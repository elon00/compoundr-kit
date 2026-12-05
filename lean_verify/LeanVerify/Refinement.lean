import LeanVerify.Correctness
namespace LeanVerify
def compoundr_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (compoundr_kitMint compoundr_kitInit 2 (2 * compoundr_kitUnitCostWei)).isSome = true := by decide
example : compoundr_kitMint { compoundr_kitInit with locked := 2 } 1 compoundr_kitUnitCostWei = none := by decide
example : compoundr_kitAcceptOwner compoundr_kitInit 0 = none := by decide
end LeanVerify
