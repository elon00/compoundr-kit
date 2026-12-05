import LeanVerify.Invariants
namespace LeanVerify
theorem compoundr_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : compoundr_kitMint st amt val = none := by
  simp [compoundr_kitMint, hLock]

theorem compoundr_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * compoundr_kitUnitCostWei) : compoundr_kitMint st amt val = none := by
  unfold compoundr_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem compoundr_kit_zero_owner_rejected (st : ContractState) :
    compoundr_kitAcceptOwner st 0 = none := by
  simp [compoundr_kitAcceptOwner]
end LeanVerify
