import LeanVerify.Transitions
namespace LeanVerify
def compoundr_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= compoundr_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
