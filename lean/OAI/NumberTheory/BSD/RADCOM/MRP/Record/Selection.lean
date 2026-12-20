module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Statement

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.MRP

def Selects (K γ K' γ' κ : ℝ) : Prop :=
  ∀ {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
    [C.ProductLength]
    {J Λ I : Type} [Fintype J] [Fintype Λ] [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} {P : PermObj C Λ I} {t : Test C J} {π : Λ → Equiv.Perm J}
    {d : Display t P.X π} {ε : ℝ} {cost : Record J → ℝ},
    0 < n → P.GoodWidth K γ n → 0 < t.Z.rk → d.Valid →
    d.Accurate P.F (ε * Real.sqrt n) → ε ≤ κ →
    (∀ r, 0 ≤ cost r) → ∑ r, cost r ≤ κ * (t.Z.rk * P.X.total.rk) →
      ∃ r, (d.result r P.π P.F).GoodWidth K' γ' n ∧ cost r ≤ (d.Y r).total.rk

class RecordSelection : Prop where
  selects {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ K' ≥ K, ∃ γ' > 0, ∃ κ > 0, Selects K γ K' γ' κ

end OAI.NumberTheory.BSD.RADCOM.MRP
