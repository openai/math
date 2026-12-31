module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PartGap

/-! Descending a local generation assertion. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base}
variable [B.Regular] [IsDense B.R]
  [GroupingKit B.R] [∀ v : B.R.Place, v.canSpec.Good]

lemma deep_fill {p : Nat.Primes} (F : LField) {a b : ℝ}
    {A : B.R.Bundle} {ι : Type} [Fintype ι] {X : ι → A.Cut}
    (h : ∀ v : FinPlace F, v.p = p →
      Finset.univ.sup (fun i => (B.place F v.toPlace).canSpec.sp a b A (X i)) = ⊤) :
    Finset.univ.sup (fun i => (B.prime p).canSpec.sp a b A (X i)) = ⊤ := by
  have g := B.groups_prime F p
  have := g.finite
  let := Fintype.ofFinite {v : FinPlace F // v.p = p}
  have k := g.any_spec (show (B.prime p).canSpec.Good from inferInstance)
    (t := fun _ => Arith.Place.canSpec _) (fun _ => inferInstance)
  apply top_unique
  rw [←gap_eq_zero, g.gap_eq_sum]
  refine Finset.sum_eq_zero fun v _ => gap_eq_zero.mpr (le_trans le_top ?_)
  rw [←h v.val v.property]
  apply Finset.sup_le
  intro i m
  rw [←k.2 v]
  exact Mor.push_mono _ (Finset.le_sup (f:=fun i => (B.prime p).canSpec.sp a b A (X i)) m)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
