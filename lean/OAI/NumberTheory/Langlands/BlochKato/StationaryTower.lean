module

public import OAI.NumberTheory.Langlands.BlochKato.Harmonic
public import OAI.NumberTheory.Langlands.FRep.Level

/-!
# Harmonic comparisons at all levels

Compatibility wrappers, any extension K/F then L/K.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

open Langlands.FinPlace Langlands.FRep
open scoped TensorProduct

variable [PeriodRings]
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field L] [NumberField L]
  {p : ℕ} [Fact p.Prime]
  {Z H : Type*} [Group Z] [AddCommGroup H] [Module ℂ H]
  {π : Z →* AbsGal F} {hπ : Function.Surjective π} {σ : Representation ℂ Z H}
  {X : FRep (QpBar p) (AbsGal F)} {R : FRep ℂ Z}
  [Algebra (QpBar p) ℂ]
  (e : ((X.selmerTower p ∅).extendScalars ℂ).Equiv (R.ρ.stationary σ π hπ))
  (i : ClosureHom F K)

abbrev levelStationary :=
  ((R.ρ.linHom σ).fixed (i.range.comap π)).subtype ∘ₗ (levelComparison e i).toLinearMap

private theorem levelTrace (l : ClosureHom F L)
    (f : (X.galRes i).selmer (above i.base ∅) →ₗ[QpBar p]
      (X.galRes l).selmer (above l.base ∅))
    {I : Type*} [Fintype I] (z : I → Z)
    (h : ∀ x, X.galAtGerm l (f x) = ∑ r, X.germRep (π (z r)) (X.galAtGerm i x))
    (x) :
    levelStationary e l (f.baseChange ℂ x) =
      ∑ r, R.ρ.linHom σ (z r) (levelStationary e i x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul]
    exact levelComparison_trace e i l z y (f y) (h y) a

variable (j : ClosureHom K L)

lemma levelStationary_up (x) :
    levelStationary e (j.comp i) ((X.selmerUp p ∅ i j).baseChange ℂ x) =
      levelStationary e i x := by
  rw [levelTrace e _ _ _ (fun _ : Unit => 1)]
  · simp
  · intro y; simp only [galAtGerm_up, map_one, Module.End.one_apply, Fintype.sum_unique]

lemma levelStationary_down [Fintype (AbsGal K ⧸ j.range)]
    (z : AbsGal K ⧸ j.range → Z) (hz : ∀ r, π (z r) = i.galMap r.out)
    (x) :
    levelStationary e i ((X.selmerDown p ∅ i j).baseChange ℂ x) =
      ∑ r, R.ρ.linHom σ (z r) (levelStationary e (j.comp i) x) := by
  refine levelTrace e _ _ _ z ?_ x
  intro y; simp only [galAtGerm_down, hz]

lemma levelStationary_conj (z x) :
    levelStationary e (conjLevel i (π z))
        ((X.selmerConj p ∅ i (π z)).toLinearMap.baseChange ℂ x) =
      R.ρ.linHom σ z (levelStationary e i x) := by
  rw [levelTrace e _ _ _ (fun _ : Unit => z)]
  · rw [Fintype.sum_unique]
  · intro y; rw [Fintype.sum_unique]
    exact X.galAtGerm_conj ..

end OAI.NumberTheory.Langlands.BlochKato
