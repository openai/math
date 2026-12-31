module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.CostDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostRules.Cost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Evaluation

/-!
# Cost laws API

See `APIClosure`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open scoped Ac
namespace Assay

variable {F B : Type} [Field F] [NumberField F]

/-- Properties of projection cost. -/
structure CostLaw (s : Assay F B) (U : Ultrafilter ℕ+) : Prop where
  tendsto {A D : Row s.C} (p : A.Proj D) : Tendsto (s.costAt p) U (𝓝 (s.cost U p))
  rules : CostRules (s.cost U)
  pre_le {A A' D : Row s.C} (p : A.Proj D) (q : A'.Proj D)
      {f : Mor A.obj A'.obj} (hf : s.Small f) (e : p.hom = f ≫ₐ q.hom) :
    s.cost U p ≤ s.cost U q
  graph {A D : Row s.C} (h : A.Same D)
      (f : Mor A.obj D.obj) (p : h.sum.Proj D) (e : p.hom = bip.desc f (aid _))
      {g : ℕ+ → (F →+* ℂ) → ℝ} {t : ℝ}
      (hb : ∀ᶠ K in U, ∀ σ, 0 ≤ g K σ ∧
        ∀ i j, ‖σ (s.ev f K i j)‖ ≤ Real.exp (g K σ))
      (hl : Tendsto (fun K ↦ (𝔼 σ, g K σ) / K.val) U (𝓝 t)) :
    s.cost U p ≤ A.dim * t

lemma CostLaw.pre {s : Assay F B} {U} (h : s.CostLaw U)
    {A D E : Row s.C} (p : A.Proj D) (q : D.Proj E) (hp : s.Small p.hom)
    {g} (hg : s.Small g) (e : g ≫ₐ p.hom = aid _) :
    s.cost U (p.seq q) = s.cost U q := by
  apply le_antisymm (h.pre_le _ _ hp rfl)
  apply h.pre_le _ _ hg
  change q.hom = g ≫ₐ p.hom ≫ₐ q.hom
  rw [← Mor.seq_assoc, e, Mor.aid_seq]

lemma CostLaw.zero_of_small {s : Assay F B} {U} (h : s.CostLaw U)
    {A D : Row s.C} (p : A.Proj D) (hp : s.Small p.hom) : s.cost U p = 0 := by
  apply le_antisymm _ (h.rules.nonneg _)
  rw [← h.rules.refl D]
  exact h.pre_le _ _ hp (Mor.seq_aid _).symm

end Assay

class CostAPI : Prop where
  law : ∀ {F B} [Field F] [NumberField F] (s : Assay F B)
    {U : Ultrafilter ℕ+}, U.toFilter ≤ atTop → s.CostLaw U

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
