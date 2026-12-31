module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.PerfectStep
import OAI.NumberTheory.Langlands.AG.ChartBuild.AffineStages

/-! # Factorization of perfect points -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Space InvSystem
variable {k : Type} [Field k] [ChartedAPI k] [Covers k] [AffineSpreadLaw] [AmpleAPI]
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Any point of a charted space over a perfect algebra factors via some
perfect-QP affine. -/
lemma factor_perfect_point {X : Space k} (hx : Charted X)
    {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    ∃ B, PerfectQP (Spec B) ∧ ∃ (f : Spec B ⟶ X) (g : B ⟶ A), f.app g = x := by
  have := (isPerfect_spec p A).mpr inferInstance
  obtain ⟨_,_,_,_,s,π,h,Q⟩ := perfection_stages A p
  obtain ⟨i,y,hy⟩ := step_charted p h
    (fun i => (Q i).1.charted.isPerfect p) hx (perfection.proj p _ ≫ ofPoint x)
  obtain ⟨B,⟨e⟩⟩ := (Q i).2
  refine ⟨B,(Q i).1.of_iso e,e.hom ≫ y,
    (perfection.homLift p (𝟙 _) ≫ π i ≫ e.inv).app (𝟙 A), ?_⟩
  change ((perfection.homLift p (𝟙 _) ≫ π i ≫ e.inv) ≫ e.hom ≫ y).app (𝟙 A) = x
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,hy,
    ←Category.assoc, perfection.homLift_proj, Category.id_comp, ofPoint_id]

end OAI.NumberTheory.Langlands.AG.ChartBuild
