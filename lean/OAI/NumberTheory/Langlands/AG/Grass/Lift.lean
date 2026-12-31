module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.IsBC.Ker
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Universal property of the Grassmannian
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k} {M : QC X} {r : ℕ}

namespace Grass

lemma surjective_q (M : QC X) (r : ℕ) : QC.Surjective (q M r) :=
  fun _ ↦ surjective_q_app

set_option backward.isDefEq.respectTransparency.types false in
/-- The morphism associated to a quotient bundle on any test family. -/
def lift (a : Y ⟶ X) (M : QC X) {N : QC Y} (hN : N.HasRank r)
    (p : (QC.pull a).obj M ⟶ N) (hp : QC.Surjective p) :
    Y ⟶ Grass M r where
  app y := ⟨a.app y, (p.appL y).ker,
    (hN y).equiv ((p.appL y).quotKerEquivOfSurjective (hp y)).symm⟩
  naturality := by
    intro A B φ y
    refine (map_eq_iff.mpr ⟨(a.naturality φ y).symm, QuotientPoint.ext ?_⟩).symm
    exact IsBC.spanMap_ker (((QC.pull a).obj M).isBC φ rfl) (N.isBC φ rfl)
      (p := p.appL y) (p' := p.appL _) (p.naturality φ rfl) (hp y)

variable (a : Y ⟶ X) (M : QC X) {N : QC Y} (hN : N.HasRank r)
    (p : (QC.pull a).obj M ⟶ N) (hp : QC.Surjective p)

@[reassoc (attr := simp)]
lemma lift_π : lift a M hN p hp ≫ π M r = a := rfl

@[simp]
lemma base_lift_app (y : Y A) :
    ((lift a M hN p hp).app y).base = a.app y := rfl

lemma kernel_lift_app (y : Y A) :
    ((lift a M hN p hp).app y).pt.kernel = (p.appL y).ker := rfl

/-- Canonical identification of the original quotient bundle and the tautological one. -/
def liftIso : (QC.pull (lift a M hN p hp)).obj (Q M r) ≅ N :=
  ((surjective_q M r).pull (lift a M hN p hp)).compare hp
    (fun _ y ↦ ker_q ((lift a M hN p hp).app y))

lemma liftIso_hom : (QC.pull (lift a M hN p hp)).map (q M r) ≫
    (liftIso a M hN p hp).hom = p :=
  QC.Surjective.comp_compare_hom ..

lemma liftIso_inv : p ≫ (liftIso a M hN p hp).inv =
    (QC.pull (lift a M hN p hp)).map (q M r) :=
  QC.Surjective.comp_compare_inv ..

@[simp]
lemma liftIso_hom_app (y : Y A) (m : M.obj (a.app y)) :
    (liftIso a M hN p hp).hom.app y ((q M r).app ((lift a M hN p hp).app y) m) =
      p.app y m :=
  congrArg (·.app y m) (liftIso_hom a M hN p hp)

lemma lift_comp (b : Z ⟶ Y) :
    lift (b ≫ a) M (hN.pull b) ((QC.pull b).map p) (hp.pull b) =
      b ≫ lift a M hN p hp := rfl

lemma lift_kernel {N' : QC Y} (hN' : N'.HasRank r)
    (p' : (QC.pull a).obj M ⟶ N') (hp' : QC.Surjective p')
    (he : ∀ ⦃A⦄ (y : Y A), (p.appL y).ker = (p'.appL y).ker) :
    lift a M hN p hp = lift a M hN' p' hp' :=
  Space.hom_ext fun _ y ↦ congrArg (Point.mk (a.app y)) (QuotientPoint.ext (he y))

lemma lift_iso {N' : QC Y} (hN' : N'.HasRank r)
    (p' : (QC.pull a).obj M ⟶ N') (hp' : QC.Surjective p')
    (e : N ≅ N') (he : p ≫ e.hom = p') :
    lift a M hN p hp = lift a M hN' p' hp' := by
  apply lift_kernel
  intro A y
  ext m
  change p.app y m = 0 ↔ p'.app y m = 0
  rw [← he, QC.comp_app]
  constructor
  · intro h
    rw [h, QC.Hom.app_zero]
  · intro h
    rw [← QC.inv_hom_app e y (p.app y m), h, QC.Hom.app_zero]

variable {M}

lemma lift_pull (f : Y ⟶ Grass M r) :
    lift (f ≫ π M r) M ((hasRank_Q M r).pull f)
      ((QC.pull f).map (q M r)) ((surjective_q M r).pull f) = f :=
  Space.hom_ext fun _ y ↦
    congrArg (Point.mk (f.app y).base) (QuotientPoint.ext (ker_q (f.app y)))

end Grass
end OAI.NumberTheory.Langlands.AG
