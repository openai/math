module

public import OAI.NumberTheory.Langlands.DG.Left.BiaRep
public import OAI.NumberTheory.Langlands.DG.Left.Criterion
public import OAI.NumberTheory.Langlands.DG.Shuffle
import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Bilin

open _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.DG.Left DGCat lin
open scoped TensorProduct

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {B : Type} [Category.{0} B] [Preadditive B] [Linear ℚ B]
variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

variable (s : Bilin A B C)

@[instance_reducible]
def gridS : Bia (lin A) (lin B) (lin C) :=
  (s.shuffle.pull (lin C)).obj (lin C).eta

theorem gridS_bar : Obj.barMap s.gridS = s.shuffle :=
  s.shuffle.barMap_eta

private theorem pull_eta_bar {D E : DGCat.{0}} (F : Strict D E) :
    (F.bar.pull E).obj E.eta = F.enh := F.enh.pull_eta

theorem gridS_left (a : A) : s.gridS.left a = (lin.map (s.right a)).enh := by
  unfold gridS Bia.left
  rw [← Strict.comp_obj, ← Shape.Hom.comp_pull, s.shuffle_inr, pull_eta_bar]

theorem gridS_right (b : B) : s.gridS.right b = (lin.map (s.left b)).enh := by
  unfold gridS Bia.right
  rw [← Strict.comp_obj, ← Shape.Hom.comp_pull, s.shuffle_inl, pull_eta_bar]

private theorem slice_app {P : Enh (lin A) (lin C)} (F : A ⥤ C) [F.Additive]
    (e : P = (lin.map F).enh) {i j : A} (f : i ⟶ j) :
    P.h.map ((ι A).map f) ≍ (ι C).map (F.map f) := by
  subst P
  apply heq_of_eq
  rw [Strict.enh_h_map]
  rfl

theorem gridS_map {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    s.gridS.map ((ι A).map f) ((ι B).map g) =
      (ι C).map (s.hom _ _ _ _ (f ⊗ₜ g)) := by
  rw [← s.cross, (ι C).map_comp, Bia.map]
  exact congrArg₂ (fun x y => x ≫ y)
    (eq_of_heq (slice_app _ (s.gridS_right b) f))
    (eq_of_heq (slice_app _ (s.gridS_left a') g))

theorem mapGrid_eq {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    mapGrid s.gridS a b a' b' f g =
      extZero C (s.obj a b) (s.obj a' b') (s.hom _ _ _ _ (f ⊗ₜ g)) :=
  s.gridS_map f g

private theorem basis (a : A) (b : B) (a' : A) (b' : B) :
    BasisOrbit ((lin C).hom (s.obj a b) (s.obj a' b')) (mapGrid s.gridS a b a' b') := by
  refine ⟨lin.pure _ _, ?_⟩
  intro I J u v
  refine ⟨(u.tensorProduct v).map ((s.hom a a' b b').trans (extZero C _ _)), ?_⟩
  intro i j
  rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
  exact s.mapGrid_eq (u i) (v j)

theorem rep_shuffle : RepPull s.shuffle := by
  rw [← s.gridS_bar]
  exact rep_bia _ s.basis

theorem builds_shuffle (h : s.Covers) : Builds s.shuffle := by
  apply builds_covers
  intro j
  obtain ⟨a,b,⟨e⟩⟩ := h j
  exact ⟨(a,b), ⟨(ι C).mapIso e⟩⟩

end Bilin

theorem shuffleLawProof : ShuffleLaw where
  morita s h := Left.criterion s.rep_shuffle (s.builds_shuffle h)

end OAI.NumberTheory.Langlands.DG
