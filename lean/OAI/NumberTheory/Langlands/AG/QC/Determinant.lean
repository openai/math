module

public import OAI.NumberTheory.Langlands.AG.QC.Exterior
public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.Exterior.Exact

/-!
# Determinant isomorphisms

`QC.RankedSES m n i q`: pointwise short exact sequence of bundles
of outer ranks `m`, `n`. Its `det` isomorphism is the canonical
multiplicativity of the determinant.

Also `QC.exteriorZero`, `QC.exteriorOne`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory exteriorPower
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k} {M N P : QC X}
variable {A B : CommAlgCat.{0} k} {x : X A} {y : X B} {m n : ℕ}

/-- Isomorphism from pointwise equivalences. -/
def isoFromEquivs (e : ∀ {A} (x : X A), M.obj x ≃ₗ[A] N.obj x)
    (h : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (eq : X.map φ x = y) v,
      e y (M.map φ eq v) = N.map φ eq (e x v)) : M ≅ N where
  hom := Hom.mk' (fun x => (e x).toLinearMap) h
  inv := Hom.mk' (fun x => (e x).symm.toLinearMap) (by
    intro A B x y φ eq v
    apply (e y).injective
    simp [h])
  hom_inv_id := hom_ext fun _ x => (e x).symm_apply_apply
  inv_hom_id := hom_ext fun _ x => (e x).apply_symm_apply

/-- Pointwise short exact sequence of bundles of constant rank. -/
def RankedSES (m n : ℕ) (i : M ⟶ N) (q : N ⟶ P) : Prop :=
  ∀ ⦃A⦄ (x : X A), Exterior.SES m n (i.appL x) (q.appL x)

namespace RankedSES

variable {i : M ⟶ N} {q : N ⟶ P}
lemma left (h : RankedSES m n i q) : M.HasRank m := fun _ x => (h x).left

lemma right (h : RankedSES m n i q) : P.HasRank n := fun _ x => (h x).right

lemma middle (h : RankedSES m n i q) : N.HasRank (m+n) := fun _ x => (h x).middle

lemma surjective (h : RankedSES m n i q) : Surjective q := fun _ x => (h x).surj

lemma pull (h : RankedSES m n i q) (f : Y ⟶ X) :
    RankedSES m n ((QC.pull f).map i) ((QC.pull f).map q) :=
  fun _ y => h (f.app y)

abbrev atIso (h : RankedSES m n i q) (x : X A) :
    ((M.exterior m).tensor (P.exterior n)).obj x ≃ₗ[A] (N.exterior (m+n)).obj x :=
  (h x).det

/-- Canonical determinant isomorphism. -/
def det (h : RankedSES m n i q) :
    (M.exterior m).tensor (P.exterior n) ≅ N.exterior (m+n) :=
  isoFromEquivs (fun x => h.atIso x) (by
    intro A B x y φ eq t
    induction t using tensor_induction with
    | zero => simp
    | add _ _ hx hy => simp [hx,hy]
    | tmul a b =>
      exact (h x).naturality (h y) (M.mapL φ eq) (N.mapL φ eq) (P.mapL φ eq)
        (i.naturality φ eq) (q.naturality φ eq) a b)

lemma det_pull (h : RankedSES m n i q) (f : Y ⟶ X) :
    (h.pull f).det = (QC.pull f).mapIso h.det := rfl
lemma det_wedge (h : RankedSES m n i q)
    (v : Fin m → M.obj x) (w : Fin n → N.obj x) :
    h.det.hom.app x (M.wedge v ⊗ₜ P.wedge (q.app x ∘ w)) =
      N.wedge (Fin.append (i.app x ∘ v) w) :=
  (h x).det_ιMulti ..

lemma det_naturality (h : RankedSES m n i q) {M' N' P' : QC X}
    {i' : M' ⟶ N'} {q' : N' ⟶ P'} (h' : RankedSES m n i' q')
    (a : M ⟶ M') (b : N ⟶ N') (c : P ⟶ P') (hi : a ≫ i' = i ≫ b)
    (hq : b ≫ q' = q ≫ c) :
    tensorHom (a.exterior m) (c.exterior n) ≫ h'.det.hom =
      h.det.hom ≫ b.exterior (m+n) := by
  apply tensor_hom_ext
  intro A x u v
  have e := (h x).naturality (h' x) (a.appL x) (b.appL x) (c.appL x)
    (fun z => congrArg (·.app x z) hi) (fun z => congrArg (·.app x z) hq) u v
  simp only [Exterior.map_linear] at e
  exact e

end RankedSES
/-- To test naturality from an exterior power, it suffices to test on wedges. -/
lemma exterior_naturality
    (e : ∀ {A} (x : X A), (M.exterior m).obj x →ₗ[A] N.obj x)
    (h : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (eq : X.map φ x = y) v,
      e y (M.wedge (M.map φ eq ∘ v)) = N.map φ eq (e x (M.wedge v)))
    (φ : A ⟶ B) (eq : X.map φ x = y) (t) :
    e y ((M.exterior m).map φ eq t) = N.map φ eq (e x t) := by
  induction t using exterior_induction with
  | zero => simp
  | add _ _ hx hy => simp [hx,hy]
  | smul _ _ hx => simp [hx]
  | wedge v => rw [exterior_map_wedge, h]

/-- Zeroth exterior power. -/
def exteriorZero (M : QC X) : M.exterior 0 ≅ unit X :=
  isoFromEquivs (fun _ => zeroEquiv _ _)
    (exterior_naturality (M := M) (m := 0) (N := unit X)
      (fun _ => (zeroEquiv _ _).toLinearMap) (by
      intro A B x y φ eq v
      change zeroEquiv _ _ (ιMulti _ _ (M.map φ eq ∘ v)) =
        φ (zeroEquiv _ _ (ιMulti _ _ v))
      rw [zeroEquiv_ιMulti, zeroEquiv_ιMulti, map_one]))

@[simp]
lemma exteriorZero_wedge (v : Fin 0 → M.obj x) :
    M.exteriorZero.hom.app x (M.wedge v) = (1 : A) :=
  zeroEquiv_ιMulti ..
lemma exteriorZero_naturality (f : M ⟶ N) :
    f.exterior 0 ≫ N.exteriorZero.hom = M.exteriorZero.hom := by
  apply exterior_hom_ext
  intro A x v
  rw [comp_app, Hom.exterior_app_wedge, exteriorZero_wedge, exteriorZero_wedge]

/-- First exterior power. -/
def exteriorOne (M : QC X) : M.exterior 1 ≅ M :=
  isoFromEquivs (fun _ => oneEquiv _ _)
    (exterior_naturality (fun _ => (oneEquiv _ _).toLinearMap) (by
      intro A B x y φ eq v
      change oneEquiv _ _ (ιMulti _ _ (M.map φ eq ∘ v)) =
        M.map φ eq (oneEquiv _ _ (ιMulti _ _ v))
      rw [oneEquiv_ιMulti, oneEquiv_ιMulti]; rfl))

@[simp]
lemma exteriorOne_wedge (v : Fin 1 → M.obj x) :
    M.exteriorOne.hom.app x (M.wedge v) = v 0 :=
  oneEquiv_ιMulti ..

lemma exteriorOne_naturality (f : M ⟶ N) :
    f.exterior 1 ≫ N.exteriorOne.hom = M.exteriorOne.hom ≫ f := by
  apply exterior_hom_ext
  intro A x v
  rw [comp_app, comp_app, Hom.exterior_app_wedge, exteriorOne_wedge, exteriorOne_wedge]
  rfl

end OAI.NumberTheory.Langlands.AG.QC
