module

import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

public import OAI.NumberTheory.Langlands.AG.PushAffine
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Push along affine and closed immersion: evaluation. -/

@[expose] public section
noncomputable section

open CategoryTheory Function
open OAI.NumberTheory.Langlands.AG.Space

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} [QC.HasPush f]
variable {A B : CommAlgCat.{0} k} {φ : A ⟶ B} {i : Spec B ⟶ X} {y : Y A}

namespace QC

open Langlands

variable (sq : IsPullback i (Spec.map φ) f (ofPoint y)) {M N : QC X}

/-- Evaluate push module on an affine pullback square. -/
def pushMapAt (sq : IsPullback i (Spec.map φ) f (ofPoint y)) (M : QC X) :
    ((push f).obj M).obj y →ₛₗ[(φ.hom : A →+* B)] M.obj (i.app (𝟙 B)) :=
  ((pushCounit f M).appL _).comp (((push f).obj M).mapL φ (sq.w_app (𝟙 B)).symm)

lemma pushMapAt_apply (m) : pushMapAt sq M m = (pushCounit f M).app (i.app (𝟙 B))
    (((push f).obj M).map φ (sq.w_app (𝟙 B)).symm m) := rfl

lemma bijective_pushMapAt (hf : Affine f) (M : QC X) : Bijective (pushMapAt sq M) :=
  (isPushAt_iff_spec sq).mp ((pushCounit_isPush f M).at_affine hf _)

lemma pushMapAt_naturality (g : M ⟶ N) (m) :
    pushMapAt sq N (((push f).map g).app y m) = g.app _ (pushMapAt sq M m) := by
  erw [pushMapAt_apply, ← Hom.naturality]
  exact congrArg (fun h => Hom.app h (i.app (𝟙 B)) _) (pushCounit_naturality f g)

lemma pushMapAt_unit (N : QC Y) (m) :
    pushMapAt sq ((pull f).obj N) (((pullPushAdj f).unit.app N).app y m) =
      N.map φ (sq.w_app (𝟙 B)).symm m := by
  erw [pushMapAt_apply, ← Hom.naturality]
  exact congrArg (fun h => Hom.app h (i.app (𝟙 B)) _) ((pullPushAdj f).left_triangle_components N)

lemma surjective_push_map (hf : Affine f) {g : M ⟶ N} (hg : Surjective g) :
    Surjective ((push f).map g) := by
  intro A y n
  obtain ⟨B, φ, i, sq⟩ := hf.exists_sq (ofPoint y)
  obtain ⟨v, hv⟩ := hg _ (pushMapAt sq N n)
  obtain ⟨m, rfl⟩ := (bijective_pushMapAt sq hf M).2 v
  exact ⟨m, (bijective_pushMapAt sq hf N).1 ((pushMapAt_naturality sq g m).trans hv)⟩

lemma isIso_pushCounit (hf : Affine f) [Mono f] (M : QC X) :
    IsIso (pushCounit f M) := by
  apply isIso_of_app_bijective
  intro A x
  rw [← ofPoint_id x]
  let i := ofPoint x
  let y := f.app (i.app (𝟙 A))
  have sq : IsPullback i (Spec.map (𝟙 A)) f (ofPoint y) := by
    rw [show Spec.map (𝟙 A) = 𝟙 _ from rfl, show ofPoint y = i ≫ f by
      unfold y; rw [← ofPoint_comp, ofPoint_app_id]]
    exact isPullback_of_app (by simp) (fun _ _ _ _ h => h) fun _ x z e =>
      ⟨z, (mono_iff_injective f).mp inferInstance _ e.symm, rfl⟩
  have e : (pushMapAt sq M : _ → _) = (pushCounit f M).app (i.app (𝟙 A)) := by
    funext m
    rw [pushMapAt_apply]
    exact congrArg _ (((push f).obj M).map_id y m)
  exact e ▸ bijective_pushMapAt sq hf M

def fullyFaithfulPush (hf : Affine f) [Mono f] : (push f).FullyFaithful :=
  have _hall (M) : IsIso ((pullPushAdj f).counit.app M) := isIso_pushCounit hf M
  have : IsIso (pullPushAdj f).counit := NatIso.isIso_of_isIso_app _
  (pullPushAdj f).fullyFaithfulROfIsIsoCounit

lemma map_surjective (N : QC Y) (hφ : Function.Surjective φ)
    {z : Y B} (h : Y.map φ y = z) : Function.Surjective (N.map φ h) := by
  intro w
  induction w using (N.isBC φ h).inductionOn with
  | mem m => exact ⟨m, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, _root_.map_add (N.mapL φ h) _ _⟩
  | smul b x hx =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := hφ b
    exact ⟨a • v, map_smulₛₗ (N.mapL φ h) _ _⟩

lemma surjective_pushUnit (hf : ClosedImm f) (N : QC Y) :
    Surjective ((pullPushAdj f).unit.app N) := by
  intro A y m
  obtain ⟨B, φ, i, sq⟩ := hf.affine.exists_sq (ofPoint y)
  obtain ⟨n, h⟩ := N.map_surjective (φ := φ) (hf.ring sq) (sq.w_app (𝟙 B)).symm
    (pushMapAt sq ((pull f).obj N) m)
  exact ⟨n, (bijective_pushMapAt sq hf.affine _).1 ((pushMapAt_unit sq N n).trans h)⟩

end QC

open QC

/-- For a closed immersion the pull-push adjunction unit detects its defining ideal. -/
lemma QIdeal.Defines.mem_iff_unit {I : QIdeal Y} (h : I.Defines f) (y : Y A) (a : A) :
    a ∈ I.val y ↔ ((pullPushAdj f).unit.app (unit Y)).app y a = 0 := by
  obtain ⟨B, φ, i, sq⟩ := h.closedImm.affine.exists_sq (ofPoint y)
  rw [h.val_ker y sq, RingHom.mem_ker]
  let v := ((pullPushAdj f).unit.app (unit Y)).app y a
  have e := (bijective_pushMapAt sq h.closedImm.affine ((QC.pull f).obj (unit Y))).1.eq_iff
    (a := v) (b := 0)
  unfold v at e
  rw [map_zero, pushMapAt_unit] at e
  exact e

end OAI.NumberTheory.Langlands.AG
