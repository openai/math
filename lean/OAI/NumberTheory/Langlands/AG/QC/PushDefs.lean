module

public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.AG.Limits
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Pushforward and (small) global sections
-/

public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Explicit zero module. -/
@[expose, simps obj]
def zeroObj (X : Space k) : QC X where
  obj {A} _ := ModuleCat.of A Unit
  map _ _ _ := ()
  map_add' _ _ _ _ := rfl
  map_smul' _ _ _ _ := rfl
  map_id _ _ := rfl
  map_map _ _ _ _ _ := rfl
  isBC' _ _ := by
    intro _ _ _ g
    exact ⟨0, fun _ => (map_zero g).symm, fun f _ =>
      LinearMap.ext (fun _ => map_zero f)⟩

lemma isZero_zeroObj (X : Space k) : IsZero (zeroObj X) :=
  (IsZero.iff_id_eq_zero _).mpr rfl

instance : HasZeroObject (QC X) := ⟨_, isZero_zeroObj X⟩

variable (f : X ⟶ Y)

/-- Existence of the pushforward on quasi-coherent modules: pullback has
a right adjoint. -/
abbrev HasPush := (pull f).IsLeftAdjoint

open Classical in
/-- Pushforward, i.e. right adjoint to pullback if it exists, and set to
zero otherwise. -/
def push : QC X ⥤ QC Y :=
  if _ : HasPush f then (pull f).rightAdjoint else
    (Functor.const _).obj (zeroObj Y)


/-- The pull-push adjunction. -/
def pullPushAdj [h : HasPush f] : pull f ⊣ push f := by
  unfold push
  rw [dite_eq_left h]
  exact Adjunction.ofIsLeftAdjoint (pull f)

instance [HasPush f] : (push f).IsRightAdjoint :=
  (pullPushAdj f).isRightAdjoint

instance : (push f).Additive := by
  by_cases h : HasPush f
  · exact (pullPushAdj f).right_adjoint_additive
  · rw [push, dite_eq_right h]
    constructor; intro _ _ _ _; rfl

instance : (push f).Linear k := by
  by_cases h : HasPush f
  · constructor
    intro _ _ g r
    apply ((pullPushAdj f).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      Adjunction.counit_naturality, Linear.comp_smul, Functor.map_smul,
      Linear.smul_comp, Adjunction.counit_naturality]
  · rw [push, dite_eq_right h]
    constructor; intro _ _ _ _; rfl

variable (k) in
/-- Evaluation for QC modules on `pt k`. -/
@[expose]
def evalPt : QC (pt k) ⥤ ModuleCat.{0} k :=
  ev (X := pt k) (A := CommAlgCat.of k k) ()

instance : (evalPt k).Additive where
  map_add := by intros; rfl

instance : (evalPt k).Linear k where
  map_smul := by intros; rfl


/-- (Small) global sections, via absolute pushforward. If global sections
can't always be shrunk to `Type`, this is a dummy zero functor. -/
@[expose]
def secs (X : Space k) : QC X ⥤ ModuleCat.{0} k :=
  push (toPt X) ⋙ evalPt k

instance : (secs X).Additive := by unfold secs; infer_instance
instance : (secs X).Linear k := by unfold secs; infer_instance

end OAI.NumberTheory.Langlands.AG.QC
