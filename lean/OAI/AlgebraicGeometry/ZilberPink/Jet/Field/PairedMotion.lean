module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Seeds

/-!
# Paired motion

uses Availability perturbation and cut API.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

open FlagInterpolation

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]

structure Duo (p : V → Prop) (x y : K) : Prop where
  left : Holds p x
  err : Holds (Availability.Mist p) (x-y)

variable {I : Type} [Fintype I] [DecidableEq I]

structure MatrixPair (p : V → Prop) (g h : GL I K) : Prop where
  left : Both p g
  err : MaxEntry (Availability.Mist p) (g.val-h.val)

variable {p : V → Prop} [Alcove p]

namespace Duo
variable {x y z w : K}

lemma refl (h : Holds p x) : Duo p x x :=
  ⟨h,by rw [sub_self]; exact .zero⟩

lemma right (a : Duo p x y) : Holds p y := by
  simpa using a.left.sub (a.err.relax Availability.Mist.cheaper)

lemma add (a : Duo p x y) (b : Duo p z w) :
    Duo p (x+z) (y+w) :=
  ⟨a.left.add b.left, by rw [add_sub_add_comm]; exact a.err.add b.err⟩

lemma mul (a : Duo p x y) (b : Duo p z w) :
    Duo p (x*z) (y*w) :=
  ⟨a.left.mul b.left, by
    rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
    exact (a.left.mul b.err).add (a.err.mul b.right)⟩

lemma inv (a : Duo p x y) (l : Holds p x⁻¹) (hx : x ≠ 0) :
    Duo p x⁻¹ y⁻¹ := by
  have e : Holds (Availability.Mist p) (y*x⁻¹-1) := by
    simpa [neg_sub,_root_.sub_mul,hx] using a.err.neg.mul l
  have r : Holds p y⁻¹ := by
    simpa [← _root_.mul_assoc,hx] using l.mul e.near_inv
  exact ⟨l,by
    rw [show x⁻¹ - y⁻¹ = (y*x⁻¹-1) * y⁻¹ by
      rw [_root_.sub_mul,mul_right_comm y, mul_inv_cancel₀ (left_ne_zero_of_mul e.near_ne)]
      simp]
    exact e.mul r⟩

end Duo

/-- Displacement checked on generators. -/
lemma duos [CharZero K] (S : Set K) (σ : K →+* K)
    (l : ∀ x ∈ adjoin ℚ S, Holds p x)
    (d : ∀ x ∈ S, Holds (Availability.Mist p) (x-σ x)) :
    ∀ x ∈ adjoin ℚ S, Duo p x (σ x) := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x h => exact ⟨l x (subset_adjoin ℚ S h), d x h⟩
  | algebraMap q =>
    simp only [eq_ratCast,_root_.map_ratCast]
    exact .refl (l _ (by rw [← eq_ratCast (algebraMap ℚ K)]; exact IntermediateField.algebraMap_mem _ _))
  | add _ _ _ _ a b => rw [_root_.map_add]; exact a.add b
  | mul _ _ _ _ a b => rw [_root_.map_mul]; exact a.mul b
  | inv x h a =>
    by_cases e : x = 0
    · simpa [e] using a
    rw [map_inv₀]
    exact a.inv (l _ (inv_mem h)) e

namespace MatrixPair

variable {g h : GL I K}

lemma right (a : MatrixPair p g h) : Both p h := by
  have b : MaxEntry (Availability.Mist p) ((h*g⁻¹).val-1) := by
    simpa [neg_sub,Matrix.sub_mul] using a.err.neg.mul a.left.back
  have c : Both p (h*g⁻¹) := b.mist_both
  simpa using c.mul a.left

lemma inv (a : MatrixPair p g h) : MatrixPair p g⁻¹ h⁻¹ :=
  ⟨a.left.inv, by
    have t := (a.left.back.mul a.err).mul a.right.back
    simpa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc] using t.neg⟩

omit [Alcove p] in
lemma entry (a : MatrixPair p g h) (i j) :
    Duo p (g.val i j) (h.val i j) :=
  ⟨a.left.val i j,a.err i j⟩

lemma blur (a : MatrixPair p g h) {F G}
    (b : NearFlags (Availability.Mist p) F G) :
    NearFlags (Availability.Mist p) (push g.val F) (push h.val G) :=
  (b.act a.left).trans (.rel _ a.err a.left a.right) Availability.Mist.cheaper

end MatrixPair

lemma blur_duos {L : Type} [Field L] {F : ModuleFlag L I}
    (f : F.Good) (a b : L →+* K) (s : ∀ z, Duo p (a z) (b z)) :
    NearFlags (Availability.Mist p) (F.vecScale a) (F.vecScale b) := by
  obtain ⟨g,w,rfl⟩ := f.exists_framed
  rw [ModuleFlag.scale_frame,ModuleFlag.scale_frame]
  have d : MatrixPair p (GeneralLinearGroup.map a g) (GeneralLinearGroup.map b g) :=
    ⟨⟨fun i j => (s (g.val i j)).left,
      by rw [← _root_.map_inv]; exact fun i j => (s (g⁻¹.val i j)).left⟩,
     fun i j => (s (g.val i j)).err⟩
  have eq (f : L →+* K) :
      (GeneralLinearGroup.map f g).val = g.val.map f := rfl
  simpa only [eq] using NearFlags.framed w d.err d.left d.right

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
