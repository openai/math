module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Retracts of filtered spaces
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function OAI.NumberTheory.Transcendence.PeriodBounds
open FlagInterpolation

variable {K : Type} [Field K]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

/-- Split injection of filtered objects, with specified filtered
retraction. -/
structure Split (F : Tape K i) (G : Tape K j)
    (f : Matrix j i K) (r : Matrix i j K) : Prop where
  left : r * f = 1
  maps : Maps F G f
  retract : Maps G F r

namespace Split

variable {F : Tape K i} {G : Tape K j} {f : Matrix j i K} {r : Matrix i j K}
section
omit [DecidableEq j]

lemma pull_eq (h : Split F G f r) : pull f G = F := by
  apply le_antisymm _ (le_pull.mpr h.maps)
  rw [← maps_one_iff, ← h.left]
  exact h.retract.mul Maps.of_pull

lemma push_eq (h : Split F G f r) : push r G = F := by
  apply le_antisymm (push_le.mpr h.retract)
  rw [← maps_one_iff, ← h.left]
  exact Maps.to_push.mul h.maps

end

lemma comp {l : Type} [Fintype l] {H : Tape K l} {g : Matrix l j K} {s : Matrix j l K}
    (k : Split G H g s) (h : Split F G f r) : Split F H (g * f) (r * s) where
  left := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc s, k.left, Matrix.one_mul, h.left]
  maps := k.maps.mul h.maps
  retract := h.retract.mul k.retract

lemma forward (F : Tape K i) (X : GL i K) :
    Split F (push X.val F) X.val X⁻¹.val where
  left := X.inv_mul
  maps := Maps.to_push
  retract := by rw [← push_le, ← push_mul, X.inv_mul, push_one]

lemma back (F : Tape K i) (X : GL i K) :
    Split (push X.val F) F X⁻¹.val X.val :=
  ⟨X.mul_inv, (forward F X).retract, Maps.to_push⟩

lemma act (h : Split F G f r) (X : GL i K) (Y : GL j K) :
    Split (push X.val F) (push Y.val G) (Y.val * f * X⁻¹.val) (X.val * r * Y⁻¹.val) := by
  rw [Matrix.mul_assoc X.val]
  exact ((forward G Y).comp h).comp (back F X)

lemma act_left (h : Split F G f r) {X : GL i K} {Y : GL j K}
    {w : Matrix j i K} (hw : w * X.val = Y.val * f) :
    Split (push X.val F) (push Y.val G) w (X.val * r * Y⁻¹.val) := by
  have := h.act X Y
  rwa [← hw, Matrix.mul_assoc w, X.mul_inv, Matrix.mul_one] at this

lemma act_right (h : Split F G f r) {X : GL i K} {Y : GL j K}
    {w : Matrix i j K} (hw : w * Y.val = X.val * r) :
    Split (push X.val F) (push Y.val G) (Y.val * f * X⁻¹.val) w := by
  have := h.act X Y
  rwa [← hw, Matrix.mul_assoc w, Y.mul_inv, Matrix.mul_one] at this

end Split
end OAI.AlgebraicGeometry.ZilberPink.Availability
