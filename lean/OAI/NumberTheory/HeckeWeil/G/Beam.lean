module
public import OAI.NumberTheory.HeckeWeil.G.Setup
public import OAI.NumberTheory.HeckeWeil.G.Shear
public import OAI.NumberTheory.HeckeWeil.AR.Sun

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Solar maps preserve centering and order -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {F : Frame} [Copies F]
variable {X : Web F} {Y : P → Web F}
    [Lat X] [Blocks X] [Conic X] [∀ v, Lat (Y v)] [∀ v, Blocks (Y v)]

namespace Beam

variable (b : Beam X Y) {A : F} (v : P)

@[simp] lemma center (x : X A) : Center (b.R v x) ↔ Center x := by
  unfold Center
  rw [← b.R_ten, (b.solar v).size, (b.solar v).size]

lemma pairStack (x y : X A) : b.R v (x ⊕ᵍ y) = b.R v x ⊕ᵍ b.R v y := by
  rw [pairStack_eq, b.R_stack, stack_two]; rfl

lemma R_shear (x y : X A) : b.R v (shear x y) = shear (b.R v x) (b.R v y) := by
  rw [shear, shear, b.R_mix, pairStack]

lemma mono : Monotone (b.R (A := A) v) := by
  intro x y h
  rw [← shear_iff, ← b.R_shear, (shear_iff ..).mpr h, pairStack]

end Beam

namespace Bare

variable {ν : P → ℝ} (S : Bare ν) {A : S.F} (v : P)

@[simp] lemma R_zero : S.R v (0 : S.X A) = 0 := (S.solar v).zero
@[simp] lemma R_anchor (s) : S.R v (anchor s : S.X A) = anchor s := (S.solar v).anchor s

variable (x y : S.X A)

lemma R_pairStack : S.R v (x ⊕ᵍ y) = S.R v x ⊕ᵍ S.R v y := S.beam.pairStack ..
lemma R_shear : S.R v (shear x y) = shear (S.R v x) (S.R v y) := S.beam.R_shear ..
lemma R_shift (s) : S.R v (shift x s) = shift (S.R v x) s := (S.solar v).shift x s

@[simp] lemma len_R : len (S.R v x) = len x := (S.solar v).len x
@[simp] lemma size_R : size (S.R v x) = size x := (S.solar v).size x
@[simp] lemma center_R : Center (S.R v x) ↔ Center x := S.beam.center ..

lemma dev_R : dev (S.R v x) = S.R v (dev x) := by simp [dev, R_shift]

lemma center_dev_R : Center (dev (S.R v x)) := by simp [dev_R, center_dev]

lemma centered_R : Center (shift (S.R v x) (-len x)) := by
  simpa [dev] using S.center_dev_R v x

lemma mono : Monotone (S.R (A := A) v) := S.beam.mono v

lemma ordered : OrderedSolar (S.R (A := A) v) := ⟨S.solar v, S.mono v⟩

lemma R_powPt (n : ℕ) : S.R v (powPt x n) = powPt (S.R v x) n := by
  induction n with
  | zero => exact R_zero ..
  | succ n ih => rw [powPt_succ, powPt_succ, R_ten, ih]

end OAI.NumberTheory.HeckeWeil.G.Bare
