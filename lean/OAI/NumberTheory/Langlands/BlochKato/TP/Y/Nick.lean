module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Apart

/-!
# Unary marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Module ℝ P]

variable {L : Type} (W : Cost P → L)

/-- Unary mark, reading by decrement along a pin. -/
def nick (x : ℕ) (p : P) : Mark (Cost P) L :=
  fun d s => W (d - poi x (max s 0 • p))

lemma nick_eq (x : ℕ) (p : P) (d) {s : ℝ} (hs : 0 ≤ s) :
    nick W x p d s = W (d - poi x (s • p)) := by rw [nick, max_eq_left hs]

lemma nick_zero (x : ℕ) (p : P) (d) : nick W x p d 0 = W d := by simp [nick]

lemma nick_one (x : ℕ) (p : P) (d) : nick W x p d 1 = W (d - poi x p) := by simp [nick]

variable [Lattice P] [CompleteLattice L] [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {W} {p q : P}

lemma nick_valid (h : Monotone W) (x : ℕ) (hp : 0 ≤ p) : Mark.Valid W (nick W x p) where
  zero _ := nick_zero ..
  le _ _ := h (sub_le_self _ (poi_nonneg.mpr (smul_nonneg (le_max_right ..) hp)))
  mono _ := fun _ _ hd => h (sub_le_sub hd le_rfl)
  anti d := fun _ _ hs => h (sub_le_sub_left (poi_le_poi.mpr
    (smul_le_smul_of_nonneg_right (max_le_max hs le_rfl) hp)) d)

lemma nick_anti (h : Monotone W) (x : ℕ) : Antitone (nick W x) :=
  fun _ _ hp _ _ => h (sub_le_sub_left (poi_le_poi.mpr
    (smul_le_smul_of_nonneg_left hp (le_max_right ..))) _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
