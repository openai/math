module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Late
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Label
public import OAI.NumberTheory.Langlands.Wires.RunningPeriod

/-!
# Spectators and joint kernels

Exactness and length manipulations. Joint kernel length (finite family)
commutes with spectators up to the rank factor, by induction and
representing joint kernels as range of a matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}
local notation "R" => B.R.active.wr

local notation "K" => B.W.coeff
local notation "ρ" => B.W.rank
local notation "ℓ" => Length.sb (len B.C)

variable {d : ℝ} {f : B.W.Mat X Y} {g : B.W.Mat Y Z}

lemma mass_shift (d : ℝ) (X W : B.N) :
    len B.C (B.W.eval d (X ⊗ₒ W)) = len B.C (B.W.eval d X) * ρ W := by
  rw [B.W.len_eval, B.R.rank_tensor, B.W.len_eval, mul_assoc]

lemma mono_shift (h : (K f d).Monic) (W : B.N) : (K (R f W) d).Monic := by
  rw [(len_faithful _).monic_iff, ← Wires.crk, B.R.crk_wr, mass_shift,
    Wires.crk, (len _).rk_monic h]

lemma epi_shift (h : (K f d).Epic) (W : B.N) : (K (R f W) d).Epic := by
  rw [(len_faithful _).epic_iff, ← Wires.crk, B.R.crk_wr, mass_shift,
    Wires.crk, (len _).rk_epic h]

lemma coeff_shift {f g : B.W.Mat X Y} (h : K f d = K g d) (W : B.N) :
    K (R f W) d = K (R g W) d := by
  rw [B.R.coeff_wr, B.R.coeff_wr, h]

lemma exact_shift (h : (K f d).range = (K g d).ker) (W : B.N) :
    (K (R f W) d).range = (K (R g W) d).ker := by
  rw [← ExactA.iff_range, (len_faithful _).exact_iff] at *
  constructor
  · rw [← B.W.coeff_seq, ← Active.wr_seq]
    exact dWr (by rw [Wires.Delay, B.W.coeff_seq, h.1]) _
  · rw [← Wires.crk, ← Wires.crk, B.R.crk_wr, B.R.crk_wr, ← add_mul, mass_shift,
      Wires.crk, Wires.crk, h.2]

variable {ι : Type} {A : ι → B.N}

def knot (p : ∀ i, B.W.Mat X (A i)) (d : ℝ) :=
  joint (fun i => K (p i) d)

variable (p : ∀ i, B.W.Mat X (A i)) (d : ℝ)

lemma knot_insert [DecidableEq ι] (a : Finset ι) (i : ι) :
    ℓ (knot p d (insert i a)) =
      ℓ (knot p d a) - ℓ ((K (p i) d).push (knot p d a)) := by
  have h := joint_insert_drop (fun i => K (p i) d) i a ⊤
  rw [top_inf_eq, top_inf_eq] at h
  rw [knot, ← h, sub_sub_cancel]

lemma knot_shift (W : B.N) (a : Finset ι) :
    ℓ (knot (fun i => R (p i) W) d a) = ℓ (knot p d a) * ρ W := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [knot, joint, Finset.inf_empty, Length.sb_top, mass_shift]
  | @insert i a _ ih =>
    obtain ⟨f,hf⟩ := B.W.column (knot p d a)
    have hw : (K (R f W) d).range = knot (fun i => R (p i) W) d a := by
      apply (len_faithful _).sb_eq
      · apply Finset.le_inf
        intro j hj
        rw [← delay_seq, ← Active.wr_seq]
        apply dWr
        rw [delay_seq, hf]
        exact joint_le _ hj
      · rw [ih, ← hf, ← Length.rk, ← Length.rk, ← Wires.crk, ← Wires.crk, B.R.crk_wr]
    rw [knot_insert, knot_insert, ih, ← hw, ← hf, sub_mul,
      ← Mor.range_seq, ← Mor.range_seq, ← B.W.coeff_seq, ← Active.wr_seq,
      ← B.W.coeff_seq]
    exact congrArg (_ - ·) (B.R.crk_wr ..)

lemma knot_push_shift (W : B.N) (a : Finset ι) (i : ι) :
    ℓ ((K (R (p i) W) d).push (knot (fun i => R (p i) W) d a)) =
      ℓ ((K (p i) d).push (knot p d a)) * ρ W := by
  classical
  have e := knot_shift p d W (insert i a)
  rw [knot_insert, knot_insert, knot_shift, sub_mul] at e
  exact sub_right_injective e

lemma knot_pre (f : B.W.Mat Y X) (a : Finset ι) :
    ℓ (knot (fun i => f ≫ₐ p i) d a) ≤ ℓ (knot p d a) + ℓ (K f d).ker := by
  have z : knot (fun i => f ≫ₐ p i) d a ≤ (K f d).pull (knot p d a) := by
    rw [← Mor.push_le_iff]
    apply Finset.le_inf
    intro i hi
    rw [Mor.push_le_iff, ← Mor.ker_seq, ← B.W.coeff_seq]
    exact joint_le _ hi
  refine ((len _).sb_mono z).trans ?_
  rw [Length.sb_pull]
  exact add_le_add_left ((len _).sb_mono inf_le_left) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
