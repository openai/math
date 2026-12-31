module

public import OAI.MathematicalPhysics.NewtonianGravity.LegBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

/-!
# Terminal wing and dials

These are two interfaces in the calibration at a fold.

* At a prepared spin and trajectory there will still be a pair of
  residuals to correct. Spin serves for one; for the second the
  terminal wing includes a sequence of adjustable windings —
  **dials**. See “The frames and their variations” and “Making the
  windings integral”.
* `Terminal.CanAim`: produce a terminal wing with 20 such dials,
  aiming the final frame to high accuracy at the nominal dial values.
  This uses the high precision steering result, so we have a *fixed
  number* of correction stages here. Each dial has unit-order east
  (base) response. Filling the dials with true windings, at close to
  nominal values, realizes the wing as a regular passage; this also
  sets the attenuation.
* `Terminal.Tune`: abstract tuning for the remaining scalar residual
  `H`. This includes the final correction by changing the entrance
  binding, producing **two** entrance winding candidates giving
  opposite signs (see “Selecting two entrance windings”).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

open Ul
open scoped Gauge Pair

abbrev m : ℕ := 20

/-- Accuracy exponent for the fine steering; also the exponent for
filling next to the seed. -/
abbrev prec : ℚ := 1 / 10^8

/-- Transmission cost from the terminal wing. -/
abbrev cost : ℚ := Exp.r - 2.5 * prec

/-- Schedule of exponents for adjustable winds (zero-based).
They must be spaced closely enough that each can correct for
rounding the previous one. -/
def ell (i : ℕ) : ℚ := 0.4 ^ (m-i+1) + 1 / 10^9

abbrev Dials := Fin m → Pair

variable [World]

def basis (i : Fin m) : Ul Dials := std (Pi.single i Pair.e₁)

@[ultra] def dial (i : Fin m) (d : Ul Dials) : Ul Pair := d (std i)

/-- Nominal dial parameters: the first component uses the schedule,
the second is zero. -/
def nominal (c : Clock) : Ul Dials :=
  std (fun K : ℝ ↦ fun i : Fin m ↦ ((Real.exp (-K * ell i), 0) : Pair)) c.K

structure Filled (c : Clock) (d : Ul Dials) : Prop where
  mesh (i : Fin m) : UMesh (dial i d)
  fst (i : Fin m) : (dial i d).fst ≍⟦c.g⟧ c.s (ell i)
  snd (i : Fin m) : (dial i d).snd ≍⟦c.g⟧ c.s (1.5 * ell i)

def base (c : Clock) (u : Ul ℝ) (x : Ul Pair) :=
  Leg.atZero (pair (nominal c) u) x

/-- Wing properties: specified east/north transport, center at the
origin (all up to small errors), east sensitivity to each dial,
transmission cost on filling. -/
structure Wing (T : Setup) (c : Clock) (u : Ul ℝ) (x : Ul Pair) (M N : Ul Pair.End)
    (L : Leg (Dials × ℝ)) : Prop where
  valid : L.Valid c.l (base c u x)
  center : un (L.center (base c u x)) ≼⟦c.g⟧ c.s prec
  east : un (L.east (base c u x) - M) ≼⟦c.g⟧ c.s prec
  north : un (L.north (base c u x) - N) ≼⟦c.g⟧ c.s prec
  sensitivity (i : Fin m) :
    (ud L.center (base c u x) (pair (pair (basis i) 0) 0)).fst ≍⟦c.l⟧ 1
  filled {y} : un (y - base c u x) ≺⟦c.l⟧ 1 → Filled c y.fst.fst →
    L.Wet T y.fst.snd y ∧ L.q y ≍⟦c.g⟧ c.s cost

def CanAim (T : Setup) (c : Clock) : Prop :=
  ∀ u x M N, u - 1 ≺⟦⊥⟧ 1 → un x < std T.r →
    udet M = 1 → udet N = 1 → un M ≼⟦⊥⟧ 1 → un N ≼⟦⊥⟧ 1 →
    ∃ L, Wing T c u x M N L

/-! ### Scalar tuning -/

def seat (c : Clock) := pair (nominal c) (c.s 0.4)

abbrev Task := Ul (Dials × ℝ) → Ul ℝ

/-- Candidate entrance binding. B is the binding derivative of
the action. -/
structure Candidate (c : Clock) (p : Pair) (H B : Task) (d : Ul Dials) (i : Ul ℝ) : Prop where
  pos : 0 < i
  near : i - c.s 0.4 ≺⟦c.g⟧ c.s 0.4
  value : H (pair d i) ≍⟦c.g⟧ c.s 1
  wind : ∃ k : Ul ℤ, ∀ w : Cal, w.p = std p → 2 * B (pair d i) + w.turn k i = 0

def Tune (c : Clock) : Prop :=
  ∀ (p : Pair) (H B : Task), Wind.Pos p →
    Good c.g ⊤ H (seat c) 1 → Good c.g ⊤ B (seat c) 1 →
    H (seat c) ≼⟦c.g⟧ c.s prec →
    (∀ j, ud H (seat c) (pair (basis j) 0) ≍⟦c.g⟧ 1) →
    ud H (seat c) (pair 0 1) ≍⟦c.g⟧ 1 →
    ∃ d i₁ i₂,
      un (d - nominal c) ≼⟦c.g⟧ c.s Focus.precision ∧ Filled c d ∧
      Candidate c p H B d i₁ ∧ Candidate c p H B d i₂ ∧
      i₁ - i₂ ≼⟦c.g⟧ c.s 1 ∧ H (pair d i₁) < 0 ∧ 0 < H (pair d i₂)

def Spec : Prop :=
  ∀ [World] (T : Setup), T.Good → T.Detect → Frame.CanSteer T →
    ∀ c : Clock, CanAim T c ∧ Tune c

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

/-!
## The dial schedule

The ell inequalities give room to step from the fine steering precision
through the dials to the final entrance winding. The factor 2.5 in
`ell_next` corresponds to rounding the winds.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

open Ul
open scoped Gauge Pair

lemma prec_pos : 0 < prec := by decide +kernel

lemma ell_start : ell 0 < prec := by decide +kernel

lemma ell_end : 0.4 < ell m := by decide +kernel

lemma ell_next (i : ℕ) : ell (i+1) < 2.5 * ell i := by
  unfold ell
  by_cases h : i < m
  · rw [show m-i+1 = m-(i+1)+1+1 by omega, pow_succ _ (m-(i+1)+1)]
    linarith
  · rw [show m-(i+1) = 0 by omega, show m-i = 0 by omega]
    decide +kernel

lemma ell_gt (i : ℕ) : Focus.precision < ell i :=
  lt_add_of_nonneg_of_lt (by positivity) (by decide +kernel)

lemma ell_pos (i : ℕ) : 0 < ell i := lt_trans (by decide +kernel) (ell_gt i)

variable [World]

lemma norm_basis (i : Fin m) : un (basis i) = 1 := by
  unfold basis
  transfer
  rw [Pi.norm_single, Pair.norm_e₁]

lemma dial_basis_same (i : Fin m) : dial i (basis i) = std Pair.e₁ := by
  unfold basis
  transfer
  exact Pi.single_eq_same i _

lemma dial_basis_ne {i j : Fin m} (h : i ≠ j) : dial i (basis j) = 0 := by
  unfold basis
  transfer
  exact Pi.single_eq_of_ne h _

lemma dial_max (d : Ul Dials) : ∃ i, un d = un (dial i d) := by
  transfer
  generalize Ul.rep d _ = r
  obtain ⟨i, -, e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (fun i => nnnorm (r i))
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, e]
  rfl

lemma dial_nominal (i : Fin m) (c : Clock) :
    dial i (nominal c) = pair (c.s (ell i)) 0 := by
  rw [nominal, Clock.s, Gauge.Scale.ofHeight_apply]
  transfer
  rfl

lemma nominal_size (c : Clock) : un (nominal c) ≺⟦c.g⟧ c.s Focus.precision := by
  obtain ⟨i, h⟩ := dial_max (nominal c)
  rw [h, dial_nominal]
  unfold Clock.g
  trop [c.s_small.lt (ell_gt i)]

lemma nominal_small (c : Clock) : un (nominal c) ≺⟦c.g⟧ 1 :=
  (nominal_size c).trans (c.s_small.lt_one (by decide +kernel))

lemma seat_small (c : Clock) : un (seat c) ≺⟦c.g⟧ 1 := by
  unfold seat
  trop [nominal_small c, c.tiny]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal
