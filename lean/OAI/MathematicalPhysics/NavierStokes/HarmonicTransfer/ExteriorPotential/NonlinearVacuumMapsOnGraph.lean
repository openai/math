module

import Mathlib.Topology.MetricSpace.Contracting

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotentialDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leibniz
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Nonlinear vacuum maps on the graph from flat data

Given the three components of potential velocity on the flat wall,
continue to a new graph by the harmonic first-order recursion (`Defs`).
Here we prove convergence, bounds, and the conservation identities at
the graph. These apply to arbitrary flat data.

Given the flat-wall operators, we get both self-field and incident-field
operators. Assuming conditions on flat data (`WallLaws`), we show convergence
of graph conversion and prove the wall identities concerning pressure,
tangential velocity and flux.

Conversion to the flat wall uses the divergence theorem between graphs.
Integrated over a horizontal set, the change in flux per area between
the two graphs is compensated by the horizontal-component flux between
graphs. This avoids any low-frequency pole problem in prescribing
normal data. Here we work purely through Taylor formulas and primitive
fluxes, so need no global correction at infinity.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

variable [Scale]

variable {τ : Tile 𝓡}

lemma half_real : (half : Sheet τ) = (1 / 2 : 𝓡) • 1 := by
  rw [half, one_div, ← algebraMap_smul 𝓒 (2⁻¹ : 𝓡), map_inv₀, map_ofNat]

theorem two_mul_half : 2 * (half : Sheet τ) = 1 := by
  have : (2 : 𝓒) • half = (1 : Sheet τ) := smul_inv_smul₀ two_ne_zero _
  simpa only [two_mul, two_smul] using this

theorem norm_half : ‖(half : Sheet τ)‖ = 1 := by
  rw [half, norm_smul, norm_inv, norm_ofNat_col, norm_one, inv_one, one_mul]

theorem norm_factor (n : ℕ) : ‖(n + 1 : 𝓒)⁻¹‖ = 1 := by
  rw [norm_inv, ← Nat.cast_add_one, norm_natCast_col (Nat.succ_ne_zero _), inv_one]

theorem Valid.norm {y : Sheet τ} (h : Valid y) : ‖y‖ ≤ 1 := by
  unfold Valid at h
  trop [h, norm_half (τ := τ)]

namespace Balcony

variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝓒 R]
  {v : Dir → Sheet τ} {B : ℝ}

/-- Inside radius of convergence. -/
def Reach (b : Balcony τ R) : Prop := ‖b.lift‖ * ‖K‖ < 1

end Balcony

theorem Valid.reach {y : Sheet τ} (hy : Valid y) : (balcony y).Reach := by
  show ‖y - half‖ * ‖K‖ < 1
  unfold Valid at hy
  trop

namespace Balcony

variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝓒 R]
  {v : Dir → Sheet τ} {B : ℝ}

/-! ## Convergence -/

variable [FrameCap (τ.prod zTile)]

theorem norm_step (h : ∀ d, ‖v d‖ ≤ B) (n d) : ‖taylorStep n v d‖ ≤ ‖K‖ * B := by
  cases d <;> simp only [taylorStep, two_mul]
  · trop [dz_bound (v .w), h .w, norm_factor n]
  · trop [da_bound (v .w), h .w, h .a, norm_factor n]
  · trop [dz_bound (v .z), da_bound (v .a), h .z, h .a, h .w, norm_factor n]

theorem norm_coeff (h : ∀ d, ‖v d‖ ≤ B) (n d) : ‖taylorFrom v n d‖ ≤ ‖K‖ ^ n * B := by
  induction n generalizing d with
  | zero => rw [pow_zero, one_mul]; exact h d
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact norm_step ih n d

variable [NormOneClass R]

theorem norm_term (b : Balcony τ R) (h : ∀ d, ‖v d‖ ≤ B) (d n) :
    ‖term b v d n‖ ≤ (‖b.lift‖ * ‖K‖) ^ n * B := by
  rw [mul_pow, mul_assoc]
  exact (norm_mul_le ..).trans
    (mul_le_mul (norm_pow_le ..) ((b.norm_board _).trans (norm_coeff h n d))
    (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))

theorem norm_intTerm (b : Balcony τ R) (h : ∀ d, ‖v d‖ ≤ B) (d n) :
    ‖intTerm b v d n‖ ≤ ‖b.lift‖ * ((‖b.lift‖ * ‖K‖) ^ n * B) := by
  rw [intTerm, norm_smul, norm_factor, one_mul, pow_succ', mul_assoc]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_term b h d n) (norm_nonneg _))

namespace Reach
variable {b : Balcony τ R} (hy : b.Reach)
include hy

section
omit [FrameCap (τ.prod zTile)] [NormOneClass R]

private theorem geo : Summable fun n : ℕ => (‖b.lift‖ * ‖K‖) ^ n :=
  summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hy

private theorem term_factor (hb : 0 ≤ B) (n : ℕ) :
    (‖b.lift‖ * ‖K‖) ^ n * B ≤ B :=
  mul_le_of_le_one_left hb (pow_le_one₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_of_lt hy))

end

variable [CompleteSpace R]

theorem hasSum_val (v d) : HasSum (term b v d) (val b v d) :=
  ((geo hy).mul_right ‖v‖).of_norm_bounded (norm_term b (norm_le_pi_norm v) d) |>.hasSum

theorem hasSum_prim (v d) : HasSum (intTerm b v d) (prim b v d) :=
  (((geo hy).mul_right ‖v‖).mul_left _).of_norm_bounded
    (norm_intTerm b (norm_le_pi_norm v) d) |>.hasSum

section
variable [IsUltrametricDist R]
omit [CompleteSpace R]

theorem norm_val (h : ∀ d, ‖v d‖ ≤ B) (d) : ‖val b v d‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun n =>
    (norm_term b h d n).trans (term_factor hy ((norm_nonneg _).trans (h d)) n)

theorem norm_prim (h : ∀ d, ‖v d‖ ≤ B) (d) :
    ‖prim b v d‖ ≤ ‖b.lift‖ * B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun n =>
    (norm_intTerm b h d n).trans
      (mul_le_mul_of_nonneg_left (term_factor hy ((norm_nonneg _).trans (h d)) n) (norm_nonneg _))

end

/-! ## Linearity -/

section
omit hy [FrameCap (τ.prod zTile)]

theorem coeff_add (v w : Dir → Sheet τ) (n) :
    taylorFrom (v + w) n = taylorFrom v n + taylorFrom w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [taylorFrom, ih]
    funext d
    cases d <;>
      simp only [Pi.add_apply, taylorStep, map_add,
        mul_add, smul_add, smul_sub, smul_neg, neg_add] <;>
      abel

private theorem coeff_smul (z : 𝓒) (v : Dir → Sheet τ) (n) :
    taylorFrom (z • v) n = z • taylorFrom v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [taylorFrom, ih]
    funext d
    cases d <;> simp only [taylorStep, Pi.smul_apply, map_smul, ← smul_neg, ← smul_sub,
      mul_smul_comm, smul_comm _ z]

end

theorem val_add (v w d) :
    val b (v + w) d = val b v d + val b w d := by
  refine (hasSum_val hy _ _).unique
    (((hasSum_val hy _ _).add (hasSum_val hy _ _)).congr_fun fun n => ?_)
  simp only [term, coeff_add, Pi.add_apply, map_add, mul_add]

theorem prim_add (v w d) :
    prim b (v + w) d = prim b v d + prim b w d := by
  refine (hasSum_prim hy _ _).unique
    (((hasSum_prim hy _ _).add (hasSum_prim hy _ _)).congr_fun fun n => ?_)
  simp only [intTerm, coeff_add, Pi.add_apply, map_add, mul_add, smul_add]

theorem val_smul (z : 𝓒) (v d) :
    b.val (z • v) d = z • b.val v d := by
  refine (hasSum_val hy _ _).unique
    (((hasSum_val hy _ _).const_smul z).congr_fun fun n => ?_)
  simp only [term, coeff_smul, Pi.smul_apply, map_smul, mul_smul_comm]

theorem prim_smul (z : 𝓒) (v d) :
    b.prim (z • v) d = z • b.prim v d := by
  refine (hasSum_prim hy _ _).unique
    (((hasSum_prim hy _ _).const_smul z).congr_fun fun n => ?_)
  simp only [intTerm, coeff_smul, Pi.smul_apply, map_smul, mul_smul_comm, smul_comm _ z]

end Reach

/-!
## Conservation

Suppose horizontal derivations differentiate the boarded packets
as expected, but with a possible slope factor `s` in z (allowing a
change of axial coordinates). We prove integrated curl and divergence
identities at the new height. Transfer the derivative of the height
to the value; the rest telescopes by the first-order recursion.
-/

def weight (b : Balcony τ R) : R := 1 + 2 * b.lift

structure Conservation (b : Balcony τ R) (X A : R →L[𝓒] R) (s : R)
    (v : Dir → Sheet τ) : Prop where
  axial :
    X (b.prim v .w) = X b.lift * b.val v .w + s * (b.val v .z - b.board (v .z))
  angle :
    A (b.prim v .w) = A b.lift * b.val v .w + (b.weight * b.val v .a - b.board (v .a))
  flux :
    -(X (b.prim v .z) - X b.lift * b.val v .z)
      - s * (A (b.prim v .a) - A b.lift * b.val v .a)
    = s * (b.weight * b.val v .w - b.board (v .w))

omit [FrameCap (τ.prod zTile)] [NormOneClass R] in
theorem term_zero (b : Balcony τ R) (v d) : b.term v d 0 = b.board (v d) := by
  rw [term, pow_zero, one_mul, taylorFrom]

namespace Reach

variable [CompleteSpace R] {b : Balcony τ R} (hy : b.Reach) (v : Dir → Sheet τ)

include hy

private theorem transfer (D : R →L[𝓒] R) (hD : Leibniz D) (d) :
    HasSum (fun n : ℕ => b.lift ^ (n + 1) *
        ((n + 1 : 𝓒)⁻¹ • D (b.board (taylorFrom v n d))))
      (D (b.prim v d) - D b.lift * b.val v d) :=
  ((D.hasSum (hy.hasSum_prim v d)).sub
    ((hy.hasSum_val v d).mul_left _)).congr_fun fun _ =>
      (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (Leibniz.intTerm D hD ..).symm))

theorem vertical (D : R →L[𝓒] R) (hD : Leibniz D)
    (h0 : ∀ f, D (b.board f) = 0) (d) :
    D (b.prim v d) = D b.lift * b.val v d := by
  have h := transfer hy v D hD d
  simp only [h0, smul_zero, mul_zero] at h
  exact sub_eq_zero.mp (h.unique hasSum_zero)

private theorem shift (d) :
    HasSum (fun n => b.term v d (n + 1)) (b.val v d - b.board (v d)) := by
  rw [hasSum_nat_add_iff, Finset.sum_range_one, term_zero, sub_add_cancel]
  exact hy.hasSum_val v d

private def beat (b : Balcony τ R) (n : ℕ) (f : Sheet τ) :=
  b.lift ^ (n + 1) * ((n + 1 : 𝓒)⁻¹ • b.board f)

private theorem weighted (d) (f : ℕ → Sheet τ)
    (h : ∀ n, taylorFrom v (n + 1) d = (n + 1 : 𝓒)⁻¹ • f n - 2 * taylorFrom v n d) :
    HasSum (fun n => beat b n (f n)) (b.weight * b.val v d - b.board (v d)) := by
  rw [weight, add_mul, one_mul, add_sub_right_comm]
  refine ((shift hy v d).add ((hy.hasSum_val v d).mul_left _)).congr_fun fun n => ?_
  rw [beat, term, h, term, map_sub, map_smul, two_mul (taylorFrom ..), map_add, pow_succ']
  ring

theorem conservation {X A : R →L[𝓒] R} (hX : Leibniz X) (hA : Leibniz A) (s : R)
    (x : ∀ f, X (b.board f) = s * b.board (dz f))
    (a : ∀ f, A (b.board f) = b.board (da f)) : Conservation b X A s v := by
  have hx d :
      HasSum (fun n => s * beat b n (dz (taylorFrom v n d)))
        (X (b.prim v d) - X b.lift * b.val v d) :=
    (transfer hy v X hX d).congr_fun fun n => by
      rw [beat, x, mul_left_comm, mul_smul_comm]
  have ha d :
      HasSum (fun n => beat b n (da (taylorFrom v n d)))
        (A (b.prim v d) - A b.lift * b.val v d) := by
    simpa only [a, beat] using transfer hy v A hA d
  constructor
  · rw [add_comm, ← sub_eq_iff_eq_add]
    exact (hx .w).unique (((shift hy v .z).mul_left s).congr_fun fun n => by
      rw [term, taylorFrom, taylorStep, map_smul, beat])
  · rw [add_comm, ← sub_eq_iff_eq_add]
    exact (ha .w).unique (weighted hy v .a (fun n => da (taylorFrom v n .w)) (fun _ => rfl))
  · refine ((hx .z).neg.sub ((ha .a).mul_left s)).unique ?_
    let u n := -dz (taylorFrom v n .z) - da (taylorFrom v n .a)
    refine ((weighted hy v .w u (fun _ => rfl)).mul_left s).congr_fun fun n => ?_
    simp only [u, beat, map_sub, map_neg, smul_sub, smul_neg, mul_sub, mul_neg]

end Reach
end Balcony

theorem balcony_weight (y : Sheet τ) : (balcony y).weight = 2 * y := by
  rw [Balcony.weight, balcony_lift, mul_sub, two_mul_half, add_sub_cancel]

theorem dz_lift (y : Sheet τ) : dz (balcony y).lift = dz y := by
  rw [balcony_lift, half, map_sub, map_smul, dz, pd_one, smul_zero, sub_zero]

theorem da_lift (y : Sheet τ) : da (balcony y).lift = da y := by
  rw [balcony_lift, half, map_sub, map_smul, da_one, smul_zero, sub_zero]

theorem Valid.conservation [FrameCap (τ.prod zTile)] {y : Sheet τ} (h : Valid y) (v) :
    (balcony y).Conservation dz da 1 v :=
  h.reach.conservation v (pd_mul _) da_mul 1 (fun _ => (one_mul _).symm) fun _ => rfl

/-! ## Incidents

Besides the self field from the Neumann solver, the cylinder
solver accepts extra harmonic germs. These include prescribed incidents,
fields from outside the cylinder, and those frozen from an earlier
solution at a seam. Here we encode them by their Cauchy data at the
reference wall. If a full potential is available, one can use it together
with the gauge-invariant equations from this file.
-/

def incVel (y p w : Sheet τ) : Dir → Sheet τ :=
  (balcony y).val (inc p w)

def incInt (y p w : Sheet τ) : Dir → Sheet τ :=
  (balcony y).prim (inc p w)

def incPot (y p w : Sheet τ) : Sheet τ :=
  p + red (incInt y p w .w)

/-- Compensation required in self flux due to change in incident
flux from the reference to the graph. -/
def incCorr (y p w : Sheet τ) : Sheet τ :=
  gz (incInt y p w .z) + da (incInt y p w .a)

theorem inc_add (p p' w w' : Sheet τ) :
    inc (p + p') (w + w') = inc p w + inc p' w' := by
  funext d
  cases d <;> simp [inc]

section
variable [FrameCap (τ.prod zTile)] {y : Sheet τ}

theorem incInt_add (h : Valid y) (p p' w w') (d) :
    incInt y (p + p') (w + w') d = incInt y p w d + incInt y p' w' d := by
  rw [incInt, inc_add, h.reach.prim_add]
  rfl

theorem incVel_add (h : Valid y) (p p' w w') (d) :
    incVel y (p + p') (w + w') d = incVel y p w d + incVel y p' w' d := by
  rw [incVel, inc_add, h.reach.val_add]
  rfl

theorem incPot_add (h : Valid y) (p p' w w') :
    incPot y (p + p') (w + w') = incPot y p w + incPot y p' w' := by
  simp only [incPot, incInt_add h, map_add]
  exact add_add_add_comm ..

theorem incCorr_add (h : Valid y) (p p' w w') :
    incCorr y (p + p') (w + w') = incCorr y p w + incCorr y p' w' := by
  simp only [incCorr, incInt_add h, map_add]
  exact add_add_add_comm ..

theorem gz_incPot (h : Valid y) (p w) :
    gz (incPot y p w) = incVel y p w .z + dz y * incVel y p w .w := by
  have H := (h.conservation (inc p w)).axial
  rw [dz_lift, balcony_board, one_mul] at H
  rw [incPot, map_add, gz_red, incInt, H, incVel]
  change gz p + (_ + (_ - gz p)) = _
  rw [add_comm _ (_ - _), ← add_assoc, add_sub_cancel]

theorem da_incPot (h : Valid y) (p w) :
    da (incPot y p w) = 2 * y * incVel y p w .a + da y * incVel y p w .w := by
  have H := (h.conservation (inc p w)).angle
  rw [da_lift, balcony_board, balcony_weight] at H
  rw [incPot, map_add, da_red, incInt, H, incVel]
  change da p + (_ + (_ - da p)) = _
  rw [add_comm _ (_ - _), ← add_assoc, add_sub_cancel]

theorem inc_flux (h : Valid y) (p w) :
    2 * y * incVel y p w .w - dz y * incVel y p w .z - da y * incVel y p w .a =
      w - red (incCorr y p w) := by
  have H := (h.conservation (inc p w)).flux
  rw [da_lift, dz_lift, balcony_board, balcony_weight, one_mul, one_mul,
    show inc p w .w = w from rfl] at H
  rw [incCorr, map_add, red_gz, red_da]
  unfold incInt incVel
  rw [← sub_add_cancel (2 * y * _) w, ← H]
  abel

end

/-- Property common to operators on an incident germ. -/
structure IncOutputs (P : (Sheet τ → Sheet τ → Sheet τ → Sheet τ) → Prop) : Prop where
  incVel (d : Dir) : P (fun y p w => ExteriorPotential.incVel y p w d)
  incInt (d : Dir) : P (fun y p w => ExteriorPotential.incInt y p w d)
  incPot : P ExteriorPotential.incPot
  incCorr : P ExteriorPotential.incCorr

theorem IncOutputs.imp {P Q} (h : IncOutputs (τ := τ) P)
    (i : ∀ g, P g → Q g) : IncOutputs Q where
  incVel d := i _ (h.incVel d)
  incInt d := i _ (h.incInt d)
  incPot := i _ h.incPot
  incCorr := i _ h.incCorr

theorem inc_zero [FrameCap (τ.prod zTile)] {y : Sheet τ} (h : Valid y) :
    IncOutputs fun g => g y 0 0 = 0 := by
  have hv (d) : ‖inc (τ := τ) 0 0 d‖ ≤ (0 : ℝ) := by cases d <;> simp [inc]
  have hi d : incInt y 0 0 d = 0 := by
    simpa [incInt] using h.reach.norm_prim hv d
  exact {
    incVel := fun d => by simpa [incVel] using h.reach.norm_val hv d
    incInt := hi
    incPot := by simp [incPot, hi]
    incCorr := by simp [incCorr, hi]
  }

/-! ## Self as an incident at converted flux -/

variable [Vacuum]

theorem intVel_eq_incInt (s) (y : Sheet τ) (f) (d) :
    intVel s y f d =
      incInt y (flatPot s (cvt s y f)) (red (cvt s y f)) d :=
  congrFun (intVel_series s y f) d

theorem vel_eq_incVel (s) (y : Sheet τ) (f) (d) :
    vel s y f d =
      incVel y (flatPot s (cvt s y f)) (red (cvt s y f)) d :=
  congrFun (vel_series s y f) d

theorem pot_eq_incPot (s) (y : Sheet τ) (f) :
    pot s y f = incPot y (flatPot s (cvt s y f)) (red (cvt s y f)) := by
  rw [pot_eq, intVel_eq_incInt, incPot]

/-- Hypotheses on the flat-wall data for the global graph results.
We allow one spatial derivative lost even on velocity. -/
class WallLaws : Prop where
  red_flatPotOut {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] (g : Sheet τ) :
    red (flatPotOut g) = flatPot .outer g
  norm_flatVel {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] (s) (g : Sheet τ) (d) :
    ‖flatVel s g d‖ ≤ ‖Λ‖ * ‖g‖
  flatPot_star {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] (s) (g : Sheet τ) :
    flatPot s (star g) = star (flatPot s g)
  flatPotOut_star {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] (g : Sheet τ) :
    flatPotOut (star g) = star (flatPotOut g)

theorem flatVel_add (s) (f g : Sheet τ) : flatVel s (f + g) = flatVel s f + flatVel s g := by
  simp only [flatVel, map_add, inc_add]

export WallLaws (red_flatPotOut)

section
variable [FrameCap (τ.prod zTile)] {y : Sheet τ}

theorem summable_iTerm (s) (h : Valid y) (g d) : Summable (iTerm s y g d) :=
  (h.reach.hasSum_prim (flatVel s g) d).summable

theorem hasSum_vel (s) (h : Valid y) (f d) :
    HasSum (vTerm s y (cvt s y f) d) (vel s y f d) := by
  rw [vel_series]
  exact h.reach.hasSum_val ..

theorem hasSum_intVel (s) (h : Valid y) (f d) :
    HasSum (iTerm s y (cvt s y f) d) (intVel s y f d) := by
  rw [intVel_series]
  exact (summable_iTerm s h _ d).hasSum

/-! ## Conversion by contraction -/

-- The flat-velocity instance of incCorr; enables grouping `update`
-- as `f` plus a correction small and linear in `g`.
private def correction (s : Side) (y g : Sheet τ) : Sheet τ :=
  gz (flatInt s y g .z) + da (flatInt s y g .a)

private theorem correction_add (s) (h : Valid y) (f g) :
    correction s y (f + g) = correction s y f + correction s y g := by
  change incCorr y (flatPot s (f + g)) (red (f + g)) = _
  rw [map_add, map_add, incCorr_add h]; rfl

omit [FrameCap (τ.prod zTile)] in
private theorem update_eq (s) (y f g : Sheet τ) :
    update s y f g = f + correction s y g := add_assoc ..

variable [WallLaws]

theorem norm_flatInt (s) (h : Valid y) (g d) :
    ‖flatInt s y g d‖ ≤ ‖y - half‖ * (‖Λ‖ * ‖g‖) :=
  h.reach.norm_prim (WallLaws.norm_flatVel s g) d

private theorem norm_correction (s) (h : Valid y) (g) :
    ‖correction s y g‖ ≤ Real.exp (-0.01) * ‖g‖ := by
  unfold correction
  trop [(show ‖y - half‖ ≤ Real.exp (-0.30) from h),
    gz_bound (flatInt s y g .z), da_bound (flatInt s y g .a),
    norm_flatInt s h g .z, norm_flatInt s h g .a]

private theorem contracting (s) (h : Valid y) (f) :
    ContractingWith ⟨Real.exp (-0.01), (Real.exp_pos _).le⟩ (update s y f) := by
  constructor
  · change Real.exp (-0.01) < 1
    trop []
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have sub : correction s y a - correction s y b = correction s y (a - b) := by
      rw [sub_eq_iff_eq_add, ← correction_add s h, sub_add_cancel]
    rw [dist_eq_norm_sub, dist_eq_norm_sub, update_eq, update_eq, add_sub_add_left_eq_sub, sub]
    exact norm_correction s h _

private theorem cvt_fixed (s) (h : Valid y) (f) :
    cvt s y f = (contracting s h f).fixedPoint _ := by
  rw [cvt_lim]
  exact ((contracting s h f).tendsto_iterate_fixedPoint f).limUnder_eq

theorem tendsto_cvt (s) (h : Valid y) (f) :
    Tendsto (fun n => (update s y f)^[n] f) atTop (𝓝 (cvt s y f)) := by
  rw [cvt_fixed s h]
  exact (contracting s h f).tendsto_iterate_fixedPoint f

theorem update_cvt (s) (h : Valid y) (f) : update s y f (cvt s y f) = cvt s y f := by
  rw [cvt_fixed s h]
  exact (contracting s h f).fixedPoint_isFixedPt

theorem cvt_eq (s) (h : Valid y) (f) :
    cvt s y f = f + gz (intVel s y f .z) + da (intVel s y f .a) := by
  rw [intVel_series]
  exact (update_cvt s h f).symm

theorem cvt_unique (s) (h : Valid y) {f g} (hg : update s y f g = g) :
    cvt s y f = g := by
  rw [cvt_fixed s h]
  exact ((contracting s h f).fixedPoint_unique hg).symm

theorem norm_cvt_le (s) (h : Valid y) (f) : ‖cvt s y f‖ ≤ ‖f‖ := by
  have h0 := update_cvt s h f
  rw [update_eq] at h0
  trop [congrArg norm h0, norm_correction s h (cvt s y f)]

theorem cvt_add (s) (h : Valid y) (f g) :
    cvt s y (f + g) = cvt s y f + cvt s y g := by
  apply cvt_unique s h
  rw [update_eq, correction_add s h, add_add_add_comm, ← update_eq, ← update_eq,
    update_cvt s h, update_cvt s h]

theorem vel_add (s) (h : Valid y) (f g d) :
    vel s y (f + g) d = vel s y f d + vel s y g d := by
  simp only [vel_eq_incVel, cvt_add s h, map_add, incVel_add h]

theorem cvt_eq_incCorr (s) (h : Valid y) (f) :
    cvt s y f = f + incCorr y (flatPot s (cvt s y f)) (red (cvt s y f)) := by
  conv_lhs => rw [cvt_eq s h f, intVel_eq_incInt, intVel_eq_incInt, add_assoc]
  rfl

theorem pot_add (s) (h : Valid y) (f g) : pot s y (f + g) = pot s y f + pot s y g := by
  simp only [pot_eq_incPot, cvt_add s h, map_add, incPot_add h]

/-! ## Wall equations -/

theorem red_potOut (y f : Sheet τ) : red (potOut y f) = pot .outer y f := by
  rw [potOut_eq, pot_eq, map_add, red_flatPotOut]

theorem red_pressureOut (y f : Sheet τ) : red (pressureOut y f) = pressure .outer y f := by
  rw [pressureOut_eq, pressure_eq, map_add, map_neg, map_add, map_smul,
    dt, dz, ← pd_red, ← pd_red, red_potOut]

omit [WallLaws] in
theorem gz_pot (s) (h : Valid y) (f) :
    gz (pot s y f) = vel s y f .z + dz y * vel s y f .w := by
  simp only [vel_eq_incVel, pot_eq_incPot, gz_incPot h]

omit [WallLaws] in
theorem da_pot (s) (h : Valid y) (f) :
    da (pot s y f) = 2 * y * vel s y f .a + da y * vel s y f .w := by
  simp only [vel_eq_incVel, pot_eq_incPot, da_incPot h]

theorem flux_eq (s) (h : Valid y) (f) :
    2 * y * vel s y f .w - dz y * vel s y f .z - da y * vel s y f .a = red f := by
  simp only [vel_eq_incVel, inc_flux h]
  rw [← map_sub, (sub_eq_iff_eq_add.mpr (cvt_eq_incCorr s h f))]

end

/-! ## Combined fields

Here `f` is still the graph flux for the self field, not the total.
-/

def fullPot (s : Side) (y f p w : Sheet τ) : Sheet τ :=
  pot s y f + incPot y p w

def fullVel (s : Side) (y f p w : Sheet τ) (d : Dir) : Sheet τ :=
  vel s y f d + incVel y p w d

def fullBern (s : Side) (y f p w : Sheet τ) : Sheet τ :=
  bernTerm y (fullVel s y f p w)

def fullPressure (s : Side) (y f p w : Sheet τ) : Sheet τ :=
  -(dt (fullPot s y f p w) + (U : 𝓒) • dz (fullPot s y f p w)) + red (fullBern s y f p w)

section
variable [FrameCap (τ.prod zTile)] {y : Sheet τ}

theorem gz_fullPot (s) (h : Valid y) (f p w) :
    gz (fullPot s y f p w) = fullVel s y f p w .z + dz y * fullVel s y f p w .w := by
  rw [fullPot, map_add, gz_pot s h, gz_incPot h]
  simp only [fullVel, mul_add]
  exact add_add_add_comm ..

theorem da_fullPot (s) (h : Valid y) (f p w) :
    da (fullPot s y f p w) = 2 * y * fullVel s y f p w .a + da y * fullVel s y f p w .w := by
  rw [fullPot, map_add, da_pot s h, da_incPot h]
  simp only [fullVel, mul_add]
  exact add_add_add_comm ..

theorem full_flux [WallLaws] (s) (h : Valid y) (f p w) :
    2 * y * fullVel s y f p w .w - dz y * fullVel s y f p w .z - da y * fullVel s y f p w .a =
      red f + (w - red (incCorr y p w)) := by
  rw [← flux_eq s h f, ← inc_flux h]
  simp only [fullVel, mul_add]
  abel

end

section
variable [FrameCap (τ.prod zTile)]

lemma fullPressure_zero (e) {y : Sheet τ} (h : Valid y) (f) :
    fullPressure e y f 0 0 = pressure e y f := by
  have v : fullVel e y f 0 0 = vel e y f :=
    funext fun d => add_eq_left.mpr ((inc_zero h).incVel d)
  rw [fullPressure, fullBern, v, fullPot, (inc_zero h).incPot, add_zero,
    pressure_eq]
  rfl

end

/-! ## Global bounds -/

/-- Property common to all output maps.
For example, `(API.all_macro h hy hf).pressure .outer`. -/
structure Outputs (P : (Sheet τ → Sheet τ → Sheet τ) → Prop) : Prop where
  cvt (s : Side) : P (ExteriorPotential.cvt s)
  vel (s : Side) (d : Dir) : P (fun y f => ExteriorPotential.vel s y f d)
  intVel (s : Side) (d : Dir) : P (fun y f => ExteriorPotential.intVel s y f d)
  pot (s : Side) : P (ExteriorPotential.pot s)
  potOut : P ExteriorPotential.potOut
  bern (s : Side) : P (ExteriorPotential.bern s)
  pressure (s : Side) : P (ExteriorPotential.pressure s)
  pressureOut : P ExteriorPotential.pressureOut
  flatPot (s : Side) : P (fun _ f => ExteriorPotential.flatPot s f)
  flatPotOut : P (fun _ f => ExteriorPotential.flatPotOut f)
  flatVel (s : Side) (d : Dir) : P (fun _ f => ExteriorPotential.flatVel s f d)

theorem Outputs.imp {P Q} (h : Outputs (τ := τ) P) (i : ∀ g, P g → Q g) : Outputs Q where
  cvt s := i _ (h.cvt s)
  vel s d := i _ (h.vel s d)
  intVel s d := i _ (h.intVel s d)
  pot s := i _ (h.pot s)
  potOut := i _ h.potOut
  bern s := i _ (h.bern s)
  pressure s := i _ (h.pressure s)
  pressureOut := i _ h.pressureOut
  flatPot s := i _ (h.flatPot s)
  flatPotOut := i _ h.flatPotOut
  flatVel s d := i _ (h.flatVel s d)

/-- Flat data and the coarse bound package. -/
class Global : Prop extends WallLaws where
  all_bound_mul {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] {y f : Sheet τ} (h : Valid y) (hf : ‖f‖ ≤ 1) :
    Outputs fun g => ‖g y f‖ ≤ Real.exp 10 * ‖f‖

export Global (all_bound_mul)

variable [FrameCap (τ.prod zTile)] [Global] {y : Sheet τ}
variable {f : Sheet τ}

theorem all_bound (h : Valid y) (hf : ‖f‖ ≤ 1) : Outputs fun g => ‖g y f‖ ≤ Real.exp 10 :=
  (all_bound_mul h hf).imp fun _ hg => hg.trans (mul_le_of_le_one_right (Real.exp_pos _).le hf)

theorem all_zero (h : Valid y) : Outputs fun g => g y 0 = 0 :=
  (all_bound_mul h (f := 0) (by simp)).imp fun _ hg => by simpa using hg

end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
