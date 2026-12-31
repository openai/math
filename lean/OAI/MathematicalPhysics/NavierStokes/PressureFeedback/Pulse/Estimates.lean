module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Scores
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.MatrixNorm
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Bookkeeping for the Pulse construction

Two sets of tools:

* `fee` for values and Lipschitz estimates at fixed depth. With the
  `Rates` tropical rules this is as light as doing value estimates.
* `Venue`, `Soft`, `Narrow` and `Ladder` for arc pricing on
  spacetime (time × labels). We use here the filing/loan calculus
  (`HasLineExtensionBound`: finite arc cost; `LineExtensionBound`: quantitative version). On our
  soft sheets, once filing is ensured, pricing reduces to values.
  And we can file denominators via conditioning just of values,
  by narrowing the sheet.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Time

/-!
## Two-time estimates

Throughout the pulse construction values of geometry and unintended
columns are paid through one derivative in time. We use pairs at
the same depth, measuring first differences. This is especially
convenient because we'll need **only values** of a primitive's integrand.

This file also sets the local tropical rules for subsequent estimates.
For the custom rules it's useful to write `fee t u f` without
duplicating the expression at `t` and `u`.
-/

variable [Scale]

/-- Charge first difference when the points are `‖d‖` apart.
No difference cost when `d = 0` (the two values in use then agree). -/
def charge {X : Type} [NormedAddCommGroup X] (d : 𝓡) (x y : X) :=
  max (max ‖x‖ ‖y‖) (‖x - y‖ / ‖d‖)

/-- Charge values and first difference at two times. -/
abbrev fee {X : Type} [NormedAddCommGroup X] (t u : 𝓡) (f : 𝓡 → X) :=
  charge (t - u) (f t) (f u)

namespace Rates

attribute [scoped trop_rule] norm_matMul_le norm_mulVec_le norm_transpose
  norm_dotProduct_le norm_dotProduct_self norm_crossProduct_le norm_clen
  norm_vecMulVec_le norm_trace_ultra

section

variable {X : Type} [NormedAddCommGroup X]

@[scoped trop_rule]
theorem nn (d : 𝓡) (x y : X) :
    Trop.Trigger (charge d x y) (0 ≤ charge d x y) :=
  le_trans (le_trans (norm_nonneg x) (le_max_left ..)) (le_max_left ..)

@[scoped trop_rule]
theorem same (d : 𝓡) (x : X) : charge d x x = ‖x‖ := by simp [charge]

private theorem pieces (d : 𝓡) (x y : X) :
    ‖x‖ ≤ charge d x y ∧ ‖y‖ ≤ charge d x y ∧ ‖x - y‖ / ‖d‖ ≤ charge d x y :=
  ⟨le_trans (le_max_left ..) (le_max_left ..), le_trans (le_max_right ..) (le_max_left ..),
    le_max_right ..⟩

@[scoped trop_rule]
theorem negative (d : 𝓡) (x y : X) : charge d (-x) (-y) = charge d x y := by
  rw [charge, charge, ← neg_sub']
  simp only [norm_neg]

variable [IsUltrametricDist X]

@[scoped trop_rule]
theorem plus (d : 𝓡) (x y X' Y : X) :
    charge d (x + X') (y + Y) ≤ max (charge d x y) (charge d X' Y) := by
  rw [charge, add_sub_add_comm]
  trop [pieces d x y, pieces d X' Y]

@[scoped trop_rule]
theorem minus (d : 𝓡) (x y X' Y : X) :
    charge d (x - X') (y - Y) ≤ max (charge d x y) (charge d X' Y) := by
  simpa only [negative, ← sub_eq_add_neg] using plus d x y (-X') (-Y)

end

private theorem bi {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [IsUltrametricDist Z]
    (b : X → Y → Z) (h : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖)
    (d : 𝓡) (x x' : X) (y y' : Y)
    (hl : b (x - x') y = b x y - b x' y)
    (hr : b x' (y - y') = b x' y - b x' y') :
    charge d (b x y) (b x' y') ≤ charge d x x' * charge d y y' := by
  rw [charge, show b x y - b x' y' = b (x - x') y + b x' (y - y') by
    rw [hl, hr, sub_add_sub_cancel]]
  trop [pieces d x x', pieces d y y', h x y, h x' y', h (x - x') y, h x' (y - y')]

@[scoped trop_rule]
theorem scale {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [IsUltrametricDist X]
    (d a b : 𝓡) (x y : X) :
    charge d (a • x) (b • y) ≤ charge d a b * charge d x y :=
  bi (· • ·) norm_smul_le d a b x y (sub_smul ..) (smul_sub ..)

@[scoped trop_rule]
theorem product (d a b x y : 𝓡) :
    charge d (a * x) (b * y) ≤ charge d a b * charge d x y :=
  scale d a b x y

@[scoped trop_rule]
theorem power (d x y : 𝓡) (n : ℕ) :
    charge d (x ^ n) (y ^ n) ≤ (charge d x y) ^ n := by
  induction n with
  | zero => simp [same]
  | succ n ih =>
    simp only [pow_succ]
    exact (product ..).trans (mul_le_mul_of_nonneg_right ih (nn ..))

@[scoped trop_rule]
theorem inverse (d x y : 𝓡) :
    charge d x⁻¹ y⁻¹ ≤ charge d x y * (max ‖x‖⁻¹ ‖y‖⁻¹) ^ 2 := by
  have m : ‖x⁻¹ - y⁻¹‖ ≤ ‖x - y‖ * (max ‖x‖⁻¹ ‖y‖⁻¹) ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [_root_.inv_zero, zero_sub]
      trop []
    rcases eq_or_ne y 0 with rfl | hy
    · simp only [_root_.inv_zero, sub_zero]
      trop []
    rw [_root_.inv_sub_inv hx hy, norm_sub_rev x]
    trop []
  rw [charge]
  trop [pieces d x y, m]

@[scoped trop_rule]
theorem ratio (d a b x y : 𝓡) :
    charge d (a / x) (b / y) ≤ charge d a b * charge d x⁻¹ y⁻¹ := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact product ..

@[scoped trop_rule]
theorem mat (d : 𝓡) (a b x y : AsymptoticMatrix3) :
    charge d (a * x) (b * y) ≤ charge d a b * charge d x y :=
  bi (· * ·) norm_matMul_le d a b x y (Matrix.sub_mul ..) (Matrix.mul_sub ..)

@[scoped trop_rule]
theorem mat_vec (d : 𝓡) (a b : AsymptoticMatrix3) (x y : AsymptoticVector3) :
    charge d (a *ᵥ x) (b *ᵥ y) ≤ charge d a b * charge d x y :=
  bi (· *ᵥ ·) norm_mulVec_le d a b x y (sub_mulVec ..) (mulVec_sub ..)

@[scoped trop_rule]
theorem dot (d : 𝓡) (a b x y : AsymptoticVector3) :
    charge d (a ⬝ᵥ x) (b ⬝ᵥ y) ≤ charge d a b * charge d x y :=
  bi (· ⬝ᵥ ·) norm_dotProduct_le d a b x y (sub_dotProduct ..) (dotProduct_sub ..)

@[scoped trop_rule]
theorem cross (d : 𝓡) (a b x y : AsymptoticVector3) :
    charge d (a ⨯₃ x) (b ⨯₃ y) ≤ charge d a b * charge d x y :=
  bi (· ⨯₃ ·) norm_crossProduct_le d a b x y (by simp) (map_sub ..)

@[scoped trop_rule]
theorem tensor (d : 𝓡) (a b x y : AsymptoticVector3) :
    charge d (vecMulVec a x) (vecMulVec b y) ≤ charge d a b * charge d x y :=
  bi vecMulVec norm_vecMulVec_le d a b x y (sub_vecMulVec ..) (vecMulVec_sub ..)

@[scoped trop_rule]
theorem traced (d : 𝓡) (a b : AsymptoticMatrix3) : charge d a.trace b.trace ≤ charge d a b := by
  rw [charge, ← trace_sub]
  trop [pieces d a b]

@[scoped trop_rule]
theorem length (d : 𝓡) (a b : AsymptoticVector3) : charge d (clen a) (clen b) ≤ charge d a b := by
  rw [charge]
  trop [pieces d a b, norm_clen_sub_le a b]

end Rates

open scoped Rates

section
variable {X : Type} [NormedAddCommGroup X]
  {S : Set 𝓡} {f : 𝓡 → X} {t u : 𝓡} {A : ℝ}

theorem fee_left {x y : X} (h : charge t x y ≤ A) : ‖x‖ ≤ A :=
  le_trans (le_max_left ..) (le_trans (le_max_left ..) h)

theorem fee_right {x y : X} (h : charge t x y ≤ A) : ‖y‖ ≤ A :=
  le_trans (le_max_right ..) (le_trans (le_max_left ..) h)

theorem fee_sub (h : fee t u f ≤ A) : ‖f t - f u‖ ≤ A * ‖t - u‖ := by
  rcases eq_or_ne t u with rfl | hne
  · simp
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp ((le_max_right ..).trans h)

theorem fee_le (ht : ‖f t‖ ≤ A) (hu : ‖f u‖ ≤ A)
    (hd : ‖f t - f u‖ ≤ A * ‖t - u‖) : fee t u f ≤ A :=
  max_le (max_le ht hu) (by trop [ht, hd])

variable [NormedSpace 𝓡 X]

open Filter Topology

theorem dirDerivWithin_bound (hd : DifferentiableAt 𝓡 f t)
    (hf : ∀ᶠ u in 𝓝 t, fee u t f ≤ A) : ‖dirDerivWithin univ 1 f t‖ ≤ A := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_dirDerivWithin hd)).norm
    (nhdsWithin_le_nhds (hf.mono (fun u h => ?_)))
  rw [slope_def_module, norm_smul, norm_inv, mul_comm, ← div_eq_mul_inv]
  exact (le_max_right ..).trans h

variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀]

theorem time_lip (hf : RegularOn f S) (ho : IsOpen S) (hs : uIcc t u ⊆ S)
    (hd : ∀ v ∈ uIcc t u, ‖dirDerivWithin univ 1 f v‖ ≤ A) :
    ‖f t - f u‖ ≤ A * ‖t - u‖ := by
  rw [norm_sub_rev, norm_sub_rev t, mul_comm]
  refine (hf.ni.mono hs).norm_sub_le' (fun v hv => HasDerivAt.hasDerivWithinAt ?_) hd
  exact hasDerivAt_dirDerivWithin (hf.regAt (ho.mem_nhds (hs hv))).diff

end

namespace Route

open Filter Topology

/-- One of two times at a fixed depth `R`. -/
structure At (r : Route) (R : ℝ) (t : 𝓡) : Prop where
  mem : t ∈ r.U
  eq : r.depth t = R

variable {r : Route} {R : ℝ} {t u : 𝓡}

theorem at_depth (ht : t ∈ r.U) : r.At (r.depth t) t := ⟨ht, rfl⟩

variable [p : Params]

namespace Good

variable (h : r.Good)
include h

theorem one_le (ht : r.At R t) : 1 ≤ R := ht.eq ▸ (h.depth t ht.mem).1
theorem cap (ht : r.At R t) : R ≤ cost 403.5 := ht.eq ▸ (h.depth t ht.mem).2
theorem dist_le (ht : t ∈ r.U) (hu : u ∈ r.U) : ‖t - u‖ ≤ 1 := by
  trop [h.small t ht, h.small u hu]

theorem openness : IsOpen r.U := by
  obtain ⟨δ, hd, hm⟩ := h.time
  exact Metric.isOpen_iff.mpr fun t ht => ⟨δ, hd, fun u hu => by
    have hl : ‖u - t‖ < δ := by simpa [dist_eq_norm_sub] using hu
    simpa using hm t ht (u - t) hl⟩

theorem flat_near (ht : r.At R t) : ∀ᶠ u in 𝓝 t, r.At R u := by
  have δpos : 0 < (cost 307)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  filter_upwards [h.openness.mem_nhds ht.mem, Metric.ball_mem_nhds t δpos] with u hu hb
  exact ⟨hu, (h.flat t ht.mem u hu (by simpa [dist_eq_norm_sub] using hb)).trans ht.eq⟩

theorem segment (ht : r.At R t) (hu : r.At R u) {v} (hv : v ∈ uIcc t u) :
    r.At R v := by
  have hm := h.ord.uIcc_subset ht.mem hu.mem hv
  refine ⟨hm, ?_⟩
  rcases mem_uIcc.mp hv with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact le_antisymm ((h.nearer ht.mem hm lo).trans ht.eq.le)
      (hu.eq.ge.trans (h.nearer hm hu.mem hi))
  · exact le_antisymm ((h.nearer hu.mem hm lo).trans hu.eq.le)
      (ht.eq.ge.trans (h.nearer hm ht.mem hi))

theorem earlier (ht : r.At R t) {v} (hv : v ∈ uIcc r.launch t) : R ≤ r.depth v := by
  have hm := h.ord.uIcc_subset h.launch ht.mem hv
  rcases mem_uIcc.mp hv with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ht.eq.ge.trans (h.nearer hm ht.mem hi)
  · exact (ht.eq.symm.trans ((h.collar t ht.mem (lo.trans hi)).trans
      (h.collar v hm hi).symm)).le

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] {X₀ : ℕ → Type}
  [Model X X₀] {f : 𝓡 → X} {A : ℝ}

theorem dirDerivWithin_from_fee (hf : RegularOn f r.U) (ht : r.At R t)
    (hb : ∀ u, r.At R u → fee u t f ≤ A) : ‖dirDerivWithin univ 1 f t‖ ≤ A :=
  dirDerivWithin_bound (hf.regAt (h.openness.mem_nhds ht.mem)).diff ((h.flat_near ht).mono hb)

variable [ModelVectorSpace X X₀]

theorem fee_from_dirDerivWithin (hf : RegularOn f r.U) (ht : r.At R t) (hu : r.At R u)
    (hb : ∀ v, r.At R v → ‖f v‖ ≤ A)
    (hd : ∀ v, r.At R v → ‖dirDerivWithin univ 1 f v‖ ≤ A) : fee t u f ≤ A :=
  fee_le (hb _ ht) (hb _ hu) (time_lip hf h.openness
    (h.ord.uIcc_subset ht.mem hu.mem) (fun v hv => hd v (h.segment ht hu hv)))

theorem lip (hf : RegularOn f r.U) (ht : t ∈ r.U) (hu : u ∈ r.U)
    (hb : ∀ ⦃R v w⦄, r.At R v → r.At R w → fee v w f ≤ A) : ‖f t - f u‖ ≤ A * ‖t - u‖ :=
  let m := h.ord.uIcc_subset ht hu
  time_lip hf h.openness m (fun _ hv =>
    h.dirDerivWithin_from_fee hf (at_depth (m hv)) (fun _ hw => hb hw (at_depth (m hv))))

theorem intervalIntegral_bound (hf : NearlyInternalOn f r.U) (ht : t ∈ r.U) (hu : u ∈ r.U)
    (hb : ∀ v ∈ uIcc t u, ‖f v‖ ≤ A) :
    ‖intervalIntegral t u f‖ ≤ A := by
  trop [h.dist_le hu ht, hb _ left_mem_uIcc,
    norm_intervalIntegral_le (hf.mono (h.ord.uIcc_subset ht hu)) hb]

theorem fee_intervalIntegral (hf : NearlyInternalOn f r.U) (ht : r.At R t) (hu : r.At R u)
    (hb : ∀ v ∈ r.U, R ≤ r.depth v → ‖f v‖ ≤ A) :
    fee t u (fun v => intervalIntegral r.launch v f) ≤ A := by
  have ha (s) (hs : r.At R s) :=
    h.intervalIntegral_bound hf h.launch hs.mem
      (fun v hv => hb v (h.ord.uIcc_subset h.launch hs.mem hv) (h.earlier hs hv))
  refine fee_le (ha t ht) (ha u hu) ?_
  have hut := hf.mono (h.ord.uIcc_subset hu.mem ht.mem)
  rw [hf.intervalIntegral_sub_intervalIntegral h.ord h.launch hu.mem ht.mem, mul_comm]
  exact norm_intervalIntegral_le hut
    (fun v hv => hb v (h.segment hu ht hv).mem (h.segment hu ht hv).eq.ge)

variable {q q' : ℚ}

theorem left (g : r.Gate t q) : r.launch < t :=
  g.start.trans (sub_lt_self _ h.gap_pos)

theorem right (g : r.Gate t q) : t < r.finish :=
  (lt_add_of_pos_right _ h.gap_pos).trans g.stop

theorem gate (g : r.Gate t q) : t ∈ r.U :=
  h.ord.out h.launch h.finish ⟨(h.left g).le, (h.right g).le⟩

theorem minus (g : r.Gate t q) : t - r.gap ∈ r.U :=
  h.ord.out h.launch (h.gate g) ⟨g.start.le, (sub_lt_self _ h.gap_pos).le⟩

theorem plus (g : r.Gate t q) : t + r.gap ∈ r.U :=
  h.ord.out (h.gate g) h.finish ⟨(lt_add_of_pos_right _ h.gap_pos).le, g.stop.le⟩

theorem before (g : r.Gate t q) (hu : u ∈ r.U) (he : u ≤ t + r.gap) :
    cost (q - 0.05) ≤ r.depth u :=
  g.lower.trans (h.nearer hu (h.plus g) he)

theorem after (g : r.Gate t q) (hu : u ∈ r.U) (he : t - r.gap ≤ u) :
    r.depth u ≤ cost (q + 0.05) :=
  (h.nearer (h.minus g) hu he).trans g.upper

theorem past (g : r.Gate t q) (hu : u ∈ r.U) (he : t ≤ u) :
    r.depth u ≤ cost (q + 0.05) :=
  h.after g hu ((sub_lt_self _ h.gap_pos).le.trans he)

private theorem earlier_gate (g : r.Gate t q) (g' : r.Gate u q')
    (hc : cost (q' + 0.05) < cost (q - 0.05)) : t + r.gap < u - r.gap :=
  lt_of_not_ge fun he => hc.not_ge ((h.before g (h.minus g') he).trans g'.upper)

theorem plane_before [Separated p] : r.plane + r.gap < r.mixed - r.gap :=
  h.earlier_gate h.plane h.mixed (by tfast)

theorem mixed_before [Separated p] : r.mixed + r.gap < r.axial - r.gap :=
  h.earlier_gate h.mixed h.axial (by tfast)

end Good

/-- A suffix chosen by depth, convenient for the column solver. -/
def zone (r : Route) (cap : ℝ) := {t ∈ r.U | r.depth t ≤ cap}

namespace Good

variable (h : r.Good)
include h

theorem zone_tail (ht : t ∈ r.zone R) (hu : u ∈ r.U) (he : t ≤ u) :
    u ∈ r.zone R :=
  ⟨hu, (h.nearer ht.1 hu he).trans ht.2⟩

theorem zone_ord : (r.zone R).OrdConnected :=
  .mk fun _ ht _ hu _ hv => h.zone_tail ht (h.ord.out ht.1 hu.1 hv) hv.1

theorem zone_near (ht : t ∈ r.zone R) (hu : u ∈ r.U) (he : ‖u - t‖ < (cost 307)⁻¹) :
    u ∈ r.zone R :=
  ⟨hu, (h.flat t ht.1 u hu he).le.trans ht.2⟩

end Good
end Route

end Time

section Width

/-!
## Pulse width calculus

Only 'petite' tests are needed for the planner itself (except the
sharp response estimate for fast orders, where we rely on the
column engine). Thus once filing is paid, valuation estimates become
purely pointwise.

This file sets up sheet operations for these tests, including the
basic rule for filing denominators: pay only a pointwise condition
number and narrow the width proportionally.
-/

variable [Scale]

section Softness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Only petite directions are used in a soft sheet. -/
structure Soft (S : MovingDomain.Sheet X) : Prop where
  ok : S.OK
  fixed : S = MovingDomain.plate S.dom (S.dir 0)
  stretch : MovingDomain.Dilates (S.dir 0) (S.dir 0)

/-- To use denominators with pointwise data in `[K⁻¹, K]` just narrow
the sheet by `K²` in all directions. -/
structure Narrow (K : ℝ) (S T : MovingDomain.Sheet X) : Prop where
  one_le : 1 ≤ K
  soft : Soft S
  softer : Soft T
  dom : T.dom ⊆ S.dom
  scale : ∀ x ∈ T.dom, ∀ v ∈ T.dir x, ∀ b : 𝓡, ‖b‖ ≤ K ^ 2 → b • v ∈ S.dir x

variable {S T : MovingDomain.Sheet X} {K : ℝ}

theorem Narrow.sub (h : Narrow K S T) : T.Sub S :=
  ⟨h.dom, fun {x} hx v hv => by simpa using h.scale x hx v hv 1 (by trop [h.one_le])⟩

variable {X₀ : ℕ → Type} [Model X X₀]

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {f : X → Y} {A : ℝ}

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

/-- On a soft sheet, pointwise prices suffice (after filing). -/
theorem Soft.pay (h : Soft S) (hf : MovingDomain.HasLineExtensionBound S f) (ha : 0 ≤ A)
    (hb : ∀ x ∈ S.dom, ‖f x‖ ≤ A) : MovingDomain.LineExtensionBound S f A := by
  have ok := h.ok
  rw [h.fixed] at hf ok ⊢
  exact hf.improve_plate ok h.stretch ha hb

omit [FiniteDimensional 𝓡 X] in
theorem Soft.jet (h : Soft S) (hf : RegularOn f S.dom) (ha : 0 ≤ A)
    (hb : ∀ x ∈ S.dom, JetBound (S.dir x) f x A) : MovingDomain.LineExtensionBound S f A := by
  have ok := h.ok
  rw [h.fixed] at hb ok ⊢
  exact MovingDomain.lineExtensionBound_plate_of_cjet ok h.stretch ha hf hb

theorem Narrow.down (h : Narrow K S T) (hf : MovingDomain.HasLineExtensionBound S f)
    (hb : ∀ x ∈ S.dom, ‖f x‖ ≤ K) {x} (hx : x ∈ T.dom) :
    CJetOffset (T.dir x) f x K⁻¹ := by
  obtain ⟨r, hr, hr'⟩ := MovingDomain.exists_billet (show 0 < K ^ 2 by trop [h.one_le])
  have j := (h.soft.pay hf (by trop [h.one_le]) hb).cjet h.soft.ok (h.dom hx)
  exact (j.toOffset.shrink hr (h.sub.dir hx)
    (fun v hv => h.scale x hx v hv _ hr'.le)).mono (by trop [h.one_le, hr'])

end

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {f : X → 𝓡}

/-- The input now has a jet bound *relative* to its value, so the
usual CJet rules for nonlinear operations with denominators apply. -/
private theorem Narrow.relative {g : X → 𝓡}
    (h : Narrow K S T) (hf : MovingDomain.HasLineExtensionBound S f)
      (hb : ∀ x ∈ S.dom, ‖f x‖ ∈ Icc K⁻¹ K)
    (hg : RegularOn g S.dom)
    (step : ∀ x ∈ S.dom, JetBound (T.dir x) f x ‖f x‖ → JetBound (T.dir x) g x K) :
      MovingDomain.HasLineExtensionBound T g :=
  (h.softer.jet (hg.mono h.dom) (by trop [h.one_le]) (fun x hx =>
    step x (h.dom hx) (((h.down hf (fun y hy => (hb y hy).2) hx).mono
      (hb x (h.dom hx)).1).cjet le_rfl))).filed

theorem Narrow.inv (h : Narrow K S T) (hf : MovingDomain.HasLineExtensionBound S f)
    (hb : ∀ x ∈ S.dom, ‖f x‖ ∈ Icc K⁻¹ K) :
    MovingDomain.HasLineExtensionBound T (fun x => (f x)⁻¹) := by
  have he : ∀ x ∈ S.dom, f x ≠ 0 :=
    fun x hx => norm_pos_iff.mp (by trop [h.one_le, (hb x hx).1])
  exact h.relative hf hb ((hf.reg h.soft.ok).inv he) fun x hx j =>
    (j.inv (he x hx) le_rfl).mono (by trop [h.one_le, (hb x hx).1])

theorem Narrow.root (h : Narrow K S T) (hf : MovingDomain.HasLineExtensionBound S f)
    (hp : ∀ x ∈ S.dom, 0 < f x) (hb : ∀ x ∈ S.dom, ‖f x‖ ∈ Icc K⁻¹ K) :
    MovingDomain.HasLineExtensionBound T (fun x => csqrt (f x)) := by
  exact h.relative hf hb ((hf.reg h.soft.ok).csqrt hp) fun x hx j =>
    (j.csqrt (hp x hx) le_rfl).mono (by
      trop [h.one_le, norm_csqrt (hp x hx).le, (hb x hx).2])

theorem Narrow.cut (h : Narrow K S T) (hf : MovingDomain.HasLineExtensionBound S f)
    (hb : ∀ x ∈ S.dom, ‖f x‖ ≤ K) : MovingDomain.HasLineExtensionBound T (fun x => cstep (f x)) := by
  refine (h.softer.jet ((hf.reg h.soft.ok).cstep.mono h.dom)
    zero_le_one (fun x hx => ?_)).filed
  exact (cjet_cstep _).comp_offset ((h.down hf hb hx).mono (by trop [h.one_le]))

/-- The variation is cheap even on tested arcs. -/
theorem Narrow.shift (h : Narrow K S T) (hk : 1 < K) (hf : MovingDomain.HasLineExtensionBound S f)
    (hb : ∀ x ∈ S.dom, ‖f x‖ ≤ K) {p : ℝ} (hp : K⁻¹ ≤ p) :
    Orr.Shift T f p := by
  intro x v hr
  obtain ⟨c, -, e⟩ := MovingDomain.exists_billet (show 0 < K ^ 2 by trop [hk])
  let bill := h.soft.pay hf (by trop [hk]) hb
  refine (MovingDomain.fare_slide (A := K) (hf.reg h.soft.ok) h.soft.ok.open_dom
    (fun t ht => h.dom (hr.stays t ht)) ?_ (by trop [hk, e])
    (h.scale _ hr.mem _ (hr.mem_dir h.softer.ok) _ e.le)).mono (by trop [hp, hk, e])
  intro t ht
  have jet := bill.cjet h.soft.ok (h.dom (hr.stays t ht))
  rw [h.soft.fixed] at jet ⊢
  exact jet

end Softness

/-- A Cartesian filing venue (for a given spatial arena). -/
structure Venue where
  times : Set 𝓡
  span : ℝ
  ways : Set AsymptoticVector3

/-- A valuation ball of directions (centered at zero). -/
def aperture {X : Type} [Norm X] (δ : ℝ) : Set X := {x | ‖x‖ < δ}

omit [Scale] in
theorem aperture_large {X : Type} [NormedAddCommGroup X]
    {δ : ℝ} (hd : 0 < δ) : aperture δ ∈ nhds (0 : X) :=
  (isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : X)‖ < δ by simpa)

theorem aperture_soft {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {δ : ℝ} (hd : 0 < δ) {D : Set X} (hr : ∀ x ∈ D, ∀ v ∈ aperture δ, x + v ∈ D) :
    Soft (MovingDomain.plate D (aperture δ)) where
  ok := MovingDomain.plate_ok (aperture_large hd) fun x hx v (hv : ‖v‖ < δ) t ht =>
    hr x hx _ (show ‖t • v‖ < δ by trop [hv, MovingDomain.norm_le_of_slit ht])
  fixed := rfl
  stretch := by
    intro v hv
    obtain ⟨c, hc, hs⟩ := MovingDomain.exists_dilator (show ‖v‖ < δ from hv)
    exact ⟨c, hc, show ‖c • v‖ < δ by rwa [norm_smul]⟩

namespace Venue

def dial (a : Venue) := MovingDomain.plate a.times (aperture a.span)
def run (a : Venue) (r : Route) : Orr.Run AsymptoticVector3 := ⟨a.dial, r.land a.ways⟩
/-- Sheet testing pure time and pure space directions. -/
def sheet (a : Venue) (r : Route) := (a.run r).sheet

/-- Hypotheses giving soft pricing and Run calculus (in particular primitives). -/
structure Ready (a : Venue) (r : Route) : Prop where
  small : ∀ t ∈ a.times, ‖t‖ ≤ 1
  ord : a.times.OrdConnected
  pos : 0 < a.span
  span : a.span ≤ 1
  room : ∀ t ∈ a.times, ∀ v ∈ aperture a.span, t + v ∈ a.times
  land : Soft (r.land a.ways)

variable {a b : Venue} {r : Route}

theorem sub (ht : a.times ⊆ b.times) (hs : a.span ≤ b.span) (hw : a.ways ⊆ b.ways) :
    (a.sheet r).Sub (b.sheet r) :=
  ⟨prod_mono ht Subset.rfl, fun _ _ => Or.imp
    (fun h => ⟨h.1, lt_of_lt_of_le h.2 hs⟩) (fun h => ⟨h.1, hw h.2⟩)⟩

theorem Ready.dial (h : a.Ready r) : Soft a.dial := aperture_soft h.pos h.room

theorem Ready.run (h : a.Ready r) : (a.run r).Good :=
  ⟨h.dial.ok, h.land.ok, h.ord, fun t ht u hu => by trop [h.small t ht, h.small u hu],
    fun _ _ v (hv : ‖v‖ < a.span) => hv.le.trans h.span⟩

theorem Ready.soft (h : a.Ready r) : Soft (a.sheet r) where
  ok := h.run.ok
  fixed := rfl
  stretch v hv := by
    rcases hv with ⟨e, hv⟩ | ⟨e, hv⟩
    · obtain ⟨c, hc, hm⟩ := h.dial.stretch _ hv
      exact ⟨c, hc, .inl ⟨by simp [e], hm⟩⟩
    · obtain ⟨c, hc, hm⟩ := h.land.stretch _ hv
      exact ⟨c, hc, .inr ⟨by simp [e], hm⟩⟩

theorem here (a : Venue) (r : Route) : (a.sheet r).Maps (r.land a.ways) (fun p => p.2) :=
  (a.run r).place

theorem lane (a : Venue) {x : AsymptoticVector3} (hx : x ∈ r.Ω) :
    a.dial.Maps (a.sheet r) (fun t => (t, x)) :=
  (a.run r).row hx

theorem slice (a : Venue) (r : Route) {t} (ht : t ∈ a.times) :
    (r.land a.ways).Maps (a.sheet r) (fun x => (t, x)) :=
  (a.run r).atTime ht

theorem Ready.clock (h : a.Ready r) :
    MovingDomain.LineExtensionBound (a.sheet r) (fun p => p.1) 1 := by
  refine LineExtensionBound.comp (g := fun t => t)
    (LineExtensionBound.mk' zero_le_one NearlyInternalOn.id (fun t v hr => ?_))
      (a.run r).clock
  exact ((LineExtensionBound.const MovingDomain.solo t).add
    (LineExtensionBound.fare_id.mul
    (LineExtensionBound.const MovingDomain.solo v))).mono (by
    trop [h.small t hr.mem, show ‖v‖ < a.span from hr.mem_dir h.dial.ok, h.span])

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

theorem Ready.primitive (h : a.Ready r) {c : 𝓡} (hc : c ∈ a.times)
    {f : 𝓡 × AsymptoticVector3 → Y} (hf : MovingDomain.HasLineExtensionBound (a.sheet r) f) :
    MovingDomain.HasLineExtensionBound (a.sheet r)
      (fun p => intervalIntegral c p.1 (fun u => f (u, p.2))) :=
  (h.run.prim hc hf.loan).filed

end Venue

/-- Geometrically shrinking widths over a given set of times and
labels. Used for denominators coming from geometry only. -/
structure Ladder where
  times : Set 𝓡
  K : ℝ
  span : ℝ
  room : ℝ

namespace Ladder

/-- One rung in the scale of sheets. Time and space widths decay with n. -/
def rung (d : Ladder) (n : ℕ) : Venue :=
  ⟨d.times, d.span / (d.K ^ 2) ^ n, aperture (d.room / (d.K ^ 2) ^ n)⟩

structure OK (d : Ladder) (r : Route) : Prop where
  one_le : 1 ≤ d.K
  small : ∀ t ∈ d.times, ‖t‖ ≤ 1
  ord : d.times.OrdConnected
  span : 0 < d.span
  room : 0 < d.room
  short : d.span ≤ 1
  time : ∀ t ∈ d.times, ∀ v ∈ aperture d.span, t + v ∈ d.times
  land : ∀ x ∈ r.Ω, ∀ v ∈ aperture d.room, x + v ∈ r.Ω

variable {r : Route} {d : Ladder}

theorem rung_zero (d : Ladder) : d.rung 0 = ⟨d.times, d.span, aperture d.room⟩ := by simp [rung]

omit [Scale] in
private theorem falls {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k) {m n : ℕ} (hm : m ≤ n) :
    a / k ^ n ≤ a / k ^ m :=
  div_le_div_of_nonneg_left ha.le (pow_pos (zero_lt_one.trans_le hk) _)
    (pow_le_pow_right₀ hk hm)

theorem OK.sub (h : d.OK r) {m n} (hm : m ≤ n) :
    ((d.rung n).sheet r).Sub ((d.rung m).sheet r) :=
  Venue.sub Subset.rfl (falls h.span (one_le_pow₀ h.one_le) hm)
    (fun _ hv => lt_of_lt_of_le hv (falls h.room (one_le_pow₀ h.one_le) hm))

theorem OK.ready (h : d.OK r) (n : ℕ) : (d.rung n).Ready r := by
  have hn : 1 ≤ (d.K ^ 2) ^ n := one_le_pow₀ (one_le_pow₀ h.one_le)
  have hs : (d.rung n).span ≤ d.span := div_le_self h.span.le hn
  have hr : 0 < d.room / (d.K ^ 2) ^ n := div_pos h.room (zero_lt_one.trans_le hn)
  exact ⟨h.small, h.ord, div_pos h.span (zero_lt_one.trans_le hn),
    hs.trans h.short, fun t ht v hv => h.time t ht v (lt_of_lt_of_le hv hs),
    aperture_soft hr fun x hx v hv => h.land x hx v
      (lt_of_lt_of_le hv (div_le_self h.room.le hn))⟩

private theorem descend {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {a k : ℝ} {n : ℕ} {v : X} {c : 𝓡} (hk : 1 ≤ k)
    (hv : ‖v‖ < a / k ^ (n + 1)) (hc : ‖c‖ ≤ k) :
    ‖c • v‖ < a / k ^ n := by
  rw [pow_succ, ← div_div] at hv
  exact (show ‖c • v‖ ≤ ‖v‖ * k by trop [hc]).trans_lt
    ((lt_div_iff₀ (zero_lt_one.trans_le hk)).mp hv)

theorem OK.narrow (h : d.OK r) (n : ℕ) :
    Narrow d.K ((d.rung n).sheet r) ((d.rung (n + 1)).sheet r) := by
  refine ⟨h.one_le, (h.ready _).soft, (h.ready _).soft, Subset.rfl,
    fun x _ v hv b hb => ?_⟩
  rcases hv with ⟨e, hv⟩ | ⟨e, hv⟩
  · exact .inl ⟨by simp [e], descend (one_le_pow₀ h.one_le) hv hb⟩
  · exact .inr ⟨by simp [e], descend (one_le_pow₀ h.one_le) hv hb⟩

theorem OK.land_narrow (h : d.OK r) (n : ℕ) :
    Narrow d.K (r.land (d.rung n).ways) (r.land (d.rung (n + 1)).ways) :=
  ⟨h.one_le, (h.ready _).land, (h.ready _).land, Subset.rfl, fun _ _ _ hv _ hb =>
    descend (one_le_pow₀ h.one_le) hv hb⟩

end Ladder

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Time derivative taken with label already fixed (for one-label calculations).
On the regular domain this agrees with the spacetime `cd` in time direction
(`AsymptoticField.MovingDomain.dot`), so we can also file this derivative. See `timeDot_eq`. -/
def timeDot (f : 𝓡 × AsymptoticVector3 → Y) (p : 𝓡 × AsymptoticVector3) :=
  dirDerivWithin univ 1 (fun t => f (t, p.2)) p.1

variable {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
  {S : MovingDomain.Sheet (𝓡 × AsymptoticVector3)} {f : 𝓡 × AsymptoticVector3 → Y}

theorem timeDot_eq (h : S.OK) (hf : MovingDomain.HasLineExtensionBound S f) :
    EqOn (timeDot f) (dirDerivWithin univ (1, 0) f) S.dom :=
  fun _ hp => dirDerivWithin_of_hasDerivAt
    (hasDerivAt_dirDerivWithin_left ((hf.reg h).regAt (h.open_dom.mem_nhds hp)).diff)

theorem timeDot_hasLineExtensionBound (h : S.OK) (hf : MovingDomain.HasLineExtensionBound S f) :
    MovingDomain.HasLineExtensionBound S (timeDot f) :=
  (hf.cd h _).congr (timeDot_eq h hf)

end

variable [p : Params] [Separated p]

theorem tips_ball : tips ⊆ ball 406 :=
  fun _ hv => hv.1.trans (by tfast)

theorem tips_thick : tips ∈ nhds (0 : AsymptoticVector3) :=
  Filter.mem_of_superset (aperture_large (show 0 < (cost 409)⁻¹ by tfast))
    (fun v hv => ⟨lt_of_lt_of_le hv (by tfast), (norm_le_pi_norm v 2).trans_lt hv⟩)

theorem Route.Good.tips_soft {r : Route} (h : r.Good) : Soft (r.land tips) where
  ok := MovingDomain.plate_ok tips_thick (fun x hx v hv t ht => h.room x hx _ (by
    change ‖t • v‖ < (cost 404.5)⁻¹
    trop [MovingDomain.norm_le_of_slit ht, hv.1]))
  fixed := rfl
  stretch := by
    rintro v ⟨ha, hb⟩
    have hl : max (‖v‖ * cost 407) (‖v 2‖ * cost 409) < 1 := by trop [ha, hb]
    obtain ⟨c, hc, hm⟩ := MovingDomain.exists_dilator hl
    exact ⟨c, hc, by trop [hm], show ‖c • (v 2)‖ < _ by trop [hm]⟩

omit [Separated p] in
theorem Route.Good.aperture_soft {r : Route} (h : r.Good) {δ : ℝ}
    (hd : 0 < δ) (hu : δ ≤ (cost 404.5)⁻¹) : Soft (r.land (aperture δ)) :=
  Pulse.aperture_soft hd (fun x hx v hv => h.room x hx v (lt_of_lt_of_le hv hu))

end Width

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
