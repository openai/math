module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Props
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffConversion
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SkyBasics
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Reference metric matching across gauges and scales

We compare two versions of a slowly spinning model. The incoming one is
given by AP fields (polynomial in spin); the target is exactly stationary
Kerr. A key issue is chart choice: after coordinating **both** time and
rotation, we get *exact* agreement to first order in spin. We also prepare
the comparison with flat space at large zoom, where the charts and their
metric estimates must remain regular.

We first compute the differentials of the chart shifts. Then, using the
explicit AP metric of `Conversion`, we give a formula for that metric
in cylinder coordinates and show it extends smoothly. We do the same
for the chart B (both coordinates already advanced there). Finally we
check the zero-mass and linearized Kerr identities. These are pointwise
calculations on the polar frame.

In the last part we establish the required reference jet estimates,
notably the comparisons `kerr_jet` and `sky_test`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Kerr SmoothBranching.Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Reference charts

* `P`: cylinder → past AP, including an arbitrary time shift.
* `F`: cylinder → future AP (in reversed time).
* `B`: advanced → past AP.

These are written in normalized units (mass `m`), also at very large zooms,
i.e. `m` arbitrarily small.
-/

@[expose] public section

open AP

inductive Chart
| P | F | B
deriving DecidableEq

namespace Chart

def o : Chart → ℝ
  | P | B => 1
  | F => -1

def lag (s : Chart) (m r : ℝ) : ℝ := match s with
  | P => m * vShift (m * r)
  | F => m * (offset - m * r)
  | B => 0

def time (s : Chart) (m b : ℝ) (z : V 4) : ℝ :=
  s.o * z 0 + s.lag m (x z) + b

def phase (s : Chart) (r : ℝ) : ℝ := match s with
  | P => twirl r
  | F => twirl r - turn r
  | B => 0

def orient (s : Chart) (a : V 3) : V 3 := match s with
  | P | B => a
  | F => -a

def side : Chart → ℝ
  | P | F => 1
  | B => -1

variable (s : Chart)

def map (m b : ℝ) (a : V 3) (z : V 4) :=
  polar (s.time m b z) (x z) (rot a (s.phase (m * x z)) (ang z))

def param (m : ℝ) (a : V 3) : V 3 := m ^ 2 • ((-3 : ℝ) • s.orient a)

variable (m b : ℝ) (a : V 3) {z : V 4}

lemma map_time (z : V 4) : s.map m b a z 0 = s.time m b z := rfl

lemma x_map (hz : x z < 2) : x (s.map m b a z) = x z :=
  x_polar _ hz ((rad_rot ..).trans (rad_ang hz))

lemma ang_map (hz : x z < 2) :
    ang (s.map m b a z) = rot a (s.phase (m * x z)) (ang z) :=
  ang_polar _ hz ((rad_rot ..).trans (rad_ang hz))

private def output (s : Chart) (u : ℝ × (ℝ × V 3) × V 4) :=
  polar u.1 (x u.2.2) (rot u.2.1.2 (s.phase (u.2.1.1 * x u.2.2)) (ang u.2.2))

private lemma cd_output {t : ℝ} (hx : x z < 2)
    (hf : s = .F → m * x z < 1 / 2) :
    ContDiffAt ℝ ∞ s.output (t, (m, a), z) := by
  let p := (t, (m, a), z)
  have dp : ContDiffAt ℝ ∞ s.phase (m * x z) := by
    cases s
    · exact contDiff_twirl.contDiffAt
    · exact contDiff_twirl.contDiffAt.sub (cd_turn (gap_ne (hf rfl)))
    · exact contDiffAt_const
  have dz := (contDiffAt_snd (p := p) (𝕜 := ℝ) (n := ∞)).snd
  have dr := ContDiffAt.comp p (f := fun u : ℝ × (ℝ × V 3) × V 4 => u.2.2) (contDiffAt_x hx) dz
  have dn := ContDiffAt.comp p (f := fun u : ℝ × (ℝ × V 3) × V 4 => u.2.2) (contDiffAt_ang hx) dz
  exact contDiffAt_polar contDiffAt_fst dr (contDiffAt_rot contDiffAt_snd.fst.snd
    (dp.comp p (f := fun u => u.2.1.1 * x u.2.2) (contDiffAt_snd.fst.fst.mul dr)) dn)

lemma cd_map (hm : 0 < m) (hz : x z ∈ Ioo 0 2)
    (hf : s = .F → m * x z < 1 / 2) :
    ContDiffAt ℝ ∞ (s.map m b a) z := by
  have dt : ContDiffAt ℝ ∞ (fun u : V 4 => u 0) z :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt
  have dr := contDiffAt_const (c := m) |>.mul (contDiffAt_x (k := ∞) hz.2)
  have dl : ContDiffAt ℝ ∞ (fun y => s.lag m (x y)) z := by
    cases s
    · exact contDiffAt_const.mul ((contDiffAt_vShift (mul_pos hm hz.1)).comp z (g := vShift) dr)
    · exact contDiffAt_const.mul (contDiffAt_const.sub dr)
    · exact contDiffAt_const
  have dt' : ContDiffAt ℝ ∞ (s.time m b) z :=
    ((contDiffAt_const.mul dt).add dl).add contDiffAt_const
  exact (cd_output _ _ _ hz.2 hf).comp z (f := fun y => (s.time m b y, (m, a), y))
    (dt'.prodMk (contDiffAt_const.prodMk contDiffAt_id))

end Chart

end

namespace Chart

/-!
## Radial coefficients of the chart transformations

Write `r = x z`, `n = ang z`, and denote the transformed coordinates
with primes. In these charts

* d t' = o d t + L d r
* d r' = d r
* d n' = rot (d n + W d r (a × n)).

Here F is used only for small original depth (`m * r < 1/5`).
We give formulas for L and W regular across the horizon (for P)
and smooth down to zero mass. For smoothness even at zero depth,
use `r² * L` in the case of P. Since 1/m is the zoom factor, it's
important to have this extension to zero mass.
-/

section Profiles

def X (m r : ℝ) : ℝ := r ^ 2 * (1 - 2 * m * r)

/-- Time-depth coefficient triple for the reference form.
The first two constituents give its mixed and depth coefficients up to scaling.
The third controls angular dragging along depth. -/
def profile (c : Chart) (r : ℝ) :=
  if c = B then (-1, 0, 0)
  else (Model.s 0 r, Model.b 0 r, Model.s 0 r)

/-- Weight giving `r² * L` (evaluate at `m * r`). -/
def H (c : Chart) (r : ℝ) : ℝ := match c with
  | P => -cap r
  | F => -(r ^ 2)
  | B => 0

def L (c : Chart) (m r : ℝ) : ℝ := match c with
  | P => -cap (m * r) / r ^ 2
  | F => -(m ^ 2)
  | B => 0

def W (c : Chart) (m r : ℝ) : ℝ :=
  2 * c.o * m ^ 2 * r * c.H (m * r) - m * (c.profile (m * r)).2.2

variable (c : Chart) {m r : ℝ}

lemma o_sq : c.o ^ 2 = 1 := by cases c <;> simp only [o, neg_sq, one_pow]

lemma orient_eq (a : V 3) : c.orient a = c.o • a := by
  cases c <;> simp only [orient, o, one_smul, neg_smul]

lemma weight (m : ℝ) (hr : 0 < r) : r ^ 2 * c.L m r = c.H (m * r) := by
  cases c <;> rw [L, H]
  · exact mul_div_cancel₀ _ (pow_pos hr _).ne'
  · ring
  · exact mul_zero _

lemma hasDerivAt_lag (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (c.lag m) (c.L m r) r := by
  have d := (hasDerivAt_id' r).const_mul m
  cases c
  · rw [L]
    refine (((hasDerivAt_vShift (mul_pos hm hr)).comp r d).const_mul m).congr_deriv ?_
    rw [slope, mul_pow, ← div_div]
    field_simp
  · rw [L]
    refine ((d.const_sub offset).const_mul m).congr_deriv ?_
    ring
  · exact hasDerivAt_const _ _

lemma rate_future (h : r < 1 / 5) :
    rate r - (-2 * r * (1 / 2 - r)⁻¹) = -Model.s 0 r + 2 * r ^ 3 := by
  rw [half_gap, rate, cap_far h.le]
  ring

lemma hasDerivAt_phase (hf : c = F → m * r < 1 / 5) :
    HasDerivAt (fun y => c.phase (m * y)) (c.W m r) r := by
  have d := (hasDerivAt_id' r).const_mul m
  cases c
  · refine ((hasDerivAt_twirl _).comp r d).congr_deriv ?_
    rw [W, H, profile, ite_eq_right (by decide), o, rate]
    ring
  · have h := hf rfl
    refine (((hasDerivAt_twirl _).sub
      (deriv_turn (gap_ne (h.trans (by norm_num))))).comp r d).congr_deriv ?_
    rw [W, H, profile, ite_eq_right (by decide), o, rate_future h]
    ring
  · simp only [W, H, profile, ↓reduceIte, mul_zero, sub_zero]
    exact hasDerivAt_const _ _

lemma cd_profile : ContDiff ℝ ∞ c.profile := by
  unfold profile
  by_cases h : c = B
  · simp only [h, ↓reduceIte]; exact contDiff_const
  · simp only [h, ↓reduceIte]
    exact (Model.contDiff_s 0).prodMk
      ((Model.contDiff_b Model.zero_small).prodMk (Model.contDiff_s 0))

lemma cd_H : ContDiff ℝ ∞ c.H := by
  cases c
  · exact cd_cap.neg
  · exact (contDiff_id.pow _).neg
  · exact contDiff_const

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : E → ℝ} {y : E}

lemma contDiffAt_X (hm : ContDiffAt ℝ ∞ m y) (hr : ContDiffAt ℝ ∞ r y) :
    ContDiffAt ℝ ∞ (fun w => X (m w) (r w)) y :=
  (hr.pow _).mul (contDiffAt_const.sub ((contDiffAt_const.mul hm).mul hr))

lemma contDiffAt_L (hm : ContDiffAt ℝ ∞ m y) (hr : ContDiffAt ℝ ∞ r y)
    (hp : c = P → 0 < r y) :
    ContDiffAt ℝ ∞ (fun w => c.L (m w) (r w)) y := by
  cases c
  · exact (cd_cap.contDiffAt.comp y (hm.mul hr)).neg.div (hr.pow _) (pow_pos (hp rfl) _).ne'
  · exact (hm.pow _).neg
  · exact contDiffAt_const

end Smooth

lemma P_eq (m r : ℝ) : Model.P 0 (m * r) = m ^ 2 * X m r := by
  rw [Model.P_zero, X, mul_pow, mul_assoc, mul_assoc 2]

lemma block (hp : 0 < r) (hf : c = F → m * r < 1 / 5) :
    -c.o * (1 + X m r * c.L m r) = (c.profile (m * r)).1 ∧
    -(X m r * c.L m r ^ 2) - 2 * c.L m r = m ^ 2 * (c.profile (m * r)).2.1 := by
  cases c <;> simp only [profile, reduceCtorEq, ↓reduceIte, o]
  · rw [neg_one_mul]
    rcases le_total (38 / 100) (m * r) with h | h
    · rw [L, cap_inner h, mul_pow, neg_div, mul_div_cancel_right₀ _ (pow_pos hp _).ne',
        Model.s_inner _ h, Model.b_inner _ h, P_eq]
      constructor <;> ring
    · have hd := gap_ne (h.trans_lt (by norm_num))
      have hx : X m r ≠ 0 := mul_ne_zero (pow_pos hp _).ne' (by rw [mul_assoc]; exact hd)
      have hs : -(1 + X m r * P.L m r) = Model.s 0 (m * r) := by
        rw [X, mul_comm (r ^ 2), mul_assoc, weight _ _ hp, H, cap, mul_assoc, mul_neg, mul_sub,
          mul_div_cancel₀ _ hd, Model.s, Model.P_zero]
        ring
      refine ⟨hs, mul_left_cancel₀ hx ?_⟩
      have eqn := Model.profile Model.zero_small (m * r)
      rw [P_eq, ← hs] at eqn
      linear_combination -eqn
  · rw [L, Model.s_far _ (hf rfl).le, Model.b_far _ (hf rfl).le, P_eq]
    constructor <;> ring
  · rw [L]; constructor <;> ring

end Profiles

/-!
## Smooth formula for the transformed metric

The AP model is explicit in the polar frame. Transform it via the
differentials L and W of the radial shifts. The undifferentiated shifts
drop out: angular rotations by symmetry, time delays by stationarity.
Hence we can work with an expression smooth even where, as a function
of mass, the chart itself has logarithmic effects.
See `form`; remarkably the P and F answers are identical except for
the final, purely quadratic term.
-/

section Frame

/-- Time, depth, direction components. -/
abbrev Vec := ℝ × ℝ × V 3

def frame (z ξ : V 4) : Vec := (ξ 0, fderiv ℝ x z ξ, fderiv ℝ ang z ξ)

def J (a : V 3) (z : V 4) := a ⨯₃ ang z

/-- Coefficient of the quadratic residue in the AP model formula. -/
def res (c : Chart) (m r : ℝ) (u : Vec) :=
  m ^ 2 * r * (r ^ 2 * u.1 + c.o * c.H (m * r) * u.2.1)

/-- Angular component after frame dragging. -/
def dy (c : Chart) (m r : ℝ) (j : V 3) (u : Vec) :=
  u.2.2 - (2 * m ^ 2 * r ^ 3 * u.1 + m * (c.profile (m * r)).2.2 * u.2.1) • j

/-- AP metric formula after chart change. -/
def form (c : Chart) (m r : ℝ) (j : V 3) (u v : Vec) :=
  -X m r * u.1 * v.1 +
  (c.profile (m * r)).1 * (u.1 * v.2.1 + v.1 * u.2.1) +
  (m ^ 2 * (c.profile (m * r)).2.1) * u.2.1 * v.2.1 +
  (c.dy m r j u ⬝ᵥ c.dy m r j v) -
  15 / 4 * ((c.res m r u • j) ⬝ᵥ (c.res m r v • j))

/-- Smoothly extended metric of our reference model. -/
public def extension (c : Chart) (m : ℝ) (a : V 3) (z : V 4) : Mat 4 4 :=
  Matrix.of fun i j =>
    c.form m (x z) (J a z) (frame z (Pi.single i 1)) (frame z (Pi.single j 1))

variable (c : Chart) {m : ℝ} (b : ℝ) (a : V 3) {z : V 4}

def dT (c : Chart) (m r : ℝ) (u : Vec) := c.o * u.1 + c.L m r * u.2.1

lemma frame_map (hm : 0 < m) (hz : x z ∈ Ioo 0 2)
    (hf : c = F → m * x z < 1 / 5) (ξ : V 4) :
    let u := frame z ξ
    let y := c.map m b a z
    let v := fderiv ℝ (c.map m b a) z ξ
    v 0 = c.dT m (x z) u ∧
    fderiv ℝ x y v = u.2.1 ∧
    fderiv ℝ ang y v = rot a (c.phase (m * x z)) ((c.W m (x z) * u.2.1) • J a z + u.2.2) := by
  obtain ⟨g, rfl, hg⟩ : ∃ g : ℝ → V 4, z = g 0 ∧ HasDerivAt g ξ 0 := by
    refine ⟨fun t => z + t • ξ, by simp only [zero_smul, add_zero], ?_⟩
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add z
  have hd := ((c.cd_map m b a hm hz fun e => (hf e).trans (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hy : x (c.map m b a (g 0)) < 2 := (c.x_map _ _ _ hz.2).trans_lt hz.2
  have dx := (differentiableAt_x hz.2).hasFDerivAt.comp_hasDerivAt 0 hg
  have he := dx.continuousAt.eventually (eventually_lt_nhds hz.2)
  refine ⟨?_, ?_, ?_⟩
  · let T : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine (T.hasFDerivAt.comp_hasDerivAt 0 hd).unique ?_
    have d₀ := (T.hasFDerivAt.comp_hasDerivAt 0 hg).const_mul c.o
    have d₁ := (c.hasDerivAt_lag hm hz.1).comp 0 (h := x ∘ g) dx
    exact (d₀.add d₁).add_const b
  · refine ((differentiableAt_x hy).hasFDerivAt.comp_hasDerivAt 0
      (f := c.map m b a ∘ g) hd).unique ?_
    exact dx.congr_of_eventuallyEq (he.mono fun _ h => c.x_map _ _ _ h)
  · refine ((differentiableAt_ang hy).hasFDerivAt.comp_hasDerivAt 0
      (f := c.map m b a ∘ g) hd).unique ?_
    have dn := (differentiableAt_ang hz.2).hasFDerivAt.comp_hasDerivAt 0 hg
    have dn' := deriv_rot a ((c.hasDerivAt_phase hf).comp 0 (h := x ∘ g) dx) dn
    rw [← rot_comm, ← map_smul, ← map_add] at dn'
    exact dn'.congr_of_eventuallyEq (he.mono fun _ h => c.ang_map _ _ _ h)

lemma J_smul (t : ℝ) (z : V 4) : J (t • a) z = t • J a z := by
  unfold J
  rw [map_smul]
  rfl

lemma res_eq {r : ℝ} (hr : 0 < r) (u : Vec) :
    r ^ 3 * c.dT m r u * (m ^ 2 * c.o) = c.res m r u := by
  rw [res, ← weight _ _ hr, dT]
  linear_combination r ^ 3 * m ^ 2 * u.1 * c.o_sq

lemma dy_eq (r : ℝ) (u : Vec) (j : V 3) :
    (c.W m r * u.2.1) • j + u.2.2 - (2 : ℝ) • (c.res m r u • j) =
    c.dy m r j u := by
  rw [dy, smul_smul, add_comm _ u.2.2, add_sub_assoc, ← sub_smul,
    sub_eq_add_neg u.2.2, ← neg_smul]
  congr 2
  unfold W res
  ring

lemma block_eq {r : ℝ} (hp : 0 < r) (hf : c = F → m * r < 1 / 5) (u v : Vec) :
    -X m r * c.dT m r u * c.dT m r v -
    (c.dT m r u * v.2.1 + c.dT m r v * u.2.1) =
    -X m r * u.1 * v.1 +
    (c.profile (m * r)).1 * (u.1 * v.2.1 + v.1 * u.2.1) +
    (m ^ 2 * (c.profile (m * r)).2.1) * u.2.1 * v.2.1 := by
  obtain ⟨hs, hb⟩ := c.block hp hf
  rw [← hs, ← hb, dT, dT]
  linear_combination -X m r * u.1 * v.1 * c.o_sq

lemma metric_eq [Conversion] (hm : 0 < m) (hz : x z ∈ Ioo 0 2)
    (hf : c = F → m * x z < 1 / 5) :
    Coord.pullback (c.map m b a) (AP.cg 1 (AP.KP.model m (c.param m a))) z = c.extension m a z := by
  have hp : c.param m a = (-3 : ℝ) • ((m ^ 2 * c.o) • a) := by
    rw [param, orient_eq, mul_smul, smul_comm (m ^ 2)]
  have hy := (c.x_map m b a hz.2).trans_lt hz.2
  have hj (t : ℝ) :
      J (t • a) (c.map m b a z) = rot a (c.phase (m * x z)) (t • J a z) := by
    rw [J_smul, J, ang_map _ _ _ _ hz.2, ← rot_comm, map_smul]; rfl
  ext i j
  let ξ : V 4 := Pi.single i 1
  let η : V 4 := Pi.single j 1
  have hj' (u : Vec) :
      ((x z) ^ 3 * c.dT m (x z) u) •
        (((m ^ 2 * c.o) • a) ⨯₃ ang (c.map m b a z)) =
      rot a (c.phase (m * x z)) (c.res m (x z) u • J a z) := by
    rw [← J, hj, ← map_smul, smul_smul, c.res_eq hz.1]
  obtain ⟨tu, xu, nu⟩ := c.frame_map b a hm hz hf ξ
  obtain ⟨tv, xv, nv⟩ := c.frame_map b a hm hz hf η
  rw [← bil_single (Coord.pullback _ _ z), Coord.pullback, bil_pull, jacmat_mulVec, jacmat_mulVec, hp,
    Conversion.bil_model _ _ hy]
  dsimp only
  rw [c.x_map _ _ _ hz.2, tu, tv, xu, xv, nu, nv, hj', hj',
    dot_rot, ← map_smul, ← map_smul, ← map_sub, ← map_sub, dot_rot, c.dy_eq, c.dy_eq,
    ← X, c.block_eq hz.1 hf]
  rfl

lemma metric_eq_germ [Conversion] (hm : 0 < m) (hz : x z ∈ Ioo 0 2)
    (hf : c = F → m * x z < 1 / 5) :
    Coord.pullback (c.map m b a) (AP.cg 1 (AP.KP.model m (c.param m a))) =ᶠ[𝓝 z] c.extension m a := by
  have e : ∀ᶠ y in 𝓝 z, c = F → m * x y < 1 / 5 := by
    rw [eventually_imp_distrib_left]
    exact fun h => (continuous_const.mul continuous_x).continuousAt.eventually
      (eventually_lt_nhds (hf h))
  filter_upwards [continuous_x.continuousAt.eventually (isOpen_Ioo.mem_nhds hz), e]
    with y hy hf
  exact c.metric_eq b a hm hy hf

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
  {m r : E → ℝ} {j a : E → V 3} {u v : E → Vec} {z : E → V 4}

open Kerr.Model (cd_dot cd_cross)

lemma contDiffAt_form (hm : ContDiffAt ℝ ∞ m y) (hr : ContDiffAt ℝ ∞ r y)
    (hj : ContDiffAt ℝ ∞ j y)
    (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y) :
    ContDiffAt ℝ ∞ (fun w => c.form (m w) (r w) (j w) (u w) (v w)) y := by
  have hp := c.cd_profile.contDiffAt.comp y (hm.mul hr)
  have dy {w : E → Vec} (h : ContDiffAt ℝ ∞ w y) :
      ContDiffAt ℝ ∞ (fun z => c.dy (m z) (r z) (j z) (w z)) y :=
    h.snd.snd.sub (((((contDiffAt_const.mul (hm.pow _)).mul (hr.pow _)).mul h.fst).add
      ((hm.mul hp.snd.snd).mul h.snd.fst)).smul hj)
  have dr {w : E → Vec} (h : ContDiffAt ℝ ∞ w y) :
      ContDiffAt ℝ ∞ (fun z => c.res (m z) (r z) (w z)) y :=
    ((hm.pow _).mul hr).mul (((hr.pow _).mul h.fst).add
      ((contDiffAt_const.mul (c.cd_H.contDiffAt.comp y (hm.mul hr))).mul h.snd.fst))
  have dx := (((contDiffAt_X hm hr).neg.mul hu.fst).mul hv.fst).add
    (hp.fst.mul ((hu.fst.mul hv.snd.fst).add (hv.fst.mul hu.snd.fst)))
  have db := (((hm.pow 2).mul hp.snd.fst).mul hu.snd.fst).mul hv.snd.fst
  exact ((dx.add db).add (cd_dot (dy hu) (dy hv))).sub
    (contDiffAt_const.mul (cd_dot ((dr hu).smul hj) ((dr hv).smul hj)))

lemma contDiffAt_frame (hz : ContDiffAt ℝ ∞ z y) (hx : x (z y) < 2) (ξ : V 4) :
    ContDiffAt ℝ ∞ (fun w => frame (z w) ξ) y := by
  have h : Model.Family z z y := ⟨hz, hz, hx⟩
  exact contDiffAt_const.prodMk
    ((h.cdx.clm_apply contDiffAt_const).prodMk (h.cdn.clm_apply contDiffAt_const))

lemma contDiffAt_extension (hm : ContDiffAt ℝ ∞ m y) (ha : ContDiffAt ℝ ∞ a y)
    (hz : ContDiffAt ℝ ∞ z y) (hx : x (z y) < 2) :
    ContDiffAt ℝ ∞ (fun w => c.extension (m w) (a w) (z w)) y := by
  have h : Model.Family z z y := ⟨hz, hz, hx⟩
  exact contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    c.contDiffAt_form hm h.cx (cd_cross ha h.cn)
      (contDiffAt_frame hz hx _) (contDiffAt_frame hz hx _)

end Smooth
end Frame

/-!
## Matching the reference metrics

* At mass zero the smooth extension is the compactified flat metric.
* At mass one in either cylinder chart it agrees to first order in spin
  with our chosen gauge for Kerr. The variation in polar coordinates is
  `2 (-2 r³ d t - s d r) ((a × n) · d n)`.
-/

section Matching

/-! ### Zero spin -/

variable (c : Chart) (a : V 3) {z : V 4}

lemma extension_sky : c.extension 0 a = sky c.side := by
  have hs : Model.s 0 0 = 1 := by rw [Model.s_far _ (by norm_num), Model.P_zero]; ring
  have hp : (c.profile 0).1 = c.side := by
    cases c <;> simp only [profile, reduceCtorEq, ↓reduceIte, side, hs]
  ext z i j
  rw [← bil_single (sky c.side z), bil_sky, extension, Matrix.of_apply]
  simp [form, X, dy, frame, res, hp]

lemma extension_zero (hc : c ≠ B) : c.extension 1 0 = Model.g (tx 0 0) := by
  rw [tx_zero_zero]
  ext z i j
  have hj : J 0 z = 0 := by simp only [J, map_zero, LinearMap.zero_apply]
  rw [extension, Matrix.of_apply, hj, ← bil_single (Model.g 0 z), Model.bil_g_zero,
    Model.P_zero]
  simp [form, X, frame, profile, hc, dy]

/-! ### First variation -/

def drag (r : ℝ) (j : V 3) (u v : Vec) :=
  (-2 * r ^ 3 * u.1 - Model.s 0 r * u.2.1) * (j ⬝ᵥ v.2.2) +
  (-2 * r ^ 3 * v.1 - Model.s 0 r * v.2.1) * (j ⬝ᵥ u.2.2)

lemma dline (j : V 3) : HasDerivAt (fun t : ℝ => t • j) j 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const j)

lemma dform (hc : c ≠ B) (r : ℝ) (j : V 3) (u v : Vec) :
    HasDerivAt (fun t : ℝ => c.form 1 r (t • j) u v) (drag r j u v) 0 := by
  have dj := dline j
  have dn (w : Vec) := (dj.const_smul
    (2 * 1 ^ 2 * r ^ 3 * w.1 + 1 * (c.profile (1 * r)).2.2 * w.2.1)).const_sub w.2.2
  have dr (w : Vec) := dj.const_smul (c.res 1 r w)
  unfold form
  apply HasDerivAt.congr_deriv ((((dn u).dotProduct (dn v)).const_add _).sub
    (((dr u).dotProduct (dr v)).const_mul _))
  simp [drag, profile, hc, smul_dotProduct, dotProduct_smul]
  rw [dotProduct_comm u.2.2]; ring

lemma even_deriv {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) (he : ∀ t, f (-t) = f t) :
    HasDerivAt f 0 0 := by
  have e := deriv_comp_neg f 0
  rw [neg_zero, funext he] at e
  exact (h.differentiableAt (by simp)).hasDerivAt.congr_deriv (neg_eq_self.mp e.symm)

section Spin

def spinPath (a : V 3) (t : ℝ) := tx 0 (t • a)

lemma start : spinPath a 0 = 0 := by rw [spinPath, zero_smul, tx_zero_zero]

lemma family (hz : x z < 2) : Model.Family (spinPath a) (fun _ => z) 0 :=
  ⟨contDiffAt_const.tx (contDiffAt_id.smul contDiffAt_const), contDiffAt_const, hz⟩

lemma P_even (r t : ℝ) :
    Model.P (spinPath a (-t)) r = Model.P (spinPath a t) r := by
  simp only [Model.P, Model.D, Model.A, Model.spinSq, Model.spin, Model.mass, spinPath,
    tx_zero, sp_tx, neg_smul, neg_dotProduct, dotProduct_neg, neg_neg]

lemma dq (hz : x z < 2) : HasDerivAt (fun t => Model.q (spinPath a t) z) 0 0 :=
  even_deriv (family a hz).cq fun t => by
    simp only [Model.q, Model.c, Model.μ, Model.spin, spinPath, sp_tx,
      neg_smul, neg_dotProduct, mul_neg, neg_sq]

lemma dv : HasDerivAt (fun t => Model.v (spinPath a t) z) (J a z) 0 := by
  have h (t) : Model.v (spinPath a t) z = t • J a z := by
    rw [Model.v, Model.spin, spinPath, sp_tx]
    exact J_smul ..
  rw [funext h]
  exact dline _

lemma dθ (ξ : V 4) :
    HasDerivAt (fun t => Model.θ (spinPath a t) z ξ) (-(J a z ⬝ᵥ fderiv ℝ ang z ξ)) 0 := by
  refine (((dv (z := z) a).dotProduct (hasDerivAt_const _ (fderiv ℝ ang z ξ))).const_sub
    (ξ 0)).congr_deriv ?_
  rw [dotProduct_zero, add_zero]

lemma dδ (hz : x z < 2) (ξ : V 4) :
    HasDerivAt (fun t => Model.δ (spinPath a t) z ξ) (-((x z ^ 2 * ξ 0) • J a z)) 0 := by
  refine (((((hasDerivAt_const _ (x z ^ 2)).div (dq a hz) (Model.q_pos ..).ne').mul
    (dθ (z := z) a ξ)).smul (dv (z := z) a)).const_sub (fderiv ℝ ang z ξ)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply, start, Model.q_zero, Model.θ_zero, Model.v_zero,
    smul_zero, div_one, add_zero]

lemma dg (hz : x z < 2) (ξ η : V 4) :
    HasDerivAt (fun t => let p := spinPath a t
      Model.gForm p z (Model.s p (x z)) (Model.b p (x z)) ξ η)
      (drag (x z) (J a z) (frame z ξ) (frame z η)) 0 := by
  have H := family a hz
  have dP := even_deriv H.cP (P_even a (x z))
  have ds := even_deriv H.cs (fun t => by rw [Model.s, Model.s, P_even])
  have db := even_deriv (H.cb (by rw [start]; exact Model.zero_small))
    (fun t => by rw [Model.b, Model.b, P_even])
  have dQ := dq a hz
  have dT := dθ (z := z) a
  have d₁ := ((dP.div dQ (Model.q_pos ..).ne').neg.mul (dT ξ)).mul (dT η)
  have d₂ := ds.mul (((dT ξ).mul_const (fderiv ℝ x z η)).add
    ((dT η).mul_const (fderiv ℝ x z ξ)))
  have d₃ := ((db.mul dQ).mul_const (fderiv ℝ x z ξ)).mul_const (fderiv ℝ x z η)
  have d₄ := dQ.mul ((dδ a hz ξ).dotProduct (dδ a hz η))
  refine (((d₁.add d₂).add d₃).add d₄).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, start, Model.δ_zero, Model.q_zero,
    Model.θ_zero, Model.P_zero, zero_mul, mul_zero, one_mul, div_one, add_zero,
    neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    drag, frame]
  rw [dotProduct_comm (fderiv ℝ ang z ξ)]
  ring

end Spin

lemma variation (hc : c ≠ B) (hz : x z < 2) :
    HasDerivAt (fun t : ℝ => c.extension 1 (t • a) z - Model.g (tx 0 (t • a)) z) 0 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  let ξ : V 4 := Pi.single i 1
  let η : V 4 := Pi.single j 1
  have df : HasDerivAt (fun t : ℝ => c.extension 1 (t • a) z i j)
      (drag (x z) (J a z) (frame z ξ) (frame z η)) 0 := by
    simp only [extension, Matrix.of_apply, J_smul]
    exact c.dform hc ..
  exact (df.sub (dg a hz ξ η)).congr_deriv (sub_self _)

end Matching

end Chart

/-!
## Full jets and conormal jets at normalized depth

In both directions at strictly positive standard depth; the estimate of
conormal by full jets persists as depth tends to zero.
-/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {z : Hy (V 4)} {f : Hy (V 4 → E)} {a : Hy ℝ}

lemma bnorm_core (hx : Ev (x z ∈ Ioo (0 : ℝ) 1.5)) (h : JetAt .base k a f z) :
    bnorm k f z ≲[Budget.base] a := by
  obtain ⟨C, _, hC⟩ := exists_bnorm_le_jnorm (E := E) k (b := 1.5) (by norm_num)
  refine .trans (.of_le (.of_forall (bnorm_nonneg ..)) ?_)
    ((Budget.Bound.const C).mul_left h.bound)
  filter_upwards [hx, h.cd] with i hx hf
  exact hC (Ioo_subset_Icc_self hx) hf

public lemma bnorm2_of_jet (hx : Ev (x z ∈ Ioo (0 : ℝ) 1.5))
    (h : JetAt .base (k + 2) a f z) : bnorm2 k 0.5 f z ≲ a := by
  have hp : (x z ^ (0.5 : ℝ)) ≲[Budget.base] 1 := by
    rw [Budget.bound_base, bound_one_iff]
    refine ⟨(1.5 : ℝ) ^ (0.5 : ℝ), ?_⟩
    filter_upwards [hx] with i hx
    rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact Real.rpow_le_rpow hx.1.le hx.2.le (by norm_num)
  unfold bnorm2
  refine Budget.bound_base.mp (.max (bnorm_core hx (h.of_le ?_))
    (.max (bnorm_core hx (h.fderiv.of_le ?_)) (hp.mul_left (bnorm_core hx h.fderiv.fderiv))))
    <;> exact .of_forall (Nat.le_add_right ..)

public lemma jet_of_bnorm2 (hx : Ev (x z ∈ Ioo (0 : ℝ) 1.5)) (hz : 1 ≲ x z)
    (cd : Ev (ContDiffAt ℝ ↑(k + 2) f z)) (h : bnorm2 k 0.5 f z ≲ a) :
    JetAt .base (k + 2) a f z := by
  obtain ⟨b, hb, hb'⟩ := hz
  obtain ⟨C, _, hC⟩ := exists_jnorm_le_bnorm2 (E := E) k 0.5
    (one_div_pos.mpr hb) (b := 1.5) (by norm_num)
  refine JetAt.of_bound (Budget.bound_base.mpr (h.const_mul C)) ?_
  filter_upwards [cd, hx, hb'] with i cd hx he
  rw [abs_one, abs_of_pos hx.1] at he
  exact ⟨cd, hC ⟨(div_le_iff₀' hb).mpr he, hx.2.le⟩ cd⟩

end

/-!
## Jet estimates

The matching identities are promoted to jet estimates uniform on the
normalized windows of `Chart` by smooth dependence (except for the
zeroth-order advanced time shift as the normalized mass tends to zero,
which we bound separately).

* At mass one the error versus Kerr vanishes to first order in spin,
  giving jets quadratic in spin by a parameterized Taylor estimate.
* At mass tending to zero, comparing with flat instead gives jets
  linear in mass (inverse-linear in the zoom factor).
-/

open Spatial.Seam

lemma limited {u : Hy ℝ} {d : ℝ} (h : Near (𝓝 d) u) : ‖u‖ ≲[Budget.base] 1 :=
  Budget.bound_base.mpr (Spatial.AuxJet.near_fin h)

/-! ### Normal points -/

/-- Normalized point: units `r`, depth positive with limit in [0, 1.5). -/
public structure Base (r : Hy ℝ) (z : Hy (V 4)) : Prop where
  scale : Ev (1 ≤ r)
  depth_pos : Ev (0 < x z)
  limit : ∃ z₀, Near (𝓝 z₀) z ∧ x z₀ < 1.5

/-- Normalized point in the range of a reference chart. -/
public structure Normal (c : Chart) (r : Hy ℝ) (z : Hy (V 4)) : Prop extends Base r z where
  past : c = .P → 1 ≲ x z
  future : c = .F → Ev (r⁻¹ * x z < 0.1)

variable {c : Chart} {r b : Hy ℝ} {z : Hy (V 4)} {a : Hy (V 3)}
  {m₀ d : ℝ} {z₀ : V 4}

public lemma near_x (hn : Near (𝓝 z₀) z) : Near (𝓝 (x z₀)) (x z) :=
  hn.map_nhds continuous_x.continuousAt

namespace Base

public lemma of_bound (hr : Ev (1 ≤ r)) (hz : Ev (‖z‖ ≤ 10))
    (hx : Ev (x z ∈ Ioo (0 : ℝ) 1.3)) : Base r z := by
  obtain ⟨u, h⟩ := exists_near_of_norm_le hz
  exact ⟨hr, hx.mono (fun h => h.1), u, h,
    ((near_x h).le (.const _) (hx.mono fun h => h.2.le)).trans_lt (by norm_num)⟩

variable (h : Base r z)
include h

public lemma bound : ‖z‖ ≲ 1 :=
  h.limit.elim fun _ hn => Spatial.AuxJet.near_fin hn.1

public lemma pos : Ev (0 < r) := h.scale.mono fun hr => zero_lt_one.trans_le hr

public lemma mass : r⁻¹ ≲ 1 :=
  .of_le (h.pos.mono fun hr => inv_nonneg.mpr hr.le)
    (h.scale.mono fun hr => inv_le_one_of_one_le₀ hr)

public lemma mass_limit : ∃ m₀, Near (𝓝 m₀) (r⁻¹) := extractNear h.mass.abs

lemma mass_pos : Ev (0 < r⁻¹) := h.pos.mono fun hr => inv_pos.mpr hr

public lemma depth : Ev (x z ∈ Ioo (0 : ℝ) 1.5) := by
  obtain ⟨_, hz, hx⟩ := h.limit
  exact h.depth_pos.and ((near_x hz).ev_lt (.const _) hx)

public lemma depth' : Ev (x z ∈ Ioo (0 : ℝ) 2) :=
  h.depth.mono fun hx => ⟨hx.1, hx.2.trans (by norm_num)⟩

public lemma depth_limit (hd : Near (𝓝 d) (x z)) : d ∈ Ico 0 1.5 := by
  obtain ⟨_, hz, hx⟩ := h.limit
  exact ⟨(Near.const _).le hd (h.depth_pos.mono fun h => h.le),
    (near_x hz).unique hd ▸ hx⟩

public lemma limit_lt (hn : Near (𝓝 z₀) z) : x z₀ < 2 :=
  (h.depth_limit (near_x hn)).2.trans (by norm_num)

end Base

namespace Normal

variable (h : Normal c r z)
include h

public lemma x_pos (hd : Near (𝓝 d) (x z)) (hc : c = .P) : 0 < d :=
  lt_of_le_of_ne (h.depth_limit hd).1 fun he =>
    (near_zero_iff.mp (he.symm ▸ hd)) (h.past hc)

public lemma future_limit (hm : Near (𝓝 m₀) (r⁻¹)) (hd : Near (𝓝 d) (x z)) (hc : c = .F) :
    m₀ * d < 1 / 2 :=
  ((hm.mul hd).le (.const _)
    ((h.future hc).mono fun hi => hi.le)).trans_lt (by norm_num)

public lemma germ [Conversion] (b : Hy ℝ) (a : Hy (V 3)) :
    Ev (Coord.pullback (c.map r⁻¹ b a) (AP.cg 1 (AP.KP.model r⁻¹ (c.param r⁻¹ a))) =ᶠ[𝓝 z]
      c.extension r⁻¹ a) := by
  have hf := eventually_imp_distrib_left.mpr h.future
  filter_upwards [h.mass_pos, h.depth', hf] with i hm hx hf
  exact c.metric_eq_germ b a hm hx (fun hc => (hf hc).trans (by norm_num))

/-! ### Reference charts -/

variable (hm : Near (𝓝 m₀) (r⁻¹)) (hz : Near (𝓝 z₀) z)
include hm hz

lemma lag_limited : ‖c.lag r⁻¹ (x z)‖ ≲[Budget.base] 1 := by
  have hr := near_x hz
  have hp := hm.mul hr
  cases c with
  | B => exact limited (.const 0)
  | F => exact limited (hm.mul ((Near.const offset).sub hp))
  | P =>
    have he : Ev (r⁻¹ * x z ∈ Ioi 0) := by
      filter_upwards [h.mass_pos, h.depth] with i hm hr using mul_pos hm hr.1
    rcases ((Near.const 0).le hp (he.mono fun hi => (mem_Ioi.mp hi).le)).eq_or_lt with ho | ho
    · rw [← ho] at hp
      refine limited ((((hp.within he).map tendsto_mul_vShift).div hr
        (h.x_pos (near_x hz) rfl).ne').congr ?_)
      filter_upwards [h.depth] with i hx
      rw [Chart.lag, div_eq_iff hx.1.ne']
      ring
    · exact limited (hm.mul (hp.map_nhds (contDiffAt_vShift ho).continuousAt))

lemma jet_lag (k : ℕ) : J k 1 (c.lag r⁻¹) (x z) := by
  have hr := near_x hz
  have jL := ((Center.const (k := k) _).visible hm).prod (Center.id.visible hr)
  have jD := (jL.map _
    (c.contDiffAt_L contDiffAt_fst contDiffAt_snd (h.x_pos (near_x hz)))).jet.map
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap
  refine (JetAt.of_hasFDerivAt jD (h.lag_limited hm hz) ?_).of_le
    (.of_forall (Nat.le_succ _))
  filter_upwards [h.mass_pos, h.depth] with i hm hr
  filter_upwards [lt_mem_nhds hr.1] with y hr
  exact (c.hasDerivAt_lag hm hr).hasFDerivAt

lemma jet_time (hb : b ≲ 1) (k : ℕ) : J k 1 (c.time r⁻¹ b) z := by
  have jt := Visible.of_near (k := k) (f := fun y : V 4 => c.o * y 0)
    (contDiffAt_const.mul
      (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt) hz
  have js := (h.jet_lag hm hz k).pre (Visible.of_near (contDiffAt_x (h.limit_lt hz)) hz).center
  exact (jt.jet.add js).add (.const (Budget.bound_base.mpr hb.abs))

end Normal

public lemma chart_jet (h : Normal c r z) (ha : ‖a‖ ≲ 1) (hb : b ≲ 1) (k : ℕ) :
    JetAt .base k 1 (c.map r⁻¹ b a) z := by
  obtain ⟨z₀, hz, _⟩ := h.limit
  obtain ⟨m₀, hm⟩ := h.mass_limit
  obtain ⟨a₀, ha⟩ := extractNear ha
  obtain ⟨t₀, jt⟩ := (h.jet_time hm hz hb k).extract
  have hx := h.limit_lt hz
  have df : ContDiffAt ℝ ∞ c.output (t₀, (m₀, a₀), z₀) :=
    c.cd_output _ _ hx (h.future_limit hm (near_x hz))
  exact ((jt.prod (((Center.const _).visible (hm.prodMk ha)).prod (Center.id.visible hz))).map
    _ df).jet

public lemma model_jet [Conversion] (h : Base r z) (ha : ‖a‖ ≲ 1) (k : ℕ) :
    JetAt .base k 1 (AP.cg 1 (AP.KP.model r⁻¹ (Chart.B.param r⁻¹ a))) z := by
  obtain ⟨_, hm⟩ := h.mass_limit
  obtain ⟨_, hn⟩ := extractNear ha
  obtain ⟨_, hz, _⟩ := h.limit
  refine ((((Center.const _).visible (hm.prodMk hn)).prod (Center.id.visible hz)).map _
    (Chart.B.contDiffAt_extension contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd
      (h.limit_lt hz))).jet.congr ?_
  have e (m a) : Chart.B.map m 0 a = id := by
    funext y
    simp only [Chart.map, Chart.time, Chart.o, Chart.lag, Chart.phase, add_zero, one_mul,
      rot_zero, polar_repr, id]
  have hb : Normal .B r z := ⟨h, nofun, nofun⟩
  simpa only [e, Coord.pullback_id] using hb.germ 0 a

/-! ### Cylinder Kerr estimate -/

public lemma kerr_jet {α : Hy ℝ} (h : Base 1 z) (hc : c ≠ .B)
    (hqa : ‖a‖ ^ 2 ≲ α) (hu : ‖a‖ ≺ 1) (k : ℕ) :
    JetAt .base k α (c.extension 1 a - Model.g (tx 0 a)) z := by
  obtain ⟨z₀, hz, _⟩ := h.limit
  have hx := h.limit_lt hz
  let f (u : V 4 × V 3) := c.extension 1 u.2 u.1 - Model.g (tx 0 u.2) u.1
  have df {y : V 4} (hy : x y < 2) : ContDiffAt ℝ ∞ f (y, 0) := by
    refine (c.contDiffAt_extension contDiffAt_const contDiffAt_snd contDiffAt_fst hy).sub
      (Model.Family.cg ⟨contDiffAt_const.tx contDiffAt_snd, contDiffAt_fst, hy⟩ ?_)
    exact tx_zero_zero.symm ▸ Model.zero_small
  have hq : J k (‖a‖ ^ 2) (fun y => f (y, a)) z := by
    simp only [sq]
    refine (Center.id.visible hz).vanish_sq (r := fun _ => a) (.const .rfl) hu f (df hx) ?_
    filter_upwards [continuous_x.continuousAt (gt_mem_nhds hx)] with y hy
    refine ⟨sub_eq_zero.mpr (congrFun (c.extension_zero hc) y), fun b => ?_⟩
    refine HasDerivAt.unique ?_ (c.variation b hc hy)
    exact HasFDerivAt.comp_hasDerivAt 0 (by
      simpa only [zero_smul] using ((df hy).differentiableAt (by simp)).hasFDerivAt)
      ((hasDerivAt_const _ y).prodMk (Chart.dline b))
  exact hq.mono (Budget.bound_base.mpr hqa)

/-! ### Sky estimate -/

lemma sky_jet (c : Chart) (h : Base r z) (ha : ‖a‖ ≲ 1) (hm : Near (𝓝 0) (r⁻¹)) (k : ℕ) :
    J k ‖r⁻¹‖ (c.extension r⁻¹ a - sky c.side) z := by
  obtain ⟨_, hz, _⟩ := h.limit
  obtain ⟨_, hn⟩ := extractNear ha
  suffices J k ‖r⁻¹‖ (c.extension r⁻¹ a - c.extension 0 a) z by
    simpa only [c.extension_sky] using this
  have hj := ((Center.const _).visible (k := k) hn).prod (Center.id.visible hz)
  refine (((Center.const _).visible hm).prod hj).mapSub ((Visible.const _).prod hj) ?_
    (fun p => c.extension p.1 p.2.1 p.2.2)
    (c.contDiffAt_extension contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd (h.limit_lt hz))
  change J _ _ (fun y => (r⁻¹ - 0, (a, y) - (a, y))) z
  simp only [sub_zero, sub_self]
  exact (JetAt.const .rfl).prodMk JetAt.zero

@[expose] public def SkyTest (k : ℕ) (r : ℝ) : Prop :=
  ∀ (s : Chart) (a : V 3) (z : V 4), ‖a‖ ≤ 1 →
    ‖z‖ ≤ 10 → x z ∈ Ioo 0 1.3 →
      ContDiffAt ℝ ↑(k + 2) (s.extension r⁻¹ a - sky s.side) z ∧
      bnorm2 k 0.5 (s.extension r⁻¹ a - sky s.side) z ≤ r ^ (-0.125 : ℝ) / 2

lemma to_sky_rate {r u : Hy ℝ} (hr : Near atTop r) (h : u ≲ ‖r⁻¹‖) :
    Ev (u ≤ r ^ (-0.125 : ℝ) / 2) := by
  obtain ⟨C, _, hC⟩ := h
  have hpow : Near atTop (r ^ (-0.125 + 1 : ℝ)) := hr.map (tendsto_rpow_atTop (by norm_num))
  filter_upwards [hC, near_atTop.mp hpow (2 * C), hr.ev (eventually_gt_atTop 0)]
    with i hC hp hr
  refine (le_of_abs_le hC).trans ?_
  rw [abs_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    ← div_eq_mul_inv, div_le_div_iff₀ hr zero_lt_two, mul_comm C]
  rwa [Real.rpow_add hr, Real.rpow_one] at hp

public lemma sky_test (k : ℕ) : ∀ᶠ r in atTop, SkyTest k r := by
  let : Fintype Chart := ⟨{.P, .F, .B}, by intro c; cases c <;> simp⟩
  unfold SkyTest
  refine eventually_all.mpr fun c => eventually_iff_near.mpr fun r hr =>
    ev_forall.mpr fun a => ev_forall.mpr fun z =>
    ev_imp.mpr fun ha => ev_imp.mpr fun ht =>
    ev_imp.mpr fun hx => ?_
  have h := Base.of_bound (hr.ev (eventually_ge_atTop _)) ht hx
  have j := sky_jet c h (.of_le (.of_forall (norm_nonneg _)) ha)
    (hr.map tendsto_inv_atTop_zero) (k + 2)
  exact j.cd.and (to_sky_rate hr (bnorm2_of_jet h.depth j))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
