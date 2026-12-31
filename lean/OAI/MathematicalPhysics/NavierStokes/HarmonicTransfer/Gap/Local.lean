module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RestorationCriterion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbols
import Mathlib.Analysis.Calculus.Deriv.Inv

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap
open Analysis.AsymptoticField MovingLoop Room Meridian Set Filter Metric
open scoped FastCol Topology

variable [Scale]

section
variable [MovingLoop] [Wind] [Params] [Room]
-- Use uniform reference-geometry context in stretches of this file,
-- including on intermediate estimates that don't need all its hypotheses.

theorem width_pos (q) : 0 < width q :=
  div_pos (cpowN_pos _) (mul_pos (g_pos q) (Room.r_pos q))

theorem broad_pos (q) : 0 < broad q :=
  mul_pos (cpowN_pos _) (Room.r_pos q)

theorem norm_width (q) :
    ‖width q‖ = Real.exp (-0.1) * weight q * ‖r q‖ := by
  rw [width, norm_div, norm_mul, norm_cpowN, weight_eq]
  field_simp [(g_norm_pos q).ne', (r_norm_pos q).ne']

theorem width_bound (q) : ‖width q‖ ≤ Real.exp (-0.1) * ‖r q‖ := by
  rw [norm_width]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.exp_nonneg _) (weight_le q)) (norm_nonneg _)

omit [Wind] [Params] [Room] in
theorem norm_broad (q) : ‖broad q‖ = Real.exp (-0.05) * ‖r q‖ := by
  rw [broad, norm_mul, norm_cpowN]

theorem norm_width_lt (q) : ‖width q‖ < ‖broad q‖ := by
  rw [norm_broad]
  exact (width_bound q).trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by norm_num)) (r_norm_pos q))

theorem width_lt (q) : width q < broad q :=
  col_lt (broad_pos q).le (norm_width_lt q)

theorem broad_lt (q) : ‖broad q‖ < ‖r q‖ := by
  rw [norm_broad]
  exact mul_lt_of_lt_one_left (r_norm_pos q) (Real.exp_lt_one_iff.mpr (by norm_num))

theorem meridian_lt {q : 𝓡 × 𝓡} {h : 𝓡} (hh : ‖h‖ < ‖r q‖) :
    ‖h • nu q‖ < ‖r q‖ := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Room.jet_nu q).norm).trans_lt hh

theorem meridian_radial {q : 𝓡 × 𝓡} {h : 𝓡} (hh : ‖h‖ < ‖r q‖) :
    0 < (MovingLoop.chart (q, h)).1 ∧ ‖(MovingLoop.chart (q, h)).1‖ = ‖r q‖ := by
  refine radius_of_near (x := MovingLoop.Y q) (Room.r_pos _) ?_
  rw [MovingLoop.chart, add_sub_cancel_left]
  exact meridian_lt hh

theorem range {s : Spot} (hh : ‖s.2 2‖ < ‖r (s.1.1, s.2 0)‖) :
    ‖chart s‖ ≤ 1 ∧ max ‖chart s 0‖ ‖chart s 1‖ = ‖r (s.1.1, s.2 0)‖ := by
  rw [chart, rev_norm, radial_rev]
  exact ⟨um_add (Room.jet_Y _).norm ((meridian_lt hh).le.trans (Room.r_upper _)),
    (meridian_radial hh).2⟩

variable {B : Set Panel} {p : Panel}

theorem wide_lt {s} (hs : s ∈ wide B) : ‖s.2 2‖ < ‖r (s.1.1, s.2 0)‖ :=
  (norm_le_of_abs_le hs.2.le).trans_lt (broad_lt _)

omit [Params] [Room] in
theorem tube_iff {s} : s ∈ (reference B).tube ↔
    s.1 ∈ B ∧ |s.2 2| < width (s.1.1, s.2 0) := by
  change _ ∧ |_ - (0 : 𝓡)| < _ ↔ _
  rw [sub_zero]
  rfl

theorem tube_sub : (reference B).tube ⊆ wide B :=
  fun _ hs => ⟨hs.1, (tube_iff.mp hs).2.trans (width_lt _)⟩

theorem center_tube (hp : p ∈ B) (z) : (p, coord z 0) ∈ (reference B).tube := by
  rw [tube_iff]
  exact ⟨hp, (abs_zero (α := 𝓡)).trans_lt (width_pos _)⟩

omit [Params] [Room] in
theorem center_chart (p : Panel) (z) :
    chart (p, coord z 0) = rev z.2 (MovingLoop.Y (p.1, z.1)) := by
  change rev _ (_ + (0 : 𝓡) • _) = _
  rw [zero_smul, add_zero]
  rfl

variable {V : Vacuum} {H : Offset}

omit [MovingLoop] [Wind] [Params] [Room] in
theorem tie_disk (hd : p.1 ≤ ChargingGeometry.join) (z : Label) :
    tie H (p, z) = H (p, z.1) := by
  simp only [tie, min_eq_left hd]

omit [Params] [Room] in
theorem tie_neck (W : Window B) (D : Drift B V H)
    (hp : p ∈ B) (hn : ChargingGeometry.join ≤ p.1) (z) :
    tie H (p, z) = 0 := by
  simp only [tie, min_eq_right hn]
  exact D.initial (W.adjust hp _ right_mem_uIcc) rfl _

omit [Params] [Room] in
theorem tie_small (W : Window B) (D : Drift B V H) (hp : p ∈ B) (z) :
    ‖tie H (p, z)‖ ≤ scalePowerNorm (-0.8) := by
  rcases le_total p.1 ChargingGeometry.join with h | h
  · rw [tie_disk h]
    exact D.small hp h _
  · rw [tie_neck W D hp h, norm_zero]
    exact Real.exp_nonneg _

theorem tie_lt (W : Window B) (D : Drift B V H) (hp : p ∈ B) (z) :
    ‖tie H (p, z)‖ < ‖broad (p.1, z.1)‖ := by
  rcases le_total p.1 ChargingGeometry.join with h | h
  · rw [norm_broad, Room.r_disk (p := (p.1, z.1)) h, mul_one]
    exact (tie_small W D hp _).trans_lt
      (Real.exp_lt_exp.mpr (by norm_num [Ex.N]))
  · rw [tie_neck W D hp h, norm_zero]
    exact norm_pos_iff.mpr (broad_pos _).ne'

theorem moved_sub (W : Window B) (D : Drift B V H) :
    (moved B H).tube ⊆ wide B := by
  intro s hs
  refine ⟨hs.1, col_abs_lt (broad_pos _).le ?_⟩
  exact um_pass_lt ((norm_le_of_abs_le hs.2.le).trans_lt (norm_width_lt _))
    (tie_lt W D hs.1 (label s.2))

end

/-!
## Local reference geometry

Here "local" is in slot units, i.e. neighbors with
`‖g · Δlabel‖ < 1`.
-/

section

variable [Params] [MovingLoop] [Wind] [Room]


abbrev cost (q : 𝓡 × 𝓡) := ‖g q‖⁻¹

section

omit [Params] [Wind] [Room]

theorem cost_pos (q) : 0 < cost q := inv_pos.mpr (g_norm_pos q)

theorem cost_le (q) : cost q ≤ 1 := inv_le_one_of_one_le₀ (one_le_g q)

theorem bill {p q} (h : ‖q - p‖ < cost p) : closedBall 0 (cost p) ⊆ cap q := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff] at h
  rw [cap, norm_g_eq (h.1.trans_le (cost_le _)) h.2]
  intro d hd
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hd
  exact ⟨hd.1.trans (cost_le _), hd.2⟩

end

theorem tight (q) : Tight (nu q) (tangent q) :=
  ⟨(jet_nu q).norm, (jet_tangent q).norm, norm_wedge_nu_tangent q⟩

variable {t x x' : 𝓡}

omit [Params] [MovingLoop] [Wind] [Room] in
theorem norm_sep (t x x' : 𝓡) : ‖(t, x') - (t, x)‖ = ‖x' - x‖ := by simp [Prod.norm_def]

theorem local_chord (h : ‖x' - x‖ < cost (t, x))
    (z : 𝓡) {z' : 𝓡} (hz' : ‖z'‖ < 1) :
    ‖MovingLoop.chart ((t, x'), z') - MovingLoop.chart ((t, x), z)‖ =
      max (‖g (t, x)‖ * ‖x' - x‖) ‖z' - z‖ := by
  rw [← norm_sep t] at h
  have rate : ‖(t, x') - (t, x)‖ * (1 / cost (t, x)) = ‖(x' - x) * g (t, x)‖ := by
    rw [norm_sep, cost, one_div, inv_inv, norm_mul]
  have lin := short_linear regular_Y h (fun _ hz => (jet_Y _).mono_set (bill hz))
  have lip := short_secant regular_nu h (fun _ hz => (jet_nu _).mono_set (bill hz))
  have deriv : dirDerivWithin univ ((t, x') - (t, x)) MovingLoop.Y
    (t, x) = ((x' - x) * g (t, x)) • tangent (t, x) := by
    rw [mul_smul, ← deriv_Y, ← dirDerivWithin_smul_dir]
    congr 2
    ext <;> simp
  rw [rate] at lin lip
  rw [deriv] at lin
  rw [mul_comm, ← norm_mul]
  exact (tight _).chord ((div_lt_one (cost_pos _)).mpr h) lin lip z hz'

theorem chord_rev (h : ‖x' - x‖ < cost (t, x)) :
    ‖MovingLoop.Y (t, x') - MovingLoop.Y (t, x)‖ = ‖g (t, x)‖ * ‖x' - x‖ := by
  simpa [MovingLoop.chart, mul_nonneg] using local_chord h 0 (z' := 0) (by simp)

theorem chord (h : ‖x - x'‖ < ‖g (t, x)‖⁻¹) :
    ‖MovingLoop.Y (t, x) - MovingLoop.Y (t, x')‖ = ‖g (t, x)‖ * ‖x - x'‖ := by
  rw [norm_sub_rev] at h
  rw [norm_sub_rev, chord_rev h, norm_sub_rev]

theorem world_chord {p : Panel} {x y : AsymptoticVector3}
    (h : ‖y 0 - x 0‖ < cost (p.1, x 0)) (ha : ‖y 1 - x 1‖ < 1)
    (hx : ‖x 2‖ < ‖r (p.1, x 0)‖) (hy : ‖y 2‖ < ‖r (p.1, y 0)‖) :
    ‖chart (p, y) - chart (p, x)‖ = tariff ‖g (p.1, x 0)‖ ‖r (p.1, x 0)‖ (y - x) := by
  have my := meridian_radial hy
  have mx := meridian_radial hx
  rw [chart, chart, rev_chord mx.1.le my.1.le ha, local_chord h _ (hy.trans_le (r_upper _)), mx.2]
  rfl

theorem regular_chart : Regular chart := by
  have hs : Regular (fun s : Spot => s) := .id
  have hy : Regular (fun s : Spot => MovingLoop.chart ((s.1.1, s.2 0), s.2 2)) :=
    MovingLoop.regular_chart.comp
      ((hs.fst.fst.prod (hs.snd.apply 0)).prod (hs.snd.apply 2)) (mapsTo_univ _ _)
  have ha := (hs.snd.apply 1).wave
  refine RegularOn.pi ?_
  intro i
  fin_cases i
  · exact hy.fst.mul ha.cre
  · exact hy.fst.mul ha.cim
  · exact hy.snd

omit [Params] [Wind] [Room] in
theorem isOpen_wide {B} (h : IsOpen B) : IsOpen (wide B) := by
  have hr : Continuous r := continuousOn_univ.mp regular_r.diff.continuousOn
  refine (h.preimage continuous_fst).inter
    (isOpen_lt ?_ (show Continuous (fun s : Spot => broad (s.1.1, s.2 0)) from ?_))
  · fun_prop
  exact continuous_const.mul (hr.comp (by fun_prop))

variable {B : Set Panel} {p : Panel} {y : AsymptoticVector3}

theorem rate (hy : (p, y) ∈ wide B) (v : AsymptoticVector3) :
    ‖fderiv 𝓡 (slice chart p) y v‖ = tariff ‖g (p.1, y 0)‖ ‖r (p.1, y 0)‖ v := by
  have hd : DifferentiableAt 𝓡 (slice chart p) y :=
    (differentiableOn_univ.mp regular_chart.diff _).comp _
      ((differentiableAt_const p).prodMk differentiableAt_id)
  refine rate_of_chord hd ?_ v
  have hu : (p, y) ∈ wide univ := ⟨trivial, hy.2⟩
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    ((isOpen_wide isOpen_univ).mem_nhds hu), ball_mem_nhds y (cost_pos (p.1, y 0))] with z hz hd
  change (p, z) ∈ wide univ at hz
  rw [mem_ball, dist_eq_norm] at hd
  exact world_chord ((norm_le_pi_norm (z - y) 0).trans_lt hd)
    ((norm_le_pi_norm (z - y) 1).trans_lt (hd.trans_le (cost_le _)))
    (wide_lt hy) (wide_lt hz)

theorem nonsing (hy : (p, y) ∈ wide B) : Function.Bijective (fderiv 𝓡 (slice chart p) y) :=
  bijective_of_rate (g_norm_pos _) (r_norm_pos _) (rate hy)

end

/-!
## Ribbon dynamics

Paper II A4.9. To monitor a variation `d` of a meridian particle, use
its "ribbon area" (the weighted determinant against the material
tangent). The ribbon would be constant for homogeneous linearized
evolution. We also use the tangential coefficient relative to the
material tangent.
-/

theorem Tight.norm {ν τ : 𝓡 × 𝓡} (h : Tight ν τ) (x : 𝓡 × 𝓡) :
    ‖x‖ = max ‖wedge ν x‖ ‖wedge x τ‖ := by
  have e : wedge ν τ • x = wedge ν x • τ + wedge x τ • ν := by
    ext <;> simp [wedge] <;> ring
  simpa only [norm_smul, h.det, one_mul, h.iso] using congrArg Norm.norm e

namespace Ribbon

variable [Params] [MovingLoop] [Wind] [Room]

abbrev Vec := 𝓡 × 𝓡
abbrev Y (x t : 𝓡) : Vec := MovingLoop.Y (t, x)
abbrev N (x t : 𝓡) : Vec := nu (t, x)
abbrev T (x t : 𝓡) : Vec := dirDerivWithin univ (0, 1) MovingLoop.Y (t, x)
abbrev G (x t : 𝓡) := ‖g (t, x)‖
abbrev U (t : 𝓡) (v : Vec) : Vec := MovingLoop.u (t, v)
abbrev A (x t : 𝓡) := fderiv 𝓡 (U t) (Y x t)

/-- Error in the linearized equation along particle `x`. -/
def forcing (x : 𝓡) (d : 𝓡 → Vec) (t : 𝓡) : Vec := deriv d t - A x t (d t)

def area (x : 𝓡) (d e : 𝓡 → Vec) (t : 𝓡) :=
  r (t, x) * wedge (d t) (e t)

/-- Ribbon area in the linearized problem (signed; with cylindrical
volume factor, omitting the angular integration). Uses the actual
transported tangent rather than a unit vector. -/
def ribbon (x : 𝓡) (d : 𝓡 → Vec) := area x d (T x)

/-- Coefficient in the material tangential direction (other direction: `N`). -/
def slide (x : 𝓡) (d : 𝓡 → Vec) (t : 𝓡) :=
  area x (N x) d t / area x (N x) (T x) t

omit [Params] [Wind] [Room] in
theorem Y_regular (x) : Regular (Y x) :=
  regular_Y.comp (.prod .id (.const x)) (mapsTo_univ ..)

theorem N_regular (x) : Regular (N x) :=
  regular_nu.comp (.prod .id (.const x)) (mapsTo_univ ..)

omit [Params] [Wind] [Room] in
theorem T_regular (x) : Regular (T x) :=
  (regular_Y.cd uniqueDiffOn_univ _).comp (.prod .id (.const x)) (mapsTo_univ ..)

theorem U_regular (t) : Regular (U t) :=
  regular_u.comp (.prod (.const t) .id) (mapsTo_univ ..)

theorem Y_deriv (x t) : deriv (Y x) t = U t (Y x t) := by
  rw [deriv, ← dirDerivWithin_univ, (regular_Y.regAt Filter.univ_mem).dirDerivWithin_left, move_Y]

theorem Y_dot (x t) : HasDerivAt (Y x) (U t (Y x t)) t := by
  rw [← Y_deriv]
  exact ((Y_regular x).regAt Filter.univ_mem).diff.hasDerivAt

theorem r_dot (x t) : HasDerivAt (fun s => r (s, x)) (U t (Y x t)).1 t :=
  (ContinuousLinearMap.fst 𝓡 𝓡 𝓡).hasFDerivAt.comp_hasDerivAt t (Y_dot x t)

theorem A_eq (x t v) :
    A x t v = dirDerivWithin univ (0, v) u (t, Y x t) :=
  (dirDerivWithin_univ ..).symm.trans ((regular_u.regAt Filter.univ_mem).dirDerivWithin_right v)

theorem T_hom (x t) : forcing x (T x) t = 0 := by
  have h : RegularAt MovingLoop.Y (t, x) := regular_Y.regAt Filter.univ_mem
  rw [forcing, sub_eq_zero, deriv, ← dirDerivWithin_univ,
    (h.cd _).dirDerivWithin_left, h.dirDerivWithin_comm,
    funext move_Y, A_eq]
  rw [(regular_u.regAt Filter.univ_mem).cdr.dirDerivWithin_after (RegularAt.id.fst.prod h).cdr,
    RegularAt.id.fst.cdr.dirDerivWithin_prod h.cdr,
      RegularAt.id.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ]

theorem det_norm (x t) :
    ‖wedge (N x t) (T x t)‖ = G x t := by
  rw [T, N, deriv_Y, wedge_smul_right, norm_mul, (tight _).det, mul_one]

theorem divisor (x t) :
    area x (N x) (T x) t ≠ 0 :=
  mul_ne_zero (r_pos _).ne' (norm_pos_iff.mp (by rw [det_norm]; exact g_norm_pos _))

variable {S : Set 𝓡} {d e : 𝓡 → Vec} {t : 𝓡}

omit [Params] [Wind] [Room] in
theorem area_reg (hd : RegularOn d S) (he : RegularOn e S) (x) : RegularOn (area x d e) S :=
  ((Y_regular x).fst.mono (subset_univ _)).mul
    ((hd.fst.mul he.snd).sub (hd.snd.mul he.fst))

omit [Params] [Wind] [Room] in
theorem ribbon_reg (hd : RegularOn d S) (x) : RegularOn (ribbon x d) S :=
  area_reg hd ((T_regular x).mono (subset_univ _)) x

theorem slide_reg (hd : RegularOn d S) (x) : RegularOn (slide x d) S :=
  (area_reg ((N_regular x).mono (subset_univ _)) hd x).div
    ((area_reg (N_regular x) (T_regular x) x).mono (subset_univ _)) (fun _ _ => divisor _ _)

theorem trace_zero (x t) :
    (U t (Y x t)).1 + r (t, x) * div2 (U t) (Y x t) = 0 := by
  unfold div2
  change _ + _ * ((A x t _).1 + (A x t _).2) = 0
  rw [A_eq, A_eq]
  exact div_u ..

theorem area_dot (hd : RegularAt d t) (he : RegularAt e t) (x) :
    HasDerivAt (area x d e)
      (r (t, x) * (wedge (forcing x d t) (e t) + wedge (d t) (forcing x e t))) t := by
  have h := (r_dot x t).mul (hasDerivAt_wedge hd.diff.hasDerivAt he.diff.hasDerivAt)
  have f (p : 𝓡 → Vec) : deriv p t = fderiv 𝓡 (U t) (Y x t) (p t) + forcing x p t :=
    (add_sub_cancel ..).symm
  rw [f d, f e, wedge_add_left, wedge_add_right, add_add_add_comm, ← div2_wedge] at h
  have f₀ (a b : 𝓡) : (U t (Y x t)).1 * a +
      r (t, x) * (div2 (U t) (Y x t) * a + b) = r (t, x) * b := by
    linear_combination a * trace_zero x t
  rw [f₀] at h
  exact h

theorem ribbon_dot (hd : RegularAt d t) (x) :
    deriv (ribbon x d) t = r (t, x) * wedge (forcing x d t) (T x t) := by
  have he := (area_dot hd ((T_regular x).regAt Filter.univ_mem) x).deriv
  rw [T_hom, show wedge (d t) 0 = 0 by simp [wedge], add_zero] at he
  exact he

omit [Params] [MovingLoop] [Wind] [Room] in
private theorem plucker (a b c d : Vec) :
    wedge a c * wedge b d - wedge b c * wedge a d =
      wedge a b * wedge c d := by unfold wedge; ring

theorem slide_dot (hd : RegularAt d t) (x) :
    (area x (N x) (T x) t) ^ 2 * deriv (slide x d) t =
      area x (N x) (T x) t * (r (t, x) * wedge (N x t) (forcing x d t)) +
      r (t, x) * wedge (forcing x (N x) t) (N x t) * ribbon x d t := by
  have hn := (N_regular x).regAt (x := t) Filter.univ_mem
  have hs := ((area_dot hn hd x).div
    (area_dot hn ((T_regular x).regAt Filter.univ_mem) x) (divisor x t)).deriv
  rw [T_hom, show wedge (N x t) 0 = 0 by simp [wedge], add_zero] at hs
  rw [show slide x d = area x (N x) d / area x (N x) (T x) from rfl,
    hs, mul_div_cancel₀ _ (pow_ne_zero _ (divisor _ _))]
  unfold ribbon area
  linear_combination (r (t, x)) ^ 2 * plucker (forcing x (N x) t) (N x t) (d t) (T x t)

theorem U_jet (t : 𝓡) {v : Vec} (hv : ‖v‖ ≤ 1) :
    JetBound (Metric.closedBall 0 1) (U t) v 1 := by
  refine (jet_u t hv).comp ?_
  have h : PositiveOrderJetBound (Metric.closedBall 0 1) (fun x => (t, x)) v
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) :=
    (.prod (.const _ (Metric.mem_closedBall_self zero_le_one))
      (.id (Metric.mem_closedBall_self zero_le_one) subset_rfl))
  convert h using 1
  ext
  simp [Prod.norm_def]

theorem near_jet {x t : 𝓡} {z : Vec} (hz : ‖z - Y x t‖ < 1) :
    JetBound (Metric.closedBall 0 1) (U t) z 1 :=
  U_jet _ (um_pass hz.le (jet_Y _).norm)

theorem A_norm (x t v) : ‖A x t v‖ ≤ ‖v‖ := by
  simpa only [div_one, mul_one, dirDerivWithin_univ] using
    ((U_jet t (jet_Y (t, x)).norm).dirDerivWithin_ball zero_lt_one v).norm

theorem N_forcing (x t) : ‖forcing x (N x) t‖ ≤ 1 := by
  refine um_sub ?_ ((A_norm ..).trans (tight _).normal)
  rw [deriv, ← dirDerivWithin_univ, (regular_nu.regAt Filter.univ_mem).dirDerivWithin_left]
  exact ((jet_nu _).cd ⟨norm_one.le, by simp⟩).norm

theorem area_norm (x) (h : t ≤ ChargingGeometry.join) :
    ‖area x d e t‖ = ‖wedge (d t) (e t)‖ := by
  rw [area, norm_mul, r_disk h, one_mul]

theorem ribbon_norm (x) (h : t ≤ ChargingGeometry.join) :
    ‖ribbon x d t‖ = G x t * ‖wedge (d t) (tangent (t, x))‖ := by
  rw [ribbon, area_norm x h, T, deriv_Y, wedge_smul_right, norm_mul]

theorem split (x) (h : t ≤ ChargingGeometry.join) :
    G x t * ‖d t‖ = max (G x t ^ 2 * ‖slide x d t‖) ‖ribbon x d t‖ := by
  rw [ribbon_norm x h, slide, norm_div, area_norm x h, area_norm x h, det_norm]
  rw [sq, mul_assoc, mul_div_cancel₀ _ (g_norm_pos _).ne',
    (tight (t, x)).norm (d t), mul_max_of_nonneg _ _ (norm_nonneg _)]

theorem ribbon_rate_exact (x) (h : t ≤ ChargingGeometry.join) (hd : RegularAt d t) :
    ‖deriv (ribbon x d) t‖ = G x t * ‖wedge (forcing x d t) (tangent (t, x))‖ := by
  rw [ribbon_dot hd, norm_mul, r_disk h, one_mul, T, deriv_Y, wedge_smul_right, norm_mul]

theorem ribbon_rate (x) (h : t ≤ ChargingGeometry.join) (hd : RegularAt d t) :
    ‖deriv (ribbon x d) t‖ ≤ G x t * ‖forcing x d t‖ := by
  rw [ribbon_rate_exact x h hd]
  exact mul_le_mul_of_nonneg_left
    ((norm_wedge_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (tight _).tangent))
    (norm_nonneg _)

/-- Triangular control: for small external forcing, ribbon has small
derivative; smallness of ribbon then pays for the coupling into slide. Here and
in `split`, the squared density is essential as slide is relative to
the **material** tangent. -/
theorem slide_rate (x) (h : t ≤ ChargingGeometry.join) (hd : RegularAt d t) :
    G x t ^ 2 * ‖deriv (slide x d) t‖ ≤ max (G x t * ‖forcing x d t‖) ‖ribbon x d t‖ := by
  have he : ‖area x (N x) (T x) t‖ = G x t := by rw [area_norm x h, det_norm]
  rw [← he, ← norm_pow, ← norm_mul, slide_dot hd, he]
  refine um_add' ?_ ?_
  · rw [norm_mul, he, norm_mul, r_disk h, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_wedge_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (tight _).normal))
      (norm_nonneg _)
  · rw [norm_mul, norm_mul, r_disk h, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_wedge_le ..).trans
      (ProductBound.le_one (N_forcing ..) (norm_nonneg _) (tight _).normal))

end Ribbon
end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
