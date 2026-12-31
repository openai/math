module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Offset rays

We will need the retarded-coordinate cost of the change of gauge
between the yard and the launch arena. This is an accuracy issue:
the change of gauge itself needn't be small to the needed order,
and the vertex offset is also larger than the acceptable error.

Here we prove an estimate using normal coordinates
and a first variation trick on straight rays. It's local and doesn't
use the field equations; `Display` sets up the comparison and
`Display.Good.estimate` is the conclusion.

* On an offset ray in source coordinates write `γ` for the target
  metric, `V` for the velocity vector in target coordinates.
  By first variation the velocity is null to high accuracy.
* Also write `C` for the average velocity out from the vertex.
  To control `Q = η(C,C)`, integrate an energy identity using
  the Gauss relation `γ(C,·)=η(C,·)`. Besides `γ(V,V)`, it has
  a term quadratic in a spatial mismatch
  `D = C - (C₀/V₀)V`.
* Conversely `D` can be controlled by derivatives across rays of
  `Q` together with errors linear in the offset.
* By interpolation on a fixed box and bootstrap the mismatch is
  small enough to give the full accuracy for Q in jets.
  Then rescale. (Throughout, component subscripts are coordinate
  components, including on vectors.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith Ultra.Auction Ultra.JPrice

open Ultra _root_.Filter _root_.Set Metric Launch
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Launch.Price

@[expose] public section

/-! ## Local comparison of metrics -/

/-- A chart map H. Target metric `g` (values evaluated at corresponding
points); source metric `s`. A point `endpoint` in space indexing
the desired outgoing ray. -/
structure Display where
  H : V 4 → V 4
  g : V 4 → Mat 4 4
  s : V 4 → Mat 4 4
  endpoint : V 3

namespace Display

def beta (f : Display) (p : V 4) : Mat 4 4 := pull (f.g p) (jacmat f.H p)

def err (f : Display) := f.beta - f.s

def region [Request] [Design] [Moment] : Set (V 4) := ball 0 (1000 * r0)

structure Exact [Request] [Design] [Moment] (f : Display) : Prop where
  length : r0 / 100 ≤ rad f.endpoint ∧ rad f.endpoint ≤ 100 * r0
  center : f.H offset = 0
  base : f.g offset = eta 4
  normal : ∀ p ∈ region, (f.g p).IsSymm ∧ f.g p *ᵥ f.H p = eta 4 *ᵥ f.H p
  source : ∃ b : V 4 → ℝ, ∀ p ∈ region,
    (f.s p).IsSymm ∧ ContinuousAt b p ∧ f.s p *ᵥ p = b p • (eta 4 *ᵥ p)

/-- Target in exact Gauss gauge, source in conformal Gauss gauge;
pullback agrees up to a high-accuracy error. -/
structure Good [Request] [Design] [Scene] (f : Hy Display) : Prop where
  data : Ev f.Exact
  small {p : Hy (V 4)} : Ev (p ∈ region) →
    AllJetAt .base (M ^ (0.4 : ℝ)) (f.H - id) p
  metric {p : Hy (V 4)} : Ev (p ∈ region) →
    AllJetAt .base 1 f.g p
  error {p : Hy (V 4)} : Ev (p ∈ region) → AllJetAt bM m f.err p

/-! ## Box of rays -/

abbrev Z := V 3 × ℝ

def k (x : V 3) : V 4 := tx (rad x) x

def R (f : Display) := rad f.endpoint / 10
def star (f : Display) := f.R⁻¹ • f.endpoint
def box (f : Display) : Set Z := closedBall (f.star, 1/2) (1/2)
def wide (f : Display) : Set Z := ball (f.star, 1/2) 1

def r (f : Display) (z : Z) := f.R * z.2
def basePoint (f : Display) (z : Z) := f.r z • k z.1

variable [Request] [Design]

section
variable [Moment] (f : Display)

def y (z : Z) := offset + f.basePoint z

/-- Velocity. -/
def vel (z : Z) := fderiv ℝ f.H (f.y z) (k z.1)

/-- Secant velocity. -/
def C (z : Z) := k z.1 + chord (f.H - id) (f.y z, offset) (k z.1)

def G (z : Z) := f.g (f.y z)

/-- Spatial mismatch. -/
def D (z : Z) := f.C z - (f.C z 0 / f.vel z 0) • f.vel z

def Q (z : Z) := bil (eta 4) (f.C z) (f.C z)

def E (z : Z) := bil (f.G z) (f.vel z) (f.vel z)

end
end Display
end

namespace Display

/-! ## Box geometry -/

lemma k_time (x : V 3) : k x 0 = rad x := rfl
lemma k_sp (x : V 3) : sp (k x) = x := sp_tx ..

lemma k_norm (x : V 3) : ‖k x‖ = rad x := by
  rw [k, norm_tx, Real.norm_eq_abs, abs_of_nonneg (rad_nonneg _), max_eq_left (norm_le_rad _)]

lemma k_null (x : V 3) : bil (eta 4) (k x) (k x) = 0 := by
  rw [bil_eta, k_time, k_sp, ← rad_sq, sq, neg_add_cancel]

lemma box_iff {f : Display} {z : Z} :
    z ∈ f.box ↔ dist z.1 f.star ≤ 1/2 ∧ z.2 ∈ Icc 0 1 := by
  rw [box, mem_closedBall, Prod.dist_eq, max_le_iff]
  refine and_congr_right fun _ => ?_
  change dist z.2 (1/2) ≤ _ ↔ _
  rw [Real.dist_eq, abs_sub_le_iff, mem_Icc]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by rarith [b], by rarith [a]⟩
  · rintro ⟨a, b⟩; exact ⟨by rarith [b], by rarith [a]⟩

lemma wide_of_space {f : Display} {x : V 3} {t : ℝ}
    (hx : dist x f.star < 1) (ht : t ∈ Icc 0 1) : (x, t) ∈ f.wide := by
  rw [wide, mem_ball, Prod.dist_eq]
  refine max_lt hx ?_
  change dist t (1/2) < 1
  exact Real.dist_eq .. ▸ abs_lt.mpr ⟨by rarith [ht.1], by rarith [ht.2]⟩

lemma narrow {f : Display} : f.box ⊆ f.wide :=
  closedBall_subset_ball (by norm_num)

variable [Request] [Design]

namespace Exact
variable [Moment] {f : Display} (hf : f.Exact) {z : Z}
include hf

lemma R_bounds : r0 / 1000 ≤ f.R ∧ f.R ≤ 10 * r0 :=
  ⟨by unfold R; rarith [hf.length.1], by unfold R; rarith [hf.length.2]⟩
lemma R_pos : 0 < f.R := by rarith [hf.R_bounds.1, r0_pos]

lemma star_rad : rad f.star = 10 := by
  rw [star, rad_smul, abs_of_pos (inv_pos.mpr hf.R_pos), ← div_eq_inv_mul,
    div_eq_iff hf.R_pos.ne', R]
  rarith []

lemma bounds (hz : z ∈ f.wide) :
    8 ≤ rad z.1 ∧ rad z.1 ≤ 12 ∧ |z.2| ≤ 2 ∧ ‖z‖ ≤ 12 := by
  rw [wide, mem_ball, Prod.dist_eq, max_lt_iff] at hz
  have ht : |z.2| ≤ 2 := by
    obtain ⟨a, b⟩ := abs_lt.mp (show |z.2 - 1 / 2| < 1 from hz.2)
    exact abs_le.mpr ⟨by rarith [a], by rarith [b]⟩
  have hx : |rad z.1 - 10| ≤ 2 := calc
    _ ≤ rad (z.1 - f.star) := hf.star_rad ▸ abs_rad_sub_rad_le ..
    _ ≤ _ := (rad_le _).trans ((mul_le_mul
      (show √(↑(3:ℕ) : ℝ) ≤ 2 from Real.sqrt_le_iff.mpr (by norm_num))
      (show ‖z.1 - f.star‖ ≤ 1 by rw [← dist_eq_norm]; exact hz.1.le)
      (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hu : rad z.1 ≤ 12 := by rarith [(abs_le.mp hx).2]
  exact ⟨by rarith [(abs_le.mp hx).1], hu, ht, max_le ((norm_le_rad _).trans hu)
    (ht.trans (by norm_num))⟩

lemma base_norm (hz : z ∈ f.wide) : ‖f.basePoint z‖ < 300 * r0 := by
  rw [basePoint, norm_smul, k_norm, Real.norm_eq_abs,
    r, abs_mul, abs_of_pos hf.R_pos]
  obtain ⟨_, hx, ht, _⟩ := hf.bounds hz
  apply lt_of_le_of_lt (mul_le_mul
    (mul_le_mul hf.R_bounds.2 ht (abs_nonneg _) (by rarith [r0_pos])) hx
    (rad_nonneg _) (by rarith [r0_pos]))
  rarith [r0_pos]

lemma base_mem (hz : z ∈ f.wide) : f.basePoint z ∈ region := by
  rw [region, mem_ball, dist_zero_right]; rarith [hf.base_norm hz, r0_pos]

lemma y_mem (hz : z ∈ f.wide) (ha : ‖offset‖ ≤ r0) : f.y z ∈ region := by
  rw [region, mem_ball, dist_zero_right]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rarith [ha, hf.base_norm hz, r0_pos]

end Exact

variable [Scene] {f : Hy Display} {z : Hy Z}

omit [Request] [Design] [Scene] in
lemma widen (hz : Ev (z ∈ f.box)) : Ev (z ∈ f.wide) := hz.mono fun h => narrow h

variable [Sparse]

lemma offset_tiny : ‖offset‖ ≺ m ^ (0.95 : ℝ) := by
  simp only [offset, norm_tx, norm_zero, max_eq_left (norm_nonneg _)]
  unfold Years.N Years.alpha
  price []

lemma early : Ev (‖offset‖ ≤ r0) := by price [offset_tiny]

public lemma origin : Ev (offset ∈ region) := by
  simp only [region, mem_ball, dist_zero_right]
  price [offset_tiny]

public lemma limited {p : Hy (V 4)} (hp : Ev (p ∈ region)) : ‖p‖ ≺ 1 := by
  simp only [region, mem_ball, dist_zero_right] at hp
  price [hp]

namespace Good

variable (hf : Good f)
include hf

lemma y_mem (hz : Ev (z ∈ f.wide)) : Ev (f.y z ∈ region) := by
  filter_upwards [hf.data, hz, early] with _ h hz ha using h.y_mem hz ha

lemma scales : f.R ≐ r0 ∧ Ev (0 < f.R) ∧ f.R ≺ 1 ∧ f.R ≐[bM] 1 := by
  have hb := hf.data.mono fun h => h.R_bounds
  price [hb]

omit [Sparse] in
lemma space (hz : Ev (z ∈ f.wide)) :
    ‖z‖ ≲ 1 ∧ ‖z.1‖ ≲ 1 ∧ z.2 ≲ 1 ∧ rad z.1 ≐ 1 ∧ Ev (0 < rad z.1) := by
  have h : Ev (8 ≤ rad z.1 ∧ rad z.1 ≤ 12 ∧ |z.2| ≤ 2 ∧ ‖z‖ ≤ 12 ∧ ‖z.1‖ ≤ rad z.1) := by
    filter_upwards [hf.data, hz] with _ h hz
    obtain ⟨a, b, c, d⟩ := h.bounds hz
    exact ⟨a, b, c, d, norm_le_rad _⟩
  aprice [h]

omit [Sparse] in
lemma jet_k (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 (fun z : Z => k z.1) z := by
  unfold k; ajprice [hf.space hz]

lemma jet_y (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 f.y z := by
  unfold y basePoint r
  jprice [hf.space hz, hf.jet_k hz, hf.scales, offset_tiny]

variable {p : Hy (V 4)}

lemma map (hp : Ev (p ∈ region)) : AllJetAt .base 1 f.H p :=
  (((hf.small hp).mono (by price [])).add (.id (by price [limited hp]))).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma jet_beta (hp : Ev (p ∈ region)) : AllJetAt .base 1 f.beta p := by
  have hd : AllJetAt .base 1 (jacmat f.H) p := by
    apply ((hf.map hp).fderiv.map (matCL 4 4).symm.toContinuousLinearMap).congr
    exact .of_forall (.of_forall fun q => Matrix.ext_of_mulVec_single fun _ => by
      change jacmat f.H q *ᵥ _ = (matCL 4 4).symm _ *ᵥ _
      rw [jacmat_mulVec, matCL_symm_mulVec])
  unfold beta; ajprice [hf.metric hp, hd]

lemma jet_s (hp : Ev (p ∈ region)) : AllJetAt .base 1 f.s p := by
  have he : AllJetAt .base 1 f.err p :=
    fun k => ⟨(hf.error hp k).cd, by price [(hf.error hp k).bound]⟩
  exact ((hf.jet_beta hp).sub he).congr
    (.of_forall (.of_forall fun _ => (sub_sub_cancel ..).symm))

lemma jet_G (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 f.G z :=
  (hf.jet_y hz).comp_left (hf.metric (hf.y_mem hz))

lemma jet_vel (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 f.vel z := by
  unfold vel; ajprice [hf.jet_y hz, (hf.map (hf.y_mem hz)).fderiv, hf.jet_k hz]

end Good

omit [Sparse] in
lemma between {p q u : Hy (V 4)} (hp : Ev (p ∈ region)) (hq : Ev (q ∈ region))
    (hu : Ev (u ∈ segment ℝ p q)) : Ev (u ∈ region) := by
  filter_upwards [hp, hq, hu] with _ hp hq hu
    using (convex_ball _ _).segment_subset hp hq hu

lemma lipschitz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Hy (V 4 → F)}
    (hg : ∀ p : Hy (V 4), Ev (p ∈ region) → AllJetAt .base 1 g p)
    {p q : Hy (V 4)} (hp : Ev (p ∈ region)) (hq : Ev (q ∈ region)) :
    ‖g p - g q‖ ≲ ‖p - q‖ := by
  have hp' : AllJetAt .base 1 (fun _ : ℝ => p) 0 := .const (by aprice [limited hp])
  have hq' : AllJetAt .base 1 (fun _ : ℝ => q) 0 := .const (by aprice [limited hq])
  have hd : AllJetAt .base ‖p - q‖ (fun _ : ℝ => p - q) 0 := .const (.refl _)
  have h := hd.comp_sub hp' hq' fun u hu => hg u (between hp hq hu)
  aprice [h.val]

namespace Good
variable (hf : Good f)
include hf

lemma C_diff (hz : Ev (z ∈ f.wide)) :
    AllJetAt .base (M ^ (0.4 : ℝ)) (fun z => f.C z - k z.1) z := by
  have h := AllJetAt.chord fun u hu => hf.small (between (hf.y_mem hz) origin hu)
  simp only [C, add_sub_cancel_left]
  ajprice [h, hf.jet_k hz, hf.jet_y hz, limited origin]

lemma jet_C (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 f.C z :=
  (((hf.C_diff hz).mono (by price [])).add (hf.jet_k hz)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma C_near (hz : Ev (z ∈ f.wide)) : ‖f.C z - k z.1‖ ≺ 1 := by
  price [(hf.C_diff hz).val]

lemma vel_near (hz : Ev (z ∈ f.wide)) : ‖f.vel z - k z.1‖ ≺ 1 := by
  have hd := (hf.small (hf.y_mem hz)).fderiv
  have h : AllJetAt .base (M ^ (0.4 : ℝ))
      (fun z => fderiv ℝ (f.H - id) (f.y z) (k z.1)) z := by
    ajprice [hd, hf.jet_y hz, hf.jet_k hz]
  have he : Ev (‖f.vel z - k z.1‖ = ‖fderiv ℝ (f.H - id) (f.y z) (k z.1)‖) := by
    filter_upwards [(hf.map (hf.y_mem hz) 1).cd] with _ h
    rw [fderiv_sub (h.differentiableAt (by decide)) differentiableAt_id, fderiv_id]
    rfl
  price [he, h.val]

lemma G_near (hz : Ev (z ∈ f.wide)) : ‖f.G z - eta 4‖ ≺ 1 := by
  have he : Ev (‖f.G z - eta 4‖ = ‖f.g (f.y z) - f.g offset‖) :=
    hf.data.mono fun h => by rw [h.base]; rfl
  have hy := hf.y_mem hz
  have ht : Ev (‖f.y z - offset‖ ≤ ‖f.y z‖ + ‖offset‖) := .of_forall (norm_sub_le ..)
  aprice [he, lipschitz (fun _ => hf.metric) hy origin, ht, limited hy, limited origin]

lemma times (hz : Ev (z ∈ f.wide)) :
    f.C z 0 - rad z.1 ≺ 1 ∧ f.vel z 0 - rad z.1 ≺ 1 ∧
    f.C z 0 ≐ 1 ∧ f.vel z 0 ≐ 1 ∧ Ev (0 < f.C z 0 ∧ 0 < f.vel z 0) := by
  have ht (v : Hy (V 4)) : Ev (|v 0 - rad z.1| ≤ ‖v - k z.1‖) :=
    .of_forall (norm_le_pi_norm (v - k z.1) 0)
  aprice [ht (f.C z), ht (f.vel z), hf.C_near hz, hf.vel_near hz, hf.space hz]

lemma jet_D (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 f.D z := by
  unfold D; ajprice [hf.jet_C hz, hf.jet_vel hz, hf.times hz]

lemma D_near (hz : Ev (z ∈ f.wide)) : ‖f.D z‖ ≺ 1 := by
  have hh : Ev (‖f.D z‖ ≤
      ‖f.C z - k z.1‖ + ‖f.vel z - k z.1‖ +
        |1 - f.C z 0 / f.vel z 0| * ‖f.vel z‖) := by
    refine .of_forall ?_
    intro
    unfold D
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f.vel z) _).trans
    apply add_le_add
    · rw [norm_sub_rev (f.vel z)]
      apply norm_sub_le_norm_sub_add_norm_sub
    · rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]

  have he : Ev (1 - f.C z 0 / f.vel z 0 =
      ((f.vel z 0 - rad z.1) - (f.C z 0 - rad z.1)) / f.vel z 0) := by
    filter_upwards [(hf.times hz).2.2.2.2] with _ h
    rw [sub_sub_sub_cancel_right, sub_div, div_self h.2.ne']
  aprice [hh, he, hf.times hz, hf.C_near hz, hf.vel_near hz, (hf.jet_vel hz).val]

end Good

end Display

namespace Display

/-! ## First variation estimate at offset rays

Contracting against k twice at a point on the centered ray gives
zero. The same is true to first order in offset. Thus on our
offset ray the error is quadratic.
-/

lemma proportional {g : Mat 4 4} {p : V 4} {a : ℝ}
    (h : g *ᵥ p = a • (eta 4 *ᵥ p)) (v : V 4) :
    bil g v p = a * bil (eta 4) v p := by
  rw [bil, h, dotProduct_smul]
  rfl

lemma proportional_ray {g : Mat 4 4} {v : V 4} {a r : ℝ}
    (h : g *ᵥ (r • v) = a • (eta 4 *ᵥ (r • v))) (hr : r ≠ 0) (w : V 4) :
    bil g w v = a * bil (eta 4) w v := by
  have he := proportional h w
  rw [bil_smul_right, bil_smul_right, mul_left_comm a] at he
  exact mul_left_cancel₀ hr he

lemma first_variation_aux (g : ℝ → Mat 4 4) (b : ℝ → ℝ)
    (e v : V 4) (r : ℝ) (hr : r ≠ 0) (hv : bil (eta 4) v v = 0)
    (hg : ContinuousAt g 0) (hb : ContinuousAt b 0)
    (hs : (g 0).IsSymm)
    (h : ∀ᶠ a in 𝓝 0,
      g a *ᵥ (a • e + r • v) = b a • (eta 4 *ᵥ (a • e + r • v))) :
    bil (g 0) v v = 0 ∧ HasDerivAt (fun a => bil (g a) v v) 0 0 := by
  have h0 := h.self_of_nhds
  rw [zero_smul, zero_add] at h0
  have h00 : bil (g 0) v v = 0 := by rw [proportional_ray h0 hr, hv, mul_zero]

  refine ⟨h00, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  have ht : Tendsto (fun a => (b a * bil (eta 4) v e - bil (g a) v e) / r) (𝓝[≠] 0) (𝓝 0) := by
    have hc := ((hb.mul (continuousAt_const (y := bil (eta 4) v e))).sub
      (hg.bil (continuousAt_const (y := v)) (continuousAt_const (y := e)))).div_const r
    have he : bil (g 0) v e = b 0 * bil (eta 4) v e := by
      rw [bil_comm hs, proportional_ray h0 hr, bil_comm (isSymm_eta _)]
    simpa only [Pi.sub_apply, Pi.mul_apply, he, sub_self, zero_div] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a he ha
  have hp := proportional he v
  simp only [bil_add_right, bil_smul_right, hv] at hp
  rw [slope_def_field, h00, sub_zero, sub_zero, div_eq_div_iff hr ha]
  rarith [hp]

lemma twice (F : ℝ → ℝ) (A : ℝ) (hA : 0 < A) (hF : F 0 = 0)
    (h0 : HasDerivAt F 0 0) (hc : ∀ u ∈ Icc 0 A, ContDiffAt ℝ 2 F u) :
    ∃ t ∈ Icc 0 A, |F A| ≤ A^2 * |deriv (deriv F) t| := by
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope F hA
    (fun _ hu => (hc _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => ((hc _ (Ioo_subset_Icc_self hu)).differentiableAt (by decide)).differentiableWithinAt)
  have hd (u : ℝ) (hu : u ∈ Icc 0 x) : DifferentiableAt ℝ (deriv F) u :=
    (((hc u ⟨hu.1, hu.2.trans hx.2.le⟩).fderiv_right (m := 1)
      (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope (deriv F) hx.1
    (fun _ hu => (hd _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => (hd _ (Ioo_subset_Icc_self hu)).differentiableWithinAt)
  rw [hF, sub_zero, sub_zero, eq_div_iff hA.ne'] at he
  rw [h0.deriv, sub_zero, sub_zero, eq_div_iff hx.1.ne'] at ht'
  refine ⟨t, ⟨ht.1.le, (ht.2.trans hx.2).le⟩, ?_⟩
  rw [←he, ←ht', abs_mul, abs_mul, abs_of_pos hx.1, abs_of_pos hA, mul_comm (A^2),
    mul_assoc, sq]
  gcongr; exact hx.2.le

lemma deriv_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Hy ℝ} {F : Hy (ℝ → E)} {t : Hy ℝ}
    (h : AllJetAt .base B F t) : AllJetAt .base B (deriv F) t := by
  change AllJetAt .base B (fun x => fderiv ℝ F x 1) t
  ajprice [h.fderiv]

lemma twice_bound {F : Hy (ℝ → ℝ)} {a : Hy ℝ}
    (ha : Ev (0 < a)) (h0 : Ev (F 0 = 0 ∧ HasDerivAt F 0 0))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 a) → AllJetAt .base 1 F t) : F a ≲ a ^ 2 := by
  have hd : Ev (∀ u ∈ Icc 0 a, ContDiffAt ℝ 2 F u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (hc _ hu 2).cd
  have hx : Ev (∃ t ∈ Icc 0 a, |F a| ≤ a^2 * |deriv (deriv F) t|) := by
    filter_upwards [ha, h0, hd] with _ ha h hd using twice F a ha h.1 h.2 hd
  obtain ⟨t, ht⟩ := ev_exists.mp hx
  obtain ⟨ht, he⟩ := ev_and.mp ht
  aprice [he, (deriv_jet (deriv_jet (hc t ht))).val]

variable [Request] [Design]

def L [Moment] (f : Display) (z : Z) : ℝ :=
  bil (f.s (f.y z)) (k z.1) (k z.1)

lemma vel_pair [Moment] (f : Display) (z : Z) (w : V 4) :
    bil (f.G z) (f.vel z) (fderiv ℝ f.H (f.y z) w) =
      bil (f.beta (f.y z)) (k z.1) w := by
  rw [beta, bil_pull, jacmat_mulVec, jacmat_mulVec]; rfl

def e : V 4 := tx 1 0
def path (f : Display) (z : Z) (a : ℝ) : V 4 :=
  a • e + f.basePoint z

def test (f : Display) (z : Z) (a : ℝ) : ℝ :=
  bil (f.s (path f z a)) (k z.1) (k z.1)

lemma test_zero [Moment] {f : Display} (h : f.Exact) {z : Z}
    (hz : z ∈ f.wide) (ht : z.2 ≠ 0) (hc : ContinuousAt f.s (f.basePoint z)) :
    test f z 0 = 0 ∧ HasDerivAt (test f z) 0 0 := by
  obtain ⟨b, hb⟩ := h.source
  have h0 : path f z 0 = f.basePoint z := by rw [path, zero_smul, zero_add]
  have hp : path f z 0 ∈ region := h0.symm ▸ h.base_mem hz
  have hd : ContinuousAt (path f z) 0 :=
    (continuousAt_id.smul continuousAt_const).add continuousAt_const
  exact first_variation_aux (f.s ∘ path f z) (b ∘ path f z) e (k z.1) (f.r z)
    (mul_ne_zero h.R_pos.ne' ht) (k_null _) ((h0 ▸ hc).comp hd)
    ((hb _ hp).2.1.comp hd) (hb _ hp).1
    ((hd.eventually (isOpen_ball.mem_nhds hp)).mono fun _ h => (hb _ h).2.2)

abbrev a [Moment] := m * Years.N

lemma e_eq [Moment] : a • e = offset := by
  rw [e, ← tx_smul, smul_zero, mul_one]
  rfl

variable [Scene] [Sparse] {f : Hy Display} {z : Hy Z}

lemma a_info : Ev (0 < a) ∧ a ≺ m ^ (0.95 : ℝ) := by
  unfold a Years.N Years.alpha; price []

namespace Good
variable (hf : Good f)
include hf

omit [Sparse] in
lemma base_mem (hz : Ev (z ∈ f.wide)) : Ev (f.basePoint z ∈ region) := by
  filter_upwards [hf.data, hz] with _ h hz using h.base_mem hz

lemma test_bound (hz : Ev (z ∈ f.wide)) (ht : Ev (z.2 ≠ 0)) :
    test f z a ≲ a ^ 2 := by
  apply twice_bound a_info.1
  · filter_upwards [hf.data, hz, ht, (hf.jet_s (hf.base_mem hz) 0).cd] with _ h hz ht hc
      using test_zero h hz ht hc.continuousAt
  intro u hu
  obtain ⟨hu₁, hu₂⟩ := ev_and.mp hu
  have hr : Ev (‖u • e‖ ≤ r0) := by
    simp only [norm_smul]; price [hu₁, hu₂, a_info]
  have hp : Ev (path f z u ∈ region) := by
    filter_upwards [hf.data, hz, hr] with _ h hz hr
    rw [region, mem_ball, dist_zero_right]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rarith [hr, h.base_norm hz, r0_pos]
  have hj : AllJetAt .base 1 (path f z) u := by
    unfold path
    jprice [limited (hf.base_mem hz), hu₁, hu₂, a_info]
  unfold test
  ajprice [hj, hf.jet_s hp, (hf.jet_k hz).val]

lemma jet_L (hz : Ev (z ∈ f.wide)) : AllJetAt .base 1 f.L z := by
  unfold L; ajprice [hf.jet_k hz, hf.jet_y hz, hf.jet_s (hf.y_mem hz)]

lemma L_open (hz : Ev (z ∈ f.wide)) (ht : Ev (z.2 ≠ 0)) :
    f.L z ≺ m ^ (1.8 : ℝ) := by
  have he : Ev (test f z a = f.L z) :=
    .of_forall (by intro; rw [test, path, e_eq]; rfl)
  price [he, hf.test_bound hz ht, a_info]

lemma L_val (hz : Ev (z ∈ f.wide)) : f.L z ≲ m ^ (1.8 : ℝ) := by
  -- Extend through t = 0.
  have ho : Ev (∀ z ∈ f.wide, z.2 ≠ 0 → |f.L z| ≤ m ^ (1.8 : ℝ)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun ht =>
      by price [hf.L_open hz ht]
  have h : Ev (|f.L z| ≤ m ^ (1.8 : ℝ)) := by
    filter_upwards [ho, hz, (hf.jet_L hz 0).cd] with _ ho hz hc
    by_cases he : z.2 = 0
    swap; · exact ho z hz he
    have hp : Tendsto (fun t : ℝ => (z.1, t)) (𝓝[≠] 0) (𝓝 z) := by
      conv_lhs => rw [←he]
      exact tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    refine le_of_tendsto (hc.continuousAt.abs.tendsto.comp hp) ?_
    filter_upwards [hp.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin]
      with t ht he using ho _ ht he
  aprice [h]

lemma L_small (hz : Ev (z ∈ f.wide)) : AllJetAt .base m f.L z :=
  ((InterpCone.of_ball hz).all_interp (A := m ^ (1.8 : ℝ)) (θ := 0.2)
    (fun _ h => by aprice [hf.L_val h])
    (fun _ => hf.jet_L) (by norm_num) (by norm_num)).mono (by price [])

lemma jet_E (hz : Ev (z ∈ f.wide)) : AllJetAt bM m f.E z := by
  have h : AllJetAt bM m (fun z =>
      bil (f.err (f.y z)) (k z.1) (k z.1) + f.L z) z := by
    jprice [hf.jet_k hz, hf.jet_y hz, hf.L_small hz, hf.error (hf.y_mem hz)]
  refine h.congr (.of_forall (.of_forall fun z => ?_))
  simp only [E, L, err, Pi.sub_apply, sub_bil, sub_add_cancel]
  exact vel_pair ..

end Good
end Display

/-! ## Energy and gradient identities -/

namespace Display

variable [Request] [Design]

/-- Enough pointwise regularity for the identities. -/
structure Regular [Moment] (f : Display) : Prop extends f.Exact where
  start : offset ∈ region
  maps : MapsTo f.y f.wide region
  cd : ∀ p ∈ region, ContDiffAt ℝ 1 f.H p
  diff : ∀ z ∈ f.wide, DifferentiableAt ℝ f.C z
  times : ∀ z ∈ f.wide, 0 < f.C z 0 ∧ 0 < f.vel z 0

lemma Good.regular [Scene] [Sparse] {f : Hy Display} (hf : Good f) : Ev f.Regular := by
  have hm : Ev (∀ z ∈ f.wide, f.y z ∈ region) :=
    ev_forall.mpr fun z => ev_imp.mpr hf.y_mem
  have hc : Ev (∀ p ∈ region, ContDiffAt ℝ 1 f.H p) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => (hf.map hp 1).cd
  have hd : Ev (∀ z ∈ f.wide, DifferentiableAt ℝ f.C z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (hf.jet_C hz 1).cd.mono fun h => h.differentiableAt (by decide)
  have ht : Ev (∀ z ∈ f.wide, 0 < f.C z 0 ∧ 0 < f.vel z 0) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hf.times hz).2.2.2.2
  filter_upwards [hf.data, origin, hm, hc, hd, ht] with _ h hs hm hc hd ht
  exact ⟨h, hs, fun _ => hm _, hc, hd, ht⟩

variable [Moment]
namespace Regular
variable {f : Display} (hf : f.Regular) {z : Z}
include hf

lemma anchor (hz : z ∈ f.wide) : f.H (f.y z) = f.r z • f.C z := by
  have hc : ∀ p ∈ segment ℝ (f.y z) offset, ContDiffAt ℝ 1 (f.H - id) p := fun p hp =>
    (hf.cd _ ((convex_ball _ _).segment_subset (hf.maps hz) hf.start hp)).sub contDiffAt_id
  have hy : f.r z • k z.1 = f.y z - offset := (add_sub_cancel_left ..).symm
  rw [C, smul_add, ← map_smul, hy, chord_apply_sub hc, Pi.sub_apply, Pi.sub_apply,
    hf.center, id_eq, id_eq]
  abel

lemma diag (ht : z.2 = 0) : f.C z = f.vel z := by
  have hy : f.y z = offset := by simp [y, basePoint, r, ht]
  rw [C, vel, hy, chord_diag, fderiv_sub ((hf.cd _ hf.start).differentiableAt (by decide))
    differentiableAt_id, fderiv_id]
  exact add_sub_cancel _ _

lemma symm (hz : z ∈ f.wide) : (f.G z).IsSymm := (hf.normal _ (hf.maps hz)).1

lemma gauss (hz : z ∈ f.wide) (w : V 4) :
    bil (f.G z) (f.C z) w = bil (eta 4) (f.C z) w := by
  by_cases hr : f.r z = 0
  · rw [G, y, basePoint, hr, zero_smul, add_zero, hf.base]
  rw [bil_comm (hf.symm hz), bil_comm (isSymm_eta _)]
  apply mul_left_cancel₀ hr
  rw [← bil_smul_right, ← bil_smul_right, ← hf.anchor hz, G, bil,
    (hf.normal _ (hf.maps hz)).2]
  rfl

lemma vary_t {x : V 3} {t : ℝ} (hz : (x, t) ∈ f.wide) :
    ∃ v, HasDerivAt (fun s => f.C (x, s)) v t ∧
      t • v + f.C (x, t) = f.vel (x, t) := by
  have hi := hasDerivAt_id' t
  have hz' := (hasDerivAt_const t x).prodMk hi
  have hc := (hf.diff _ hz).hasFDerivAt.comp_hasDerivAt t hz'
  have hr : HasDerivAt (fun s => f.r (x, s)) f.R t := by
    simpa only [r, mul_one] using hi.const_mul f.R
  have hy : HasDerivAt (fun s => f.y (x, s)) (f.R • k x) t :=
    (hr.smul_const (k x)).const_add offset
  have hh := ((hf.cd _ (hf.maps hz)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt t hy
  have he := (hr.smul hc).unique (hh.congr_of_eventuallyEq
    ((hz'.continuousAt.eventually (isOpen_ball.mem_nhds hz)).mono fun _ hu =>
      (hf.anchor hu).symm))
  rw [map_smul] at he
  refine ⟨_, hc, ?_⟩
  apply smul_right_injective _ hf.toExact.R_pos.ne'
  dsimp only
  rw [smul_add, smul_smul]
  exact he

lemma Q_deriv {p : ℝ → Z} {t : ℝ} {v : V 4} (hz : p t ∈ f.wide)
    (h : HasDerivAt (f.C ∘ p) v t) :
    HasDerivAt (f.Q ∘ p) (2 * bil (f.G (p t)) (f.C (p t)) v) t := by
  rw [hf.gauss hz]
  have hd := (hasDerivAt_const t (eta 4)).bil h h

  rw [zero_bil, zero_add, bil_comm (isSymm_eta _) v, ← two_mul] at hd
  exact hd

end Regular

/-- Integrand in the energy identity. -/
def rhs (f : Display) (z : Z) : ℝ :=
  f.E z / f.vel z 0 - (f.vel z 0 / f.C z 0 ^ 2) * bil (f.G z) (f.D z) (f.D z)

omit [Request] [Design] [Moment] in
lemma energy_alg (t T T' U Q Q' c e : ℝ) (hT : 0 < T) (hU : 0 < U)
    (h : t * T' + T = U) (h' : t * Q' + 2 * Q = 2 * c) :
    ((1*Q + t*Q')*T - t*Q*T') / T^2 =
      e / U - U / T^2 * ((Q - T / U * c) - T / U * (c - T / U * e)) := by
  field_simp

  linear_combination T * U * h' - Q * U * h

lemma Regular.energy {f : Display} (hf : f.Regular)
    {x : V 3} {t : ℝ} (hz : (x, t) ∈ f.wide) :
    HasDerivAt (fun s => (s * f.Q (x, s)) / f.C (x, s) 0) (f.rhs (x, t)) t := by
  let z := (x, t)
  obtain ⟨v, hc, hv⟩ := hf.vary_t hz
  obtain ⟨hT, hU⟩ := hf.times _ hz
  have hd := ((hasDerivAt_id' t).mul (hf.Q_deriv (p := Prod.mk x) hz hc)).div
    (hasDerivAt_pi.mp hc 0) hT.ne'
  have he : ((1 * f.Q z + t * (2 * bil (f.G z) (f.C z) v)) * f.C z 0 -
      (t * f.Q z) * v 0) / f.C z 0 ^ 2 = f.rhs z := by
    have hg : bil (f.G z) (f.C z) (f.C z) = f.Q z := hf.gauss hz _
    rw [rhs, D, bil_sub_left, bil_smul_left, bil_sub_right, bil_smul_right,
      bil_sub_right, bil_smul_right, bil_comm (hf.symm hz) (f.vel z), hg]
    refine energy_alg _ _ _ _ _ _ _ _ hT hU (congrFun hv 0) ?_
    rw [← show _ = f.vel z from hv, bil_add_right, bil_smul_right, hg]
    rarith []
  rw [← he]
  exact hd

lemma Regular.gradient {f : Display} (hf : f.Regular) (p : ℝ → V 3) (t : ℝ)
    (hz : (p 0, t) ∈ f.wide) (ht : t ≠ 0)
    (hp : DifferentiableAt ℝ p 0) {u : V 4}
    (hk : HasDerivAt (k ∘ p) u 0) :
    let z := (p 0, t)
    deriv (fun s => f.Q (p s, t)) 0 =
      2 * (bil (f.G z) (f.D z) (fderiv ℝ f.H (f.y z) u) +
        (f.C z 0 / f.vel z 0) * bil (f.beta (f.y z)) (k z.1) u) := by
  intro z
  have hr : f.r z ≠ 0 := mul_ne_zero hf.toExact.R_pos.ne' ht
  have hz' := hp.hasDerivAt.prodMk (hasDerivAt_const 0 t)
  have hc := (hf.diff _ hz).hasFDerivAt.comp_hasDerivAt 0 hz'
  have hy : HasDerivAt (fun s => f.y (p s, t)) (f.r z • u) 0 :=
    (hk.const_smul (f.r z)).const_add offset
  have hh := ((hf.cd _ (hf.maps hz)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 hy
  have he := (hc.const_smul (f.r z)).unique (hh.congr_of_eventuallyEq
    ((hz'.continuousAt.eventually (isOpen_ball.mem_nhds hz)).mono fun _ hu =>
      (hf.anchor hu).symm))
  rw [map_smul] at he
  rw [smul_right_injective _ hr he] at hc
  rw [← f.vel_pair z, D, bil_sub_left, bil_smul_left, sub_add_cancel]
  exact (hf.Q_deriv (p := fun s => (p s, t)) hz hc).deriv

end Display

/-! ## Integrating in jets -/

namespace Display

open MeasureTheory

variable [Request] [Design]

lemma integral [Moment] {f : Display} (hf : f.Regular)
    (hc : ∀ z ∈ f.wide, ContinuousAt f.rhs z)
    {z : Z} (hz : z ∈ f.box) (hpos : 0 < z.2) :
    (fun x => f.Q (x, z.2)) =ᶠ[𝓝 z.1]
      fun x => f.C (x, z.2) 0 * ((∫ t in Icc 0 z.2, f.rhs (x, t)) * z.2⁻¹) := by
  obtain ⟨hx, ht⟩ := box_iff.mp hz
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr (hx.trans_lt (by norm_num : (1:ℝ)/2<1)))]
    with x hx
  have hw (t) (ht' : t ∈ uIcc 0 z.2) : (x, t) ∈ f.wide := by
    rw [uIcc_of_le hpos.le] at ht'
    exact wide_of_space hx ⟨ht'.1, ht'.2.trans ht.2⟩
  have hT := (hf.times _ (wide_of_space hx ht)).1
  have hi : ContinuousOn (fun t => f.rhs (x, t)) (uIcc 0 z.2) :=
    fun t ht => ((hc _ (hw t ht)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hf.energy (hw t ht))
      hi.intervalIntegrable, zero_mul, zero_div, sub_zero]
  field_simp

namespace Good
variable [Scene] [Sparse] {f : Hy Display} (hf : Good f) {z : Hy Z}
include hf

lemma jet_E_base (hz : Ev (z ∈ f.wide)) :
    AllJetAt .base (m ^ (0.9 : ℝ)) f.E z :=
  fun k => ⟨(hf.jet_E hz k).cd, by price [(hf.jet_E hz k).bound]⟩

lemma jet_rhs (hz : Ev (z ∈ f.wide)) {b : Budget} {A d : Hy ℝ}
    (he : AllJetAt b A f.E z)
    (hd : AllJetAt b d f.D z) (hs : d^2 ≲[b] A) : AllJetAt b A f.rhs z := by
  unfold rhs
  ajprice [hf.jet_vel hz, hf.jet_C hz, hf.times hz, hf.jet_G hz, he, hd, hs]

lemma cont_rhs : Ev (∀ z ∈ f.wide, ContinuousAt f.rhs z) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
    let h := hf.jet_rhs hz (A := 1) ((hf.jet_E_base hz).mono (by price [])) (hf.jet_D hz)
      (by aprice [])
    (h 0).cd.mono fun h => h.continuousAt

lemma Q_gain (hz : Ev (z ∈ f.box)) (ht : Ev (0 < z.2))
    {b : Budget} {A : Hy ℝ}
    (h : ∀ z : Hy Z, Ev (z ∈ f.box) → AllJetAt b A f.rhs z) :
    AllJetAt b A (fun x => f.Q (x, z.2)) z.1 := by
  let i : Hy (V 3 → ℝ) := fun x => ∫ t in Icc 0 z.2, f.rhs (x, t)
  have hi : AllJetAt b (A * volume.real (Icc 0 z.2)) i z.1 := by
    refine AllJetAt.setIntegral_compact (.of_forall fun [_] => isCompact_Icc) ?_
    intro t ht
    apply h
    filter_upwards [ht, hz] with _ ht hz
    exact box_iff.mpr ⟨(box_iff.mp hz).1, ht.1, ht.2.trans (box_iff.mp hz).2.2⟩
  have hm : Ev (volume.real (Icc 0 z.2) = z.2) :=
    ht.mono fun ht => by rw [Real.volume_real_Icc, sub_zero, max_eq_left ht.le]
  have hj : AllJetAt b A (fun x => f.C (x, z.2) 0 * (i x * z.2⁻¹)) z.1 := by
    have hc : AllJetAt .base 1 (fun x => f.C (x, z.2)) z.1 :=
      fun k => (hf.jet_C (widen hz) k).partial_left
    ajprice [ht, hc, hm, hi]
  apply hj.congr
  filter_upwards [hf.regular, hf.cont_rhs, hz, ht] with _ hf hc hz ht using integral hf hc hz ht

/-! ## The gradient controls the mismatch -/

attribute [local price_rule bil] abs_bil_le

lemma cross (hz : Ev (z ∈ f.wide)) (ht : Ev (0 < z.2)) {u : Hy (V 4)}
    (hu : ‖u‖ ≲ 1) (hperp : Ev (bil (eta 4) u (k z.1) = 0)) :
    bil (f.beta (f.y z)) (k z.1) u ≲ m ^ (0.9 : ℝ) := by
  have he : Ev (bil (f.beta (f.y z)) (k z.1) u =
      bil (f.err (f.y z)) (k z.1) u +
      bil (f.s (f.y z) - f.s (f.basePoint z)) (k z.1) u) := by
    filter_upwards [hf.data, hf.base_mem hz, ht, hperp] with _ h hb ht hp
    obtain ⟨b, hn⟩ := h.source
    obtain ⟨hs, _, hg⟩ := hn _ hb
    have h0 : bil (f.s (f.basePoint z)) (k z.1) u = 0 := by
      rw [bil_comm hs]
      exact (proportional_ray hg (mul_ne_zero h.R_pos.ne' ht.ne') u).trans
        (by rw [hp, mul_zero])
    rw [sub_bil, h0, sub_zero, err, Pi.sub_apply, sub_bil, sub_add_cancel]
  have hb := lipschitz (fun _ => hf.jet_s) (hf.y_mem hz) (hf.base_mem hz)
  have hp : Ev (‖f.y z - f.basePoint z‖ = ‖offset‖) :=
    .of_forall (by intro; rw [y, add_sub_cancel_right])
  price [he, hu, hb, hp, offset_tiny, (hf.error (hf.y_mem hz)).val, (hf.jet_k hz).val]

lemma detects (hz : Ev (z ∈ f.wide)) {u : Hy (V 4)}
    (hu : ‖u‖ ≲ 1) (hs : Ev (‖f.D z‖ ≤ bil (eta 4) (f.D z) u)) :
    ‖f.D z‖ ≲ bil (f.G z) (f.D z) (fderiv ℝ f.H (f.y z) u) := by
  have he : Ev (bil (eta 4) (f.D z) u =
      bil (f.G z) (f.D z) (fderiv ℝ f.H (f.y z) u) -
      bil (f.G z) (f.D z) (fderiv ℝ f.H (f.y z) u - u) -
      bil (f.G z - eta 4) (f.D z) u) :=
    .of_forall (by intro; rw [bil_sub_right, sub_bil, sub_sub_cancel, sub_sub_cancel])
  have h : Ev (‖fderiv ℝ f.H (f.y z) u - u‖ ≤ ‖fderiv ℝ (f.H - id) (f.y z)‖ * ‖u‖) := by
    filter_upwards [(hf.map (hf.y_mem hz) 1).cd] with _ hc
    rw [fderiv_sub (hc.differentiableAt (by decide)) differentiableAt_id, fderiv_id]
    exact (fderiv ℝ f.H (f.y z) - ContinuousLinearMap.id ℝ _).le_opNorm _
  price [he, hu, hs, h, (hf.small (hf.y_mem hz)).fderiv.val, hf.G_near hz,
    (hf.jet_G hz).val]

omit [Request] [Design] [Scene] [Sparse] hf in
lemma dir_prop (x : V 3) :
    ‖dir x‖ ≤ 1 ∧ x ⬝ᵥ dir x = rad x := by
  by_cases hx : x = 0
  · simp [hx]
  refine ⟨(norm_le_rad _).trans (rad_dir hx).le, ?_⟩
  rw [dir, dotProduct_smul, ← rad_sq, smul_eq_mul, sq, ← mul_assoc,
    inv_mul_cancel₀ (rad_pos_iff.mpr hx).ne', one_mul]

lemma witness (hz : Ev (z ∈ f.wide)) :
    ∃ p : Hy (ℝ → V 3), ∃ u : Hy (V 4), ‖u‖ ≲ 1 ∧ AllJetAt .base 1 p 0 ∧
      Ev (p 0 = z.1 ∧ HasDerivAt (k ∘ p) u 0 ∧ bil (eta 4) u (k z.1) = 0 ∧
        ‖f.D z‖ ≤ bil (eta 4) (f.D z) u) := by
  let d : Hy (V 3) := dir (sp (f.D z))
  let p : Hy (ℝ → V 3) := fun t => z.1 + t • d
  let u : Hy (V 4) := deriv (k ∘ p) 0
  have h0 : ∀ [UIdx], p 0 = z.1 := by intro; simp [p]
  have hp : AllJetAt .base 1 p 0 := by
    have hd : Ev (‖d‖ ≤ 1) := .of_forall (dir_prop _).1
    unfold p; ajprice [hd, hf.space hz]
  have hj : AllJetAt .base 1 (k ∘ p) 0 := by
    have he : Ev (rad (p 0) = rad z.1) := .of_forall (congrArg rad h0)
    unfold k; ajprice [hp, he, hf.space hz]

  refine ⟨p, u, ?_, hp, ?_⟩
  · change ‖deriv (k ∘ p) 0‖ ≲ _
    aprice [(deriv_jet hj).val]
  filter_upwards [(hj 1).cd, (hf.times hz).2.2.2.2] with _ hc ht
  have hu : HasDerivAt (k ∘ p) u 0 := (hc.differentiableAt (by decide)).hasDerivAt
  refine ⟨h0, hu, ?_, ?_⟩
  · have hh := (hasDerivAt_const 0 (eta 4)).bil hu hu
    simp only [Function.comp_apply, k_null, zero_bil, zero_add, h0] at hh
    have he := hh.unique (hasDerivAt_const _ _)
    rw [bil_comm (isSymm_eta _) (k _)] at he
    rarith [he]
  have hs : sp u = d := by
    have h := hu.sp
    simp only [Function.comp_apply, k_sp] at h
    refine h.unique ?_
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z.1
  have ht0 : f.D z 0 = 0 := by
    rw [D, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ht.2.ne', sub_self]

  rw [bil_eta, ht0, zero_mul, neg_zero, zero_add, hs]
  show ‖_‖ ≤ _ ⬝ᵥ dir _
  rw [(dir_prop _).2]
  conv_lhs => rw [← tx_sp (f.D z), norm_tx, ht0, norm_zero]
  exact max_le (rad_nonneg _) (norm_le_rad _)

lemma mismatch (hz : Ev (z ∈ f.wide)) (ht : Ev (0 < z.2))
    {A : Hy ℝ} (hA : m ^ (0.9 : ℝ) ≲ A)
    (hq : AllJetAt .base A (fun x => f.Q (x, z.2)) z.1) :
    ‖f.D z‖ ≲ A := by
  obtain ⟨p, u, hu, hp, h⟩ := hf.witness hz
  have he : Ev (p 0 = z.1) := (ev_and.mp h).1
  have hg := hp.comp_left (hq.congr_point (he.mono Eq.symm))
  have hid : Ev (deriv (fun s => f.Q (p s, z.2)) 0 =
      2 * (bil (f.G z) (f.D z) (fderiv ℝ f.H (f.y z) u) +
        (f.C z 0 / f.vel z 0) * bil (f.beta (f.y z)) (k z.1) u)) := by
    filter_upwards [h, hf.regular, hz, ht, (hp 1).cd] with _ h hr hz ht hp
    have hg := hr.gradient p z.2 (by rwa [h.1, Prod.eta]) ht.ne'
      (hp.differentiableAt (by decide)) h.2.1
    dsimp only at hg
    rw [h.1, Prod.eta] at hg
    exact hg
  refine (hf.detects hz hu (h.mono fun h => h.2.2.2)).trans ?_
  aprice [hid, hf.cross hz ht hu (h.mono fun h => h.2.2.1), (deriv_jet hg).val,
    hf.times hz, hA]

end Good

/-! ## Bootstrap -/

namespace Good
variable [Scene] [Sparse] {f : Hy Display} (hf : Good f) {z : Hy Z}
include hf

lemma D_gain {d : Hy ℝ} (hd : Ev (0 ≤ d))
    (hb : ∀ z : Hy Z, Ev (z ∈ f.box) → ‖f.D z‖ ≲ d)
    (hz : Ev (z ∈ f.box)) :
    AllJetAt .base (d ^ (0.8 : ℝ)) f.D z :=
  ((((InterpCone.of_closedBall hz).scale (by aprice [])).all_interp (θ := 0.2)
      (A := d) (fun z hz => by aprice [hb z hz]) (fun z hz => hf.jet_D (widen hz))
      (by norm_num) (by norm_num))).mono (by aprice [hd])

lemma D_peak (hz : Ev (z ∈ f.box))
    (hb : ∀ w : Hy Z, Ev (w ∈ f.box) → ‖f.D w‖ ≲ ‖f.D z‖) :
    ‖f.D z‖ ≲ m ^ (0.9 : ℝ) := by
  have hw := widen hz
  rcases ev_or.mp (hz.mono fun h => (box_iff.mp h).2.1.lt_or_eq) with ht | ht
  · have hq : AllJetAt .base (m ^ (0.9 : ℝ) + ‖f.D z‖ ^ (1.6 : ℝ))
        (fun x => f.Q (x, z.2)) z.1 :=
      hf.Q_gain hz ht fun w hw =>
        hf.jet_rhs (widen hw)
          ((hf.jet_E_base (widen hw)).mono (by price []))
          (hf.D_gain (.of_forall (norm_nonneg _)) hb hw) (by price [])
    price [hf.mismatch hw ht (by price []) hq, hf.D_near hw]

  · have he : Ev (‖f.D z‖ = 0) := by
      filter_upwards [hf.regular, hw, ht] with _ hr hw ht
      rw [D, hr.diag ht.symm, div_self (hr.times _ hw).2.ne', one_smul, sub_self, norm_zero]
    aprice [he]

lemma D_val (hz : Ev (z ∈ f.box)) : ‖f.D z‖ ≲ m ^ (0.9 : ℝ) := by
  have hd : Ev (∀ z ∈ f.box, ContinuousAt f.D z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h =>
      (hf.jet_D (widen h) 0).cd.mono fun h => h.continuousAt
  have hm : Ev (∃ p ∈ f.box, ∀ w ∈ f.box, ‖f.D w‖ ≤ ‖f.D p‖) := by
    filter_upwards [hd, hz] with _ hd hz
    obtain ⟨p, hp, hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn
      (f := fun w => ‖f.D w‖) ⟨z, hz⟩ (fun w hw => (hd w hw).norm.continuousWithinAt)
    exact ⟨p, hp, fun _ hw => hm hw⟩
  obtain ⟨p, hp⟩ := ev_exists.mp hm
  obtain ⟨hp, hm⟩ := ev_and.mp hp
  have hb (w : Hy Z) (hw : Ev (w ∈ f.box)) : ‖f.D w‖ ≲ ‖f.D p‖ :=
    .of_le (.of_forall (norm_nonneg _)) (ev_imp.mp (ev_forall.mp hm w) hw)
  exact (hb z hz).trans (hf.D_peak hp hb)

/-- Thus the energy controls every spatial derivative, now at
the precise accuracy from the metric difference. -/
lemma Q_precise (hz : Ev (z ∈ f.box)) (ht : Ev (0 < z.2)) :
    AllJetAt bM m (fun x => f.Q (x, z.2)) z.1 :=
  hf.Q_gain hz ht fun _ hw =>
    hf.jet_rhs (widen hw) (hf.jet_E (widen hw))
      ((hf.D_gain (by price []) (fun _ => hf.D_val) hw).mono_budget (by price []))
      (by price [])

end Good

/-! ## Retarded coordinate -/

def denom [Moment] (f : Display) (z : Z) :=
  f.C z 0 + rad (sp (f.C z))

lemma Regular.phase [Moment] {f : Display} (hf : f.Regular) {x : V 3}
    (hx : (x, 1) ∈ f.wide) :
    u (f.H (f.y (x, 1))) = -f.R * f.Q (x, 1) * (f.denom (x, 1))⁻¹ := by
  let v := f.C (x, 1)
  have hp : 0 < v 0 + rad (sp v) := add_pos_of_pos_of_nonneg (hf.times _ hx).1 (rad_nonneg _)
  rw [hf.anchor hx, show f.r (x, 1) = f.R from mul_one _, u, sp_smul, rad_smul,
    abs_of_pos hf.toExact.R_pos, Pi.smul_apply, smul_eq_mul,
    Q, bil_eta, ← rad_sq, denom, ← div_eq_mul_inv, eq_div_iff hp.ne']
  rarith []

namespace Good
variable [Scene] [Sparse] {f : Hy Display} (hf : Good f)
include hf

lemma jet_denom {z : Hy Z} (hz : Ev (z ∈ f.wide)) :
    AllJetAt .base 1 (fun w => (f.denom w)⁻¹) z := by
  have h : Ev (|rad (sp (f.C z)) - rad z.1| ≤ √3 * ‖f.C z - k z.1‖) := by
    refine .of_forall ?_
    intro
    apply (abs_rad_sub_rad_le ..).trans
    apply (rad_le _).trans
    have he := norm_sp_le (f.C z - k z.1)
    rw [sp_sub, k_sp] at he
    exact_mod_cast mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 3)
  unfold denom
  ajprice [hf.C_near hz, hf.jet_C hz, h, hf.space hz, hf.times hz]

omit [Request] [Design] [Scene] [Sparse] hf in
lemma Qproject {b : Budget} {A : Hy ℝ}
    (g : Hy (Z → ℝ)) (x : Hy (V 3)) (t : Hy ℝ)
    (h : AllJetAt b A (fun y => g (y, (x, t).2)) (x, t).1) :
    AllJetAt b A (fun y => g (y, t)) x := h

lemma star_jet :
    AllJetAt bM m (fun x => u (f.H (f.y (x, 1)))) f.star := by
  have hz : Ev ((f.star, 1) ∈ f.box) :=
    .of_forall (box_iff.mpr ⟨by simp, zero_le_one, le_rfl⟩)
  have hj' : AllJetAt .base 1 (fun x => (f.denom (x, 1))⁻¹) f.star :=
    fun k => (hf.jet_denom (widen hz) k).partial_left
  have hq : AllJetAt bM m (fun x => f.Q (x, 1)) f.star :=
    Qproject f.Q f.star 1 (hf.Q_precise hz (.of_forall one_pos))
  have hj : AllJetAt bM m (fun x => -f.R * f.Q (x, 1) * (f.denom (x, 1))⁻¹) f.star := by
    jprice [hq, hj', hf.scales]
  apply hj.congr
  filter_upwards [hf.regular, widen hz] with _ hf hz
  have hp : ∀ᶠ x in 𝓝 f.star, (x, (1:ℝ)) ∈ f.wide :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (isOpen_ball.mem_nhds hz)
  exact hp.mono fun x hx => hf.phase hx

/-- Retarded-coordinate estimate on the offset sheet. -/
public theorem estimate :
    AllJetAt bM m (fun x => u (f.H (offset + k x))) f.endpoint := by
  have he : Ev (‖f.endpoint‖ ≤ 100 * r0) :=
    hf.data.mono fun h => (norm_le_rad _).trans h.length.2
  have hr : AllJetAt bM 1 (fun x => f.R⁻¹ • x) f.endpoint := by
    jprice [he, hf.scales]
  refine (hr.comp_left hf.star_jet).congr ?_
  filter_upwards [hf.data] with _ h
  refine .of_forall fun x => ?_
  simp only [y, basePoint, r, k, rad_smul, mul_one]

  rw [abs_of_pos (inv_pos.mpr h.R_pos), ← tx_smul, mul_inv_cancel_left₀ h.R_pos.ne',
    smul_inv_smul₀ h.R_pos.ne']

end Good
end Display

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Ray
