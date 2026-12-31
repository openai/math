module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.SkyTestFoundation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Transverse approach to Scri

Part of comparison in "Recognizing the last cut"; cf. CLK W4d.

On the interior of a good collar take physical affinely parametrized null
geodesics. Track the lifted state: tangent divided by height squared (i.e.,
the conformal affine tangent). Say the launch and a transverse face datum
form a `Blaze` if the ray lives into the infinite future and the lifted
state tends to this datum. Show:

* Stability (nearby launches also blaze), continuous dependence (joint
  limit of lifted state as launch varies and time tends to infinity), and
  rate asymptotic for height (again jointly).
* Every transverse datum occurs, with a local compact-cover property
  including visits to all nearby interior states.

Instead of solving ODEs from boundary data, both follow from trapping in a
compact tube around transverse data: near enough, lifted flow is trapped to
the future, and to the past up to some fixed positive height section. The
estimate uses the small total variation in **momentum** and position while in
the tube. For covering, take limits from the interior.

This uses no tangential Lipschitz hypothesis. We also show that, *given*
uniqueness (proved separately for the strong collar), this yields control of
the inverse map: all nearby data arise from nearby launches.

Finally prove that uniqueness. Parametrize by collar coordinate 0 (positive
inside), shortening to a tail interval. Use the position and the last three
components of momentum as state; the ODE then only sees the metric and its
tangential derivatives. One recovers full velocity information from this
reduced momentum by nullness and transversality. Comparing to a second ray
with same terminal lifted state:

* `Uniq.velocity`: error bound for velocities by errors in reduced momenta
  and metric. Indeed (sum of velocities) dot (difference of momenta) agrees,
  up to sign convention, with the pairing of velocities against the
  difference of metrics; solve for component 0.
* `Uniq.estimate`: difference of RHSs controlled by difference in states,
  by this algebra and the tangential Lipschitz bounds at equal height in
  collar coordinates.

Hence actual agreement on a tail. This avoids endpoint regularity of any
derivative of the metric. Among tangential Lipschitz hypotheses only their interior forms
are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar

set_option autoImplicit false

@[expose] public section

noncomputable section
open Collar.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter Asymptotics
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {N X : Mfd 4}

variable {c : Collar X} {e : CoordChart X} {p q : Tangent X} {t : ℝ} {ι : Type*} {l : Filter ι}

/-! ## Phase coordinates -/

def mom (c : Collar X) (e : CoordChart X) (p : Tangent X) : V 4 :=
  c.H e (loc e p) *ᵥ vel e p

def force (c : Collar X) (e : CoordChart X) (p : Tangent X) : V 4 :=
  fun j => bil (fderiv ℝ (c.H e) (loc e p) (Pi.single j 1)) (vel e p) (vel e p) / 2

def phase (c : Collar X) (e : CoordChart X) (p : Tangent X) := (loc e p, c.mom e p)
def phaseV (c : Collar X) (e : CoordChart X) (p : Tangent X) := (vel e p, c.force e p)

namespace Good
variable (h : c.Good)
include h

lemma tendsto_mom (he : IsChart X 1 e) (hp : p.base ∈ c.D) (hb : p.base ∈ e.source)
    {P : ι → Tangent X} (ht : Tendsto P l (𝓝 p)) (hm : ∀ᶠ i in l, (P i).base ∈ c.D) :
    Tendsto (fun i => c.mom e (P i)) l (𝓝 (c.mom e p)) :=
  (h.tendsto_H he hp hb ht.skyBase hm).matrix_mulVec ((continuousAt_vel he hb).tendsto.comp ht)

lemma tendsto_phase (he : IsChart X 1 e) (hp : p.base ∈ c.D) (hb : p.base ∈ e.source)
    {P : ι → Tangent X} (ht : Tendsto P l (𝓝 p)) (hm : ∀ᶠ i in l, (P i).base ∈ c.D) :
    Tendsto (fun i => c.phase e (P i)) l (𝓝 (c.phase e p)) :=
  ((continuousAt_loc hb).tendsto.comp ht).prodMk_nhds (h.tendsto_mom he hp hb ht hm)

lemma phase_inj (he : IsChart X 1 e) (hp : p.base ∈ c.D)
    (hb : p.base ∈ e.source) (hb' : q.base ∈ e.source)
    (heq : c.phase e p = c.phase e q) : p = q := by
  rcases Prod.mk.inj heq with ⟨hl, hm⟩
  refine ext_vel he hb (e.injOn hb hb' hl)
    (mulVec_injective_iff_det_ne.mpr (h.H_Lorentz he hp hb).det_ne ?_)
  rwa [mom, mom, ← hl] at hm

section
variable [ConnectAPI] [Lor.GeoAPI] [CurvatureAPI]

lemma deriv_mom (he : IsChart X 2 e) (hp : p ∈ c.rays) (ht : c.live p t)
    (hb : (c.lift p t).base ∈ e.source) :
    HasDerivAt (fun s => c.mom e (c.lift p s))
      (c.y (c.lift p t)^2 • c.force e (c.lift p t)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  rw [Pi.smul_apply, smul_eq_mul, force, ← mul_div_assoc]
  refine (h.deriv_lift_momentum he hp ht hb _).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually_time h.regular,
    ht.continuousAt_path h.regular (e.open_source.mem_nhds hb)] with s hs hb
  rw [mom, ← bil_single_left]
  exact bil_comm (h.H_Lorentz (he.of_le (by decide)) (h.subset hs.pos_mem) hb).isSymm ..

lemma deriv_phase (he : IsChart X 2 e) (hp : p ∈ c.rays) (ht : c.live p t)
    (hb : (c.lift p t).base ∈ e.source) :
    HasDerivAt (fun s => c.phase e (c.lift p s))
      (c.y (c.lift p t)^2 • c.phaseV e (c.lift p t)) t :=
  (h.deriv_loc_lift (he.of_le (by decide)) ht hb).prodMk (h.deriv_mom he hp ht hb)

end

lemma phaseV_bound (he : c.Chart q.base e) (hq : c.Target q) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ p in 𝓝 q, p.base ∈ c.P → √(c.y p) * ‖c.phaseV e p‖ ≤ C := by
  obtain ⟨f, _, hf, heq⟩ := he.ratio
  obtain ⟨D, hD⟩ := he.bound
  let F := √(f q.base) + 1
  let B := ‖vel e q‖ + 1
  have hF : 0 < F := by unfold F; positivity
  have hB : 0 < B := by unfold B; positivity
  have hf' : ∀ᶠ p in 𝓝 q, √(f p.base) < F :=
    Tangent.continuous_base.continuousAt.tendsto.eventually
      (hf.continuousAt.tendsto.sqrt.eventually (gt_mem_nhds (lt_add_one _)))
  have hy : √(c.y q) < 1 := by rw [y, h.zero hq.face, Real.sqrt_zero]; exact zero_lt_one
  refine ⟨max B (16 * (F * |D|) * B * B / 2), hB.le.trans (le_max_left ..), ?_⟩
  filter_upwards [hf', (h.cont_y hq.mem.1).tendsto.sqrt.eventually (gt_mem_nhds hy),
    Tangent.continuous_base.continuousAt.tendsto.eventually (heq.and he.side),
    (continuousAt_loc he.source).tendsto.eventually hD,
    (continuousAt_vel he.one he.source).tendsto.norm.eventually
      (gt_mem_nhds (lt_add_one _))] with p hf hy ha hD hv hp
  have hv : ‖vel e p‖ ≤ B := hv.le
  rw [phaseV, Prod.norm_mk, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  refine max_le_max (by rarith [hv, hy.le * (norm_nonneg (vel e p))]) ?_
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr (h.y_pos hp))]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let A := fderiv ℝ (c.H e) (loc e p) (Pi.single j 1)
  have hz := ha.2.2.mp hp
  have bd : √(e p.base 0) * ‖A‖ ≤ D := by
    simpa only [Pi.norm_single, norm_one, mul_one] using hD hz (Pi.single j 1)
  have b : √(c.y p) * ‖A‖ ≤ F * |D| := by
    rw [y, ha.1, Real.sqrt_mul hz.le, mul_comm _ (Real.sqrt _), mul_assoc]
    exact mul_le_mul hf.le (bd.trans (le_abs_self _)) (by positivity) hF.le
  rw [le_div_iff₀' (Real.sqrt_pos.mpr (h.y_pos hp)), force, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ 16 * (√(c.y p) * ‖A‖) * ‖vel e p‖ * ‖vel e p‖ := by
      have h' := abs_bil_le A (vel e p) (vel e p)
      norm_num at h'
      change √(c.y p) * |bil A _ _| ≤ _
      rarith [Real.sqrt_nonneg (c.y p) * h']
    _ ≤ _ := by gcongr

end Good

/-! ## Trapping -/

lemma variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} (f' : ℝ → E) (g' : ℝ → ℝ) {s t : ℝ}
    (hst : s ≤ t) (hf : ∀ u ∈ Icc s t, HasDerivAt f (f' u) u)
    (hg : ∀ u ∈ Icc s t, HasDerivAt g (g' u) u) (hb : ∀ u ∈ Icc s t, ‖f' u‖ ≤ g' u) :
    dist (f t) (f s) ≤ g t - g s := by
  have h₁ (u) (hu : u ∈ Icc s t) := (hf u hu).sub_const (f s)
  have h₂ (u) (hu : u ∈ Icc s t) := (hg u hu).sub_const (g s)
  rw [dist_eq_norm]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun _ hu => (h₁ _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => (h₁ _ (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simp)
    (fun _ hu => (h₂ _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => (h₂ _ (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun _ hu => hb _ (Ico_subset_Icc_self hu)) (right_mem_Icc.mpr hst)

/-- Trapping to the future, and to some section in the past. -/
structure Trap (c : Collar X) (K U : Set (Tangent X)) (m δ : ℝ) : Prop where
  compact : IsCompact K
  sky : K ⊆ c.sky
  pos : 0 < m
  neg : ∀ z ∈ K, m ≤ -c.dy z
  future : ∀ p ∈ c.rays, c.lift p 0 ∈ U →
    ∀ t : ℝ, 0 ≤ t → c.live p t ∧ c.lift p t ∈ K
  section_pos : 0 < δ
  past : ∀ p ∈ c.rays, c.lift p 0 ∈ U →
    ∃ t ≤ 0, c.live p t ∧ c.lift p t ∈ K ∧ δ ≤ c.y (c.lift p t)

namespace Good
variable (h : c.Good) [Lor.GeoAPI]
include h

lemma deriv_inv_y (ht : c.live p t) :
    HasDerivAt (fun u => (c.y (c.lift p u))⁻¹) (-c.dy (c.lift p t)) t := by
  have hy : c.y (c.lift p t) ≠ 0 := (h.y_pos ht.pos_mem).ne'
  have hd := (h.deriv_y_lift ht).inv hy
  rwa [neg_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hy)] at hd

lemma climb {s t m : ℝ} (hst : s ≤ t)
    (hseg : ∀ u ∈ Icc s t, c.live p u ∧ m ≤ -c.dy (c.lift p u)) :
    m * (t - s) ≤ (c.y (c.lift p t))⁻¹ - (c.y (c.lift p s))⁻¹ := by
  obtain ⟨u, hu, he⟩ := mvt_le _ (fun r => -c.dy (c.lift p r)) hst
    (fun u hu => h.deriv_inv_y (hseg _ hu).1)
  rw [he]
  exact mul_le_mul_of_nonneg_right (hseg _ hu).2 (sub_nonneg.mpr hst)

variable [ConnectAPI] [CurvatureAPI]

private lemma travel (he : IsChart X 2 e) (hp : p ∈ c.rays) {s t C : ℝ} (hst : s ≤ t) (hC : 0 ≤ C)
    (hl : ∀ u ∈ Icc s t, c.live p u)
    (hb : ∀ u ∈ Icc s t,
      let z := c.lift p u
      z.base ∈ e.source ∧ 2 * (√(c.y z) * ‖c.phaseV e z‖) ≤ C * -c.dy z) :
    dist (c.phase e (c.lift p t)) (c.phase e (c.lift p s)) ≤ C * √(c.y (c.lift p s)) := by
  let z := c.lift p
  let y u := c.y (z u)
  have hy (u) (hu : u ∈ Icc s t) : 0 < y u := h.y_pos (hl u hu).pos_mem
  calc
    _ ≤ -C * √(y t) - (-C * √(y s)) := by
      refine variation (f := fun u => c.phase e (z u)) (g := fun u => -C * √(y u))
        (fun u => y u ^ 2 • c.phaseV e (z u))
        (fun u => -C * ((y u ^ 2 * c.dy (z u)) / (2 * √(y u)))) hst
        (fun _ hu => h.deriv_phase he hp (hl _ hu) (hb _ hu).1)
        (fun _ hu => ((h.deriv_y_lift (hl _ hu)).sqrt (hy _ hu).ne').const_mul _) ?_
      intro u hu
      have hpos := hy u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hpos), ← mul_div_assoc,
        le_div_iff₀ (by positivity)]
      rarith [(hb u hu).2 * sq_nonneg (y u)]
    _ ≤ _ := by rarith [hC * Real.sqrt_nonneg (y t)]

omit [ConnectAPI] [CurvatureAPI] in
private lemma trap_boot {K : Set (Tangent X)} (hK : IsCompact K) (hk : K ⊆ c.sky)
    (hp : p ∈ c.rays) (h0 : c.lift p 0 ∈ K) (T : ℝ)
    (step : ∀ t ∈ uIcc 0 T, (∀ s ∈ uIcc 0 t, c.live p s ∧ c.lift p s ∈ K) →
      K ∈ 𝓝[c.sky] (c.lift p t)) :
    ∀ t ∈ uIcc 0 T, c.live p t ∧ c.lift p t ∈ K := by
  have hc : ContinuousOn (fun z => c.y z * c.dy z) K := fun z hz =>
    ((h.cont_y (hk hz).1).tendsto.mono_left nhdsWithin_le_nhds).mul
      (h.tendsto_dy (hk hz).1 (tendsto_id.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun _ hz => (hk hz).1))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine h.bootstrap hK c.lower (fun _ hz => (h.cont_lower (hk hz).1).continuousWithinAt)
    (fun _ hz => (hk hz).1) (c.lift p)
    (fun _ ht => h.tendsto_lift ht tendsto_const_nhds tendsto_id)
    (fun _ ht => h.lower_lift ht) (C := C) ?_ (h.live_zero hp) h0 T ?_
  · intro t ht hm
    change |c.dy (c.go p t) / c.y (c.lift p t)| ≤ C
    rw [← h.lower_lift ht, lower, dy_smul, sq, mul_assoc, mul_div_cancel_left₀]
    · exact hC _ hm
    · exact (h.y_pos ht.pos_mem).ne'
  · intro t ht hs
    have hl := (hs _ right_mem_uIcc).1
    exact (tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_lift hl tendsto_const_nhds tendsto_id,
      (hl.eventually_time h.regular).mono (fun _ hl => h.rays_sky (h.lift_mem hp hl))⟩)
      (step t ht hs)

omit [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] in
private lemma trap_sep (he : IsChart X 1 e) {K : Set (Tangent X)}
    (hK : IsCompact K) (hk : K ⊆ c.sky) (hb : ∀ z ∈ K, z.base ∈ e.source)
    (hq : q ∈ K) (hq' : K ∈ 𝓝[c.sky] q) :
    ∃ r > 0, ∀ z ∈ K, dist (c.phase e z) (c.phase e q) < r → K ∈ 𝓝[c.sky] z := by
  obtain ⟨W, hw, hqw, hsub⟩ := mem_nhdsWithin.mp hq'
  have hc : ContinuousOn (c.phase e) K := fun z hz =>
    h.tendsto_phase he (hk hz).1 (hb z hz) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hz => (hk hz).1)
  have hC := ((hK.diff hw).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hn : c.phase e q ∈ (c.phase e '' (K \ W))ᶜ := by
    rintro ⟨z, ⟨hz, hn⟩, heq⟩
    exact hn ((h.phase_inj he (hk hz).1 (hb z hz) (hb q hq) heq).symm ▸ hqw)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hC.isOpen_compl.mem_nhds hn)
  refine ⟨r, hr, fun z hz hd => mem_nhdsWithin.mpr ⟨W, hw, ?_, hsub⟩⟩
  exact by_contra fun hn => hball hd ⟨z, ⟨hz, hn⟩, rfl⟩

private lemma trapping (he : IsChart X 2 e) {K : Set (Tangent X)}
    (hK : IsCompact K) (hk : K ⊆ c.sky) (hb : ∀ z ∈ K, z.base ∈ e.source)
    (hq : c.Target q) (hq' : K ∈ 𝓝[c.sky] q)
    {m C : ℝ} (hm : 0 < m) (hn : ∀ z ∈ K, m ≤ -c.dy z)
    (hC : 0 ≤ C) (hd : ∀ z ∈ K, z.base ∈ c.P →
      2 * (√(c.y z) * ‖c.phaseV e z‖) ≤ C * -c.dy z) :
    ∃ U ∈ 𝓝[c.sky] q, ∃ δ, c.Trap K U m δ := by
  have hqk := mem_of_mem_nhdsWithin hq.mem hq'
  have he1 := he.of_le (show 1 ≤ (2 : ℕ∞ω) by decide)
  obtain ⟨r, hr, hsep⟩ := h.trap_sep he1 hK hk hb hqk hq'
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ C * √δ < r/2 := by
    have t := (tendsto_id (x := 𝓝 (0:ℝ))).sqrt.const_mul C
    rw [Real.sqrt_zero, mul_zero] at t
    exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and
      ((t.eventually (gt_mem_nhds (half_pos hr))).filter_mono nhdsWithin_le_nhds)).exists
  let d (z : Tangent X) := dist (c.phase e z) (c.phase e q)
  let U := {z | z ∈ K ∧ d z < r/2 ∧ c.y z < δ}
  have hU : U ∈ 𝓝[c.sky] q := by
    have ht := h.tendsto_phase he1 hq.mem.1 (hb q hqk)
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := c.sky)))
      (eventually_mem_nhdsWithin.mono fun _ hz => hz.1)
    have hy := h.cont_y hq.mem.1
    have hyq : c.y q < δ := by rw [y, h.zero hq.face]; exact hδ
    filter_upwards [hq', ht (Metric.ball_mem_nhds _ (half_pos hr)),
      mem_nhdsWithin_of_mem_nhds (hy (gt_mem_nhds hyq))] with z hz hd hy
    exact ⟨hz, hd, hy⟩
  have short {p : Tangent X} (hp : p ∈ c.rays) {s t} (hst : s ≤ t)
      (hs : ∀ u ∈ Icc s t, c.live p u ∧ c.lift p u ∈ K)
      (hy : c.y (c.lift p s) < δ) :
      dist (c.phase e (c.lift p t)) (c.phase e (c.lift p s)) < r/2 :=
    (h.travel he hp hst hC (fun _ hu => (hs _ hu).1)
      (fun _ hu => ⟨hb _ (hs _ hu).2, hd _ (hs _ hu).2 (hs _ hu).1.pos_mem⟩)).trans_lt
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.le) hC).trans_lt hδ')
  have sep {z z₀} (hz : z ∈ K) (hz₀ : z₀ ∈ U)
      (hs : dist (c.phase e z) (c.phase e z₀) < r/2) : K ∈ 𝓝[c.sky] z :=
    hsep z hz ((dist_triangle ..).trans_lt (add_halves r ▸ add_lt_add hs hz₀.2.1))
  refine ⟨U, hU, δ, hK, hk, hm, hn, ?_, hδ, ?_⟩
  · intro p hp hz T hT
    refine h.trap_boot hK hk hp hz.1 T ?_ _ right_mem_uIcc
    intro t ht hs
    apply sep (hs _ right_mem_uIcc).2 hz
    rw [uIcc_of_le hT] at ht
    rw [uIcc_of_le ht.1] at hs
    exact short hp ht.1 hs hz.2.2
  · intro p hp hz
    by_contra! hc
    let y t := c.y (c.lift p t)
    let T := -((y 0)⁻¹ / m)
    have hT : T ≤ 0 := by
      have hpos : 0 < y 0 := h.y_pos (h.live_zero hp).pos_mem
      exact neg_nonpos.mpr (by positivity)
    have seg : ∀ u ∈ uIcc 0 T, c.live p u ∧ c.lift p u ∈ K := by
      refine h.trap_boot hK hk hp hz.1 T ?_
      intro t ht hs
      obtain ⟨hl, hmem⟩ := hs _ right_mem_uIcc
      apply sep hmem hz
      rw [uIcc_of_ge hT] at ht
      rw [uIcc_of_ge ht.2] at hs
      rw [dist_comm]
      exact short hp ht.2 hs (hc t ht.2 hl hmem)
    have hyT : 0 < (y T)⁻¹ := inv_pos.mpr (h.y_pos (seg _ right_mem_uIcc).1.pos_mem)
    rw [uIcc_of_ge hT] at seg
    have hle : m * (0 - T) ≤ (y 0)⁻¹ - (y T)⁻¹ :=
      h.climb hT (fun _ hu => ⟨(seg _ hu).1, hn _ (seg _ hu).2⟩)
    rw [show m * (0 - T) = (y 0)⁻¹ by
      unfold T; rw [zero_sub, neg_neg, mul_div_cancel₀ _ hm.ne']] at hle
    exact (sub_lt_self _ hyT).not_ge hle

lemma trap (hq : c.Target q) {S : Set (Tangent X)} (hS : S ∈ 𝓝[c.sky] q) :
    ∃ K ⊆ S, ∃ U ∈ 𝓝[c.sky] q, ∃ m δ, c.Trap K U m δ := by
  obtain ⟨e, he⟩ := h.chart _ hq.face
  obtain ⟨B, hB, hd⟩ := h.phaseV_bound he hq
  obtain ⟨m, hm, hm'⟩ := exists_between (neg_pos.mpr hq.neg)
  let C := 2 * B / m
  have hC : 0 ≤ C := by unfold C; positivity
  have t := h.tendsto_dy hq.mem.1 (tendsto_id.mono_left (nhdsWithin_le_nhds (s := c.sky)))
    (eventually_mem_nhdsWithin.mono fun _ hz => hz.1)
  have hu := (Tangent.continuous_base.continuousAt.tendsto.eventually
    (e.open_source.eventually_mem he.source)).and hd
  have := h.locCompact
  obtain ⟨K, hqk, hK, hk, hsub⟩ := compact_near (h.sky_closed_near hq.mem)
    (inter_mem hS (inter_mem (mem_nhdsWithin_of_mem_nhds hu)
      (t.neg.eventually (lt_mem_nhds hm'))))
  have hn : ∀ z ∈ K, m ≤ -c.dy z := fun _ hz => le_of_lt (hsub hz).2.2
  have hd' : ∀ z ∈ K, z.base ∈ c.P →
      2 * (√(c.y z) * ‖c.phaseV e z‖) ≤ C * -c.dy z := by
    intro z hz hp
    apply le_trans _ (mul_le_mul_of_nonneg_left (hn z hz) hC)
    rw [show C * m = 2 * B from div_mul_cancel₀ _ hm.ne']
    exact mul_le_mul_of_nonneg_left ((hsub hz).2.1.2 hp) (by norm_num)
  obtain ⟨U, hU, δ, htrap⟩ := h.trapping he.chart hK hk
    (fun _ hz => (hsub hz).2.1.1) hq hqk hm hn hC hd'
  exact ⟨K, fun _ hz => (hsub hz).1, U, hU, m, δ, htrap⟩

end Good

/-! ## Transverse rays -/

structure Blaze (c : Collar X) (p q : Tangent X) : Prop where
  ray : p ∈ c.rays
  live : ∀ ⦃t : ℝ⦄, 0 ≤ t → c.live p t
  target : c.Target q
  tendsto : Tendsto (c.lift p) atTop (𝓝 q)

namespace Blaze

lemma unique (hp : c.Blaze p q) {q'} (hp' : c.Blaze p q') : q = q' :=
  tendsto_nhds_unique hp.tendsto hp'.tendsto

lemma pos_lim (hp : c.Blaze p q) : Tendsto (c.g.pos c.P p) atTop (𝓝 q.base) :=
  hp.tendsto.skyBase

variable [Lor.GeoAPI]

lemma tendsto_sky (hp : c.Blaze p q) (h : c.Good) :
    Tendsto (c.lift p) atTop (𝓝[c.sky] q) :=
  tendsto_nhdsWithin_iff.mpr ⟨hp.tendsto, (eventually_ge_atTop 0).mono
    (fun _ ht => h.rays_sky (h.lift_mem hp.ray (hp.live ht)))⟩

omit [Lor.GeoAPI] in
lemma make (hr : p ∈ c.rays) (hl : ∀ᶠ t in atTop, c.live p t)
    (hq : c.Target q) (ht : Tendsto (c.lift p) atTop (𝓝 q)) :
    c.Blaze p q := by
  refine ⟨hr, ?_, hq, ht⟩
  intro s hs
  obtain ⟨t, hl, hst⟩ := (hl.and (eventually_ge_atTop s)).exists
  exact hl.of_mem (mem_uIcc_of_le hs hst)

lemma shift (hp : c.Blaze p q) (h : c.Good) (ht : c.live p t) :
    c.Blaze (c.go p t) q := by
  have tsum : Tendsto (fun s => t + s) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hl : ∀ᶠ s in atTop, c.live (c.go p t) s :=
    (tsum.eventually (eventually_ge_atTop 0)).mono (fun _ hs => (ht.add_iff h.regular).mp (hp.live hs))
  exact make (h.go_mem hp.ray ht) hl hp.target ((hp.tendsto.comp tsum).congr'
    (hl.mono fun _ hs => h.lift_add ht hs))

lemma unshift (hp : c.Blaze (c.go p t) q) (h : c.Good) (ht : c.live p t) :
    c.Blaze p q := by
  have b := hp.shift h (ht.back h.regular)
  rwa [go, ht.flow_back h.regular] at b

end Blaze

namespace Trap

variable [Lor.GeoAPI] {K U : Set (Tangent X)} {m δ : ℝ}

lemma entry (k : c.Trap K U m δ) (h : c.Good)
    (hp : p ∈ c.rays) (ht : c.live p t) (hu : c.lift p t ∈ U)
    {s} (hs : t ≤ s) : c.live p s ∧ c.lift p s ∈ K := by
  have hu' : c.lift (c.go p t) 0 ∈ U := by rw [lift, go, Lor.flow_zero]; exact hu
  obtain ⟨hl, hm⟩ := k.future _ (h.go_mem hp ht) hu' _ (sub_nonneg.mpr hs)
  rw [← add_sub_cancel t s]
  exact ⟨ht.add h.regular hl, (h.lift_add ht hl).symm ▸ hm⟩

variable [ConnectAPI] [CurvatureAPI]

lemma blaze_zero (k : c.Trap K U m δ) (h : c.Good)
    (hp : p ∈ c.rays) (hu : c.lift p 0 ∈ U) :
    ∃ q ∈ K, c.Blaze p q := by
  have hf := k.future _ hp hu
  let y t := c.y (c.lift p t)
  have ty : Tendsto y atTop (𝓝 0) := by
    have hi : Tendsto (fun t => (y t)⁻¹) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop k.pos)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have b := h.climb ht (fun _ hs => ⟨(hf _ hs.1).1, k.neg _ (hf _ hs.1).2⟩)
      rw [sub_zero] at b
      exact b.trans (sub_le_self _ (inv_pos.mpr (h.y_pos (hf _ le_rfl).1.pos_mem)).le)
    exact hi.inv_tendsto_atTop.congr (fun _ => inv_inv _)
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have hu : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have hf' : ∀ᶠ t in (u : Filter ℝ), c.live p t ∧ c.lift p t ∈ K :=
    ((eventually_ge_atTop 0).filter_mono hu).mono hf
  obtain ⟨q, hq, tq⟩ := compact_lim k.compact (hf'.mono fun _ ht => ht.2)
  have hs := k.sky hq
  have hyq := tendsto_nhds_unique ((h.cont_y hs.1).tendsto.comp tq) (ty.mono_left hu)
  have hq' : c.Target q :=
    ⟨h.face_zero hs.1 hyq, hs.2, neg_pos.mp (k.pos.trans_le (k.neg _ hq))⟩
  refine ⟨q, hq, hp, fun t ht => (hf _ ht).1, hq', ?_⟩
  have tq' := tendsto_nhdsWithin_iff.mpr ⟨tq, hf'.mono fun _ ht => k.sky ht.2⟩
  intro S hS
  obtain ⟨_, hs, U', hu, _, _, k'⟩ := h.trap hq' (mem_nhdsWithin_of_mem_nhds hS)
  obtain ⟨t, hut, ht, _⟩ := (tq'.eventually hu |>.and hf').exists
  exact (eventually_ge_atTop t).mono (fun _ hs' => hs (k'.entry h hp ht hut hs').2)

lemma blaze (k : c.Trap K U m δ) (h : c.Good)
    (hp : p ∈ c.rays) (ht : c.live p t) (hu : c.lift p t ∈ U) :
    ∃ q ∈ K, c.Blaze p q := by
  have hu' : c.lift (c.go p t) 0 ∈ U := by rw [lift, go, Lor.flow_zero]; exact hu
  obtain ⟨q, hq, hb⟩ := k.blaze_zero h (h.go_mem hp ht) hu'
  exact ⟨q, hq, hb.unshift h ht⟩

end Trap

/-! ## Stability -/

namespace Blaze
variable [ConnectAPI] [Lor.GeoAPI] [CurvatureAPI]

lemma stable (hp : c.Blaze p q) (h : c.Good)
    {S : Set (Tangent X)} (hS : S ∈ 𝓝[c.sky] q) :
    ∃ T, ∀ᶠ r in 𝓝[c.rays] p,
      (∃ q' ∈ S, c.Blaze r q') ∧ ∀ t, T ≤ t → c.lift r t ∈ S := by
  obtain ⟨_, hs, U, hu, _, _, k⟩ := h.trap hp.target hS
  obtain ⟨W, hw, hqw, hw'⟩ := mem_nhdsWithin.mp hu
  obtain ⟨T, hT, hwT⟩ := ((eventually_ge_atTop 0).and
    (hp.tendsto.eventually (hw.eventually_mem hqw))).exists
  refine ⟨T, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(hp.live hT).eventually_phase h.regular,
    h.tendsto_lift (hp.live hT) tendsto_id tendsto_const_nhds
      (hw.mem_nhds hwT)] with r hl hw hr
  have hu := hw' ⟨hw, h.rays_sky (h.lift_mem hr hl)⟩
  obtain ⟨q', hq', b⟩ := k.blaze h hr hl hu
  exact ⟨⟨q', hs hq', b⟩, fun _ ht => hs (k.entry h hr hl hu ht).2⟩

lemma eventually_blaze (hp : c.Blaze p q) (h : c.Good) :
    ∀ᶠ r in 𝓝[c.rays] p, ∃ q', c.Blaze r q' := by
  obtain ⟨_, he⟩ := hp.stable h univ_mem
  exact he.mono fun _ ⟨⟨q', _, b⟩, _⟩ => ⟨q', b⟩

lemma joint (hp : c.Blaze p q) (h : c.Good)
    {P : ι → Tangent X} {T : ι → ℝ}
    (hP : Tendsto P l (𝓝[c.rays] p)) (hT : Tendsto T l atTop) :
    Tendsto (fun i => c.lift (P i) (T i)) l (𝓝 q) := by
  intro S hS
  obtain ⟨t, he⟩ := hp.stable h (mem_nhdsWithin_of_mem_nhds hS)
  exact ((hP.eventually he).and (hT.eventually (eventually_ge_atTop t))).mono
    fun _ hi => hi.1.2 _ hi.2

lemma face_limit (hp : c.Blaze p q) (h : c.Good)
    {P Q : ι → Tangent X} (hP : Tendsto P l (𝓝 p))
    (he : ∀ᶠ i in l, c.Blaze (P i) (Q i)) :
    Tendsto Q l (𝓝 q) := by
  intro S hS
  obtain ⟨_, hn⟩ := hp.stable h (mem_nhdsWithin_of_mem_nhds hS)
  have hP' := tendsto_nhdsWithin_iff.mpr ⟨hP, he.mono fun _ hi => hi.ray⟩
  exact (he.and (hP'.eventually hn)).mono fun _ ⟨b, ⟨_, hs, b'⟩, _⟩ => b'.unique b ▸ hs

lemma rate (hp : c.Blaze p q) (h : c.Good)
    {P : ι → Tangent X} {T : ι → ℝ}
    (hP : Tendsto P l (𝓝[c.rays] p)) (hT : Tendsto T l atTop) :
    Tendsto (fun i => T i * c.y (c.lift (P i) (T i))) l (𝓝 (-c.dy q)⁻¹) := by
  let f p t := (c.y (c.lift p t))⁻¹
  suffices ht : Tendsto (fun i => f (P i) (T i) / T i) l (𝓝 (-c.dy q)) by
    exact (ht.inv₀ (neg_pos.mpr hp.target.neg).ne').congr
      (fun i => by unfold f; rw [inv_div, div_inv_eq_mul])
  intro S hS
  -- S contains d * (1 - r) + s whenever d near -dy and r,s near 0.
  have ht : Tendsto (fun z : ℝ × ℝ × ℝ => z.1 * (1 - z.2.1) + z.2.2)
      (𝓝 (-c.dy q) ×ˢ (𝓝 0 ×ˢ 𝓝 0)) (𝓝 (-c.dy q)) := by
    have hz := tendsto_id (x := 𝓝 (-c.dy q) ×ˢ 𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ))
    simpa only [sub_zero, mul_one, add_zero, Function.comp_def, id_eq] using
      (hz.fst.mul (hz.snd.fst.const_sub 1)).add hz.snd.snd
  obtain ⟨D, hd, U, hu, hs⟩ := mem_prod_iff.mp (mem_map.mp (ht hS))
  have td := h.tendsto_dy hp.target.mem.1 (tendsto_id.mono_left (nhdsWithin_le_nhds (s := c.sky)))
    (eventually_mem_nhdsWithin.mono fun _ hz => hz.1)
  obtain ⟨r, he⟩ := hp.stable h (mem_map.mp (td.neg hd))
  let s := max r 0
  have hl := hp.live (show 0 ≤ s from le_max_right ..)
  have tf : Tendsto (fun i => f (P i) s) l (𝓝 (f p s)) :=
    ((h.cont_y (h.subset hl.pos_mem)).tendsto.comp
      (h.tendsto_go hl (hP.mono_right nhdsWithin_le_nhds) tendsto_const_nhds)).inv₀
        (h.y_pos hl.pos_mem).ne'
  have tu := ((tendsto_const_nhds (x := s)).div_atTop hT).prodMk (tf.div_atTop hT)
  rw [mem_map]
  filter_upwards [hP.eventually he, tu hu, hT.eventually (eventually_gt_atTop s)]
    with i hi hu hTi
  obtain ⟨⟨_, _, b⟩, hlim⟩ := hi
  obtain ⟨w, hw, eq⟩ := mvt_le (f (P i)) (fun t => -c.dy (c.lift (P i) t)) hTi.le
    (fun t ht => h.deriv_inv_y (b.live ((le_max_right ..).trans ht.1)))
  let d := -c.dy (c.lift (P i) w)
  have hd : d ∈ D := hlim w ((le_max_left ..).trans hw.1)
  have eq' : f (P i) (T i) / T i = d * (1 - s / T i) + f (P i) s / T i := by
    have hne := ((le_max_right ..).trans_lt hTi).ne'
    rw [← sub_eq_iff_eq_add, ← sub_div, eq, mul_div_assoc,
      sub_div, div_self hne]
  change f (P i) (T i) / T i ∈ S
  rw [eq']
  exact hs (show (d, s / T i, f (P i) s / T i) ∈ D ×ˢ U from ⟨hd, hu⟩)

end Blaze

/-! ## Covering -/

lemma choose_eventually {A : Type*} {f : ι → A → Prop} [l.NeBot] (h : ∀ᶠ i in l, ∃ a, f i a) :
    ∃ g : ι → A, ∀ᶠ i in l, f i (g i) := by
  obtain ⟨_, a, _⟩ := h.exists
  have : Nonempty A := ⟨a⟩
  exact ⟨fun i => Classical.epsilon (f i), h.mono (fun i hi => Classical.epsilon_spec (p := f i) hi)⟩

namespace Good
variable (h : c.Good) [ConnectAPI] [Lor.GeoAPI] [CurvatureAPI]
include h

private lemma compact_cover (hq : c.Target q) :
    ∃ A : Set (Tangent X), IsCompact A ∧ (∀ p ∈ A, ∃ q', c.Blaze p q') ∧
      ∀ᶠ z in 𝓝[c.rays] q, ∃ a ∈ A ×ˢ Ici 0, c.lift a.1 a.2 = z := by
  obtain ⟨_, _, U₀, hu₀, _, _, k₀⟩ := h.trap hq univ_mem
  obtain ⟨K, hsub, U, hu, _, δ, k⟩ := h.trap hq hu₀
  let S := {z | z ∈ K ∧ δ ≤ c.y z}
  have hs : IsCompact S :=
    k.compact.of_isClosed_subset
      (k.compact.isClosed.isClosed_le continuousOn_const
        (fun _ hz => (h.cont_y (k.sky hz).1).continuousWithinAt))
      (fun _ hz => hz.1)
  refine ⟨c.lower '' S, hs.image_of_continuousOn
    (fun _ hz => (h.cont_lower (k.sky hz.1).1).continuousWithinAt), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hm := k.sky hz.1
    have hb := h.mem_pos hm.1 (k.section_pos.trans_le hz.2)
    have hr : z ∈ c.rays := ⟨hb, (h.light_iff hb).mp hm.2⟩
    have he : c.lift (c.lower z) 0 ∈ U₀ := by rw [h.lift_lower hb]; exact hsub hz.1
    obtain ⟨_, _, b⟩ := k₀.blaze_zero h (h.lower_mem hr) he
    exact ⟨_, b⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ h.rays_sky hu] with z hz hu
    obtain ⟨t, ht, hl, hm, hd⟩ := k.past _ (h.lower_mem hz) (by rwa [h.lift_lower hz.1])
    refine ⟨(c.go (c.lower z) t, 0 - t), ⟨⟨_, ⟨hm, hd⟩, h.lower_lift hl⟩, sub_nonneg.mpr ht⟩, ?_⟩
    exact (h.lift_sub hl hl.zero).trans (h.lift_lower hz.1)

private lemma compact_visit {A : Set (Tangent X)} (hA : IsCompact A)
    (ha : ∀ p ∈ A, ∃ q, c.Blaze p q) (hq : q.base ∉ c.P)
    (u : Ultrafilter (Tangent X)) (tu : (u : Filter _) ≤ 𝓝 q)
    (he : ∀ᶠ z in u, ∃ a ∈ A ×ˢ Ici 0, c.lift a.1 a.2 = z) :
    ∃ r ∈ A, c.Blaze r q ∧
      ∃ (R : Tangent X → Tangent X) (T : Tangent X → ℝ),
        Tendsto R u (𝓝[c.rays] r) ∧ Tendsto T u atTop ∧
        ∀ᶠ z in u, c.live (R z) (T z) ∧ c.lift (R z) (T z) = z := by
  obtain ⟨a, he⟩ := choose_eventually he
  let R z := (a z).1
  let T z := (a z).2
  obtain ⟨r, hr, tr⟩ := compact_lim hA (x := R) (he.mono fun _ hz => hz.1.1)
  obtain ⟨q', b⟩ := ha _ hr
  have ev : ∀ᶠ z in u, R z ∈ c.rays ∧ c.live (R z) (T z) ∧ c.lift (R z) (T z) = z := by
    filter_upwards [he] with z hz
    obtain ⟨_, b'⟩ := ha _ hz.1.1
    exact ⟨b'.ray, b'.live hz.1.2, hz.2⟩
  have tz : Tendsto (fun z => c.lift (R z) (T z)) u (𝓝 q) :=
    (tendsto_id.mono_left tu).congr' (ev.mono fun _ hz => hz.2.2.symm)
  have tT : Tendsto T u atTop := by
    apply tendsto_atTop.2
    intro s
    by_contra! hn
    have hb : ∀ᶠ z in u, T z ∈ Icc 0 s := by
      filter_upwards [he, hn] with z he hz
      exact ⟨he.1.2, hz.le⟩
    obtain ⟨t, ht, hlim⟩ := compact_lim isCompact_Icc hb
    have hl := b.live ht.1
    apply hq
    rw [tendsto_nhds_unique tz (h.tendsto_lift hl tr hlim)]
    exact hl.pos_mem
  have tr' := tendsto_nhdsWithin_iff.mpr ⟨tr, ev.mono fun _ hz => hz.1⟩
  have eq := tendsto_nhds_unique (b.joint h tr' tT) tz
  exact ⟨r, hr, eq ▸ b, R, T, tr', tT, ev.mono fun _ hz => hz.2⟩

private lemma compact_face (hq : c.Target q) :
    ∃ A, IsCompact A ∧ (∀ p ∈ A, ∃ q, c.Blaze p q) ∧
      ∀ᶠ z in 𝓝[c.sky] q, z.base ∉ c.P → ∃ r ∈ A, c.Blaze r z := by
  obtain ⟨A, hA, ha, he⟩ := h.compact_cover hq
  refine ⟨A, hA, ha, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono nhdsWithin_le_nhds]
    with z hz he hn
  have : (𝓝[c.rays] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (h.rays_dense hz)
  have le := Ultrafilter.of_le (𝓝[c.rays] z)
  obtain ⟨r, hr, b, _⟩ := h.compact_visit hA ha hn _ (le.trans nhdsWithin_le_nhds)
    ((eventually_nhdsWithin_iff.mpr he).filter_mono le)
  exact ⟨r, hr, b⟩

/-- Every transverse datum occurs. -/
lemma cover (hq : c.Target q) : ∃ p, c.Blaze p q := by
  obtain ⟨_, _, _, he⟩ := h.compact_face hq
  obtain ⟨p, _, b⟩ := he.self_of_nhdsWithin hq.mem hq.face.2
  exact ⟨p, b⟩

end Good

/-! ## Pinning -/

/-- Uniqueness for transverse rays by terminal data. -/
def Uniqueness (c : Collar X) :=
  ∀ ⦃p r q⦄, c.Blaze p q → c.Blaze r q → ∃ s, c.live p s ∧ c.go p s = r

namespace Good
variable (h : c.Good) [Lor.GeoAPI]
include h

private lemma shift_to {R : ι → Tangent X} {r : Tangent X} {s : ℝ}
    (tr : Tendsto R l (𝓝[c.rays] r)) (hl : c.live r s) :
    (∀ᶠ i in l, c.live (R i) s) ∧
    Tendsto (fun i => c.go (R i) s) l (𝓝[c.rays] (c.go r s)) := by
  obtain ⟨t, m⟩ := tendsto_nhdsWithin_iff.mp tr
  have he := t.eventually (hl.eventually_phase h.regular)
  exact ⟨he, tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_go hl t tendsto_const_nhds,
    (m.and he).mono fun _ hi => h.go_mem hi.1 hi.2⟩⟩

variable [ConnectAPI] [CurvatureAPI]

/-- Near the endpoint, interior light data are reached from near the launch,
at late times. -/
lemma pin (uniq : c.Uniqueness) (hp : c.Blaze p q) :
    𝓝[c.rays] q ≤ map (Function.uncurry c.lift) (𝓝[c.rays] p ×ˢ atTop) := by
  obtain ⟨A, hA, ha, he⟩ := h.compact_cover hp.target
  intro S hS
  refine ev_ultra (p := fun z => z ∈ S) (fun u hu => ?_)
  obtain ⟨r, _, b, R, T, tr, tT, hev⟩ :=
    h.compact_visit hA ha hp.target.face.2 u (hu.trans nhdsWithin_le_nhds) (he.filter_mono hu)
  obtain ⟨s, hl, eq⟩ := uniq b hp
  obtain ⟨hel, t⟩ := h.shift_to tr hl
  rw [eq] at t
  have tT' : Tendsto (fun z => T z - s) u atTop := tendsto_atTop_add_const_right _ (-s) tT
  filter_upwards [hel, hev, (t.prodMk tT') (mem_map.mp hS)] with z hl hv hz
  change c.lift (c.go (R z) s) (T z - s) ∈ S at hz
  rwa [h.lift_sub hl hv.1, hv.2] at hz

/-- To reach all boundary light data near q from S it suffices
that S is a neighborhood of at least one launch on every ray to q. -/
lemma pin_face_cover (hq : c.Target q) {S : Set (Tangent X)}
    (cover : ∀ r, c.Blaze r q → ∃ s, c.live r s ∧ S ∈ 𝓝[c.rays] (c.go r s)) :
    ∀ᶠ z in 𝓝[c.sky] q, z.base ∉ c.P → ∃ r ∈ S, c.Blaze r z := by
  obtain ⟨A, hA, ha, he⟩ := h.compact_face hq
  refine ev_ultra fun u hu => Ultrafilter.eventually_imp.mpr fun hn => ?_
  obtain ⟨R, he⟩ := choose_eventually (hn.mp (he.filter_mono hu))
  obtain ⟨r, hr, t⟩ := compact_lim hA (he.mono fun _ hz => hz.1)
  obtain ⟨q', b⟩ := ha _ hr
  have eq := tendsto_nhds_unique (b.face_limit h t (Q := id) (he.mono fun _ hz => hz.2))
    (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds))
  subst q'
  obtain ⟨s, hl, hS⟩ := cover _ b
  obtain ⟨hel, t'⟩ := h.shift_to
    (tendsto_nhdsWithin_iff.mpr ⟨t, he.mono fun _ hz => hz.2.ray⟩) hl
  filter_upwards [he, hel, t' hS] with z hz hl hs
  exact ⟨_, hs, hz.2.shift h hl⟩

/-- Near the endpoint, boundary light data are reached from near the launch. -/
lemma pin_face (uniq : c.Uniqueness) (hp : c.Blaze p q) {S : Set (Tangent X)}
    (hS : S ∈ 𝓝[c.rays] p) :
    ∀ᶠ z in 𝓝[c.sky] q, z.base ∉ c.P → ∃ r ∈ S, c.Blaze r z := by
  refine h.pin_face_cover hp.target (fun _ b => ?_)
  obtain ⟨s, hl, eq⟩ := uniq b hp
  exact ⟨s, hl, eq.symm ▸ hS⟩

end Good

/-! ## Asymptotic estimate helpers -/

namespace Est
variable {v w : ι → V 4} {M : ι → Mat 4 4} {d e : ι → ℝ}

abbrev Bd (l : Filter ι) {E : Type*} [Norm E] (f : ι → E) := f =O[l] fun _ => (1 : ℝ)

lemma dot (hv : v =O[l] d) (hw : w =O[l] e) :
    (fun i => v i ⬝ᵥ w i) =O[l] fun i => d i * e i :=
  (IsBigO.of_norm_le (fun i => norm_dotProduct_le (v i) (w i))).trans
    ((hv.norm_left.const_mul_left _).mul hw.norm_left)

lemma mv (hm : M =O[l] d) (hv : v =O[l] e) :
    (fun i => M i *ᵥ v i) =O[l] fun i => d i * e i :=
  (IsBigO.of_norm_le (fun i => norm_mulVec_le (M i) (v i))).trans
    ((hm.norm_left.const_mul_left _).mul hv.norm_left)

section
variable {E : Type*} [Norm E] {f : ι → E}

lemma one_l (h : f =O[l] fun i => 1 * d i) : f =O[l] d := h.congr_right (fun _ => one_mul _)
lemma one_r (h : f =O[l] fun i => d i * 1) : f =O[l] d := h.congr_right (fun _ => mul_one _)

lemma congr (h : f =O[l] d) {g : ι → E} (he : g =ᶠ[l] f) : g =O[l] d :=
  h.congr' he.symm .rfl

end

lemma bil1 (hm : M =O[l] d) (hv : Bd l v) (hw : Bd l w) :
    (fun i => bil (M i) (v i) (w i)) =O[l] d :=
  one_l (dot hv (one_r (mv hm hw)))

lemma bil2 (hm : Bd l M) (hv : v =O[l] d) (hw : Bd l w) :
    (fun i => bil (M i) (v i) (w i)) =O[l] d :=
  one_r (dot hv (one_r (mv hm hw)))

lemma bil3 (hm : Bd l M) (hv : Bd l v) (hw : w =O[l] d) :
    (fun i => bil (M i) (v i) (w i)) =O[l] d :=
  one_l (dot hv (one_l (mv hm hw)))

lemma cancel {f g : ι → ℝ} (h : (fun i => g i * f i) =O[l] d)
    {a : ℝ} (hg : Tendsto g l (𝓝 a)) (ha : a ≠ 0) : f =O[l] d :=
  congr (one_l (((hg.inv₀ ha).isBigO_one ℝ).mul h))
    ((hg.eventually (eventually_ne_nhds ha)).mono fun _ hi => (inv_mul_cancel_left₀ hi _).symm)

end Est

/-! ## Uniqueness: parametrize by collar coordinate -/

private lemma tail_inv (f f' : ℝ → ℝ) (ht : Tendsto f atTop (𝓝 0))
    (he : ∀ᶠ t in atTop, 0 < f t ∧ f' t < 0 ∧ HasDerivAt f (f' t) t) :
    ∃ T, Tendsto T (𝓝[>] (0:ℝ)) atTop ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), f (T s) = s ∧ HasDerivAt T (f' (T s))⁻¹ s := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  have hm : StrictAntiOn f (Ici a) := by
    intro x hx y _ hxy
    obtain ⟨u, hu, eq⟩ := mvt_le f f' hxy.le (fun _ hu => (ha _ (le_trans hx hu.1)).2.2)
    exact sub_neg.mp (eq.symm ▸ mul_neg_of_neg_of_pos (ha _ (le_trans hx hu.1)).2.1 (sub_pos.mpr hxy))
  have ex (s) (hs : s ∈ Ioo 0 (f a)) : ∃ t, a < t ∧ f t = s := by
    obtain ⟨t, ht, hl⟩ := ((eventually_ge_atTop a).and (ht.eventually (gt_mem_nhds hs.1))).exists
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht
      (fun _ hu => (ha _ hu.1).2.2.continuousAt.continuousWithinAt) (show s ∈ Icc _ _ from ⟨hl.le, hs.2.le⟩)
    exact ⟨u, lt_of_le_of_ne hu.1 (fun h => hs.2.ne (h.symm ▸ he.symm)), he⟩
  choose! T hTa hTe using ex
  have hi : Ioo 0 (f a) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (ha _ le_rfl).1
  refine ⟨T, tendsto_atTop.2 (fun b => ?_), ?_⟩
  · have hb := le_max_left a b
    filter_upwards [hi, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (ha _ hb).1)] with s hs hl
    rw [← hTe s hs] at hl
    exact le_trans (le_max_right ..) (le_of_not_gt fun h => hl.not_ge (hm (hTa s hs).le hb h).le)
  filter_upwards [hi] with s hs
  have hv := hTa s hs
  have hd := ha _ hv.le
  have hI := isOpen_Ioo.eventually_mem hs
  refine ⟨hTe _ hs, HasDerivAt.of_local_left_inverse ?_ hd.2.2 hd.2.1.ne (hI.mono hTe)⟩
  apply tendsto_order.2
  constructor
  · intro b hb
    let r := max a b
    have hlt : s < f r :=
      (hTe s hs).symm.trans_lt (hm (le_max_left a b) hv.le (max_lt hv hb))
    filter_upwards [hI, gt_mem_nhds hlt] with s hs hl
    refine lt_of_le_of_lt (le_max_right a b) (lt_of_not_ge fun h => ?_)
    exact hl.not_ge ((hm.antitoneOn (hTa s hs).le (le_max_left a b) h).trans (hTe s hs).le)
  · intro b hb
    have hba := (hv.trans hb).le
    have hlt : f b < s := (hm hv.le hba hb).trans_eq (hTe s hs)
    filter_upwards [hI, lt_mem_nhds hlt] with s hs hl
    exact lt_of_not_ge fun h => hl.not_ge ((hTe s hs).ge.trans (hm.antitoneOn hba (hTa s hs).le h))
namespace Uniq

abbrev start := 𝓝[>] (0 : ℝ)

/-- ODE in the collar parameter. -/
structure Tail (c : Collar X) (e : CoordChart X) (q : Tangent X)
    (r : ℝ → Tangent X) : Prop where
  tends : Tendsto r start (𝓝 q)
  mem : ∀ᶠ t in start, r t ∈ c.rays
  loc_zero : ∀ᶠ t in start, loc e (r t) 0 = t
  deriv : ∀ᶠ t in start, HasDerivAt (fun s => c.phase e (r s))
    ((vel e (r t) 0)⁻¹ • c.phaseV e (r t)) t

lemma tail [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI]
    (h : c.Good) (hp : c.Blaze p q) (he : c.Chart q.base e) :
    ∃ T, Tendsto T start atTop ∧ Tail c e q (fun t => c.lift p (T t)) := by
  let z := c.lift p
  let f t := loc e (z t) 0
  let f' t := c.y (z t)^2 * vel e (z t) 0
  have ht : Tendsto f atTop (𝓝 0) := by
    rw [← he.zero hp.target.face]
    exact tendsto_pi_nhds.mp ((continuousAt_loc he.source).tendsto.comp hp.tendsto) _
  have hl : ∀ᶠ t in atTop, c.live p t := (eventually_ge_atTop 0).mono fun _ ht => hp.live ht
  have hb := hp.tendsto.skyBase.eventually (e.open_source.eventually_mem he.source)
  have hn : ∀ᶠ t in atTop, vel e (z t) 0 < 0 :=
    (tendsto_pi_nhds.mp ((continuousAt_vel he.one he.source).tendsto.comp hp.tendsto) 0).eventually
      (gt_mem_nhds (h.chart_neg hp.target he))
  have hd : ∀ᶠ t in atTop, 0 < f t ∧ f' t < 0 ∧ HasDerivAt f (f' t) t := by
    filter_upwards [hl, hb, hn, hp.tendsto.skyBase.eventually he.side] with t hl hb hn hs
    exact ⟨hs.2.mp hl.pos_mem, mul_neg_of_pos_of_neg (pow_pos (h.y_pos hl.pos_mem) _) hn,
      hasDerivAt_pi.mp (h.deriv_loc_lift he.one hl hb) 0⟩
  obtain ⟨T, tT, heq⟩ := tail_inv _ _ ht hd
  refine ⟨T, tT, hp.tendsto.comp tT, tT.eventually (hl.mono fun _ => h.lift_mem hp.ray),
    heq.mono (fun _ hs => hs.1), ?_⟩
  filter_upwards [heq, tT.eventually hl, tT.eventually hb] with s hs hl hb
  have hd := (h.deriv_phase he.chart hp.ray hl hb).scomp s hs.2
  have hne : c.y (c.lift p (T s)) ^ 2 ≠ 0 := (pow_pos (h.y_pos hl.pos_mem) _).ne'
  dsimp only [f', z] at hd
  rwa [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne, mul_one] at hd

open Est

def trim (u : V 4) : V 3 := fun i => u i.succ

/-- Recovering velocity from reduced momentum. `d` here is an error scale. -/
lemma velocity {M N : ι → Mat 4 4} {u v : ι → V 4} {a : V 4} {g : Mat 4 4} {d : ι → ℝ}
    (tu : Tendsto u l (𝓝 a)) (tv : Tendsto v l (𝓝 a)) (ha : a 0 < 0)
    (tm : Tendsto M l (𝓝 g)) (hg : g.det ≠ 0)
    (he : ∀ᶠ i in l, (M i).det ≠ 0 ∧ (M i).IsSymm ∧
      bil (M i) (u i) (u i) = 0 ∧ bil (N i) (v i) (v i) = 0)
    (hm : (fun i => M i - N i) =O[l] d)
    (hp : (fun i => trim (M i *ᵥ u i - N i *ᵥ v i)) =O[l] d) :
    (fun i => u i - v i) =O[l] d := by
  let z i := u i + v i
  let w i := M i *ᵥ u i - N i *ᵥ v i
  have hdp : (fun i => z i ⬝ᵥ w i) =O[l] d := by
    apply Est.congr (bil1 hm (tu.isBigO_one ℝ) (tv.isBigO_one ℝ))
    filter_upwards [he] with i hi
    unfold z w
    rw [dotProduct_sub, ← bil, ← bil, bil_add_left, bil_add_left, hi.2.2.1, hi.2.2.2,
      zero_add, add_zero, sub_bil, bil_comm hi.2.1 (v i) (u i)]
  have tz : Tendsto z l (𝓝 (a + a)) := tu.add tv
  have hpt (j : Fin 3) : (fun i => w i j.succ) =O[l] d := isBigO_pi.mp hp j
  have hw : w =O[l] d := by
    refine isBigO_pi.mpr (Fin.cases ?_ hpt)
    have ht : (fun i => ∑ j : Fin 3, z i j.succ * w i j.succ) =O[l] d :=
      IsBigO.fun_sum fun j _ => one_l (((tendsto_pi_nhds.mp tz j.succ).isBigO_one ℝ).mul (hpt j))
    refine Est.cancel ?_ (tendsto_pi_nhds.mp tz 0) (add_neg ha ha).ne
    exact (hdp.sub ht).congr_left fun i => by
      rw [dotProduct, Fin.sum_univ_succ, add_sub_cancel_right]
  have hz := hw.sub (one_r (mv hm (tv.isBigO_one ℝ)))
  apply Est.congr (one_l (mv ((tm.matrix_inv hg).isBigO_one ℝ) hz))
  filter_upwards [he] with i hi
  unfold w
  rw [Matrix.sub_mulVec, sub_sub_sub_cancel_right, ← Matrix.mulVec_sub,
    inv_mulVec_mulVec₀ hi.1]

def state (c : Collar X) (e : CoordChart X) (p : Tangent X) :=
  (loc e p, trim (c.mom e p))

def rhs (c : Collar X) (e : CoordChart X) (p : Tangent X) :=
  (vel e p 0)⁻¹ • (vel e p, trim (c.force e p))

variable {r s : ℝ → Tangent X}

lemma Tail.deriv_state (hr : Tail c e q r) :
    ∀ᶠ t in start, HasDerivAt (fun t => state c e (r t)) (rhs c e (r t)) t := by
  filter_upwards [hr.deriv] with t hd
  have hf : HasDerivAt (fun s => (c.phase e (r s)).1) ((vel e (r t) 0)⁻¹ • vel e (r t)) t := hd.fst
  have hs : HasDerivAt (fun s => (c.phase e (r s)).2) ((vel e (r t) 0)⁻¹ • c.force e (r t)) t := hd.snd
  exact hf.prodMk (hasDerivAt_pi.mpr (fun i : Fin 3 => hasDerivAt_pi.mp hs i.succ))

lemma Tail.tendsto_state (hr : Tail c e q r) (h : c.Good) (he : c.Chart q.base e)
    (hq : c.Target q) :
    Tendsto (fun t => state c e (r t)) start (𝓝 (state c e q)) := by
  have hm := h.tendsto_mom he.one hq.mem.1 he.source hr.tends
    (hr.mem.mono fun _ ht => h.subset ht.1)
  exact ((continuousAt_loc he.source).tendsto.comp hr.tends).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hm i.succ)

lemma estimate (h : c.Good) (he : c.Chart q.base e) (hq : c.Target q)
    (ht : Tangential (c.H e) (loc e q))
    (hr : Tail c e q r) (hs : Tail c e q s) :
    let d t := ‖state c e (r t) - state c e (s t)‖
    (fun t => vel e (r t) - vel e (s t)) =O[start] d ∧
    (fun t => rhs c e (r t) - rhs c e (s t)) =O[start] d := by
  intro d
  let x t := loc e (r t)
  let y t := loc e (s t)
  let u t := vel e (r t)
  let v t := vel e (s t)
  let H := c.H e
  have tx : Tendsto x start (𝓝 (loc e q)) := (continuousAt_loc he.source).tendsto.comp hr.tends
  have ty : Tendsto y start (𝓝 (loc e q)) := (continuousAt_loc he.source).tendsto.comp hs.tends
  have tu : Tendsto u start (𝓝 (vel e q)) :=
    (continuousAt_vel he.one he.source).tendsto.comp hr.tends
  have tv : Tendsto v start (𝓝 (vel e q)) :=
    (continuousAt_vel he.one he.source).tendsto.comp hs.tends
  have hx : (fun t => x t - y t) =O[start] d :=
    IsBigO.of_norm_le (fun t => le_max_left ..)
  obtain ⟨U, hU, C, hc⟩ := ht
  have e0 : ∀ᶠ t in start, x t ∈ U ∧ y t ∈ U ∧ 0 < x t 0 ∧ x t 0 = y t 0 := by
    filter_upwards [tx hU, ty hU, hr.loc_zero, hs.loc_zero, self_mem_nhdsWithin]
      with t hx hy ex ey ht
    exact ⟨hx, hy, lt_of_lt_of_eq ht ex.symm, ex.trans ey.symm⟩
  have ev := e0.mono fun t ht => hc _ ht.1 _ ht.2.1 ht.2.2.1 ht.2.2.2
  have hn := h.chart_neg hq he
  have hv : (fun t => u t - v t) =O[start] d := by
    have hm : (fun t => H (x t) - H (y t)) =O[start] d :=
      (IsBigO.of_bound C (ev.mono fun _ ht => ht.1)).trans hx
    have tm := h.tendsto_H he.one hq.mem.1 he.source hr.tends.skyBase
      (hr.mem.mono fun _ ht => h.subset ht.1)
    refine velocity tu tv hn tm (h.H_Lorentz he.one hq.mem.1 he.source).det_ne ?_ hm
      (IsBigO.of_norm_le fun t => le_max_right ..)
    filter_upwards [hr.mem, hs.mem, hr.tends.skyBase (e.open_source.mem_nhds he.source),
      hs.tends.skyBase (e.open_source.mem_nhds he.source)] with t hr hs hb hb'
    have hg := h.H_Lorentz he.one (h.subset hr.1) hb
    exact ⟨hg.det_ne, hg.isSymm, ((h.rays_sky hr).2.inChart he.one hb).null,
      ((h.rays_sky hs).2.inChart he.one hb').null⟩
  refine ⟨hv, ?_⟩
  let F t := trim (c.force e (r t))
  let G t := trim (c.force e (s t))
  have bu := tu.isBigO_one ℝ
  have bv := tv.isBigO_one ℝ
  have hb (j : Fin 3) : Bd start (fun t => F t j) ∧ (fun t => F t j - G t j) =O[start] d := by
    let A t := fderiv ℝ H (x t) (Pi.single j.succ 1)
    let B t := fderiv ℝ H (y t) (Pi.single j.succ 1)
    have e1 : ∀ᶠ t in start, ‖A t‖ ≤ C ∧ ‖A t - B t‖ ≤ C * ‖x t - y t‖ := by
      filter_upwards [ev] with t ht
      simpa only [Pi.norm_single, norm_one, mul_one] using ht.2 (Pi.single j.succ 1) (by simp)
    have ba : Bd start A :=
      IsBigO.of_bound C (e1.mono fun _ ht => by rw [norm_one, mul_one]; exact ht.1)
    have bd : (fun t => A t - B t) =O[start] d :=
      (IsBigO.of_bound C (e1.mono fun _ ht => ht.2)).trans hx
    change Bd start (fun t => bil (A t) (u t) (u t) / 2) ∧
      (fun t => bil (A t) (u t) (u t) / 2 - bil (B t) (v t) (v t) / 2) =O[start] d
    refine ⟨((bil1 ba bu bu).const_mul_left 2⁻¹).congr_left fun _ => by rarith, ?_⟩
    apply ((((bil2 ba hv bu).add (bil3 ba bv hv)).add
      (bil1 bd bv bv)).const_mul_left 2⁻¹).congr_left
    intro t
    rw [bil_sub_left, bil_sub_right, sub_bil]
    rarith
  have h₁ : Bd start (fun t => (u t, F t)) :=
    isBigO_prod_left.mpr ⟨bu, isBigO_pi.mpr (fun j => (hb j).1)⟩
  have h₂ : (fun t => (u t, F t) - (v t, G t)) =O[start] d :=
    isBigO_prod_left.mpr ⟨hv, isBigO_pi.mpr (fun j => (hb j).2)⟩
  have t₀ := tendsto_pi_nhds.mp tu 0
  have t₁ := tendsto_pi_nhds.mp tv 0
  have hi : (fun t => (u t 0)⁻¹ - (v t 0)⁻¹) =O[start] d := by
    refine Est.cancel (Est.cancel ?_ t₀ hn.ne) t₁ hn.ne
    apply Est.congr ((isBigO_pi.mp hv 0).neg_left)
    filter_upwards [t₀.eventually (eventually_ne_nhds hn.ne), t₁.eventually (eventually_ne_nhds hn.ne)]
      with t hu hv
    rw [Pi.sub_apply, mul_sub, mul_sub]
    rarith [(mul_inv_cancel₀ hu) * v t 0, mul_inv_cancel₀ hv * u t 0]
  change (fun t => (u t 0)⁻¹ • (u t, F t) - (v t 0)⁻¹ • (v t, G t)) =O[start] d
  apply ((one_r (hi.smul h₁)).add (one_l (((t₁.inv₀ hn.ne).isBigO_one ℝ).smul h₂))).congr_left
  intro t
  rw [sub_smul, smul_sub, sub_add_sub_cancel]

private lemma gronwall_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hf : Tendsto f start (𝓝 0)) (hg : g =O[start] f)
    (hd : ∀ᶠ t in start, HasDerivAt f (g t) t) :
    ∀ᶠ t in start, f t = 0 := by
  obtain ⟨C, hC, hb⟩ := hg.exists_pos
  obtain ⟨u, hu, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hd.and hb.bound)
  have hlim := hf.norm.const_mul (2:ℝ)
  rw [norm_zero, mul_zero] at hlim
  filter_upwards [Ioc_mem_nhdsGT hu,
    Ioc_mem_nhdsGT (show 0 < (1/2)/C by positivity)] with b hb hbC
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT hb.1] with a ha
  have sub : Icc a b ⊆ Ioc 0 u :=
    fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans hb.2⟩
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.2)
    (f := fun t => ‖f t‖) (fun _ hx => (he (sub hx)).1.continuousAt.norm.continuousWithinAt)
  have bd (x) (hx : x ∈ Ico a b) : ‖g x‖ ≤ C * ‖f z‖ :=
    (he (sub (Ico_subset_Icc_self hx))).2.trans
      (mul_le_mul_of_nonneg_left (hm (Ico_subset_Icc_self hx)) hC.le)
  have hl := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun _ hx => (he (sub hx)).1.hasDerivWithinAt) bd z hz
  have hhalf : (z - a) * C ≤ 1 / 2 :=
    (le_div_iff₀ hC).mp (((sub_le_self z ha.1.le).trans hz.2).trans hbC.2)
  apply le_trans (show ‖f b‖ ≤ ‖f z‖ from hm (right_mem_Icc.mpr ha.2))
  rarith [hl, norm_sub_norm_le (f z) (f a), hhalf * norm_nonneg (f z)]

lemma agree (h : c.Good) (he : c.Chart q.base e) (hq : c.Target q)
    (ht : Tangential (c.H e) (loc e q))
    (hr : Tail c e q r) (hs : Tail c e q s) :
    r =ᶠ[start] s := by
  obtain ⟨hv, hd⟩ := estimate h he hq ht hr hs
  have t := (hr.tendsto_state h he hq).sub (hs.tendsto_state h he hq)
  rw [sub_self] at t
  have hz := gronwall_zero t hd.of_norm_right ((hr.deriv_state.and hs.deriv_state).mono
    fun _ h => h.1.sub h.2)
  obtain ⟨_, _, hv⟩ := hv.of_norm_right.exists_pos
  have hb := e.open_source.mem_nhds he.source
  filter_upwards [hz, hv.bound, hr.tends.skyBase hb, hs.tends.skyBase hb] with t hz hv hr hs
  rw [hz, norm_zero, mul_zero] at hv
  exact ext_vel he.one hr (e.injOn hr hs (congrArg Prod.fst (sub_eq_zero.mp hz)))
    (sub_eq_zero.mp (norm_le_zero_iff.mp hv))

end Uniq

/-- Uniqueness modulo translation in physical affine time, given the terminal
lifted state, on a strong collar. -/
lemma Strong.uniqueness [ConnectAPI] [Lor.GeoAPI] [CurvatureAPI]
    (hc : c.Strong) : c.Uniqueness := by
  intro p r q hp hr
  have h := hc.toGood
  obtain ⟨e, he, ht⟩ := hc.strong _ hp.target.face
  obtain ⟨T, tT, hT⟩ := Uniq.tail h hp he
  obtain ⟨S, tS, hS⟩ := Uniq.tail h hr he
  have heq := Uniq.agree h he hp.target ht hT hS
  obtain ⟨s, heq, ht, hs⟩ := (heq.and ((tT.eventually (eventually_ge_atTop 0)).and
    (tS.eventually (eventually_ge_atTop 0)))).exists
  have ht := hp.live ht
  have hs := hr.live hs
  have heq' : c.go p (T s) = c.go r (S s) := by
    rw [← h.lower_lift ht, ← h.lower_lift hs]
    exact congrArg c.lower heq
  have hl : c.live (c.go p (T s)) (-(S s)) := by rw [heq']; exact hs.back h.regular
  exact ⟨_, ht.add h.regular hl, (ht.flow_add h.regular hl).trans
    (show c.go (c.go p (T s)) (-(S s)) = r by rw [heq']; exact hs.flow_back h.regular)⟩

lemma Blaze.smul [Lor.GeoAPI] (hp : c.Blaze p q) (h : c.Good) {a : ℝ} (ha : 0 < a) :
    c.Blaze (a • p) (a • q) := by
  have hb := hp.target
  have hl (t) (ht : 0 ≤ t) := hp.live (mul_nonneg ha.le ht)
  refine ⟨⟨hp.ray.1, hp.ray.2.smul ha⟩, fun t ht => (hl t ht).smul,
    ⟨hb.face, hb.light.smul ha, ?_⟩, ?_⟩
  · rw [dy_smul]
    exact mul_neg_of_pos_of_neg ha hb.neg
  refine ((hp.tendsto.comp (tendsto_id.const_mul_atTop ha)).const_smul a).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  change a • c.raise _ = c.raise (c.g.flow _ _ _)
  rw [(hl t ht).flow_smul h.regular, raise, raise, smul_comm a]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar
