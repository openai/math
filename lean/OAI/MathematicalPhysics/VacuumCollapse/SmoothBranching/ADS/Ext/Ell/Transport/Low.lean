module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Meridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Twin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Low estimates for vertical transport

The key observation: although the ODE for stress was parametrized
globally (with the integration path potentially crossing the
equator), by reflection symmetry we can price the output at x
entirely in terms of the force along the absolute-height ride
(`Meridian.stop`). On the latter, the weight radius does not decrease,
up to a factor. This is true even outside the integration rectangle:
if a clipped point is very close to the critical ring, clipping was
inactive there (`ride_core`).

Difference estimates for two such rides are then routine: use the Y
bounds for the force and ordinary first derivative estimates for
the connection. The Volterra equation plays well with two-point estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealLinear Ultra.Grow

open Ultra _root_.Filter
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A d : Hy ℝ}

/-! ## Differential equation -/

open Volterra
open scoped unitInterval

variable [CompleteSpace E] {a a' : Hy (ℝ → E →L[ℝ] E)}
  {f f' : Hy (ℝ → E)}

private theorem solve_real {a : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (ha : Continuous a) (hf : Continuous f) {t : ℝ} (ht : t ∈ I) :
    ∃ r ∈ I, ∃ s ∈ I, ‖solve a f t‖ ≤ Real.exp ‖a r‖ * ‖f s‖ := by
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ ha.norm.continuousOn
  obtain ⟨s, hs, hm'⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hf.norm.continuousOn
  refine ⟨_, hr, _, hs, (Volterra.norm_le ha hf (fun _ h => hm h) ht).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)⟩
  simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => ‖f s‖)
    zero_le_one (hf.norm.intervalIntegrable _ _) intervalIntegrable_const (fun _ h => hm' h)

theorem solve_bound (ha : Ev (Continuous a)) (hf : Ev (Continuous f))
    (ha' : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖a t‖ ≲[.base] 1)
    (hf' : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖f t‖ ≲[.base] A)
    {t : Hy ℝ} (ht : Ev (t ∈ I)) : ‖solve a f t‖ ≲[.base] A := by
  have hh := ((ha.and hf).and ht).mono fun ⟨⟨u, v⟩, w⟩ => solve_real u v w
  obtain ⟨r, hr⟩ := ev_exists.mp hh
  obtain ⟨hr, h⟩ := ev_and.mp hr
  obtain ⟨s, hs⟩ := ev_exists.mp h
  obtain ⟨hs, h⟩ := ev_and.mp hs
  refine (nb_le h).trans (.mul_left ?_ (hf' s hs))
  obtain ⟨z, hz⟩ := near_of_nb (x := ‖a r‖) (ha' r hr |>.abs)
  simpa using near_nb (b := .base) (hz.map Real.continuous_exp.continuousAt)

private theorem solve_sub {a a' : ℝ → E →L[ℝ] E} {f f' : ℝ → E}
    (ha : Continuous a) (hf : Continuous f) (ha' : Continuous a') (hf' : Continuous f')
    (t : ℝ) :
    solve a f t - solve a' f' t =
      solve a (fun s => f s - f' s + (a s - a' s) (solve a' f' s)) t := by
  symm
  refine Volterra.eq (v := fun s => solve a f s - solve a' f' s) ha
    ((hf.sub hf').add ((ha.sub ha').clm_apply (Volterra.continuous ha' hf'))) ?_ ?_ t
  · rw [Volterra.zero ha hf, Volterra.zero ha' hf', sub_self]
  · intro s
    apply ((Volterra.deriv ha hf s).fun_sub (Volterra.deriv ha' hf' s)).congr_deriv
    simp only [map_sub, Pi.add_apply, Pi.sub_apply, sub_apply]
    abel

theorem solve_twin (ca : Ev (Continuous a)) (cf : Ev (Continuous f))
    (ca' : Ev (Continuous a')) (cf' : Ev (Continuous f'))
    (ha : ∀ t : Hy ℝ, Ev (t ∈ I) → Twin .base d 1 (a t) (a' t))
    (hf : ∀ t : Hy ℝ, Ev (t ∈ I) → Twin .base d A (f t) (f' t))
    {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    Twin .base d A (solve a f t) (solve a' f' t) := by
  have l t ht := (ha t ht).left
  have r t ht := solve_bound ca' cf' (fun t h => (ha t h).right)
    (fun t h => (hf t h).right) (t := t) ht
  refine ⟨solve_bound ca cf l (fun t h => (hf t h).left) ht, r t ht, ?_⟩
  have h := ((ca.and cf).and (ca'.and cf'))
  refine nb_eq (h.mono fun ⟨⟨u, v⟩, w, z⟩ => solve_sub u v w z t)
    (solve_bound ca (h.mono ?_) l (fun t h => nb_add (hf t h).diff
      (nb_clm (ha t h).gap (r t h))) ht)
  rintro _ ⟨⟨u, v⟩, w, z⟩
  exact (v.sub z).add ((u.sub w).clm_apply (Volterra.continuous w z))

end

open Ax
open scoped unitInterval Real Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-- Center a spacetime point in time. -/
@[expose] def now (x : V 4) : V 4 := tx 0 (sp x)

lemma now_shift (x) : now x = shiftT (-x 0) x := by
  simp [now, shiftT]

lemma norm_now (x) : ‖now x‖ ≤ srad x := by
  simpa [now, norm_tx] using norm_le_rad (sp x)

lemma dist_now (x y) : ‖now x - now y‖ ≤ dist x y := by
  rw [now, now, ← tx_sub, norm_tx, ← sp_sub, dist_eq_norm]
  simpa using norm_sp_le (x - y)

variable {x y : Hy (V 4)} {h A r d : Hy ℝ}

lemma now_bound (hx : Ev (x ∈ belt)) : ‖now x‖ ≲[.base] 1 :=
  (nb_le (hx.mono fun hi => (norm_now _).trans hi.2)).trans (.const _)

lemma twin_now (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt))
    (hd : dist x y ≲[.base] d) :
    Twin .base d 1 (now x) (now y) :=
  ⟨now_bound hx, now_bound hy,
    by simpa using (nb_le (.of_forall (dist_now ..))).trans hd⟩

lemma z_le (x : V 4) : |x 3| ≤ srad x :=
  (norm_le_pi_norm (now x) 3).trans (norm_now x)

lemma radius_max {h : ℝ} (hh : h ∈ Set.Ioc 0 1) {x} (hx : x ∈ belt) : radius h x ≤ 10 := by
  have hh' : h ^ (0.9 : ℝ) ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  unfold radius
  rlinear [hx.1, hx.2, hh', z_le x]

lemma radius_bound (hh : Ev (h ∈ Set.Ioc 0 1)) (hx : Ev (x ∈ belt)) :
    radius h x ≲[.base] 1 :=
  .trans (.of_le ((YCost.rad (hh.mono fun hi => hi.1) x).mono le_of_lt)
    ((hh.and hx).mono fun ⟨hh, hx⟩ => radius_max hh hx)) (.const _)

namespace Meridian

/-- Read data from the absolute-height ride. -/
@[expose] def upper (x : V 4) : Coord := ((proj x).1, |x 3|)

@[expose] def stop (x : V 4) (t : ℝ) : V 4 := base (ride (upper x) t)

lemma stop_ann (x t) : stop x t ∈ sourceAnn := ann _

lemma ride_core {x : V 4} {t : ℝ} (ht : t ∈ I) (hy : stop x t ∈ box) :
    srad (stop x t) = srad x ∧ |x 3| ≤ |stop x t 3| := by
  have hp := base_box hy
  have he : proj (stop x t) = ride (upper x) t := proj_base (core_rect hp)
  refine ⟨same_radius (by rw [he]; rfl), ?_⟩
  change _ ≤ |(proj (stop x t)).2|
  rw [he]
  have hz : 1 + (|x 3| - 1) * t ≤ 0.8 := le_trans (le_abs_self _) hp.2
  have : |x 3| ≤ 1 := by
    by_contra! hx
    rlinear [hz, mul_nonneg (sub_nonneg.mpr hx.le) ht.1]
  refine le_trans ?_ (le_abs_self _)
  change _ ≤ 1 + (|x 3| - 1) * t
  rlinear [mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr this)]

lemma ride_rad {h t : ℝ} (hh : h ∈ Set.Ioc 0 1) {x : V 4}
    (hx : x ∈ belt) (ht : t ∈ I) :
    radius h x ≤ 100 * radius h (stop x t) := by
  by_cases hz : 0.1 ≤ radius h (stop x t)
  · rlinear [hz, radius_max hh hx]
  have hv : 0 < h ^ (0.9 : ℝ) := Real.rpow_pos_of_pos hh.1 _
  have hy : stop x t ∈ box := by
    set y := stop x t
    unfold radius at hz
    have l : 2.9 ≤ srad y := by rlinear [hv, hz]
    have u : srad y ≤ 3.1 := by rlinear [hv, hz]
    change |srad y ^ 2 - 11.5| ≤ 4.9 ∧ |y 3| ≤ 0.8
    rlinear [hv, hz, pow_le_pow_left₀ (by norm_num) l 2, pow_le_pow_left₀ (srad_nonneg _) u 2,
      show (2.9 : ℝ) ^ 2 ≥ 8 by norm_num, show (3.1 : ℝ) ^ 2 ≤ 10 by norm_num]
  obtain ⟨he, hv'⟩ := ride_core ht hy
  unfold radius
  rw [he]
  rlinear [hv, hv']

lemma radius_stop (hh : Ev (h ∈ Set.Ioc 0 1)) (hx : Ev (x ∈ belt))
    {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    radius h x ≲[.base] radius h (stop x t) :=
  .trans (.of_le ((YCost.rad (hh.mono fun hi => hi.1) x).mono le_of_lt)
    (((hh.and hx).and ht).mono fun ⟨⟨hh, hx⟩, ht⟩ => ride_rad hh hx ht))
    (.mul_left (.const _) .rfl)

private lemma twin_proj (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt))
    (hd : dist x y ≲[.base] d) :
    Twin .base d 1 (proj x) (proj y) := by
  simpa only [now_shift, proj_shift] using (twin_now hx hy hd).smooth proj_cd

lemma twin_patch (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt))
    (hd : dist x y ≲[.base] d) :
    Twin .base d 1 (patch x) (patch y) := by
  simpa only [now_shift, patch_shift] using (twin_now hx hy hd).smooth patch_cd

lemma twin_upper (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt))
    (hd : dist x y ≲[.base] d) :
    Twin .base d 1 (upper x) (upper y) :=
  let h := twin_proj hx hy hd
  h.fst.prod h.snd.norm

lemma twin_ride {p q : Hy Coord} (hp : Twin .base d 1 p q)
    {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    Twin .base d 1 (ride p t) (ride q t) :=
  (hp.prod (.same (nb_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)))).smooth ride_cd

variable {g : Hy FieldM} {f : Hy FieldV}

private lemma ride_cont (p : Coord) : Continuous (ride p) :=
  ride_cd.continuous.comp (continuous_const.prodMk continuous_id)

private lemma matrix_cont {g} (hg : Ready g) (p) :
    Continuous fun t => (p.2 - 1) • coeff (feedback g (ride p t)) :=
  (continuous_const (y := p.2 - 1)).smul (hg.matrix_cd.continuous.comp (ride_cont p))

private lemma forcing_cont {g} (hg : Ready g) {f} (hf : SourceV f) (p) :
    Continuous fun t => drive g f (ride p t) :=
  (hg.drive_cd hf.cd).continuous.comp (ride_cont p)

lemma ride_one (p) : ride p 1 = p := by simp [ride]

lemma twin_data (hg : Ev (Ready g)) (hf : Ev (SourceV f)) {p q : Hy Coord}
    (hp : Twin .base d 1 p q)
    (hL : ∀ t : Hy ℝ, Ev (t ∈ I) →
      Twin .base d 1 (feedback g (ride p t)) (feedback g (ride q t)))
    (hF : ∀ t : Hy ℝ, Ev (t ∈ I) →
      Twin .base d A (f (base (ride p t))) (f (base (ride q t)))) :
    Twin .base d A (data g f p) (data g f q) := by
  have hw : Twin .base d 1 (p.2 - 1) (q.2 - 1) := hp.snd.add (.const _)
  have cm (p : Hy Coord) := hg.mono fun hi => matrix_cont hi p
  have cf (p : Hy Coord) := (hg.and hf).mono fun h => forcing_cont h.1 h.2 p
  have eq (p : Hy Coord) := (hg.and hf).mono fun h => h.1.state_eq h.2.cd p
  have ht : Ev ((1 : ℝ) ∈ I) := .of_forall (Set.right_mem_Icc.mpr zero_le_one)
  have h : Twin .base d A (state g f p) (state g f q) :=
    (hw.smul (solve_twin (cm p) (cf p) (cm q) (cf q)
      (fun t ht => hw.smul ((hL t ht).map coeff))
      (fun t ht => ((hL t ht).apply (.prod .zero (hF t ht))).snd) ht)).congr (eq p) (eq q)
  specialize hL 1 ht
  specialize hF 1 ht
  simp only [ride_one] at hL hF
  exact (hL.apply (h.prod hF)).fst.prod h

end Meridian

open Cal EE.Spot Meridian

/-! ## Local geometry cache

For uniform estimates also at fixed (small) physical scale, record
compact control of first jets and non-degeneracies.
-/

abbrev Stamp := Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)

@[expose] def stamp (g : FieldM) (x : V 4) : Stamp := (g x, fderiv ℝ g x)

private def fromPair (p : Stamp) : Lower := LinearMap.toContinuousLinearMap {
  toFun M := fun i => ∑ j, ∑ k, EE.christ p.1 (fun j => p.2 (Pi.single j 1)) i j k * M j k
  map_add' M N := by funext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by funext; simp [mul_left_comm _ c, Finset.mul_sum]
}

def connect (p : Stamp) : Lower := fromPair (p.1⁻¹, p.2)

lemma connect_cd {p : Stamp} (hp : p.1.det ≠ 0) : ContDiffAt ℝ ∞ connect p := by
  have h : ContDiff ℝ ∞ fromPair := by
    refine contDiff_clm_apply_iff.mpr fun M => contDiff_pi.mpr fun i => ?_
    change ContDiff ℝ ∞ (fun p : Stamp =>
      ∑ j, ∑ k, EE.christ p.1 (fun j => p.2 (Pi.single j 1)) i j k * M j k)
    unfold EE.christ
    fun_prop
  exact h.contDiffAt.comp p ((contDiffAt_fst.matrix_inv hp).prodMk contDiffAt_snd)

lemma lower_connect {g : FieldM} {x} (hg : niceM g x) : lower g x = connect (stamp g x) := by
  have e : (fun j => (stamp g x).2 (Pi.single j 1)) = dm g x := by
    ext i j k; exact hg.fderiv_D ..
  refine ContinuousLinearMap.ext fun M => ?_
  funext i
  change _ = ∑ j, ∑ k, EE.christ (g x)⁻¹
    (fun j => (stamp g x).2 (Pi.single j 1)) i j k * M j k
  rw [e]
  rfl

lemma stamp_cd {g : FieldM} {x} (hg : niceM g x) : ContDiffAt ℝ ∞ (stamp g) x :=
  (niceM_real.mp hg).contDiffAt.prodMk ((niceM_real.mp hg).contDiffAt.fderiv_right (by simp))

lemma lower_connect_ev {g : FieldM} {x} (hg : niceM g x) :
    (lower g) =ᶠ[𝓝 x] fun y => connect (stamp g y) :=
  hg.eventually.mono fun _ hy => lower_connect hy

lemma lower_cd {g : FieldM} {x} (hg : IsMetricAt g x) :
    ContDiffAt ℝ ∞ (lower g) x :=
  ((connect_cd (p := stamp g x) hg.det_ne).comp x (stamp_cd hg.nice)).congr_of_eventuallyEq
    (lower_connect_ev hg.nice)

lemma normal_eq_now : normal = now := by funext x i; fin_cases i <;> rfl

lemma now_continuous : Continuous now := by
  simp only [show now = fun x : V 4 => x + (-x 0) • dt from
    funext fun _ => (now_shift _).trans (shiftT_eq_add_smul ..)]
  fun_prop

@[expose] def viable : Set (V 4 × Stamp) :=
  {p | p.2.1.det ≠ 0 ∧ p.1 ⬝ᵥ connect p.2 tt ≠ 0}

lemma viable_open : IsOpen viable := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have h : Continuous (fun p : V 4 × Stamp => p.2.1.det) := by fun_prop
  have k : ContinuousAt (fun p : V 4 × Stamp => p.1 ⬝ᵥ connect p.2 tt) p :=
    have k : ContinuousAt (fun p : V 4 × Stamp => connect p.2 tt) p :=
      ((connect_cd (p := p.2) hp.1).continuousAt.comp
        (f := Prod.snd) (x := p) continuousAt_snd).clm_apply (continuousAt_const (y := tt))
    have h : Continuous (fun p : V 4 × V 4 => p.1 ⬝ᵥ p.2) := by unfold dotProduct; fun_prop
    h.continuousAt.comp (x := p) (f := fun p : V 4 × Stamp => (p.1, connect p.2 tt))
      (continuousAt_fst.prodMk_nhds k)
  exact ((h.continuousAt (x := p)).eventually_ne hp.1).and (k.eventually_ne hp.2)

/-- Uniform first-jet viability throughout belt. -/
structure Fleet (g : Hy FieldM) : Prop where
  body : Ev (Body g)
  cache (x : Hy (V 4)) : Ev (x ∈ belt) → ∃ p ∈ viable, Near (𝓝 p) (now x, stamp g x)

variable {g : Hy FieldM}

namespace Fleet

variable (hg : Fleet g)
include hg

lemma near_stamp (hx : Ev (x ∈ belt)) :
    ∃ p : Stamp, p.1.det ≠ 0 ∧ Near (𝓝 p) (stamp g x) :=
  (hg.cache x hx).elim fun _ h => ⟨_, h.1.1, h.2.map continuousAt_snd⟩

lemma metric (hx : Ev (x ∈ belt)) : Ev (IsMetricAt g x) :=
  (hg.body.and hx).mono fun h => h.1.metric _ h.2

lemma ready : Ev (Ready g) := by
  have h : Ev (∀ x ∈ belt, (now x, stamp g x) ∈ viable) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨p, hp, hp'⟩ := hg.cache x hx
    exact hp'.ev (viable_open.eventually_mem hp)
  refine (hg.body.and h).mono fun ⟨hg, hh⟩ => ⟨hg,
    fun _ hx => lower_cd (hg.metric _ (ann_belt hx)), ?_⟩
  intro x hx
  rw [lower_connect (hg.metric _ (ann_belt hx)).nice, normal_eq_now]
  exact (hh x (ann_belt hx)).2

lemma lower_eq (hx : Ev (x ∈ belt)) : Ev (lower g x = connect (stamp g x)) :=
  (hg.metric hx).mono fun h => lower_connect h.nice

lemma near_feed {p : Hy Coord} (hp : ‖p‖ ≲[.base] 1) :
    ∃ z, ContDiffAt ℝ ∞ feed z ∧ Near (𝓝 z) (base p, lower g (base p)) := by
  obtain ⟨p₀, hp₀⟩ := near_of_nb hp
  have hz : Near (𝓝 (base p₀)) (base p) :=
    hp₀.map base_cd.continuous.continuousAt
  have hx : Ev (base p ∈ belt) := .of_forall (ann_belt (ann _))
  obtain ⟨q, hq, hq'⟩ := hg.cache _ hx
  have he : normal (base p₀) = q.1 := by
    rw [normal_eq_now]
    exact tendsto_nhds_unique (hz.map now_continuous.continuousAt).tendsto
      (hq'.map continuousAt_fst).tendsto
  refine ⟨(base p₀, connect q.2), feed_cd (frame_invertible _ _ (he.symm ▸ hq.2)),
    hz.tendsto.prodMk_nhds ?_⟩
  exact ((hq'.map continuousAt_snd).map (connect_cd hq.1).continuousAt).tendsto.congr'
    (EventuallyEq.symm (hg.lower_eq hx))

end Fleet

structure Calm (h : Hy ℝ) (g : Hy FieldM) : Prop extends Fleet g where
  scales : Ev (h ∈ Set.Ioc 0 1)
  second (x : Hy (V 4)) : Ev (x ∈ belt) →
    ‖fderiv ℝ (stamp g) x‖ ≲[.base] (radius h x)⁻¹

lemma srad_gap (x y : Hy (V 4)) :
    srad x - srad y ≲[.base] ‖x - y‖ := by
  refine .trans (.of_abs_le ?_) (.mul_left (.const √3) .rfl)
  refine .of_forall ?_
  intro
  refine (abs_rad_sub_rad_le ..).trans ?_
  rw [← sp_sub]
  refine (rad_le _).trans (le_trans ?_ (le_abs_self _))
  simpa using mul_le_mul_of_nonneg_left (norm_sp_le (x - y)) (Real.sqrt_nonneg 3)

lemma radius_gap (h : Hy ℝ) (x y : Hy (V 4)) :
    radius h x - radius h y ≲[.base] ‖x - y‖ := by
  have hs : |srad x - 3| - |srad y - 3| ≲[.base] srad x - srad y :=
    .of_abs_le (.of_forall (by
      intro
      simpa using abs_abs_sub_abs_le_abs_sub (srad x - 3) (srad y - 3)))
  have hz : |x 3| - |y 3| ≲[.base] ‖x - y‖ :=
    .of_abs_le (.of_forall ((abs_abs_sub_abs_le_abs_sub ..).trans
      ((norm_le_pi_norm (x - y) 3).trans (le_abs_self _))))
  simpa only [radius, add_sub_add_comm, sub_self, zero_add] using
    (hs.trans (srad_gap ..)).add hz

lemma into_belt (hx : Ev (x ∈ sourceAnn)) (hd : ‖x - y‖ ≺[.base] 1) :
    Ev (y ∈ belt) := by
  have hs : Ev (|srad x - srad y| < 0.1) := by
    ugrow [hd, srad_gap x y]
  refine (hx.and hs).mono fun ⟨hx, hs⟩ => ?_
  rlinear (expand := [sourceAnn, belt]) [hs, hx]

lemma segment_gap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : Hy E} (hz : Ev (z ∈ segment ℝ x y)) :
    ‖x - z‖ ≲[.base] ‖x - y‖ := by
  refine nb_le (hz.mono fun h => ?_)
  have hm : z ∈ Metric.closedBall x (dist y x) :=
    (convex_closedBall x _).segment_subset (Metric.mem_closedBall_self dist_nonneg)
      (Metric.mem_closedBall.mpr le_rfl) h
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x, dist_comm x]
  exact hm

namespace Calm
variable (hg : Calm h g)
include hg

lemma pos : Ev (0 < h) := hg.scales.mono fun hi => hi.1

lemma stamp_gap (hx : Ev (x ∈ sourceAnn)) (hxr : r ≲[.base] radius h x)
    (hd : ‖x - y‖ ≺[.base] r) :
    ‖stamp g x - stamp g y‖ ≲[.base] r⁻¹ * ‖x - y‖ := by
  have hx' := radius_bound hg.scales (hx.mono ann_belt)
  refine nb_mean fun z hz => ?_
  have d : ‖x - z‖ ≺[.base] radius h x := by ugrow [segment_gap hz, hd, hxr]
  have hz := into_belt hx (y := z) (by ugrow [d, hx'])
  refine ⟨(hg.metric hz).mono fun h => (stamp_cd h.nice).differentiableAt (by simp),
    (hg.second z hz).trans ?_⟩
  have hr := hd.nz
  ugrow [hxr, radius_gap h x z, d, hr]

lemma twin_lower (hx : Ev (x ∈ sourceAnn)) (hy : Ev (y ∈ sourceAnn))
    (hxr : r ≲[.base] radius h x)
    (hd : ‖x - y‖ ≲[.base] d) (hd' : d ≺[.base] r) :
    Twin .base (d / r) 1 (lower g x) (lower g y) := by
  have he := hg.stamp_gap hx hxr (y := y) (by ugrow [hd, hd'])
  have x' := hx.mono ann_belt
  have y' := hy.mono ann_belt
  obtain ⟨p, p₀, hp⟩ := hg.near_stamp x'
  obtain ⟨q, q₀, hq⟩ := hg.near_stamp y'
  exact (Twin.post_near hp hq (he.trans (by ugrow [hd]))
    (connect_cd p₀) (connect_cd q₀).continuousAt).congr (hg.lower_eq x') (hg.lower_eq y')

lemma twin_feed {p q : Hy Coord} (hp : Twin .base d 1 p q)
    (hpr : r ≲[.base] radius h (base p)) (hd : d ≺[.base] r) :
    Twin .base (d / r) 1 (feedback g p) (feedback g q) := by
  have hb := hp.smooth base_cd
  have hx : Ev (base p ∈ sourceAnn) := .of_forall (ann _)
  have hl := hg.twin_lower hx (.of_forall (ann _)) hpr hb.gap hd
  have hr := hpr.trans (radius_bound hg.scales (hx.mono ann_belt))
  obtain ⟨_, h₀, h⟩ := hg.near_feed hp.left
  obtain ⟨_, h₀', h'⟩ := hg.near_feed hp.right
  exact Twin.post_near h h' (((hb.mono_d (by ugrow [hd, hr])).prod hl).gap)
    h₀ h₀'.continuousAt

variable [EE.Theory] {f : Hy FieldV}

/-- Two point estimate, reduced to values/differences of f on the rides. -/
lemma twin {e : Hy ℝ} (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt)) (hf : Ev (SourceV f))
    (hd : dist x y ≺[.base] r) (hr : r ≲[.base] radius h x)
    (he : dist x y / r ≲[.base] e)
    (hF : ∀ t : Hy ℝ, Ev (t ∈ I) → Twin .base e A (f (stop x t)) (f (stop y t))) :
    Twin .base e A (stress g f x) (stress g f y) := by
  have hdist : dist x y ≲[.base] e := by
    ugrow [he, hr.trans (radius_bound hg.scales hx), hd.nz]
  have hp := twin_upper hx hy .rfl
  have eq (x : Hy (V 4)) := (hg.ready.and hf).mono fun h => (h.1.abs_eq h.2 (Meridian.proj x)).symm
  exact (twin_patch hx hy hdist).apply
    ((twin_data hg.ready hf (hp.mono_d hdist)
      (fun _ ht => (hg.twin_feed (twin_ride hp ht)
        (hr.trans (radius_stop hg.scales hx ht)) hd).mono_d he)
      hF).congr (eq x) (eq y))

open YCost (pairRad)

/-- No loss in raw Y up to a standard constant. -/
lemma cost (hf : Ev (SourceV f)) (hY : YCost .base 0.01 h A f) :
    YCost .base 0.01 h A (stress g f) := by
  apply YCost.of_twin hg.pos (by norm_num)
  intro x y hx hy hd
  have hr := YCost.pr hg.pos x y
  have l : pairRad h x y ≲[.base] radius h x :=
    .of_le (hr.mono le_of_lt) (.of_forall (min_le_left ..))
  have u : pairRad h x y ≲[.base] radius h y :=
    .of_le (hr.mono le_of_lt) (.of_forall (min_le_right ..))
  have hn : Ev (0 ≤ dist x y) := .of_forall dist_nonneg
  refine hg.twin hx hy hf hd l (by ugrow [hr, hd, hn]) fun t ht => ?_
  have hb (x : Hy (V 4)) : Ev (stop x t ∈ belt) := .of_forall (ann_belt (stop_ann ..))
  refine hY.twin hg.pos (by norm_num) (hb _) (hb _) hr
    (l.trans (radius_stop hg.scales hx ht)) (u.trans (radius_stop hg.scales hy ht)) hn ?_
  simpa only [stop, dist_eq_norm] using
    ((twin_ride (twin_upper hx hy .rfl) ht).smooth base_cd).gap

/-- A cost-free (up to standard constants) sup estimate with ancestor. -/
lemma bound (hx : Ev (x ∈ belt)) (hf : Ev (SourceV f)) :
    ∃ t : Hy ℝ, Ev (t ∈ I) ∧ ‖stress g f x‖ ≲[.base] ‖f (stop x t)‖ := by
  have hm : Ev (∃ t ∈ I, IsMaxOn (fun t => ‖f (stop x t)‖) I t) := by
    refine hf.mono fun hf => ?_
    have hc : Continuous (stop x) := base_cd.continuous.comp (Meridian.ride_cont _)
    exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (hf.cd.continuous.comp hc).norm.continuousOn
  obtain ⟨t, ht⟩ := ev_exists.mp hm
  have hd : dist x x ≺[.base] radius h x := by
    simp only [dist_self]; ugrow [YCost.rad hg.pos x]
  refine ⟨_, (ev_and.mp ht).1, (hg.twin (e := dist x x / radius h x) hx hx hf hd
    .rfl .rfl ?_).left⟩
  exact fun _ hu => .same (nb_le ((ht.and hu).mono fun h => h.1.2 h.2))

end Calm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
