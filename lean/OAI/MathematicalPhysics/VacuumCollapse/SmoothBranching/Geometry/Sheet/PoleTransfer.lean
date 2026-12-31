module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleClassic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Pole transfer; poles by cycling

Proves `PoleAPI`. The inputs use the weak comparison in corrected
coordinates; we need transfer of angular Jacobi operators and of
position derivatives here, *not* transfer of all uncorrected Jacobi
data.

* `PoleTransfer.aperture`, `Stage`: the short-block strict cone
  tests transfer by compactness. Common to both settings below.
* `PoleTransfer.Fixed.transfer`: fixed period. Test decay on
  a sufficiently large multiple; identify axis rates by cone
  eigenvalue uniqueness.
* `PoleTransfer.Cycle.pole`: cycling stars as in Xe2, given
  valid sheets tracking on windows. Use north–south transfer,
  then read the rates by slow averaging. Only the averages need
  satisfy the sharp numerical windows; strict inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Bichar Radial Ultra
open Filter Set
open scoped ContDiff Topology FastInstances

namespace PoleTransfer
open scoped RealArith

variable {h₀ : Sheet} {g₀ : Met} {U : Set (V 4)} {a : ℕ}
  {h : Hy Sheet} {g : Hy Met} {c : Hy Corr}
  {src sink q : Hy (ℝ → V 3)} {b : Hy (V 2)} {e : Hy (Fin 2 → ℝ → V 3)}

variable {τ s : Hy ℝ} {s₀ : ℝ} {x₀ v₀ : V 3} {x v : Hy (V 3)}

lemma nearReal (t : ℝ) : Near (𝓝 t) t := tendsto_const_nhds

lemma near_coord (hx : Near (𝓝 x₀) x) (i : Fin 3) : Near (𝓝 (x₀ i)) (x i) :=
  hx.map ((continuous_apply i).tendsto _)

lemma near_apply {A₀ : V 3 →L[ℝ] V 3} {A : Hy (V 3 →L[ℝ] V 3)}
    (hA : Near (𝓝 A₀) A) (hv : Near (𝓝 v₀) v) : Near (𝓝 (A₀ v₀)) (A v) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (A₀, v₀)).comp
    (hA.tendsto.prodMk_nhds hv.tendsto)

lemma near_cone {i : Fin 2} (hx : Near (𝓝 x₀) x) (hv : Ev (ConeUnit i x v)) :
    ∃ v₀, Near (𝓝 v₀) v ∧ ConeUnit i x₀ v₀ :=
  have ⟨w, _, hw⟩ := near_angle (x := v) (hv.mono fun h => h.unit)
  ⟨w, hw, coneUnit_lim hx.tendsto hw.tendsto hv⟩

lemma display_D (hv : h₀.Raw g₀) (s₀ : ℝ) (hx : rad x₀ = 1) (w : V 3) :
    fderiv ℝ (fun y => (h₀.phase s₀ y).1) x₀ w = (fderiv ℝ (h₀.phase s₀) x₀ w).1 := by
  have hc : ContDiffAt ℝ 1 (h₀.phase s₀) x₀ :=
    (hv.reg_one.phase s₀ hx).comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
  rw [(hc.differentiableAt (by simp)).hasFDerivAt.fst.fderiv]
  rfl

/-- Display position derivative: a spatial derivative of an uncorrected
quantity (also available as a function of the corrected data). -/
lemma near_display (hw : TracksWindow g c h τ g₀ h₀ U) (hx₀ : rad x₀ = 1)
    (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) (hu : Ev (rad x = 1))
    (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (fderiv ℝ (h₀.phase s₀) x₀ v₀).1)
      (fderiv ℝ (h.phase (s+τ)) x v).1 := by
  have ht : TendsCAt 1 uf (fun _ y => (h.phase (s+τ) y).1) (fun y => (h₀.phase s₀ y).1) x₀ :=
    ((tendsCAt_const hs.tendsto).prodMk tendsCAt_id).andThen (hw.tracks.phase s₀ hx₀).fst
  have hd := (ht.fderiv_right (m := 0) (zero_add _).le).uf_near hx
  rw [← display_D hw.valid.raw _ hx₀]
  refine near_change (u := fderiv ℝ (fun y => (h.phase (s+τ) y).1) x v)
    (near_apply hd hv) ?_
  filter_upwards [hw.raw, hu] with _ h₁ h₂
  exact display_D h₁ _ h₂ _

variable {q₀ src₀ sink₀ : ℝ → V 3}

/-- Local angular and display tests. Moving time, moving direction. -/
lemma aperture [RayAPI] (hw : TracksWindow g c h τ g₀ h₀ U)
    (hs : Near (𝓝 s₀) s) (hx₀ : rad (src₀ s₀) = 1)
    (hu : Ev (rad (src (s+τ)) = 1))
    (hx : Near (𝓝 (src₀ s₀)) (src (s+τ)))
    (hy : Near (𝓝 (sink₀ s₀)) (sink (s+τ)))
    (ha : h₀.Aperture g₀ src₀ sink₀ s₀) :
    Ev (h.Aperture g src sink (s+τ)) := by
  obtain ⟨hn, hk, hxp, hpp, hcone⟩ := ha
  unfold Aperture
  refine Ev.and (((continuous_rad.tendsto _).comp
    (hx.tendsto.sub_const N)).eventually (gt_mem_nhds hn)) ?_
  refine Ev.and (((continuous_rad.tendsto _).comp
    (hy.tendsto.add_const N)).eventually (gt_mem_nhds hk)) ?_
  refine Ev.and ((near_coord hx 0).ev (lt_mem_nhds hxp)) ?_
  refine Ev.and ((near_coord (hw.near_p hx₀ hs hx) 0).ev (lt_mem_nhds hpp)) ?_
  refine eventually_all.mpr fun i => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨v₀, hv', hv₀⟩ := near_cone hx hv
  refine Ev.and ((near_display hw hx₀ hs hx hu hv').ev (hcone i v₀ hv₀).1.eventually) ?_
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
  obtain ⟨d₀, hd₀, hd'⟩ := near_of_isCompact isCompact_Icc hd
  have ht : Near (𝓝 (s₀ + coneDir i * d₀)) (s + coneDir i * d) :=
    hs.tendsto.add (hd'.tendsto.const_mul _)
  have hj := hw.stepTracks.near_jac hx₀ hs hx ht
  simp only [add_right_comm _ (coneDir i * _)] at hj
  exact (near_apply hj hv').ev ((hcone i v₀ hv₀).2 _ hd₀).eventually

/-- Periodic internal sheets with two marked orbits. Common to fixed
and long cycles. -/
structure Stage (h : Hy Sheet) (g : Hy Met) (P : Hy ℝ) (src sink : Hy (ℝ → V 3)) : Prop where
  valid : Ev (h.Valid g)
  periodic : Ev (h.Periodic g P)
  long : Ev (1 ≤ P)
  psrc : Ev (Function.Periodic src P)
  psink : Ev (Function.Periodic sink P)
  ns : Ev (h.NS g 1 src sink)

lemma orbitUnit {q : Hy (ℝ → V 3)} (ho : Ev (h.Orbit g q)) (t : Hy ℝ) : Ev (rad (q t) = 1) :=
  ho.mono fun h => h.rad _

namespace Stage
variable {P : Hy ℝ} (H : Stage h g P src sink)
include H

lemma north : Ev (h.Orbit g src) := H.ns.mono fun h => h.sourcePole.orbit

lemma south : Ev (h.Orbit g sink) := H.ns.mono fun h => h.sinkPole.orbit

variable [RayAPI]

lemma axes (ha : Ev (∀ s, h.Aperture g src sink s)) :
    ∃ (b : Hy (V 2)) (e : Hy (Fin 2 → ℝ → V 3)), Ev (h.Axes g P src b e) := by
  suffices hz : Ev (∃ b e, h.Axes g P src b e) from
    (ev_exists.mp hz).imp (fun _ he => ev_exists.mp he)
  filter_upwards [ha, H.valid, H.north, H.long, H.psrc, H.periodic]
    with _ ha hv ho hl hq hp
  exact (aperture_cones ha).axes hv ho hl hq hp

lemma pole
    (ha : Ev (∀ s, h.Aperture g src sink s)) (he : Ev (h.Axes g P src b e))
    (hn : Ev (PoleNumbers a (h.poleMark g P src) b (h.poleMark g P sink)))
    (hs : Ev (h.Turn g src (-2 * Frame.common a * h.poleMark g P src)
      (2 * Frame.common a * h.poleMark g P src)))
    (hk : Ev (h.Turn g sink (-2 * Frame.common a * h.poleMark g P src)
      (-0.5 * Frame.common a * h.poleMark g P src))) :
    Ev (h.Pole g P a src sink (h.poleMark g P src) b (h.poleMark g P sink)) := by
  filter_upwards [H.valid, H.periodic, H.long, H.ns, ha, he, hn, hs, hk]
    with _ hv hp hl hns ha he hn hs hk
  exact ⟨hv, hp, hl, hns, hn, poleMark_ret hv hp.pos _, poleMark_ret hv hp.pos _,
    hs, hk, ⟨_, he⟩, aperture_cones ha, fun s => (ha s).1, fun s => (ha s).2.1⟩

end Stage

/-! ## Fixed period -/

namespace Fixed

variable {P κ₀ k₀ : ℝ} {b₀ : V 2}

/-- At fixed period, decay on one orbit transfers by one strict
test on a multiple of the period. -/
lemma decay {f : Hy Score} {f₀ : Score} (hP : 0 < P)
    (hm : Matches f 0 f₀) (ho : Ev (h.Orbit g q))
    (hp : Ev (Function.Periodic q P)) (hq₀ : rad (q₀ 0) = 1)
    (hq : Near (𝓝 (q₀ 0)) (q 0))
    (hd : DecayAt (-1) f₀ q₀) (hf : Ev (h.Factor g f ∧ Steady P f)) :
    Ev (DecayAt (-1) f q) := by
  obtain ⟨T, hT⟩ := hd (1/2) (by norm_num)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, max T 0 < n • P :=
    have ⟨m, hm⟩ := exists_lt_nsmul hP (max T 0)
    ⟨m, by simpa only [natCast_zsmul]⟩
  let t := -1 * (n • P)
  have hb : Ev (f 0 (q 0) t < 1) := by
    have hl := hm.start hq₀ hq (orbitUnit ho 0) t t (nearReal t)
    simp only [add_zero] at hl
    exact hl.ev (gt_mem_nhds ((hT 0 t (by simpa [t] using ((max_lt_iff.mp hn).1).le)).trans_lt
      (by norm_num)))
  filter_upwards [ho, hp, hf, hb] with _ ho hp hf hb
  exact decayAt_of_period (by simp) (max_lt_iff.mp hn).2 hf.1
    ⟨hf.2.zsmul n, hf.2.matches_zero⟩ ho (hp.zsmul n) hb

variable [RayAPI] (hw : TracksWindow g c h 0 g₀ h₀ U)
include hw

lemma turn (hP : 0 < P)
    (hp : Ev (h.Periodic g P))
    (ho : Ev (h.Orbit g q)) (hq : Ev (Function.Periodic q P))
    (hx₀ : rad (q₀ 0) = 1) (hx : Near (𝓝 (q₀ 0)) (q 0))
    {lo hi : Hy ℝ} {lo₀ hi₀ : ℝ}
    (ht : h₀.Turn g₀ q₀ lo₀ hi₀)
    (hl : Near (𝓝 lo₀) lo) (hh : Near (𝓝 hi₀) hi) :
    Ev (h.Turn g q lo hi) := by
  have hl' : Near (𝓝 (-lo₀)) (-lo) := hl.tendsto.neg
  refine Ev.mp
    (decay hP ((matches_exponential hl').mul hw.stepTracks.matches_b)
      ho hq hx₀ hx ht.lower ?_)
    (Ev.mono (decay hP ((matches_exponential hh).mul hw.stepTracks.matches_a)
      ho hq hx₀ hx ht.upper ?_) fun hu hl => ⟨hl, hu⟩)
  · filter_upwards [hw.raw, hp] with _ h hp
    exact ⟨(tame_exponential _).toFactor.mul h.factor_b,
      (steady_exponential _).mul (h.steady_b hp)⟩
  · filter_upwards [hw.raw, hp] with _ h hp
    exact ⟨(tame_exponential _).toFactor.mul h.factor_a,
      (steady_exponential _).mul (h.steady_a hp)⟩

lemma mark (hP : 0 < P) (ho : Ev (h.Orbit g q)) (hx₀ : rad (q₀ 0) = 1)
    (hx : Near (𝓝 (q₀ 0)) (q 0)) (hm : h₀.m g₀ 0 (q₀ 0) P = Real.exp (κ₀ * P)) :
    Near (𝓝 κ₀) (h.poleMark g P q) := by
  have ht := hw.matches_m.start hx₀ hx (orbitUnit ho 0) P P (nearReal P)
  simp only [add_zero] at ht
  rw [← poleMark_eq hP hm]
  exact (ht.tendsto.log (hw.valid.raw.m_pos ..).ne').div_const P

variable (p : h₀.Pole g₀ P a src₀ sink₀ κ₀ b₀ k₀)
include p

lemma apertureAll (H : Stage h g P src sink)
    (hs : Follows src 0 src₀) (hk : Follows sink 0 sink₀) :
    Ev (∀ s, h.Aperture g src sink s) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨s₀, n, hn⟩ := recenter p.periodic.pos s
  have ha := aperture hw hn (p.ns.sourcePole.orbit.rad _)
    (orbitUnit H.north _) (hs _ _ hn) (hk _ _ hn)
    (p.cones.aperture (p.near_src _) (p.near_sink _))
  filter_upwards [ha, H.valid, H.periodic, H.psrc, H.psink] with _ ha hv hp hs hk
  rwa [add_zero, (aperture_period hv hp hs hk).zsmul n s] at ha

/-- Read each axis rate using its directed seam. Eigenvalue uniqueness
in that cone pins down the standard limit. -/
lemma rates (hx : Near (𝓝 (src₀ 0)) (src 0)) (he : Ev (h.Axes g P src b e)) :
    Near (𝓝 b₀) b := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  let v : Hy (V 3) := dir (e i 0)
  obtain ⟨v₀, hv, hv₀⟩ := near_cone hx (i := i) (v := v) (he.mono fun h => h.coneUnit i 0)
  let t := coneDir i * P
  let J := h₀.jac g₀ 0 (src₀ 0) t
  let d := J v₀ i.succ / v₀ i.succ
  have hj := near_apply (hw.stepTracks.near_jac (p.ns.sourcePole.orbit.rad _)
    (nearReal 0) hx (nearReal t)) hv
  simp only [add_zero] at hj
  have hd : Near (𝓝 d) (Real.exp (b i * t)) :=
    ((near_coord hj _).tendsto.div (near_coord hv _).tendsto
      (hv₀.pos (p.cones.anglePos 0)).ne').congr'
      (Eventually.mono he fun _ h => h.unit_ratio i)
  have eig : ConeEigen (src₀ 0) i J v₀ d :=
    ⟨hv₀.tang, hv₀.ne, hv₀.closed, tendsto_nhds_unique_of_eventuallyEq hj.tendsto
      (hd.tendsto.smul hv.tendsto) (Eventually.mono he fun _ h => h.unit_eigen i)⟩
  obtain ⟨_, he₀⟩ := p.axes
  have op := p.cones.seam p.valid p.ns.sourcePole.orbit p.long p.proved.periodic_src i
  have heq : d = Real.exp (b₀ i * t) := op.unique eig (he₀.eigen i)
  rw [heq] at hd
  have ht : t ≠ 0 := mul_ne_zero (coneDir.ne i) p.periodic.pos.ne'
  simpa only [Real.log_exp, mul_div_cancel_right₀ _ ht] using
    (hd.tendsto.log (Real.exp_pos _).ne').div_const t

lemma transfer (H : Stage h g P src sink)
    (hs : Follows src 0 src₀) (hk : Follows sink 0 sink₀) :
    ∃ (κ : Hy ℝ) (b : Hy (V 2)) (k : Hy ℝ),
      Ev (h.Pole g P a src sink κ b k) ∧
      Near (𝓝 κ₀) κ ∧ Near (𝓝 b₀) b ∧ Near (𝓝 k₀) k := by
  have ha := apertureAll hw p H hs hk
  obtain ⟨b, e, he⟩ := H.axes ha
  have hx₀ := p.ns.sourcePole.orbit.rad 0
  have hy₀ := p.ns.sinkPole.orbit.rad 0
  have hP := p.periodic.pos
  have hb := rates hw p hs.center he
  have hκ := mark hw hP H.north hx₀ hs.center p.m_src
  have hk' := mark hw hP H.south hy₀ hk.center p.m_sink
  refine ⟨_, b, _, H.pole ha he (p.numbers.persist hκ.tendsto hb.tendsto hk'.tendsto)
    ?_ ?_, hκ, hb, hk'⟩
  · exact turn hw hP H.periodic H.north H.psrc hx₀ hs.center p.turn_src
      (hκ.tendsto.const_mul _) (hκ.tendsto.const_mul _)
  · exact turn hw hP H.periodic H.south H.psink hy₀ hk.center p.turn_sink
      (hκ.tendsto.const_mul _) (hκ.tendsto.const_mul _)

end Fixed

/-! ## Long cycle

For contact and axis rates we use the two-sided increment criterion
`tick_mean`. For upper bounds on angular growth we apply the one-sided
criterion `tick_mean_le`. The diagonal form of the limiting windows
makes this latter application particularly simple: any fixed step,
even a single unit, suffices, without a prefactor loss.
-/

open Sphere

structure Mean (f : ℝ → ℝ) (r : ℝ) : Prop where
  cont : Continuous f
  period : Function.Periodic f 1
  avg : (∫ u in (0:ℝ)..1, f u) = r

variable {f : ℝ → ℝ} {r : ℝ} {P Q : Hy ℝ}

lemma Mean.neg (hf : Mean f r) : Mean (fun u => -f u) (-r) :=
  ⟨hf.cont.neg, fun u => congrArg Neg.neg (hf.period u),
    by rw [intervalIntegral.integral_neg, hf.avg]⟩

/-- The rate of a potential with given local increments. -/
lemma mean_exact (hP : Looping P Q) (hf : Mean f r)
    (y : Hy (ℝ → ℝ)) {rate : Hy ℝ}
    (he : Ev ((y P - y 0) / P = rate))
    (inc : ∀ (s t : Hy ℝ) (d u : ℝ), Near (𝓝 d) (t - s) → Tick Q t u →
      Near (𝓝 (d * f u)) (y t - y s)) :
    Near (𝓝 r) rate := by
  have hl := tick_mean (h := y) hP hf.cont hf.period inc 0
  simp only [hf.avg, zero_add] at hl
  exact near_change hl he

def Triangle (y : ℝ → ℝ → ℝ) : Prop :=
  ∀ s t u, y s u ≤ y s t + y t u

def LocalUpper (y : Hy (ℝ → ℝ → ℝ)) (Q : Hy ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (s t : Hy ℝ) (d u : ℝ), 0 ≤ d → Near (𝓝 d) (t - s) → Tick Q t u →
    ∀ c : ℝ, d * f u < c → Ev (y s t ≤ c)

/-- Strict upper bound on a subadditive cost given finite-window bounds. -/
lemma mean_upper (hP : Looping P Q) (hf : Mean f r)
    {y : Hy (ℝ → ℝ → ℝ)}
    (hy : Ev (Triangle y)) (hl : LocalUpper y Q f)
    (start : Hy ℝ) {R : Hy ℝ} {R₀ : ℝ} (hR : Near (𝓝 R₀) R) (hr : r < R₀) :
    Ev (y start (start+P) < P * R) := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ r + ε < R₀ :=
    ⟨(R₀-r)/2, by rarith [hr], by rarith [hr]⟩
  -- Use zero cost at start itself.
  let z : Hy (ℝ → ℝ) := fun t => if t = start then 0 else y start t
  refine Ev.mp (tick_mean_le (a := start) (h := z) hP hf.cont hf.period ?_ ?_ ε hε) ?_
  · intro t ht hb
    obtain ⟨C, hC⟩ := bound_one_iff.mp hb
    have hi : Ev (t - start ∈ Icc 0 C) := by
      filter_upwards [hC, ht] with _ h ht
      exact ⟨sub_nonneg.mpr ht.1, (abs_le.mp h).2⟩
    obtain ⟨d, hd, hd'⟩ := near_of_isCompact isCompact_Icc hi
    obtain ⟨u, hu⟩ := exists_tick Q t
    refine ⟨max 0 (d*f u+1), ?_⟩
    filter_upwards [hl _ _ _ _ hd.1 hd' hu _ (lt_add_one _)] with _ ht
    simp only [z, ↓reduceIte, sub_zero]
    split
    · exact le_max_left _ _
    · exact ht.trans (le_max_right _ _)
  · intro t _ ht u hu δ hδ
    refine ⟨1, zero_lt_one, ?_⟩
    have hd : Near (𝓝 1) (t - (t-1)) := by simp [Near]
    filter_upwards [hy, ht.ev (eventually_gt_atTop 1),
      hl _ _ _ _ zero_le_one hd hu (f u + δ) (by rarith [hδ])] with _ hy ht hh
    have ht' : start < t-1 := by rarith [ht]
    simp only [z, ite_eq_right ht'.ne', ite_eq_right (ht'.trans (sub_one_lt t)).ne']
    rarith [hh, hy start (t-1) t]
  · filter_upwards [hR.ev (lt_mem_nhds hε'), hP.long.ev (eventually_gt_atTop 0)]
      with _ hr hp hz
    have he : start < start+P := lt_add_of_pos_right _ hp
    simp only [z, ite_eq_right he.ne', ↓reduceIte, sub_zero, hf.avg] at hz
    exact hz.trans_lt (mul_lt_mul_of_pos_left hr hp)

def cost (q : ℝ → V 3) (F : Score) (s t : ℝ) : ℝ := Real.log (F s (q s) t)

lemma triangle_cost (ho : h₀.Orbit g₀ q₀) {F : Score}
    (hf : h₀.Factor g₀ F) (hp : ∀ s t, 0 < F s (q₀ s) t) :
    Triangle (cost q₀ F) := by
  intro s t u
  rw [cost, cost, cost, ← Real.log_mul (hp ..).ne' (hp ..).ne']
  have hs := hf.submul s _ u (ho.rad s) t
  rw [ho.step] at hs
  exact Real.log_le_log (hp ..) hs

/-! ### Moving pole -/

lemma near_close (hx : AngularClose q (fun _ => x₀)) (t : Hy ℝ) :
    Near (𝓝 x₀) (q t) := tendsto_iff_dist_tendsto_zero.mpr (hx t)

lemma near_rev {d : ℝ} (hd : Near (𝓝 d) (τ - s)) : Near (𝓝 (-d)) (s - τ) := by
  have hn : Near (𝓝 (-d)) (-(τ - s)) := hd.tendsto.neg
  simpa only [neg_sub] using hn

lemma near_last {F : Hy Score} {F₀ : Score} {d : ℝ}
    (ho : Ev (h.Orbit g q)) (hq : AngularClose q (fun _ => x₀))
    (hm : Matches F τ F₀) (hx : rad x₀ = 1)
    (hd : Near (𝓝 d) (τ - s)) :
    Near (𝓝 (F₀ (-d) x₀ 0)) (F s (q s) τ) := by
  simpa only [sub_add_cancel, zero_add] using
    hm hx (near_rev hd) (near_close hq s) (orbitUnit ho s) (nearReal 0)

/-- Moving internal pole with frozen-window angular rates in [lo, hi]. -/
structure Moving (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (P Q : Hy ℝ)
    (q : Hy (ℝ → V 3)) (x₀ : V 3) (κ lo hi : ℝ → ℝ) : Prop where
  looping : Looping P Q
  valid : Ev (h.Valid g)
  periodic : Ev (h.Periodic g P)
  period : Ev (Function.Periodic q P)
  orbit : Ev (h.Orbit g q)
  close : AngularClose q (fun _ => x₀)
  frozen {τ : Hy ℝ} {u : ℝ} : Tick Q τ u →
    ∃ g₀ h₀ U w, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.Diagonal g₀ x₀ 0 w ∧ h₀.grav g₀ x₀ = κ u ∧
      ∀ i, i ≠ 0 → w i ∈ Icc (lo u) (hi u)

variable {κ lo hi : ℝ → ℝ}

namespace Moving

variable [RayAPI] (H : Moving h g c P Q q x₀ κ lo hi)
include H

/-- Read the period multiplier via finite increments. -/
lemma mark (hm : Mean κ r) : Near (𝓝 r) (h.poleMark g P q) := by
  refine mean_exact H.looping hm (h.lightLevel g q) ?_ ?_
  · filter_upwards [H.valid, H.orbit] with _ hv ho
    exact light_mean hv ho _
  · intro s t d u hd hu
    obtain ⟨g₀, h₀, _, _, hw, hx, hκ, _⟩ := H.frozen hu
    have hn := near_last H.orbit H.close hw.matches_m hx.rad_one hd
    rw [hx.css.m_exp hx.rad_one hx.zero, hκ, zero_sub, neg_neg, mul_comm] at hn
    have hl : Near (𝓝 (d * κ u)) (Real.log (h.m g s (q s) t)) := by
      simpa only [Near, Real.log_exp] using hn.tendsto.log (Real.exp_pos _).ne'
    refine near_change hl ?_
    filter_upwards [H.valid, H.orbit] with _ hv ho
    exact (light_step hv ho _ _).symm

omit [RayAPI] H in
lemma ev_log {y : Hy ℝ} {y₀ C : ℝ} (hy : Near (𝓝 y₀) y) (hp : 0 < y₀)
    (hr : y₀ ≤ Real.exp r) (hC : r < C) :
    Ev (Real.log y ≤ C) :=
  (hy.tendsto.log hp.ne').eventually
    (ge_mem_nhds (((Real.log_le_iff_le_exp hp).mpr hr).trans_lt hC))

lemma upper_a : LocalUpper (cost q (h.a g)) Q (fun u => -lo u) := by
  intro s t d u hd₀ hd hu C hC
  obtain ⟨_, _, _, _, hw, hx, _, hb⟩ := H.frozen hu
  have hn := near_last H.orbit H.close hw.stepTracks.matches_a hx.rad_one hd
  exact ev_log hn (hw.valid.raw.a_pos ..)
    (hx.a_le fun i hi => by rarith [hd₀ * (hb i hi).1]) hC

lemma upper_b : LocalUpper (cost q (h.b g)) Q hi := by
  intro s t d u hd₀ hd hu C hC
  obtain ⟨_, _, _, _, hw, hx, _, hb⟩ := H.frozen hu
  have hn := near_last H.orbit H.close hw.stepTracks.matches_b hx.rad_one hd
  exact ev_log hn (hw.valid.raw.b_pos _ hx.rad_one _)
    (hx.b_le fun i hi => by rarith [hd₀ * (hb i hi).2]) hC

lemma triangle_a : Ev (Triangle (cost q (h.a g))) := by
  filter_upwards [H.valid, H.orbit] with _ hv ho
  exact triangle_cost ho hv.raw.factor_a fun _ _ => hv.raw.a_pos ..

lemma triangle_b : Ev (Triangle (cost q (h.b g))) := by
  filter_upwards [H.valid, H.orbit] with _ hv ho
  exact triangle_cost ho hv.raw.factor_b fun _ _ => hv.raw.b_pos _ (ho.rad _) _

/-- The period test uses logs of the two operator norms, not just
growth of marked axes; works also at the sink. -/
lemma turn {loAvg hiAvg : ℝ} (hlo : Mean lo loAvg) (hhi : Mean hi hiAvg)
    {L R : Hy ℝ} {L₀ R₀ : ℝ}
    (hL : Near (𝓝 L₀) L) (hR : Near (𝓝 R₀) R)
    (hl : L₀ < loAvg) (hr : hiAvg < R₀) :
    Ev (h.Turn g q L R) := by
  have hL' : Near (𝓝 (-L₀)) (-L) := hL.tendsto.neg
  have ha := mean_upper H.looping hlo.neg H.triangle_a H.upper_a (-P) hL' (neg_lt_neg hl)
  have hb := mean_upper H.looping hhi H.triangle_b H.upper_b (-P) hR hr
  simp only [neg_add_cancel] at ha hb
  filter_upwards [H.valid, H.periodic, H.orbit, H.period, ha, hb]
    with _ hv hp ho hq ha hb
  exact turn_period hv hp ho hq ha hb

end Moving

/-! ### Stars -/

structure Cycle (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (P Q : Hy ℝ)
    (κ : ℝ → ℝ) (β : ℝ → V 2) (k μ : ℝ → ℝ) : Prop where
  looping : Looping P Q
  valid : Ev (h.Valid g)
  periodic : Ev (h.Periodic g P)
  positive (u) : 0 < β u 0
  order (u) : β u 0 < β u 1
  sink_pos (u) : 0 < μ u
  frozen {τ : Hy ℝ} {u : ℝ} : Tick Q τ u →
    ∃ g₀ h₀ U, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.Star g₀ (κ u) (β u) (k u) (μ u)

lemma fixed_follows (x₀ : V 3) (τ : Hy ℝ) :
    Follows (fun _ => x₀) τ (fun _ => x₀) :=
  fun _ _ _ => tendsto_const_nhds

namespace Cycle

variable {β : ℝ → V 2} {k μ : ℝ → ℝ}
variable (H : Cycle h g c P Q κ β k μ)
include H

lemma bounds (u : ℝ) (i : Fin 2) : β u i ∈ Icc (β u 0) (β u 1) := by
  fin_cases i
  · exact ⟨le_rfl, (H.order u).le⟩
  · exact ⟨(H.order u).le, le_rfl⟩

lemma stage [RayAPI] [DynamicsAPI] :
    ∃ src sink : Hy (ℝ → V 3), Stage h g P src sink ∧
      AngularClose src (fun _ => N) ∧ AngularClose sink (fun _ => -N) := by
  have hp (x : V 3) : Ev (Function.Periodic (fun _ => x) P) :=
    Ev.of_forall fun {_} _ => rfl
  obtain ⟨src, sink, hs, hk, hps, hpk, hn⟩ := DynamicsAPI.north_south c
    (σ := 1) (by simp) H.valid H.periodic (hp N) (hp (-N)) (by
      intro τ
      obtain ⟨u, hu⟩ := exists_tick Q τ
      obtain ⟨_, _, _, hw, hs⟩ := H.frozen hu
      exact ⟨_, _, _, _, _, hw.toWindow, hw.tracks,
        hs.ns (fun i => (H.positive u).trans_le (H.bounds u i).1) (H.sink_pos u),
        fixed_follows N τ, fixed_follows (-N) τ⟩)
  exact ⟨src, sink, ⟨H.valid, H.periodic, near_atTop.mp H.looping.long 1, hps, hpk, hn⟩, hs, hk⟩

section

variable (S : Stage h g P src sink)
include S

lemma north (hs : AngularClose src (fun _ => N)) :
    Moving h g c P Q src N κ (fun u => β u 0) (fun u => β u 1) := by
  refine ⟨H.looping, H.valid, H.periodic, S.psrc, S.north, hs, fun {τ u} hu => ?_⟩
  obtain ⟨_, _, _, hw, hs⟩ := H.frozen hu
  refine ⟨_, _, _, _, hw, hs.source, hs.north_grav, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact fun hi => (hi rfl).elim
  | succ i => intro; rw [tx_succ]; exact H.bounds u i

lemma south (hk : AngularClose sink (fun _ => -N)) :
    Moving h g c P Q sink (-N) k (fun u => -μ u) (fun u => -μ u) := by
  refine ⟨H.looping, H.valid, H.periodic, S.psink, S.south, hk, fun {τ u} hu => ?_⟩
  obtain ⟨_, _, _, hw, hs⟩ := H.frozen hu
  exact ⟨_, _, _, _, hw, hs.sink, hs.south_grav, fun _ _ => ⟨le_rfl, le_rfl⟩⟩

lemma apertureAll [RayAPI] (hs : AngularClose src (fun _ => N))
    (hk : AngularClose sink (fun _ => -N)) :
    Ev (∀ s, h.Aperture g src sink s) := by
  refine ev_forall.mpr fun τ => ?_
  obtain ⟨u, hu⟩ := exists_tick Q τ
  obtain ⟨_, _, _, hw, hstar⟩ := H.frozen hu
  simpa only [zero_add] using aperture (src₀ := fun _ => N) (sink₀ := fun _ => -N)
    hw (nearReal 0) rad_N (orbitUnit S.north _)
    (near_close hs (0 + τ)) (near_close hk (0 + τ))
    ((hstar.cones (H.order u)).aperture (by simp) (by simp))

end

variable [RayAPI]

/-- Finite increments of an axis level. Normalize the *input* vector;
there is no need for the chosen axes themselves to track projectively
at this stage. In the frozen model, the corresponding component of the
output is exactly given by the diagonal prescription. -/
lemma axis_local (hs : AngularClose src (fun _ => N))
    (he : Ev (h.Axes g P src b e)) (i : Fin 2)
    {d u : ℝ} (hd : Near (𝓝 d) (τ - s)) (hu : Tick Q τ u) :
    Near (𝓝 (d * β u i)) (Axes.level b e i τ - Axes.level b e i s) := by
  obtain ⟨_, _, _, hw, hstar⟩ := H.frozen hu
  have hx := near_close hs s
  let v : Hy (V 3) := dir (e i s)
  obtain ⟨v₀, hv, hv₀⟩ := near_cone hx (i := i) (v := v) (he.mono fun h => h.coneUnit i s)
  have hj := hw.stepTracks.near_jac rad_N (near_rev hd) hx (nearReal 0)
  simp only [sub_add_cancel, zero_add] at hj
  have hn := near_coord (near_apply hj hv) i.succ
  rw [hstar.source_jac, zero_sub, neg_neg] at hn
  have hp := (hv₀.pos (by rw [N_axis]; exact zero_lt_one)).ne'
  have hl := (hn.tendsto.log (mul_ne_zero hp (Real.exp_pos _).ne')).sub
    ((near_coord hv _).tendsto.log hp)
  rw [Real.log_mul hp (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left, mul_comm] at hl
  exact hl.congr' (Eventually.mono he fun _ h => (h.step_level i _ _).symm)

/-- Read axis rates by averaging. -/
lemma axes (hs : AngularClose src (fun _ => N))
    (he : Ev (h.Axes g P src b e))
    {ba : V 2} (hβ : ∀ i, Mean (fun u => β u i) (ba i)) : Near (𝓝 ba) b := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  suffices Near (𝓝 (ba i)) (b i) from this
  refine mean_exact H.looping (hβ i) (Axes.level b e i) ?_
    (fun _ _ _ _ => H.axis_local hs he i)
  filter_upwards [he, H.periodic] with _ he hp
  rw [he.period_level, mul_div_cancel_right₀ _ hp.pos.ne']

theorem pole [DynamicsAPI]
    {κa ka μa : ℝ} {ba : V 2} (mκ : Mean κ κa) (mβ : ∀ i, Mean (fun u => β u i) (ba i))
    (mk : Mean k ka) (mμ : Mean μ μa) (nums : PoleNumbers a κa ba ka)
    (hμ : μa ∈ Ioo (0.5 * Frame.common a * κa) (2 * Frame.common a * κa)) :
    ∃ (src sink : Hy (ℝ → V 3)) (K : Hy ℝ) (b : Hy (V 2)) (L : Hy ℝ),
      Ev (h.Pole g P a src sink K b L) ∧
      AngularClose src (fun _ => N) ∧ AngularClose sink (fun _ => -N) ∧
      Near (𝓝 κa) K ∧ Near (𝓝 ba) b ∧ Near (𝓝 ka) L := by
  obtain ⟨src, sink, S, hs, hk⟩ := H.stage
  have ha := H.apertureAll S hs hk
  obtain ⟨b, e, he⟩ := S.axes ha
  have hn := H.north S hs
  have ht := H.south S hk
  have hK := hn.mark mκ
  have hL := ht.mark mk
  have hb := H.axes hs he mβ
  refine ⟨src, sink, _, b, _, S.pole ha he (nums.persist hK.tendsto hb.tendsto hL.tendsto)
    ?_ ?_, hs, hk, hK, hb, hL⟩
  · refine hn.turn (mβ 0) (mβ 1) (hK.tendsto.const_mul _) (hK.tendsto.const_mul _)
      ?_ (nums.band 1).2
    rw [neg_mul, neg_mul]
    exact (neg_lt_zero.mpr ((nums.band 1).1.trans (nums.band 1).2)).trans (nums.band 0).1
  · refine ht.turn mμ.neg mμ.neg (hK.tendsto.const_mul _) (hK.tendsto.const_mul _) ?_ ?_
    · rw [neg_mul, neg_mul]; exact neg_lt_neg hμ.2
    · rw [neg_mul, neg_mul]; exact neg_lt_neg hμ.1

end Cycle
end PoleTransfer

open PoleTransfer

theorem makePoleAPI [RayAPI] [DynamicsAPI] : PoleAPI where
  star_laws := Star.proved
  laws := Pole.proved
  transfer hp hv hper hps hpk hns hw ht _ hs hk :=
    Fixed.transfer ⟨hw, hv.mono (fun h => h.raw), ht⟩ hp
      ⟨hv, hper, ev_const.mpr hp.long, hps, hpk, hns⟩ hs hk
  cycle {P} {Q} {_} {κ} {β} {k} {μ} {_} {_} {_} {_} {h} {g} c
      cκ cβ ck cμ pκ pβ pk pμ hb ord hμ iκ iβ ik iμ nums hm looping hv hp freeze := by
    have H : Cycle h g c P Q κ β k μ := by
      refine ⟨looping, hv, hp, hb, ord, hμ, fun {τ u} hu => ?_⟩
      obtain ⟨_, _, _, hs, hw, ht, _⟩ := freeze τ u hu
      exact ⟨_, _, _, ⟨hw, hv.mono (fun h => h.raw), ht⟩, hs⟩
    exact H.pole ⟨cκ, pκ, iκ⟩ (fun i =>
      ⟨(continuous_apply i).comp cβ, fun u => congrFun (pβ u) i, iβ i⟩)
      ⟨ck, pk, ik⟩ ⟨cμ, pμ, iμ⟩ nums hm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.makePoleAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
