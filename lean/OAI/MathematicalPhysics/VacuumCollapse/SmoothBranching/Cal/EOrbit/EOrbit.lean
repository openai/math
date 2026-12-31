module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Congr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Budgets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Chamber records for a station orbit

Making the two sequences of normalized metric tickets. Here we work
from stations indexed already by cycle number (on a single program).
We get all-orders comparisons needed for the merger from:

* surface and high regularity;
* small steps in values, through the relevant chambers;
* reduced equation away from senders on the expanding side.

The static geometry and selection of the clearance/core are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Merger Stab PDE World
open Stab.Venue (site)
open Set Filter
open scoped ContDiff Topology
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => reserve Target.r

/-! ## Yearly records -/

section

variable [Target] [Era] [Bench] [Scope] [Venue] [SiteCore] [SiteData]

@[expose] public section

abbrev base (s : Station) : BaseStation := Cyl.station (site s).p (site s).g

abbrev gauge (s : Station) : BiGauge where
  i := (Scope.scene s).setup.localS.uncurry
  e := (Scope.east s).localS.uncurry

abbrev fieldI (s : Station) (p : X) := EAlg.Reduced.decode ((Scope.u s).uncurry p)

abbrev fieldE (s : Station) (p : X) := EAlg.Reduced.decode ((Scope.v s).uncurry p)

abbrev ann : Set X := {p | rad (sp p) ∈ Ioo 0.124 0.19}

def Steps (U : Station → X → EAlg.Ten ℝ) (a : ℕ → Station) (R : Set (V 3)) : Prop :=
  ∀ᶠ n in atTop, ∀ p, sp p ∈ R → ‖U (a (n+1)) p - U (a n) p‖ ≤ Era.h n ^ N

/-- Common static ingredients, before scheduling or pin properties. -/
structure Fixed (env : Env) (s : Station) : Prop where
  center : Surface env s
  good : SiteGood env true (site s)
  farm : N ≤ env.farm.j
  cdI : N ≤ env.θ.S - 200
  cdE : N ≤ env.θ.S * 9 / 10
  post (p) : p ∈ ann → p ∈ (Scope.east s).senders →
    env.crease = false ∧ 0 < (Geometry.edge (site s).e rim stop).extGraph.gap p
  gauge_zero (p) : p ∈ ann → p ∉ (Scope.east s).senders →
    Ein.C (gauge s).e (expanding 0 (fieldE s)) p = 0
  vacuum (p) : p ∈ ann → p ∉ (Scope.east s).senders →
    Coord.ricci (expanding 0 (fieldE s)) p = 0

structure Input (env : Env) (s : Station) (a : ℕ → Station) : Prop extends Fixed env s where
  period : Scope.P s = Era.cal.P
  each (n) : Surface env (a n)
  periods (n) : Scope.P (a n) = Scope.P s
  equation : ∀ᶠ n in atTop, ∀ p, p ∈ ann → p ∉ (Scope.east s).senders →
    Ein.F (gauge s).e (expanding 0 (fieldE (a n))) p = 0
  u (p) : TendsCAt N atTop (fun n => (Scope.u (a n)).uncurry) (Scope.u s).uncurry p
  v (p) : TendsCAt N atTop (fun n => (Scope.v (a n)).uncurry) (Scope.v s).uncurry p
  step_u : Steps (fun t => (Scope.u t).uncurry) a Ha.ki
  step_v : Steps (fun t => (Scope.v t).uncurry) a (Ha.ke 0.196)

def Clear (s : Station) [ECore] : Prop :=
  ∃ w > 0, Metric.thickening w ECore.K ⊆ ann \ (Scope.east s).senders

end

variable {env : Env} {s : Station} {a : ℕ → Station} (h : Input env s a)

/-! ### From values to jets -/

section

omit [Target] [Bench] [Scope] [Venue] [SiteCore] [SiteData]

open Metric

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma step_jets {j k : ℕ} {f : ℕ → E → F} {x : E}
    (hf : TendsCAt j atTop f 0 x) (hk : k + 2 ≤ j)
    (hv : ∀ᶠ p in atTop ×ˢ 𝓝 x, ‖f p.1 p.2‖ ≤ Era.h p.1 ^ j) :
    TendsCAt k atTop (fun n => cost 1 n • f n) 0 x := by
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 x
  let C := Ultra.interpC j
  have hc : 0 < C := Ultra.interpC_pos _
  have cd := hf.eventually_contDiffAt le_rfl (by simp)
  refine ⟨contDiffAt_const, ?_, ?_⟩
  · intro i hi _
    filter_upwards [cd] with p hp
    exact contDiffAt_const.smul (hp.of_le (hi.trans (by exact_mod_cast show k ≤ j by omega)))
  intro i hi
  have top : ∀ᶠ p in L, ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ 1 := by
    apply (hf.tendsto_jet _ le_rfl).norm.eventually (ge_mem_nhds _)
    simp
  obtain ⟨_, h₁, _, h₂, h₃⟩ := eventually_prod_iff.mp (hv.and (top.and cd))
  obtain ⟨r,hr,h₂⟩ := Metric.eventually_nhds_iff.mp h₂
  have small : Tendsto (fun p => Era.h p.1) L (𝓝 0) := tendsto_h.comp tendsto_fst
  have bound : Tendsto (fun p => (C+1) * Era.h p.1) L (𝓝 0) := by
    simpa using small.const_mul (C+1)
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  refine squeeze_zero_norm' ?_ bound
  filter_upwards [cd, tendsto_fst.eventually h₁, tendsto_snd.eventually (ball_mem_nhds x (half_pos hr)),
    small.eventually (ge_mem_nhds (half_pos hr)), small.eventually (ge_mem_nhds one_pos)]
    with ⟨n,y⟩ hy hn hyr hi' h1
  have sub : ball y (Era.h n) ⊆ ball x r :=
    ball_subset_ball' ((add_le_add hi' (mem_ball.mp hyr).le).trans_eq (add_halves r))
  have loc z (hz : z ∈ ball y (Era.h n)) := h₃ hn (h₂ (mem_ball.mp (sub hz)))
  have lo : i + 2 ≤ j := (Nat.add_le_add_right (Nat.cast_le.mp hi) _).trans hk
  have le : i ≤ j := by omega
  have h0 := h_pos n
  have est := Ultra.norm_iteratedFDeriv_on_ball (f := f n) (x := y)
    (A := Era.h n ^ j) (B := 1) (k := i) (n := j) h0
    (fun z hz => (loc z hz).1) (fun z hz => (loc z hz).2.1)
    (fun z hz => (loc z hz).2.2.contDiffWithinAt) le
  rw [iteratedFDeriv_const_smul_apply (hy.of_le (Nat.cast_le.mpr le)), norm_smul,
    Real.norm_of_nonneg (cost_pos ..).le, cost, Real.rpow_one]
  refine (inv_mul_le_iff₀ h0).mpr (est.trans ((div_le_iff₀ (pow_pos h0 i)).mpr ?_))
  change C * _ + _ ≤ _
  rw [← add_mul]
  calc
    _ ≤ (C+1) * Era.h n ^ (i+2) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h0.le h1 lo) (by positivity)
    _ = _ := by rw [pow_add, sq]; ac_rfl

end

omit [SiteCore] [SiteData] [Venue] [Scope] in
private lemma Steps.decode {f : Station → X → EAlg.Ten ℝ} {R x}
    (he : Steps f a R) (hf : TendsCAt N atTop (f ∘ a) (f s) x)
    (hx : ∀ᶠ y in 𝓝 x, sp y ∈ R) :
    Near order2 atTop (cost 1)
      (fun n p => EAlg.Reduced.decode (f (a (n+1)) p))
      (fun n p => EAlg.Reduced.decode (f (a n) p))
      (fun p => EAlg.Reduced.decode (f s p)) x := by
  have low : order2 + 2 ≤ N := by unfold order2 reserve; omega
  have hd := (hf.reindex (tendsto_add_atTop_nat 1)).sub hf
  simp only [sub_self] at hd
  have near : Near order2 atTop (cost 1) (fun n => f (a (n+1))) (f ∘ a) (f s) x := by
    refine Near.of_small (tends_cost one_pos)
      (hf.of_le (by exact_mod_cast show order2 ≤ N by omega)) (step_jets hd low ?_)
    filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually hx]
      with ⟨n,p⟩ e hp using e p hp
  exact near.post (φ := EAlg.Reduced.decode) (EAlg.Reduced.decode_cd contDiffAt_id)

/-! ### Tickets -/

section
omit [Target] [Era] [Bench] [Scope] [Venue] [SiteCore] [SiteData]

private lemma below (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)

private lemma exists_mask : ∃ f : V 3 → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x, rad x ∈ Icc 0.124 0.19 → f x = 1) ∧
    ∀ x, rad x ∉ Ioo 0.123 0.196 → f =ᶠ[𝓝 x] 0 := by
  have hd : Disjoint (rad ⁻¹' Icc 0.124 0.19 : Set (V 3)) (rad ⁻¹' Ioo 0.123 0.196)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (preimage_mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  obtain ⟨f,cd,_,h₁,h₀⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_Icc.preimage continuous_rad)
    (isOpen_Ioo.preimage continuous_rad).isClosed_compl hd
  exact ⟨f,cd,fun _ hx => (h₁.filter_mono (nhds_le_nhdsSet (mem_preimage.mpr hx))).self_of_nhds,
    fun x hx => h₀.filter_mono (nhds_le_nhdsSet (show x ∈ (rad ⁻¹' Ioo _ _)ᶜ from hx))⟩

private def mask (p : X) := exists_mask.choose (sp p)

private lemma cd_mask : ContDiff ℝ ∞ (mask ∘ Cyl.picker) :=
  exists_mask.choose_spec.1.comp (contDiff_sp.comp Cyl.contDiff_picker)

end

@[instance_reducible] public def issue (s : Station) (a : ℕ → Station) : Issue where
  i n := fieldI (a n)
  e n p := (base s).e p + mask (Cyl.picker p) •
    (fieldE (a n) (Cyl.picker p) - fieldE s (Cyl.picker p))

omit [Target] [Era] [SiteCore] [SiteData] in
public lemma issueI (s : Station) (a : ℕ → Station) (n) :
    (issue s a).i n = fieldI (a n) := by rw [issue]; rfl

namespace Fixed

omit [Era]
variable (q : Fixed env s)
include q

public lemma station_ok : @BaseOK (base s) :=
  Cyl.station_ok q.center.header.p_pos q.center.header.echo

public lemma base_E {p : X} (hp : rad (sp p) ∈ Icc 0.124 0.19) : (base s).e p = fieldE s p :=
  (Cyl.extendE_eq _ (Icc_subset_Icc (by norm_num) (by norm_num) hp)).trans
    (q.center.e _ (Icc_subset_Icc (by norm_num) (by norm_num) hp))

end Fixed

namespace Input
open SmoothBranching.Extensions

include h

public lemma issueE (n) (p : X) (hp : rad (sp p) ∈ Icc 0.124 0.19) :
    (issue s a).e n p = fieldE (a n) p := by
  rw [issue]
  dsimp only
  rw [Cyl.picker_eq (hp.2.trans_lt (by norm_num)), h.base_E hp, mask,
    exists_mask.choose_spec.2.1 _ hp, one_smul, add_sub_cancel]

public lemma limit_I (p : X) (hp : rad (sp p) < 0.133) :
    TendsCAt N atTop (issue s a).i (base s).i p := by
  refine ((h.u p).andThen
    (EAlg.Reduced.decode_cd contDiffAt_id).tendsCAt).congr (.of_forall fun _ => rfl) ?_
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hp)).mono
    fun q hq => (h.center.i _ hq.le).symm

private lemma limit_V (p : X) :
    TendsCAt N atTop (fun n => fieldE (a n)) (fieldE s) p :=
  (h.v p).andThen (EAlg.Reduced.decode_cd contDiffAt_id).tendsCAt

private lemma limit_E (hc : ContDiff ℝ N (base s).e) (p : X) :
    TendsCAt N atTop (issue s a).e (base s).e p := by
  have t := ((Cyl.contDiff_picker.of_le (below _)).contDiffAt (x := p)).tendsCAt.andThen
    (h.limit_V _)
  refine (hc.contDiffAt.tendsCAt.add
    (((cd_mask.of_le (below _)).contDiffAt.tendsCAt).smul (t.sub t.contDiffAt.tendsCAt))).congr
      (.of_forall fun _ => rfl) ?_
  filter_upwards
  simp

private lemma cd_E (hc : ContDiff ℝ N (base s).e) (n) :
    ContDiff ℝ N ((issue s a).e n) := by
  have c : ContDiff ℝ N (fieldE (a n)) := contDiff_iff_contDiffAt.mpr fun _ =>
    EAlg.Reduced.decode_cd
      ((h.each n).cd_v.of_le (Nat.cast_le.mpr h.cdE)).contDiffAt
  have d : ContDiff ℝ N (fieldE s) :=
    contDiff_iff_contDiffAt.mpr fun p => (h.limit_V p).contDiffAt
  exact hc.add ((cd_mask.of_le (below _)).smul
    ((c.sub d).comp (Cyl.contDiff_picker.of_le (below _))))

private lemma period_center : Scope.P s = (base s).P := h.center.period.symm

private lemma period' (n) : Scope.P (a n) = (base s).P := (h.periods n).trans h.period_center

omit h [Target] [Era] [Bench] [Scope] [Venue] [SiteCore] [SiteData] in
private lemma per_decode {P} {u : Ground (EAlg.Ten ℝ)} (hu : Function.Periodic u P) :
    Function.Periodic (fun p => EAlg.Reduced.decode (u.uncurry p)) (tx P 0) := by
  intro p
  simp only [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero, hu (p 0)]

private lemma periodic_I (n) :
    Function.Periodic ((issue s a).i n) (tx (base s).P 0) :=
  h.period' n ▸ per_decode (h.each n).per_u

private lemma periodic_E (n) :
    Function.Periodic ((issue s a).e n) (tx (base s).P 0) := by
  have e₀ : Function.Periodic (fieldE s) (tx (base s).P 0) :=
    h.period_center ▸ per_decode h.center.per_v
  have e₁ : Function.Periodic (fieldE (a n)) (tx (base s).P 0) :=
    h.period' n ▸ per_decode (h.each n).per_v
  intro p
  rw [issue]
  dsimp only
  rw [@BaseOK.period_e _ h.station_ok, Cyl.picker_add_tx, e₀, e₁, mask, sp_add, sp_tx, add_zero]
  rfl

private lemma step_I (p : X) (hp : rad (sp p) < 0.133) :
    Near order2 atTop (cost 1)
      (fun n => (issue s a).i (n+1)) (issue s a).i (fieldI s) p :=
  h.step_u.decode (h.u p)
    ((continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds hp))

private lemma step_E (p : X) :
    TendsCAt order2 atTop
      (fun n x => price n • ((issue s a).e (n+1) x - (issue s a).e n x)) 0 p := by
  by_cases hp : rad (sp (Cyl.picker p)) ∈ Ioo 0.123 0.196
  · have step : Near order2 atTop (cost 1)
        (fun n => fieldE (a (n+1))) (fun n => fieldE (a n)) (fieldE s) (Cyl.picker p) :=
      h.step_v.decode (h.v _) ((continuous_rad.comp continuous_sp).continuousAt.eventually
        (Icc_mem_nhds hp.1 hp.2))
    have pr := step.ratio (.of_forall fun _ => (cost_pos ..).ne') (price_cost one_pos)
    have pull := pr.pre ((Cyl.contDiff_picker.of_le (below _)).contDiffAt (x := p)).tendsCAt
    refine (((cd_mask.of_le (below _)).contDiffAt.tendsCAt).smul pull.small).congr ?_ ?_
    · filter_upwards with ⟨n,x⟩
      rw [issue]
      simp only [Function.comp_apply, add_sub_add_left_eq_sub,
        ← smul_sub, sub_sub_sub_cancel_right]
      rw [smul_comm]
    · filter_upwards; simp
  · have e : ∀ᶠ x in 𝓝 p, mask (Cyl.picker x) = 0 :=
      (continuous_sp.comp Cyl.contDiff_picker.continuous).continuousAt.eventually
        (exists_mask.choose_spec.2.2 _ hp)
    refine contDiffAt_const.tendsCAt.congr ?_ (.refl ..)
    filter_upwards [tendsto_snd.eventually e] with ⟨n,x⟩ he
    change (0 : M) = _
    rw [issue]
    simp [show mask (Cyl.picker x) = 0 from he]

omit h [Target] [Era] [Bench] [Scope] [Venue] [SiteCore] [SiteData] in
public lemma band {p : X} (hp : radClock (sp p) ∈ Icc (-0.5) 2) :
    rad (sp p) ∈ Ioo 0.124 0.1304 := by
  constructor
  · apply lt_of_lt_of_le _ ((le_radClock_iff (by norm_num)).mp hp.1)
    unfold radiusAt rim
    linarith only [Real.add_one_le_exp (-0.5/100)]
  · apply ((radClock_le_iff (by norm_num)).mp hp.2).trans_lt
    unfold radiusAt rim
    exact (mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)) (by norm_num)).trans_lt (by norm_num)

private lemma transfer (n) {p : X} (hp : rad (sp p) ∈ Ioo 0.124 0.1304) :
    overlap ((issue s a).i n) p = (issue s a).e n p := by
  have he : rad (sp p) ∈ Icc 0.124 0.19 := ⟨hp.1.le,hp.2.le.trans (by norm_num)⟩
  have hi : rad (sp (switch p)) ≤ 0.133 := by rw [sp_switch]; exact hp.2.le.trans (by norm_num)
  have eq : (site (a n)).i (switch p) = (issue s a).i n (switch p) := (h.each n).i _ hi
  rw [overlap, Coord.pullback, ← eq, neg_mul, h.issueE n p he]
  exact (Cyl.ge_eq _ p).symm.trans ((h.each n).e _
    (Icc_subset_Icc (by norm_num) (by norm_num) he))

private lemma cost_transfer (i : ℕ → X → M)
    (track : ∃ b : ℝ, 0 < b ∧ ∀ p : X, rad (sp p) < 0.1304 →
      TendsCAt order2 atTop
        (fun n q => cost b n • (i n q - (issue s a).i n q)) 0 p)
    (p : X) (hp : radClock (sp p) ∈ Icc (-0.5) 2) :
    TendsCAt order2 atTop
      (fun n q => price n • (overlap (i n) q - (issue s a).e n q)) 0 p := by
  obtain ⟨b,hb,hi⟩ := track
  have ht : rad (sp (switch p)) < 0.1304 := sp_switch p ▸ (band hp).2
  have t := h.limit_I (switch p) (ht.trans (by norm_num))
  have le : order2 ≤ N := Nat.sub_le ..
  have n := (Near.of_small (tends_cost hb)
    (t.of_le (Nat.cast_le.mpr le)) (hi _ ht)).ratio
      (.of_forall fun _ => (cost_pos ..).ne') (price_cost hb)
  have n' := n.pre ((contDiff_switch.of_le (below _)).contDiffAt (x := p)).tendsCAt
  let F (x : X × M) := Real.exp (-2 * radClock (sp x.1)) • pull x.2 (jacmat switch x.1)
  have cd : ContDiff ℝ ∞ F :=
    (contDiff_const.mul (contDiff_radClock.comp (contDiff_sp.comp contDiff_fst))).exp.smul
      (contDiff_snd.pull ((contDiff_iff_contDiffAt.mpr fun _ =>
        contDiff_switch.contDiffAt.jacmat (by decide)).comp contDiff_fst))
  have reg : (order2 : ℕ∞ω) + 1 ≤ ∞ := by
    simpa only [Nat.cast_add, Nat.cast_one] using below (order2 + 1)
  have test := ((Near.refl contDiffAt_id.tendsCAt).prodMk n').post (cd.of_le reg).contDiffAt
  refine test.small.congr ?_ (.refl ..)
  filter_upwards [tendsto_snd.eventually
    ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (band hp)))] with ⟨j,y⟩ hy
  rw [← h.transfer j hy]
  rfl

variable [ECore]

private lemma residual (hc : Clear s) :
    ∃ w > 0, ∀ p ∈ Metric.thickening w ECore.K,
      TendsCAt order2 atTop (fun n q =>
        price n • Ein.F (gauge s).e (expanding 0 ((issue s a).e n)) q)
      0 p := by
  obtain ⟨w,hw,hsub⟩ := hc
  refine ⟨w,hw,fun p hp => ?_⟩
  refine contDiffAt_const.tendsCAt.congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually h.equation,
    tendsto_snd.eventually (Metric.isOpen_thickening.mem_nhds hp)]
    with ⟨n,q⟩ he hq
  have germ : expanding 0 ((issue s a).e n) =ᶠ[𝓝 q] expanding 0 (fieldE (a n)) := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds hq] with y hy
    rw [expanding, expanding, h.issueE _ y (Ioo_subset_Icc_self (hsub hy).1)]
  rw [Ein.F_congr (.refl ..) germ, he _ (hsub hq).1 (hsub hq).2, smul_zero]
  rfl

public lemma schedule (hc : Clear s) :
    letI := base s
    letI := issue s a
    letI := gauge s
    EBase → ∀ [Interior.Scene] (proto : X → M),
    letI := series inferInstance (base s) (issue s a) proto
    ProtoTrack → OnSchedule := by
  let := base s
  let := issue s a
  let := gauge s
  intro he scene proto
  let := series inferInstance (base s) (issue s a) proto
  intro ht
  have e (n) : slack n = β n := by
    change β (pageIndex n (cycle BaseStation.P 0)) = _
    simp [pageIndex, cycle]
  refine
    { step := ⟨1,one_pos,fun p hp => (h.step_I _ (hp.trans (by norm_num))).small⟩
      periodic := .of_forall h.periodic_I
      limit := fun p hp => h.limit_I _ (hp.trans (by norm_num))
      wave := ht.wave
      q_pos := ht.q_pos
      track := ht.track
      slack := fun _ _ => rfl
      book :=
        { page := fun _ _ => rfl
          reg := h.cd_E EBase.cd
          per := fun n => EBase.per.add (Cyl.picker_per.comp fun q =>
            mask q • (fieldE (a n) q - fieldE s q))
          time := h.periodic_E
          symm := fun n p => (EBase.sliced p).isSymm.add
            (((EAlg.Reduced.decode_sym _).sub (EAlg.Reduced.decode_sym _)).smul _)
          limit := h.limit_E EBase.cd
          step := ?_
          matches_cost := ?_
          residual := ?_ } }
  · simp only [e]
    exact h.step_E
  · simp only [e]
    exact h.cost_transfer _ ht.track
  · simp only [e]
    exact h.residual hc

end Input

end

/-!
## Choosing the chamber records

Choose clearance by separation of the feedback senders from the
limiting pre region. The year-by-year records then solve exactly
on a fixed thickening. All-width choices are allowed to depend on
the station.
-/

open Geometry

/-! ### Clearance -/

private def Region (Γ : RadGraph) := {p : X | rim ≤ rad (sp p) ∧ Γ.gap p ≤ 0}

private theorem region_width {Γ : RadGraph} {P : ℝ} {B : Set X}
    (hr : Γ.Reg 2 univ)
    (hp : 0 < P) (he : Function.Periodic Γ.r (P,0))
    (hb : Region Γ ⊆ B)
    (hann : B ⊆ ann)
    (ho : IsOpen B)
    (hper : Function.Periodic (· ∈ B) (tx P 0)) :
    ∃ w > 0, Metric.thickening w (Region Γ) ⊆ B := by
  have closed : IsClosed (Region Γ) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p h
    by_cases h₁ : rim ≤ rad (sp p)
    · have pos : 0 < Γ.gap p := not_le.mp (fun g => h ⟨h₁,g⟩)
      exact (hr.eventually_pos trivial pos).mono fun q hq he => hq.not_ge he.2
    · exact ((continuous_rad.comp continuous_sp).continuousAt.eventually
        (gt_mem_nhds (lt_of_not_ge h₁))).mono fun q hq he => hq.not_ge he.1
  let D := (Icc 0 P ×ˢ {x : V 3 | rad x ≤ 0.19})
  have compact : IsCompact ((txCLE 3 '' D) ∩ Region Γ) :=
    ((isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous).inter_right closed
  obtain ⟨w,hw,hsub⟩ := compact.exists_thickening_subset_open ho
    (inter_subset_right.trans hb)
  have periodic : Function.Periodic (· ∈ Region Γ) (tx P 0) := by
    intro p
    simp only [Region, mem_ofPred, RadGraph.gap, RadGraph.base,
      sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]
    have e := he (p 0, angle (sp p))
    simp only [Prod.mk_add_mk, add_zero] at e
    rw [e]
  refine ⟨w,hw,fun x hx => ?_⟩
  obtain ⟨p,hp',hd⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ico hp (p 0) 0
  let q := p + m • tx P 0
  have hq : q ∈ Region Γ := (periodic.zsmul m p).symm ▸ hp'
  have hD : q ∈ txCLE 3 '' D :=
    ⟨(q 0,sp q), ⟨by simpa [q] using Ico_subset_Icc_self hm,
      (hann (hb hq)).2.le⟩, tx_sp q⟩
  exact (hper.zsmul m x).mp (hsub (Metric.mem_thickening_iff.mpr
    ⟨q, ⟨hD,hq⟩, by simpa [q] using hd⟩))

private theorem periodic_time {E : Type*} {f : Ground E} {P} (hf : Function.Periodic f P) :
    Function.Periodic f.uncurry (tx P 0) := by
  intro p
  simp only [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, hf (p 0)]

private theorem footprint_time {E : Type*} [Zero E] {f : Ground E} {P}
    (hf : Function.Periodic f P) (p : X) :
    p + tx P 0 ∈ Ha.footprint f ↔ p ∈ Ha.footprint f := by
  have e := tsupport_comp_eq_preimage f.uncurry (Homeomorph.addRight (tx P 0))
  rw [show (f.uncurry ∘ (Homeomorph.addRight (tx P 0))) = f.uncurry from funext (periodic_time hf)] at e
  have ee : p + tx P 0 ∈ tsupport f.uncurry ↔ p ∈ tsupport f.uncurry :=
    (Set.ext_iff.mp e.symm) p
  simp only [Ha.footprint, mem_inter_iff, mem_preimage, sp_add, sp_tx, add_zero, ee]

private theorem senders_time {s : Ha.Setup} {P} (hp : s.Periodic P) :
    Function.Periodic (· ∈ s.senders) (tx P 0) := by
  intro p
  simp only [Ha.Setup.senders, mem_iUnion, mem_union, footprint_time (hp.sendX _),
    footprint_time (hp.sendC _), footprint_time (hp.sendA _)]

/-! ### Station -/

variable [Target] [Era] [Bench] [Scope] [Venue] [SiteCore] [SiteData]
    {env : Env} {s : Station} {a : ℕ → Station}

namespace Fixed

open Input
omit [Era]
variable (h : Fixed env s)
include h

private lemma cb : Cyl.Base (site s).g := h.center.header.base

public lemma IBase' : @IBase (base s) := by
  let := base s
  refine ⟨fun _ hp => h.cb.sliced_i (hp.le.trans (by norm_num)), ?_, ?_⟩
  · intro p hp v hpos hv
    have he : tx 0 (sp p) ⬝ᵥ v = sp p ⬝ᵥ sp v := by
      simp only [dotProduct]; rw [Fin.sum_univ_succ]; simp [sp_apply]
    rw [← he]
    apply (Cyl.rising_rad (rad_pos_iff.mp (by rw [hp]; norm_num))).mp
      (h.cb.rad_i (by rw [hp]; norm_num))
    · exact (h.cb.sliced_i (by rw [hp]; norm_num)).causal_iff.mpr ⟨hv,hpos.le⟩
    · rintro rfl; exact hpos.false
  · intro p hp
    obtain ⟨l,u⟩ := band (Icc_subset_Icc (by norm_num) (by norm_num) hp)
    have h₀ := h.cb.i_switch (x := p) ((show _ ≤ (0.124 : ℝ) by norm_num).trans l.le)
    rw [h.cb.ori_i (u.le.trans (by norm_num))] at h₀
    exact h₀

private lemma smoothE : ContDiff ℝ N (base s).e := by
  have le : (N : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (N : ℕ∞) ≤ ⊤)
  apply Cyl.contDiff_extendE le
  exact fun p _ => Cyl.contDiffAt_back le ((h.center.header.isCd.contDiffAt (Cyl.place_ne .e p)).of_le
    (Nat.cast_le.mpr h.farm))

private lemma slicedE (p) : Sliced ((base s).e p) :=
  Cyl.sliced_extendE (fun _ hp => h.cb.sliced_e (le_trans (by norm_num) hp.1.le)) p

public lemma radial : ∀ r ∈ Icc 0.114 0.14 ∪ Icc 0.182 0.202, Geometry.Radial (base s).e r := by
  rintro r hr x rfl v hv hv0
  rw [grad_dot]
  have eq : (base s).e x = _ := Cyl.extendE_eq (site s).e (hr.elim
    (fun h => Icc_subset_Icc le_rfl (by norm_num) h) (fun h => Icc_subset_Icc (by norm_num) le_rfl h))
  rw [eq] at hv
  rcases hr with hr|hr
  · exact h.cb.rad_e (Icc_subset_Icc (by norm_num) le_rfl hr) v hv hv0
  · exact h.cb.rad_e_rear (Icc_subset_Icc le_rfl (by norm_num) hr) v hv hv0

public lemma setup : Geometry.Setup (base s).e 0.114 0.202 where
  inner_nonneg := by norm_num
  lt := by norm_num
  reg _ _ :=
    have le : 2 ≤ N := by unfold reserve; omega
    ⟨(h.smoothE.of_le (by exact_mod_cast le)).contDiffAt,.of_forall h.slicedE⟩
  inflow _ _ _ := h.radial _ (.inl (by norm_num)) _
  outflow _ _ := h.radial _ (.inr (by norm_num)) _

private lemma east : (Scope.east s).RightE ⊤ (base s).P :=
  (show Scope.P s = (base s).P from h.center.period.symm) ▸ h.center.cipher.east

private lemma graph_choice [EdgeFacts]
    (good : EGood (site s).e (site s).P rim stop env.crease env.θ.G env.K env.farm.locus)
    {ep} (ht : Pin.Tangency (site s).e (site s).P env.K ep) :
    ∃ Γ : RadGraph, Γ.Reg 2 univ ∧ Function.Periodic Γ.r ((base s).P,0) ∧
      (∀ t x, rad x = 1 → Γ.r (t,x) ∈ Icc 0.14 0.188) ∧
      (env.crease = false →
        Γ = (edge (site s).e rim stop).extGraph ∧
        ∀ t x, rad x = 1 → Γ.r (t,x) ≤ 0.18) ∧
      (env.crease = true → Γ.r = fun _ => stop + 2 * 0.0001) := by
  by_cases e : env.crease = false
  · have hh := (good.north ep ht.toUp e).toEdge
    have bounds (t x) (hx : rad x = 1) :
        (edge (site s).e rim stop).extGraph.r (t,x) ∈ Ioo 0.14 0.18 := by
      rw [Sheet.ext_radius hx]
      exact good.bounds ep ht.toUp e _ _
    have periodic : Bichar.shift (site s).P (site s).e = (site s).e :=
      funext (h.center.header.echo.back .e)
    refine ⟨_, hh.ext_reg,
      (EdgeFacts.periodic hh h.center.header.P_pos periodic).ext_period, ?_,
      fun _ => ⟨rfl, fun t x hx => (bounds t x hx).2.le⟩, by simp [e]⟩
    exact fun t x hx => ⟨(bounds t x hx).1.le,(bounds t x hx).2.le.trans (by norm_num)⟩
  · refine ⟨⟨fun _ => _⟩, ⟨?_,fun _ _ => contDiffAt_const⟩, fun _ => rfl, ?_, fun he => (e he).elim,
      fun _ => rfl⟩ <;> intros <;> norm_num [stop]

private lemma eBase' [ECore]
    (bounds : ∀ t x, rad x = 1 → ECore.Γ.r (t,x) ∈ Icc 0.14 0.188)
    (hp : 0 < ECore.clearance) (hs : ECore.clearance ≤ 0.0001) :
    @EBase _ (base s) (gauge s) _ := by
  let := base s
  let := gauge s
  have hS := h.east.smooth.localS
  refine
    { cd := h.smoothE
      sliced := h.slicedE
      per := Cyl.extendE_per _
      smooth := hS.cd
      per_s := PerOn.mk ?_
      time_s := periodic_time h.east.periodic.localS
      radial := ?_
      clearance_pos := hp
      lower := ?_ }
  · intro x _ n
    change (Scope.east s).localS _ _ = (Scope.east s).localS _ _
    rw [time_add_latt4, sp_add_latt4]
    exact hS.per _ _ n
  · intro p hp v hv hv0
    obtain ⟨l,u⟩ := band (Icc_subset_Icc (by norm_num) (by norm_num) hp)
    rw [← grad_dot]
    exact h.radial _ (.inl ⟨le_trans (by norm_num) l.le, u.le.trans (by norm_num)⟩)
      p rfl v hv hv0
  · intro t x hx
    apply le_trans _ (bounds t x hx).1
    unfold radiusAt rim
    apply (add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num)) hs).trans
    norm_num

/-- Choosing clearance, also for use when not using pin geometry. -/
public lemma clearance (Γ : RadGraph) (src : ℝ → V 3)
    (hr : Γ.Reg 2 univ) (he : Function.Periodic Γ.r ((base s).P,0))
    (bounds : ∀ t x, rad x = 1 → Γ.r (t,x) ∈ Icc 0.14 0.188)
    (hA : env.crease = false →
      Γ = (edge (site s).e rim stop).extGraph ∧
      ∀ t x, rad x = 1 → Γ.r (t,x) ≤ 0.18) :
    letI := base s
    letI := gauge s
    ∃ c : ℝ,
      letI : ECore := ⟨Γ, src, c⟩
      EBase ∧ Clear s ∧ c ≤ 0.0001 ∧
        (env.crease = false → ClosedZone) ∧ (env.crease = true → c = 0.0001) ∧
        ∀ x, 0.124 < rad (sp x) → Γ.gap x ≤ 3 * c →
          x ∉ (Scope.east s).senders ∧ Coord.ricci BaseStation.ge x = 0 ∧
            Ein.C BiGauge.e BaseStation.ge x = 0 := by
  let := base s
  let := gauge s
  have lower : 0.124 < rim := by norm_num [rim]
  have sub_ann (x : X) (hx : 0.124 < rad (sp x)) (hg : Γ.gap x ≤ 0.0003) : x ∈ ann := by
    refine ⟨hx, ?_⟩
    unfold RadGraph.gap RadGraph.base at hg
    linarith only [hg,(bounds (x 0) _ (rad_angle (sp x))).2]
  let B := ann \ (Scope.east s).senders
  have oa : IsOpen ann := isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)
  have ob : IsOpen B := by
    obtain ⟨_,_,ht⟩ := h.east.timed
    exact oa.sdiff ht.isClosed_senders
  have sub : Region Γ ⊆ B := by
    rintro x ⟨hx,hg⟩
    have ha := sub_ann x (lower.trans_le hx) (hg.trans (by norm_num))
    refine ⟨ha, fun hs => ?_⟩
    obtain ⟨e,post⟩ := h.post _ ha hs
    rw [← (hA e).1] at post
    exact post.not_ge hg
  have perB : Function.Periodic (· ∈ B) (tx (base s).P 0) := by
    intro p
    simp only [B, Set.mem_sdiff, ann, mem_ofPred, sp_add, sp_tx, add_zero, senders_time h.east.periodic p]
  obtain ⟨w,hw,hsub⟩ := region_width hr h.east.periodic.pos he sub sdiff_subset ob perB
  obtain ⟨c,hp,hs,hc,hsmall⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 0.0001 ∧ (env.crease = true → c = 0.0001) ∧
        (env.crease = false → 3 * c < w) := by
    cases env.crease
    · refine ⟨min (w/4) _, by positivity, min_le_right .., by simp, fun _ => ?_⟩
      linarith only [min_le_left (w/4) 0.0001, hw]
    · exact ⟨_, by norm_num, le_rfl, fun _ => rfl, by simp⟩
  let : ECore := ⟨Γ,src,c⟩
  have quiet (x : X) (hx : 0.124 < rad (sp x)) (hg : Γ.gap x ≤ 3 * c) :
      x ∉ (Scope.east s).senders ∧ Coord.ricci BaseStation.ge x = 0 ∧
        Ein.C BiGauge.e BaseStation.ge x = 0 := by
    have ha := sub_ann x hx (hg.trans (by linarith only [hs]))
    have off : x ∉ (Scope.east s).senders := by
      intro hsen
      obtain ⟨e,pos⟩ := h.post x ha hsen
      rw [← (hA e).1] at pos
      have close : dist x (Γ.proj x) < w :=
        (Γ.dist_proj_le _).trans_lt (by rw [abs_of_pos pos]; exact hg.trans_lt (hsmall e))
      have mem : Γ.proj x ∈ Region Γ := by
        refine ⟨?_,(hr.gap_proj trivial).le⟩
        rw [RadGraph.proj, RadGraph.base, hr.rad_pt trivial (rad_angle _)]
        exact le_trans (by norm_num [rim]) (bounds _ _ (rad_angle _)).1
      exact (hsub (Metric.mem_thickening_iff.mpr ⟨_,mem,close⟩)).2 hsen
    have germ : BaseStation.ge =ᶠ[𝓝 x] expanding 0 (fieldE s) := by
      filter_upwards [oa.mem_nhds ha] with p hp
      rw [BaseStation.ge, expanding, expanding, h.base_E (Ioo_subset_Icc_self hp)]
    rw [Coord.ricci_congr germ, Ein.C_congr (.refl ..) germ]
    exact ⟨off, h.vacuum x ha off, h.gauge_zero x ha off⟩
  have hbase : EBase := h.eBase' bounds hp hs
  refine ⟨c,hbase,⟨w,hw,hsub⟩,hs,fun e => ?_,hc,quiet⟩
  refine ⟨?_, fun p _ hp hg => (quiet _ (lower.trans hp) hg.le).2⟩
  intro t x hx
  change Γ.r _ + 3 * c ≤ 3 / 16
  linarith only [(hA e).2 t x hx,hs]

end Fixed

namespace Input

variable (h : Input env s a)
include h

public theorem realize [EdgeFacts] [Pin.CongrAPI]
    (good : EGood (site s).e (site s).P rim stop env.crease env.θ.G env.K env.farm.locus)
    (cage : env.K ⊆ World.annulus)
    (cageC : env.crease = true → env.K = World.annulus)
    (tangent : ∃ ep, Pin.Tangency (site s).e (site s).P env.K ep)
    (pinned : env.pinned = true)
    (compat : @Compatible (gauge s)) :
    letI := base s
    letI := issue s a
    letI := gauge s
    letI : PinChoice := ⟨env.K⟩
    ∃ _core : ECore, ReadyE env.crease ∧
      Stamp env.crease env (site s).shell (Scope.scene s).setup (Scope.east s)
        (fun n => Scope.u (a n)) (fun n => Scope.v (a n)) := by
  let := base s
  let := issue s a
  let := gauge s
  let : PinChoice := ⟨env.K⟩
  obtain ⟨ep,ht⟩ := tangent
  have eq : ∀ x ∈ Pin.cage env.K, (site s).e =ᶠ[𝓝 x] BaseStation.e := by
    intro x hx
    have bound : rad (sp x) ∈ Icc 0.114 0.202 :=
      Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) (show _ ∈ Icc rim stop from cage hx)
    exact (Cyl.extendE_germ bound).mono fun _ h => (h _).symm
  obtain ⟨Γ,hr,he,bounds,hA,hC⟩ := h.graph_choice good ht
  let src := fun t => (Bichar.pRay (site s).e 0 ep t).1
  obtain ⟨c,hbase,clear,hs,closed,hc,quiet⟩ := h.clearance Γ src hr he bounds hA
  let : ECore := ⟨Γ,src,c⟩
  have lower : 0.124 < rim := by norm_num [rim]
  have prepared : Prepared :=
    ⟨h.station_ok,h.IBase',hbase,compat,h.schedule clear hbase⟩
  refine ⟨inferInstance,
    { prepared
      closedZone := closed
      stopCore := ?_
      period := h.center.period.trans h.period
      limit := fun p hp => h.limit_I _ (hp.trans (by norm_num))
      sliced := fun p hp => h.cb.sliced_i (hp.le.trans (by norm_num))
      smooth := h.center.cipher.west.smooth.localS.cd },
    { base := rfl
      pinned
      cage := rfl
      cageC
      pin := ⟨ep,ht,ht.congr eq, fun _ => rfl, ?_⟩
      graph := fun e => (hA e).1
      small := hs
      setup := h.setup
      radial := h.radial
      gaugeI := rfl
      gaugeE := rfl
      quiet := fun x hx hg =>
        have q := quiet x (lower.trans_le hx) hg
        ⟨q.1,q.2.2⟩
      issueI := fun n => congrFun (issueI _ _ n)
      issueE := h.issueE }⟩
  · intro e
    refine ⟨fun z => ?_, ?_⟩
    · change Γ.r z = stop + 2 * c
      rw [hC e, hc e]
    · change stop + 2 * c < _
      rw [hc e]
      norm_num [stop]
  · intro t
    change src t = _
    unfold src
    rw [← ht.pRay_eq eq]

end Input

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit
