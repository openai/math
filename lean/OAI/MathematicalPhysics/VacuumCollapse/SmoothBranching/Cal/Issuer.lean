module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ILog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Reporting the interior launch solution

From the projection hypotheses of chamber I, and tracking the scheduled
shrinking profile ("pitch"), we complete calibration and give the report
for the Engine. This condition on pitch need only be tested on a growing
window, a part of the prototype construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Issuer

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Set Filter Interior Interior.Console Interior.Camera Ultra CPU EAlg EAlg.Reduced
open Param (YY Y cal)
open Merger (reserve order2)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def slide (c : Camera) (i : ℕ) (x : V 4) :=
  decode (c.U (x + c.zv i))

def monitors (D : ℝ) (x : V 4) : Prop :=
  |x 0| ≤ D ∧ rad (sp x) ≤ 0.13235

structure Pitch [Device] [ELog] [Target] (c : Hy Camera) : Prop where
  period : Ev (c.T = cal.P)
  static : Ev (ELog.gauge.i = c.static)
  pitch : ∃ a : Hy ℝ, Ev (0 < a) ∧
    ∀ i : Hy ℕ, Late (i * c.T) → ∀ x : Hy (V 4),
      Ev (monitors (-Real.log (hc (i * c.T))) x) →
      Ev (Hit (reserve Target.r) x (slide c i - ELog.issue.i i) (hc (i * c.T) ^ a))

/-- We keep all hypotheses on the outside of the launch construction. -/
class Master [Device] [ELog] [Target] : Prop where
  exists_shine : ∃ c s β, Shine c s β ∧ Action c ∧ Shield c ∧ Pitch c

/-! ## Classical windows -/

section
open scoped RealArith

variable [Era]

def raw (i : ℕ) := Era.cal.smoothH (i * Era.cal.P)

def width (i : ℕ) := -Real.log (raw i)

lemma pos (i : ℕ) : 0 < Era.h i := Era.cal.h_pos _

lemma raw_pos (i : ℕ) : 0 < raw i := Era.cal.smoothH_pos _

lemma year : Tendsto Era.year atTop atTop :=
  Era.cal.tendsto_yearOfCycle.comp tendsto_natCast_atTop_atTop

lemma raw_mem : ∀ᶠ i in atTop, raw i ∈ Icc (Era.h i ^ 2) (Era.h i) := by
  filter_upwards [year.eventually (eventually_ge_atTop 1)] with i hi
  have e : Era.cal.year (i * Era.cal.P) = Era.year i := by
    simpa only [Calendar.time, Int.cast_natCast, Era.year] using Era.cal.year_time i
  constructor
  · refine le_trans ?_ (Era.cal.smoothH_lower _)
    rw [e, Era.h, sq, ← Calendar.h_add]
    exact Era.cal.h_strictAnti.antitone (Nat.add_le_add_left hi _)
  · exact (Era.cal.smoothH_upper _).trans_eq (congrArg Era.cal.h e)

lemma wavelength : Tendsto Era.h atTop (𝓝 0) := Era.cal.tendsto_h.comp year

lemma widens : Tendsto width atTop atTop := by
  apply tendsto_neg_atBot_atTop.comp
  apply Real.tendsto_log_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨Era.cal.smoothH_tendsto.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const Era.cal.P_pos), .of_forall raw_pos⟩

lemma watches {x : V 4} (hx : rad (sp x) < 0.13235) :
    ∀ᶠ y in (atTop : Filter ℕ) ×ˢ 𝓝 x, monitors (width y.1) y.2 := by
  have t : ∀ᶠ y in 𝓝 x, |y 0| ≤ |x 0| + 1 :=
    (continuous_apply 0).abs.continuousAt.eventually (ge_mem_nhds (by rarith))
  have r : ∀ᶠ y in 𝓝 x, rad (sp y) ≤ 0.13235 :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds hx)
  filter_upwards [tendsto_fst.eventually (widens.eventually
    (eventually_ge_atTop (|x 0| + 1))), tendsto_snd.eventually t, tendsto_snd.eventually r]
    with y hy ht hr
  exact ⟨ht.trans hy, hr⟩

/-- Any polynomial cost is eventually cheaper than the cycle number. -/
lemma charge (k : ℕ) (B : ℝ) :
    ∀ᶠ i : ℕ in atTop, B * (raw i ^ k)⁻¹ ≤ i := by
  have t : Tendsto (fun i : ℕ => i * Era.h i ^ (2 * k)) atTop atTop := by
    simpa only [Era.h, Era.year, Function.comp_def, Int.cast_natCast, Real.rpow_natCast]
      using (Era.cal.tendsto_cycle_mul_h_rpow (2 * k : ℕ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop B), raw_mem] with i hi hr
  rw [← div_eq_mul_inv]
  refine (div_le_iff₀ (pow_pos (raw_pos i) _)).mpr (hi.trans ?_)
  rw [pow_mul]
  gcongr
  exact hr.1

variable [Issue] [Target]

def Fits (c : Camera) (a : ℝ) : Prop :=
  0 < a ∧ ∀ᶠ i in atTop, ∀ x, monitors (width i) x →
    Hit (reserve Target.r) x (slide c i - Issue.i i) (raw i ^ a)

lemma Fits.precision {c : Camera} {a : ℝ} (h : Fits c a)
    {b : ℝ} (hb : b < a) {x : V 4} (hx : rad (sp x) < 0.13235) :
    TendsCAt (reserve Target.r) atTop
      (fun i => (Era.h i ^ b)⁻¹ • (slide c i - Issue.i i)) 0 x := by
  have p : ∀ᶠ y in (atTop : Filter ℕ) ×ˢ 𝓝 x,
      Hit (reserve Target.r) y.2 ((Era.h y.1 ^ b)⁻¹ • (slide c y.1 - Issue.i y.1))
        (Era.h y.1 ^ (a - b)) := by
    filter_upwards [tendsto_fst.eventually h.2, watches hx, tendsto_fst.eventually raw_mem]
      with y hy hw hm
    obtain ⟨d, e⟩ := hy _ hw
    refine ⟨d.const_smul ((Era.h y.1 ^ b)⁻¹), ?_⟩
    rw [jnorm_const_smul _ d, Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg (pos _).le b)),
      Real.rpow_sub (pos _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (e.trans (Real.rpow_le_rpow (raw_pos _).le hm.2 h.1.le))
      (inv_nonneg.mpr (Real.rpow_nonneg (pos _).le b))
  refine TendsCAt.of_tendsto_jnorm (p.mono fun _ h => h.1) ?_
  have t := wavelength.rpow_const (.inr (sub_pos.mpr hb).le)
  rw [Real.zero_rpow (sub_pos.mpr hb).ne'] at t
  exact squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) (p.mono fun _ h => h.2)
    (t.comp tendsto_fst)

lemma Fits.limit [BaseStation] [BiGauge] [ECore] {crease : Bool} {c : Camera} {a : ℝ}
    (h : Fits c a) (r : ReadyE crease)
    {x : V 4} (hx : rad (sp x) < 0.13235) :
    TendsCAt (reserve Target.r) atTop (slide c) BaseStation.i x := by
  have d := h.precision h.1 hx
  simp only [Real.rpow_zero, inv_one, one_smul] at d
  simpa only [Pi.sub_apply, sub_add_cancel, Pi.zero_apply, zero_add] using
    d.add (r.limit _ (hx.trans (by norm_num)))

end

section

def Rich [Era] (c : Camera) : Prop :=
  ContDiff ℝ ∞ c.U ∧ ∃ K : Set (V 10), IsCompact K ∧
  ∃ D : ℕ → ℝ, ∀ᶠ i in atTop, ∀ x, monitors (width i) x →
    c.U (x + c.zv i) ∈ K ∧
    ∀ k, jnorm k c.U (x + c.zv i) ≤ D k * (raw i ^ (2 * k))⁻¹

lemma slide_smooth {c : Camera} (sm : ContDiff ℝ ∞ c.U) (i) :
    ContDiff ℝ ∞ (slide c i) :=
  contDiff_iff_contDiffAt.mpr (fun _ =>
    decode_cd (sm.comp (contDiff_id.add contDiff_const)).contDiffAt)

lemma Rich.slow [Era] {c : Camera} (h : Rich c)
    {x : V 4} (hx : rad (sp x) < 0.13235) :
    SlowCAt atTop (fun i : ℕ => i) (slide c) x := by
  obtain ⟨sm, K, hk, D, cost⟩ := h
  refine ⟨.of_forall (fun _ => (slide_smooth sm _).contDiffAt), fun k => ?_⟩
  obtain ⟨C, -, f⟩ := jet_comp (k := k) (E := V 4) (Φ := decode) hk
    (fun _ _ => decode_cd contDiffAt_id)
  apply ((slow_const C).mul (slow_time.pow k)).of_le_real
  filter_upwards [watches hx, tendsto_fst.eventually cost,
    tendsto_fst.eventually (charge (2 * k) (D k)), tendsto_fst.eventually (eventually_ge_atTop 1)]
    with y hy g by_fee py
  obtain ⟨mem, fee⟩ := g _ hy
  apply (iteratedFDeriv_le_jnorm le_rfl).trans
  refine f (u := fun x => c.U (x + c.zv y.1)) ?_ mem (by exact_mod_cast py) ?_
  · exact ((sm.comp (contDiff_id.add contDiff_const)).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · exact (jnorm_comp_add_right ..).trans_le ((fee k).trans by_fee)

end

section

open Launch

variable [Era] [Target] [BaseStation] [Issue] [BiGauge] [BiSeries]

structure Preview [Scene] (c : Camera) : Prop where
  period : BaseStation.P = c.T
  proto : BiSeries.proto = decode ∘ c.U
  static : BiGauge.i = c.static
  wavelength : Scene.h = Era.h

namespace Preview
open SmoothBranching.Extensions

variable [Scene] {c : Camera} (p : Preview c)
include p

omit [Target] [Issue] in
lemma view : BiSeries.i = slide c := by
  funext i x
  rw [BiSeries.i, p.proto, p.period, add_comm]; rfl

omit [Target] [Issue] in
lemma print : protoPhys = c.printout := by
  unfold protoPhys
  rw [p.view]
  rfl

lemma tracks {a} (h : Fits c a) (q : 0 < Scene.q) : ProtoTrack where
  wave := by rw [p.wavelength]; exact .of_forall fun _ => rfl
  q_pos := q
  track := by
    rw [p.view]
    refine ⟨a / 2, half_pos h.1, fun x hx => ?_⟩
    exact (h.precision (half_lt_self h.1) (hx.trans (by norm_num))).of_le
      (by exact_mod_cast Nat.sub_le (reserve Target.r) 2)

variable [ECore] {crease : Bool} (r : ReadyE crease)
include r

lemma series {a} (h : Fits c a) (w : Rich c) : Merger.ISeries where
  limit _ hx := by rw [p.view]; exact h.limit r (hx.trans (by norm_num))
  slow _ hx := by rw [p.view]; exact w.slow (hx.trans (by norm_num))

lemma low {a} (h : Fits c a) (w : Rich c) : SeamLow := by
  have s := (sunset_cd (c := 0) contDiff_const).exp
  have lt : (0.1323 : ℝ) < 0.13235 := by norm_num
  exact {
    h_pos := by rw [p.wavelength]; exact .of_forall pos
    h_tends := p.wavelength ▸ Issuer.wavelength
    gauge := fun _ _ => r.smooth.contDiffAt
    sliced := by
      rintro _ ⟨x, (hx : rad _ ≤ _), rfl⟩
      simp [BaseStation.gi, contracting, stamp]
      exact r.sliced _ (by simpa using hx.trans_lt (by norm_num))
    tends := by
      unfold protoPhys
      rw [p.view]
      rintro _ ⟨x, (hx : rad _ ≤ _), rfl⟩
      have t := h.limit r (x := tx 0 x) (by simpa using hx.trans_lt lt)
      apply TendsCAt.of_le (n := (reserve Target.r : ℕ)) _
        (by exact_mod_cast Nat.add_le_add_left (by decide : 11061 ≤ 12000) Target.r)
      exact (s.contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)).tendsCAt.smul t
    smooth := by
      unfold protoPhys
      rw [p.view]
      exact .of_forall fun n _ _ => (s.smul (slide_smooth w.1 n)).contDiffAt
    symm := by
      unfold protoPhys
      rw [p.view]
      exact .of_forall fun _ _ _ => .of_forall fun _ => (decode_sym _).smul _
  }

lemma ready [Service] {a} (h : Fits c a) (w : Rich c) (q : 0 < Scene.q) (api : API) :
    ReadyI :=
  ⟨api, p.series r h w, p.tracks h q, p.low r h w⟩

end Preview

def Sharp (c : Camera) (k Q : ℕ) : Prop :=
  ∀ᶠ i in atTop, ∀ x : V 3, rad x ≤ 0.1323 →
    Hit k (tx 0 x) (c.printout i) (raw i ^ Shine.exposure k)⁻¹ ∧
    Hit k (tx 0 x) (PDE.Ein.C c.static (c.printout i)) (raw i ^ Q) ∧
    Hit k (tx 0 x) (PDE.Ein.F c.static (c.printout i)) (raw i ^ Q)

end

open Launch

private lemma ball {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : V 4 → G} {b : ℝ} (hb : 0 < b)
    (h : ∀ x : V 3, rad x ≤ 0.1323 → Hit k (tx 0 x) f b) :
    PDE.CBall k seam f b :=
  ⟨hb.le, by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).1, by
    rintro _ ⟨x, hx, rfl⟩; exact (h x hx).2⟩

def order (j : ℕ) := 2 * Shine.exposure (j + 15)

lemma Preview.high [Era] [BaseStation] [BiGauge] [BiSeries] [Scene] {c : Camera}
    (p : Preview c) {Q} (h : Sharp c (Scene.j0 + 15) Q) :
    SeamHigh (order Scene.j0) Q := by
  unfold SeamHigh
  rw [p.wavelength, p.print, p.static]
  filter_upwards [raw_mem, h] with i hi g
  have f := pow_le_pow_left₀ (raw_pos i).le hi.2 Q
  have e := pow_pos (pos i) Q
  refine ⟨ball (inv_pos.mpr (pow_pos (pos i) _)) ?_,
    ball e (fun x hx => (g x hx).2.1.mono f),
    ball e (fun x hx => (g x hx).2.2.mono f)⟩
  intro x hx
  apply (g x hx).1.mono
  apply inv_anti₀ (pow_pos (pos i) _)
  rw [order, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hi.1 _

/-! ## Exporting window assertions -/
variable [Device] [Running] [DeviceOK]

lemma ends : Long.Ends where
  early e := e.not_std ((deviceClock_std_yr.map (· 0)).mono Param.YY_le_TicketLvl)
  late := ⟨cal.startTime Y, .of_forall (cal.year_startTime Y).ge⟩
  anti := deviceClock_mono
  tends := deviceClock_hc_tends

variable [Target] {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}

section

variable (sh : Shine c s β) (per : Ev (c.T = cal.P))
include sh per

lemma ev_rich : Ev (fun [_] => @Rich era c) := by
  obtain ⟨D, fee⟩ := sh.expensive
  have e : Ev (∀ᶠ i in atTop, ∀ x, monitors (@width era i) x →
      c.U (x + c.zv i) ∈ s.val ∧
      ∀ k, jnorm k c.U (x + c.zv i) ≤ D k * (@raw era i ^ (2 * k))⁻¹) := by
    apply cycle_ev ends sh.pos
    intro i late
    apply ev_forall.mpr
    intro x
    apply ev_imp.mpr
    intro hx
    let : Scale := ⟨hc (i * c.T)⟩
    have al := late.alive
    have eq : Ev (hc (i * c.T) = @raw era i) :=
      filter_all _ => by rw [¡per]; rfl
    have d : (x + c.zv i) 0 - i * c.T ≲[powb] 1 := by
      refine Budget.Bound.trans (Budget.of_bound _ ?_) (al.ok.L_sub.1.mono sub_le_powb)
      apply Bound.of_abs_le
      exact filter_all _ => by
        change |x 0 + i * c.T - i * c.T| ≤ |Real.log (hc (i * c.T))⁻¹|
        rw [add_sub_cancel_right, ¡eq, Real.log_inv]
        exact (¡hx).1.trans (le_abs_self _)
    have r : Room (x + c.zv i) := filter_all _ => by
      change rad (sp x + 0) ≤ _
      rw [add_zero]
      exact (¡hx).2.trans (by norm_num)
    have lo := sh.low _ (al.shift d).late r
    exact filter_all _ => by
      rw [← ¡eq]
      exact ⟨(¡lo).1, ¡(fee _ al _ d r)⟩
  exact filter_all _ => ⟨¡sh.smooth, _, (¡sh.ok).compact, D, ¡e⟩

lemma ev_sharp [ReducedAPI] (shield : Shield c)
    {k Q : Hy ℕ} (sk : Std YY k) (sQ : Std YY Q) :
    Ev (fun [_] => @Sharp era c k Q) :=
  filter_all _ => by
    have r : @raw era = (fun i : ℕ => hc (i * c.T)) := by rw [¡per]; rfl
    unfold Sharp
    rw [r]
    exact ¡(sh.sharp_ev shield ends k Q sk sQ)

end

variable [ELog]

lemma ev_fits (p : Pitch c) :
    Ev (∃ a, @Fits era ELog.issue _ c a) := by
  obtain ⟨a, pos, fit⟩ := p.pitch
  have posT : Ev (0 < c.T) := filter_all _ => by rw [¡p.period]; exact cal.P_pos
  apply ev_exists.mpr
  refine ⟨a, ev_and.mpr ⟨pos, cycle_ev ends posT ?_⟩⟩
  intro i late
  have eq : Ev (hc (i * c.T) = @raw era i) :=
    filter_all _ => by rw [¡p.period]; rfl
  refine ev_forall.mpr (fun x => ev_imp.mpr (fun hx => ?_))
  have hw : Ev (monitors (-Real.log (hc (i * c.T))) x) :=
    filter_all _ => by rw [¡eq]; exact ¡hx
  exact filter_all _ => by rw [← ¡eq]; exact ¡(fit i late x hw)

/-! ## Reporting -/

def Signed [Era] [BaseStation] [Issue] [BiGauge] [BiSeries] [Scene] [Service]
    (d : Camera) : Prop :=
  ReadyI ∧ ∀ Q, Sharp d (Scene.j0 + 15) Q → SeamHigh (order Scene.j0) Q

variable [Fork] [EReport]

lemma sign (p : Pitch c) (rich : Ev (fun [_] => @Rich era c))
    {j q : Hy ℕ} (pr : Project c j q) :
    Ev (∃ svc : Service, @Signed _ era ELog.base ELog.issue ELog.gauge
      (series era ELog.base ELog.issue (decode ∘ c.U))
      ⟨@Era.h era, j, q⟩ svc c) :=
  filter_all _ => by
    let : Era := era
    let : BaseStation := ELog.base
    let : Issue := ELog.issue
    let : BiGauge := ELog.gauge
    let : ECore := ELog.core
    let : BiSeries := series era ELog.base ELog.issue (decode ∘ c.U)
    let : Scene := ⟨Era.h, j, q⟩
    have r : ReadyE Fork.crease := ¡EReport.ev
    have preview : Preview c := ⟨r.period.trans (¡p.period).symm, rfl, ¡p.static, rfl⟩
    have step : ∀ᶠ i : ℕ in atTop, hc (i * c.T) ∈ Icc (Era.h i ^ 2) (Era.h i) := by
      rw [¡p.period]
      exact raw_mem
    obtain ⟨svc, api⟩ := (¡pr).2 Era.h step preview.period preview.proto preview.static
    obtain ⟨_, fits⟩ := ¡(ev_fits p)
    exact ⟨svc, preview.ready r fits ¡rich (¡pr).1 api, fun _ => preview.high⟩

variable [Master] [ReducedAPI] [PlantAPI] [Long.API]

theorem award : ∃ _ : ILog, IReport := by
  obtain ⟨c, s, β, sh, ac, shield, p⟩ := Master.exists_shine
  obtain ⟨j, q, sj, sq, pr⟩ := sh.project ends ac
  obtain ⟨svc, ok⟩ := ev_exists.mp (sign p (ev_rich sh p.period) pr)
  let log : ILog := ⟨decode ∘ c.U, ⟨@Era.h era, j, q⟩, svc⟩
  refine ⟨log, {
    ev := filter_all _ => (¡ok).1
    j0 := sj
    q := sq
    high := ⟨order j, sj.map _, fun Q sQ => ?_⟩
  }⟩
  have sharp := ev_sharp sh p.period shield (sj.map (· + 15)) sQ
  exact filter_all _ => (¡ok).2 _ ¡sharp

@[instance_reducible]
def write : ILog := award.choose

theorem write_ok : @IReport _ _ _ _ write := award.choose_spec

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.Issuer.write SmoothBranching.Cal.Issuer.write_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Issuer
