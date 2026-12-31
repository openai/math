module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacCrate
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacHome
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Chamber certificates

Damping persistence. Checks for regularity of the coefficients,
channels, etc. for trial profiles in the shrinking chamber.
Ordinary profiles near a good reference; compatibility with
the geometry and renewal theories.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.UPar
open SmoothBranching

open Set Branching.Ha SmoothBranching.Ha Branching.Gear SmoothBranching.Gear Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Filter
open scoped ENat ContDiff Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

open scoped FastGround AlmanacFast

local notation "Film" => Ground (Ten ℝ)

namespace Ha.Bench
open SmoothBranching.Ultra.Extensions

/-! ## Damping, safety and studio persistence -/

variable {s : Scene} {P : ℝ} {u : Film} {K : Set (V 3)}

private theorem calm_env (h : Season s P u K) :
    Continuous (s.env u).uncurry :=
  (h.shape.env (k := 1) orthodox u).cd.continuous

private theorem season_primed (h : Season s P u K) (hd : Dry P K u (s.env u))
    {v : ℝ} (hp : s.paint = Paint.basic (-v)) :
    Primed P K u (s.env u) v where
  period := h.periodic
  periodParam := h.period.env orthodox h.periodic
  smooth _ _ := h.field.at trivial
  cont _ _ := (calm_env h).continuousAt
  dell x _ := by
    rw [uncurry, Scene.env, Doctrine.env_dell]
    simp only [Scene.actDell, poke, hp, Paint.basic, Pi.zero_apply, Pi.smul_apply, smul_zero,
      add_zero, mul_neg, neg_mul, tx_single_zero]
  damped := hd

private theorem little_near {a : Hy ℝ} (h : a ≺₀ 1) : Near (𝓝 (0 : ℝ)) a := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa [Ev] using (little_one_iff.mp h).lt_mul hε

private theorem near_move {E : Type} [NormedAddCommGroup E] {x : E} {y z : Hy E}
    (hy : Near (𝓝 x) y) (h : ‖z - y‖ ≺₀ 1) : Near (𝓝 x) z :=
  hy.trans_dist (by simpa only [dist_eq_norm_sub'] using little_near h)

/-- Evaluate-periodically-at-`z` converges to evaluate at a standard
point, for continuous periodic profiles. Continuity only needed at that
point. -/
private theorem settled (h : IsCompact K) (hp : 0 < P) (z : Hy (V 4)) (hz : Ev (sp z ∈ K)) :
    ∃ w, sp w ∈ K ∧ ∀ {E : Type} [TopologicalSpace E] (f : Ground E),
      Function.Periodic f P → ContinuousAt f.uncurry w →
      Near (𝓝 (f.uncurry w)) (f.uncurry z) := by
  let m : Hy ℤ := (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).exists.choose
  have ht : Ev (z 0 + m • P ∈ Icc 0 (0 + P)) :=
    .of_forall (Ico_subset_Icc_self (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).exists.choose_spec)
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near ht
  obtain ⟨x, hx, hx'⟩ := h.exists_near hz
  have hw : Near (𝓝 (tx t x)) (tx (z 0 + m • P) (sp z)) :=
    (ht.prodMk hx').map_nhds (txCLE 3).continuous.continuousAt
  refine ⟨_, ?_, fun f hf hc => (hw.map_nhds hc).congr (.of_forall ?_)⟩
  · rwa [sp_tx]
  · intro
    rw [uncurry_tx, hf.zsmul m, uncurry]

private def Cert (K : Set (V 3)) (s : Scene) (u : Film)
    (e : Ground Reduced.Energies) : Prop :=
  ∀ z, sp z ∈ K → Reduced.Damped ((s.env u).uncurry z).1.1 (Reduced.body (u.uncurry z))
    ((s.C u).uncurry z) (e.j1.uncurry z)

/-- Either the full environment is controlled or, with first-jet
control, just the target-independent settings and the scale derivative. -/
def DampingClose (s : Scene) (u : Film) (s' : Hy Scene) (v : Hy Film)
    (K : Set (V 3)) : Prop :=
  (Feeling (s.env u) (s'.env v) K ∧
    (Feeling u.j1 v.j1 K ∨ Feeling (s.C u) (s'.C v) K)) ∨
  (Feeling (fun t x => (s.env u t x).1.1.2) (fun t x => (s'.env v t x).1.1.2) K ∧
    Feeling (fun t x => (s.env u t x).2.1.1) (fun t x => (s'.env v t x).2.1.1) K ∧
    Feeling u.j1 v.j1 K)

/-- Substitute environment with the relevant slots updated. -/
private def mimic (p q : Reduced.Param) : Reduced.Param :=
  (((p.1.1.1,q.1.1.2),p.1.2),(q.2.1.1,p.2.1.2),p.2.2)

open EAlg.Reduced in
private theorem mimic_transfer (p p' : Param) (j : Jet1 (Ten ℝ)) {e : Jet1 Energies} :
    Damped (mimic p p').1.1 (body j.1) (C (mimic p p',j)) e →
    Damped p'.1.1 (body j.1) (C (p',j)) e := by
  intro h
  apply h.congr
  · rfl
  rw [C_eq, C_eq]
  simp only [m0, state, add_sub_cancel_right]
  rfl

private theorem persist_cert (h : Season s P u K) {e : Ground Reduced.Energies}
    (hp : Function.Periodic e P) (hc : ∀ z, sp z ∈ K → ContDiffAt ℝ 1 e.uncurry z)
    (hd : Cert K s u e)
    {s' : Hy Scene} {v : Hy Film}
    (hu : Feeling u v K) (hdc : DampingClose s u s' v K) :
    Ev (Cert K s' v e) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨w, hw, hlimit⟩ := settled h.compact h.period.setup.pos z hz
  -- Take limits at w
  have energy := hlimit _ (periodic_j1 hp) (by
    rw [uncurry_j1]
    exact (j1_cd (m := 0) (hc w hw) (by simp)).continuousAt)
  have jet := hlimit _ (periodic_j1 h.periodic) (h.field.j1.at trivial).continuousAt
  have env := hlimit (s.env u) (h.period.env orthodox h.periodic) (calm_env h).continuousAt
  have field : Near (𝓝 (u.uncurry w)) (v.uncurry z) :=
    near_move jet.fst (hu (z 0) _ hz)
  -- Recover convergence of C, if not given
  have damp := hd w hw
  have cc : ContinuousAt Reduced.C ((s.env u).uncurry w, u.j1.uncurry w) :=
    (Reduced.C_cd (x := ((s.env u).uncurry w, u.j1.uncurry w))
      (contDiffAt_id (n := 0)) damp.sliced).continuousAt
  have body := field.map_nhds (Reduced.body_deriv _).continuousAt
  rcases hdc with ⟨he,hj⟩ | ⟨hs,hd,hj⟩
  · have env' : Near (𝓝 ((s.env u).uncurry w)) ((s'.env v).uncurry z) := near_move env (he (z 0) _ hz)
    have C : Near (𝓝 ((s.C u).uncurry w)) ((s'.C v).uncurry z) := by
      rcases hj with hj|hj
      · exact (env'.prodMk (near_move jet (hj (z 0) _ hz))).map_nhds cc
      · exact near_move ((env.prodMk jet).map_nhds cc) (hj (z 0) _ hz)
    exact (env'.fst.fst.prodMk (body.prodMk (C.prodMk energy))).open Reduced.isOpen_damped damp
  · have env' : Near (𝓝 ((s.env u).uncurry w))
        (mimic ((s.env u).uncurry z) ((s'.env v).uncurry z)) :=
      ((env.fst.fst.fst.prodMk (near_move env.fst.fst.snd (hs _ _ hz))).prodMk env.fst.snd).prodMk
        (((near_move env.snd.fst.fst (hd _ _ hz)).prodMk env.snd.fst.snd).prodMk env.snd.snd)
    have C := (env'.prodMk (near_move jet (hj (z 0) _ hz))).map_nhds cc
    exact ((env'.fst.fst.prodMk (body.prodMk (C.prodMk energy))).open Reduced.isOpen_damped damp).mono
      (fun h => mimic_transfer ((s.env u).uncurry z) ((s'.env v).uncurry z) (v.j1.uncurry z) h)

variable {v : Hy Film}

private theorem felt (h : Feeling u v K) {ε : ℝ} (he : 0 < ε) :
    Ev (∀ t x, x ∈ K → ‖v t x - u t x‖ < ε) :=
  ev_forall.mpr fun t => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (little_near (h t x hx)).ev_lt (.const _) he

private theorem ready_ev [ClipAPI] {γ : ℕ} (hK : IsCompact K)
    (hc : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P)
    (hr : Ready γ K u) (h : Feeling u v K) :
    Ev (Ready γ K v) := by
  obtain ⟨_, he, f⟩ := ClipAPI.ready_open hK hc hp hu hr
  exact (felt h he).mono (f _)

private theorem good_ev [ClipAPI] (hK : IsCompact K)
    (hc : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u t x)) (h : Feeling u v K) :
    Ev (∀ t x, x ∈ K → Reduced.Good (v t x)) := by
  obtain ⟨γ, hr⟩ := (ClipAPI.eventually_ready hK hc hp hu hg).exists
  exact (ready_ev hK hc hp hu hr h).mono fun f t x hx => ClipAPI.safe_good (f t x hx)

private theorem out_ev [PanelAPI]
    (hc : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u t x)) (h : Feeling u v K)
    {a b : ℝ} (ho : Outflow (met u) (Icc a b)) (ha : 0 < a)
    (hsub : ∀ x, rad x ∈ Icc a b → x ∈ K) :
    Ev (Outflow (met v) (Icc a b)) := by
  obtain ⟨_, he, f⟩ := PanelAPI.outflow_open isCompact_Icc
    (fun _ hx => ha.trans_le hx.1) hc hp hu (fun _ _ hx => hg _ _ (hsub _ hx)) ho
  exact (felt h he).mono fun g => f _ fun _ _ hx => g _ _ (hsub _ hx)

private theorem out_evE [PanelAPI]
    (hc : Continuous u.uncurry) (hp : 0 < P) (hu : Function.Periodic u P)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u t x)) (h : Feeling u v K)
    {a b : ℝ} (ho : OutflowE (met u) (Icc a b)) (ha : 0 < a)
    (hsub : ∀ x, radF x ∈ Icc a b → x ∈ K) :
    Ev (OutflowE (met v) (Icc a b)) := by
  obtain ⟨_, he, f⟩ := PanelAPI.outflow_openE isCompact_Icc
    (fun _ hx => ha.trans_le hx.1) hc hp hu (fun _ _ hx => hg _ _ (hsub _ hx)) ho
  exact (felt h he).mono fun g => f _ fun _ _ hx => g _ _ (hsub _ hx)

theorem persist_damped (h : Season s P u K) (hd : s.Damped P u K) {s' : Hy Scene}
    (hu : Feeling u v K) (hdc : DampingClose s u s' v K) :
    Ev (s'.Damped P v K) := by
  obtain ⟨e, hp, hc, hd⟩ := hd
  have hp' : Function.Periodic (Ground.curry e) P := fun t => funext fun x => by
    change e (tx (t + P) x) = e (tx t x)
    simpa only [← tx_add, add_zero] using hp (tx t x)
  have hd' : Cert K s u (Ground.curry e) := by
    unfold Cert
    rw [uncurry_j1, uncurry_curry]
    exact hd
  refine (persist_cert h hp' (by rw [uncurry_curry]; exact fun _ _ => hc.contDiffAt)
    hd' hu hdc).mono fun g => ⟨e, hp, hc, ?_⟩
  unfold Cert at g
  rw [uncurry_j1, uncurry_curry] at g
  exact g

theorem makeThermostatAPI [ClipAPI] [PanelAPI] : ThermostatAPI where
  primed := season_primed
  damped h hd _ _ he hu hj := persist_damped h hd hu (.inl ⟨he,hj⟩)
  dry {s P u K} h hd _ _ he hu hj := by
    obtain ⟨e, hp, hd⟩ := hd
    have hd' : Cert K s u e := fun z hz => by
      have g := (hd z hz).2
      rw [← uncurry_j1, ← uncurry_j1] at g
      exact g
    refine (persist_cert h hp (fun z hz => (hd z hz).1)
      hd' hu (.inl ⟨he,hj⟩)).mono fun g => ⟨e, hp, fun z hz => ⟨(hd z hz).1, ?_⟩⟩
    rw [← uncurry_j1, ← uncurry_j1]
    exact g z hz
  ready hK hc hp hu hr _ h := ready_ev hK hc hp hu hr h
  persistI h hc hu _ hv _ _ hs _ hf := by
    have hp := h.setup.periodic.pos
    have hg := good_ev isCompact_ki hc hp hu h.good hv
    have ho := out_ev hc hp hu h.good hv h.out (by norm_num) (fun _ hx => hx.2)
    filter_upwards [hs, hf, hg, ho] with _ hs hf hg ho
    obtain ⟨_, hp, ht⟩ := hs.timed
    refine ⟨hs, Paint.basic_smooth _, hs.periodic.shrink, ⟨_, hp, ht.shrink⟩, ?_,
      h.damp, h.pad, hf, hg, ho⟩
    simp only [Setup.shrink, Paint.basic, footprint_zero, empty_subset]
  persistE h hc hu _ hv _ _ hs _ hx := by
    have hp := h.setup.periodic.pos
    have hg := good_ev (isCompact_ke _) hc hp hu h.good hv
    have hr := out_evE hc hp hu h.good hv h.rim (by norm_num)
      (fun _ hx => ⟨hx.1, (hx.2.trans (by norm_num)).trans h.radius.1⟩)
    have he := out_evE hc hp hu h.good hv h.edge (by norm_num)
      (fun _ hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩)
    filter_upwards [hs, hx, hg, hr, he] with _ hs hx hg hr he
    exact ⟨hs, hx, h.radius, hg, hr, he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Bench.makeThermostatAPI

end Ha.Bench

namespace Stab.Almanac

open Ha.Bench

variable {θ : Turf}

/-! ## Configuration in chamber I -/

/-- Bare spatial hypotheses for machine geometry. -/
structure Roomy (τ : Take θ) (p : Props) : Prop where
  studio : StudioI τ.scene τ.damp τ.k τ.u 0 τ.P
  ready : Ready p.γ ki τ.u
  per : τ.u.Per univ

section

variable {τ : Take θ} {p : Props} {k : ℕ∞}

def Hall (τ : Take θ) (k : ℕ∞) : Prop :=
  StudioI τ.scene τ.damp τ.k τ.u k τ.P

namespace Hall

variable (h : Hall τ k)
include h

theorem shape : Shape k τ.scene :=
  ⟨⟨h.setup.smooth, h.paint⟩, h.timed, h.periodic.setup.span_pos⟩

theorem sensor (z : V 4) (hz : z ∈ τ.setup.sensors) : sp z ∈ ki :=
  (show rad (sp z) < 0.120 from h.setup.supp (.inl hz)).le.trans (by norm_num)

theorem matches_clip [ClipAPI] (hr : Ready p.γ ki τ.u) :
    Matches τ p := by
  have g := ClipAPI.match_ready (s := τ.scene) hr h.sensor
  exact ⟨g.env, funext fun _ => g.denv,
    fun t x hx => congrArg (· + _) (g.eval (hr _ _ hx)), fun b v t x hx => by
      cases b
      · exact congrArg (fun a => a.resid (v.j2 t x) + _) (g.lc (hr _ _ hx))
      · exact congrArg (· + _) (g.deval (hr _ _ hx)),
    fun t x hx => g.lc (hr _ _ hx)⟩

theorem pad_subset : tsupport τ.damp.pad ⊆ shopI.out := by
  have hs : Function.support τ.damp.pad ⊆ ball 0.120 := by
    intro x hx
    obtain ⟨n,hn⟩ := exists_grid_cube x
    refine ⟨n, h.pad ⟨subset_tsupport _ ?_, hn⟩⟩
    rw [Function.mem_support, h.damp.pc]
    exact hx
  exact (closure_mono hs).trans fun x hx => mem_ball.mpr
    (((mem_closure_ball (by norm_num) (by norm_num)).mp hx).trans_lt (by norm_num))

theorem frequency : 0 ≤ τ.k :=
  h.freq.elim (fun g => g.ge) (fun g => zero_le_one.trans g)

theorem pos : 0 < τ.P := h.setup.periodic.pos

theorem settings_real : Settings (τ.real p) shopI :=
  ⟨trivial, fun _ _ e => (by cases e), ⟨_, h.pos, h.damp⟩, h.frequency,
    fun _ => ⟨h.pad_subset, fun _ => disjoint_empty _⟩, fun _ => schedule_duty h.shape _⟩

theorem real_period (hp : Function.Periodic τ.u τ.P) :
    (τ.real p).Periodic τ.P :=
  period_real h.periodic hp h.damp.pp

theorem para_period (hp : Function.Periodic τ.u τ.P) :
    (τ.mach p).Periodic τ.P :=
  period_mach h.periodic hp h.damp.pp

variable [PanelAPI]

theorem settings_para : Settings (τ.mach p) shopI :=
  ⟨rfl, fun _ _ e => by cases e; exact ⟨PanelAPI.acceptsI, PanelAPI.acceptsI⟩,
    ⟨_, h.pos, h.damp⟩, h.frequency, fun _ => ⟨h.pad_subset, fun _ => disjoint_empty _⟩,
    fun g => (g rfl).elim⟩

theorem drum_good : (p.drum τ).Good shopI :=
  ⟨h.pos, PanelAPI.acceptsI.out, PanelAPI.acceptsI.inner _⟩

end Hall

theorem entry_le : Machine.threshold ≤ 200000 := by norm_num [Machine.threshold]

theorem Hall.run [PanelAPI] (h : Hall τ k)
    (h₁ : (τ.real p).Ready shopI 200000 univ)
    (h₂ : (τ.mach p).Ready shopI 200000 univ) (hp : Function.Periodic τ.u τ.P) :
    Operational τ p :=
  ⟨h.real_period hp, h.para_period hp, h₁, h₂,
    τ.mach_para p, h₂.of_le le_rfl entry_le, h.drum_good, h.para_period hp, fun _ => rfl⟩

namespace Roomy

variable (h : Roomy τ p)
include h

theorem hall : Hall τ 0 := h.studio

variable [PanelAPI]

theorem fit_real : (τ.real p).Fit shopI :=
  ⟨PanelAPI.goodI, PanelAPI.pastI h.studio.out h.ready h.per, Shop.past_empty,
    fun _ _ _ _ hx => hx.elim⟩

theorem fit_para : (τ.mach p).Fit shopI :=
  ⟨PanelAPI.goodI, h.fit_real.out, Shop.past_empty, fun _ _ _ _ hx => hx.elim⟩

end Roomy
end

/-! ## One-trial verification -/

/-- Coefficient regularity for one trial. -/
structure Seed (b : Budget) (p : Hy Props) (τ : Hy (Take θ)) : Prop where
  real : Matter b (τ.real p)
  delay : ∃ n, Bell b n (τ.real p).delay ∧
    ∀ i : ℕ, i < n → (τ.real p).delay.sender i ≲g[b, WS 200000 0 univ] 1

variable {b : Budget} {p : Hy Props} {T : Hy (Set ℝ)} {r : ℝ}

namespace Seed

variable {τ : Hy (Take θ)} {c : Hy ℝ} (h : Seed b p τ)
include h

theorem para : Matter b (τ.mach p) := ⟨h.real.iso, h.real.per, h.real.hyp⟩

variable [PanelAPI] [RegAPI] (ht : Ev (Roomy τ p))

include ht

/-- Regularity to a given level on a given slab. -/
theorem regular (hc : Huge b c) (hr : Machine.threshold ≤ r)
    (hl : (τ.real p).lc ≲g[b, WS r 0 T] 1)
    (hv : ∀ i : ℕ, Ev (i < (τ.real p).delay.count) →
      (τ.real p).delay.sender i ≲g[b, WS r 0 T] 1) :
    Ev ((τ.real p).Regular shopI r T c ∧ (τ.mach p).Regular shopI r T c) :=
  let ⟨_, hd, _⟩ := h.delay
  ev_and.mpr ⟨h.real.regular_huge hd
    (ht.mono fun g => g.hall.settings_real) (ht.mono fun g => g.fit_real) hc hr hl
    (fun i hi => hv i (hd.count.mono fun h => h.symm ▸ hi)),

    h.para.regular_huge_no (.of_forall rfl)
      (ht.mono fun g => g.hall.settings_para) (ht.mono fun g => g.fit_para) hc hr hl⟩

theorem regular_entry (hc : Huge b c) :
    Ev ((τ.real p).Regular shopI 200000 univ c ∧ (τ.mach p).Regular shopI 200000 univ c) :=
  let ⟨_, hd, he⟩ := h.delay
  h.regular ht hc entry_le (h.real.cake le_rfl).cake_ws (fun i hi => he i (by
    obtain ⟨_, hi, e⟩ := (hi.and hd.count).exists
    exact hi.trans_eq e))

theorem regular_afford :
    ∃ c : Hy ℝ, c ≲[b] 1 ∧
      Ev ((τ.real p).Regular shopI 200000 univ c ∧ (τ.mach p).Regular shopI 200000 univ c) :=
  afford (p := fun c => (τ.real p).Regular shopI 200000 univ c ∧
    (τ.mach p).Regular shopI 200000 univ c) (fun _ => h.regular_entry ht)

theorem operational :
    Ev (Function.Periodic τ.u τ.P → Operational τ p) := by
  obtain ⟨_, _, he⟩ := h.regular_afford ht
  exact filter_all _i => (¡ht).hall.run (¡he).1.ready (¡he).2.ready

end Seed

/-! ## The seed and estimates from a crate -/

variable {B : Hy Ultra.Box} {k l j : ℕ} {base : Setup}

structure Shelf (b : Budget) (B : Hy Ultra.Box) (k l : ℕ) (base : Setup)
    (p : Hy Props) (τ : HC (Take θ)) : Prop where
  crate : Crate b B k l base τ.scene τ.u
  std : ∃ γ, Ev (p.γ = γ)

namespace Shelf

variable {τ : HC (Take θ)} (h : Shelf b B k l base p τ)

def channels (s : Setup) : ℕ :=
  s.nx + (s.nc + (s.na + 1))

include h in
theorem configuration :
    Ev (B.At ((τ.real p).delay.count = channels base ∧ (τ.real p).delay.span = base.span)) := by
  filter_upwards [h.crate.mix.keys] with _ hk _ hs
  exact ⟨(channels_key (hk hs)).symm, (hk hs).span.symm⟩

private theorem goods_congr {D D' : Hy Doctrine} (e : Ev (D = D'))
    (h : Goods b B τ.scene D τ.u r j T) :
    Goods b B τ.scene D' τ.u r j T where
  lc := h.lc.congr (e.mono fun g => by rw [g])
  feed := h.feed.congr (e.mono fun g => by rw [g])
  recv := h.recv.congr (e.mono fun g => by rw [g])
  sensor i := (h.sensor i).congr (e.mono fun g => by rw [g])
  sender i := (h.sender i).congr (e.mono fun g => by rw [g])

section

variable [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI]

include h

theorem stored : Stored b B τ.scene (clip p.γ) τ.u l :=
  let ⟨γ, e⟩ := h.std
  fun _ _ hr hk =>
    goods_congr (e.mono fun h => congrArg clip h.symm) (h.crate.stored γ _ _ hr hk)

theorem goods (hr : 8 ≤ r) (hk : r + j + 2 ≤ k)
    (hu : τ.u.j2x ≲g[b, (WS r j T).box B] 1) :
    Goods b B τ.scene (clip p.γ) τ.u r j T :=
  let ⟨γ, e⟩ := h.std
  goods_congr (e.mono fun h => congrArg clip h.symm) (h.crate.goods γ hr hk hu)

theorem entry_goods : Goods b B τ.scene (clip p.γ) τ.u 200000 0 univ :=
  h.stored _ _ (by norm_num) (by
    have : (250000:ℝ) ≤ l := by exact_mod_cast h.crate.levels.1
    exact le_trans (by norm_num) this)

theorem seed {a : Hy (Finset ℕ)} (ha : Ev (a ⊆ B.axes)) :
    Seed b p (vertex a τ) := by
  have hl := h.crate.levels.1
  have h0 : (0:ℝ) ≤ 200000 := by norm_num
  refine ⟨?_, channels base, ⟨(ev_at.mp h.configuration a ha).mono And.left,
    fun i _ => (((h.stored.sensor i).basic hl).vertex ha).cake_of_le h0,
    fun i _ => (((h.stored.sender i).basic hl).vertex ha).cake_of_le h0⟩,
    fun i _ => (h.entry_goods.sender i).vertex ha⟩
  have hi := (h.stored.lc.basic hl).vertex ha
  refine Pool.matter ?_ hi.cake_iso hi.cake_per
  obtain ⟨γ, e⟩ := h.std
  obtain ⟨_, hk, hg, he⟩ := h.crate.principal γ
  refine ⟨_, hk, hg, ?_⟩
  filter_upwards [ev_at.mp he a ha, e] with _ g e
  rw [← e] at g
  exact g

variable [PanelAPI]

theorem discounts (ht : Ev (B.At (Roomy τ p)))
    (hd : Goods b B τ.scene (clip p.γ) τ.u r j T)
    (hr : Machine.threshold ≤ r) :
    Discount b B (τ.real p) r T ∧ Discount b B (τ.mach p) r T := by
  have costs (c : Hy ℝ) (hc : Huge b c) :
      Ev (B.At ((τ.real p).Regular shopI r T c ∧ (τ.mach p).Regular shopI r T c)) :=
    ev_at.mpr fun _ ha =>
      (h.seed ha).regular (ev_at.mp ht _ ha) hc hr
        ((hd.lc.vertex ha).ws_of_le le_rfl (Nat.zero_le _))
        (fun i _ => ((hd.sender i).vertex ha).ws_of_le le_rfl (Nat.zero_le _))
  exact ⟨afford (p := fun c => B.At ((τ.real p).Regular shopI r T c)) (fun _ hc => by
    filter_upwards [costs _ hc] with _ g _ ha using (g ha).1),
    afford (p := fun c => B.At ((τ.mach p).Regular shopI r T c)) (fun _ hc => by
      filter_upwards [costs _ hc] with _ g _ ha using (g ha).2)⟩

theorem stock (ht : Ev (B.At (Roomy τ p)))
    (htune : Machine.InTune b B (τ.real p) shopI)
    (hd : Goods b B τ.scene (clip p.γ) τ.u r j T) (hr : 0 ≤ r) :
    Stock b B p τ r j T where
  lc := hd.lc
  feed := hd.feed
  recv := hd.recv
  sensor i _ := hd.sensor i
  sender i _ := hd.sender i
  sync := {
    toInTune := htune
    actual := .of_forall (fun _ => rfl)
    lc := hd.lc.box_ws_of_le le_rfl (Nat.zero_le _)
    delay := by
      refine ⟨channels base, base.span, ?_, .const _, .const _, fun i _ =>
        ⟨(hd.sensor i).box_ws_of_le hr (Nat.zero_le _),
          (hd.sender i).box_ws_of_le le_rfl (Nat.zero_le _)⟩⟩
      filter_upwards [h.configuration] with _ g _ hs using ⟨(g hs).1, fun _ => (g hs).2⟩ }
  real hr := (h.discounts ht hd hr).1
  para hr := (h.discounts ht hd hr).2

end
end Shelf

/-! ## Crates from the field and setting bounds -/

end Stab.Almanac

namespace Stab.Cloth

open Ha.Bench Almanac

variable {θ : Turf} {b : Budget} {B : Hy Ultra.Box} {k : ℕ} {τ : HC (Take θ)} {p : Hy Props}
  (h : Cloth b B p k τ)

include h

theorem roomy : Ev (B.At (Roomy τ p)) := by
  filter_upwards [h.studio, h.ready, h.per] with _ hs hr hp _ ha
  exact ⟨(hs ha).weaken bot_le, hr ha, hp ha⟩

theorem inTuneReal : Machine.InTune b B (τ.real p) shopI :=
  ⟨⟨_, .of_forall rfl⟩, h.damp, .inr ⟨h.two, h.freq⟩⟩

theorem inTunePara : Machine.InTune b B (τ.mach p) shopI :=
  ⟨⟨_, .of_forall rfl⟩, h.damp, .inr ⟨h.two, h.freq⟩⟩

variable [RegAPI]

theorem cloth_iso : τ.u ≲g[b, (Iso θ.xt univ).box B] 1 :=
  have hlo : (θ.xt : ℝ) + 2 ≤ θ.xlo := by unfold Turf.xt Turf.xlo; upar at h.valid.tower
  (h.low.box_ws_of_le hlo le_rfl).box_ws_tri.box_tri_iso

theorem shelf : ∃ s, Shelf b B k θ.xt s p τ := by
  obtain ⟨s, hs⟩ := h.keys
  have hl : 250000 ≤ θ.xt ∧ θ.xt ≤ k := by
    have hk := h.level
    unfold Turf.pct at hk
    unfold Turf.xt; upar at h.valid.tower [hk]
  refine ⟨s, ⟨hl, ?_, h.cloth_iso, h.per, fun _ ha _ _ => h.values _ _ _ ha, ?_⟩, h.slow.γ⟩
  · refine build_mix (by omega) ((Std.const _).of_le h.dim) hs ?_
      ((Wiring.score_shrink h.wires).box_congr ?_)
    · filter_upwards [h.studio] with _ g _ ha using Hall.shape (g ha)
    · filter_upwards [h.shrink] with _ g _ ha using congrArg Scene.sheet (g ha).symm
  · obtain ⟨R, hs, ht⟩ := h.touch
    refine ⟨R, ?_, fun _ ha _ hz => ht _ _ ha hz⟩
    filter_upwards [h.shrink, hs] with _ g hs _ ha
    change τ.scene.sensors ⊆ R
    rw [g ha, Setup.shrink_sensors]
    exact hs ha

theorem low_j2x :
    τ.u.j2x ≲g[b, (WS (θ.xlo - 2) (θ.xt - 1) univ).box B] 1 :=
  (h.low.box_ws_of_le (by linarith only)
    (by unfold Turf.xt; upar at h.valid.tower)).al_j2x h.smooth (.of_forall .univ)

theorem storage [Wiring.API] [ClipAPI] [MoserAPI] [PanelAPI] :
    Storage b B p k τ := by
  obtain ⟨_, hs⟩ := h.shelf
  obtain ⟨γ, hg⟩ := hs.std
  obtain ⟨hr, hp⟩ := hs.discounts h.roomy hs.entry_goods entry_le
  have hw {r : ℝ} {j : ℕ} {T : Hy (Set ℝ)} (hl : 8 ≤ r) (hk : r + j + 20 ≤ k)
      (hu : τ.u.j2x ≲g[b, (WS r j T).box B] 1) : Stock b B p τ r j T :=
    hs.stock h.roomy h.inTuneReal (hs.goods hl (by linarith only [hk]) hu)
      (by linarith only [hl])
  refine {
    env := (hs.crate.env γ).congr (hg.mono fun g => by rw [g])
    env_per := filter_all _i => by rw [¡hg]; exact ¡(hs.crate.env_per γ)
    env_finite a ha := (hs.crate.env_finite γ a ha).congr (hg.mono fun g => by rw [g]; rfl)
    denv := ?_
    stock _ := hw
    low := ?_
    sync := {
      toInTune := h.inTunePara
      para := .of_forall (fun _ => τ.mach_para p)
      choice := ⟨p.choice, .of_forall (fun _ => rfl), p.cfg, p.cfg, .of_forall rfl,
        ⟨_, .of_forall rfl⟩, ⟨_, .of_forall rfl⟩, h.slow.scale, h.slow.scale⟩
      lc := hs.entry_goods.lc.box_ws_of_le (by norm_num) le_rfl }
    real := hr
    para := hp
    operational := ev_at.mpr fun _ ha => (hs.seed ha).operational (ev_at.mp h.roomy _ ha)
  }
  · intro _ _ _ ht hl hc hv
    obtain ⟨hb, hp⟩ := hs.crate.denv γ ht hl hc hv
    refine ⟨hb.congr (hg.mono fun g => by rw [g]), ?_⟩
    filter_upwards [hp, hg] with _ hp hg
    rw [hg]
    exact hp
  · refine hw ?_ ?_ h.low_j2x
    · unfold Turf.xlo; upar at h.valid.tower
    · have hk := h.level
      unfold Turf.pct at hk
      unfold Turf.xlo Turf.xt; upar at h.valid.tower [hk]

end Stab.Cloth

namespace Stab.Almanac
open SmoothBranching.Extensions

open Ha.Bench

variable {θ : Turf}

/-! ## Stationary trials -/

section

variable [Cusp.Engine] {τ : Take θ} {k : ℕ∞} {p : Props} {l : ℕ}

theorem live_roomy (h : τ.Live k) (hr : Ready p.γ ki τ.u) : Roomy τ p :=
  ⟨h.studio.weaken bot_le, hr, h.per⟩

theorem live_cont (h : τ.Live k) : Continuous τ.u.uncurry :=
  continuous_iff_continuousAt.mpr fun _ => (h.smooth.at trivial).continuousAt

theorem live_iso (h : τ.Live k) (hl : l ≤ θ.xt / 10) :
    (Iso l univ).mem τ.u :=
  Profile.iso ⟨by
    rw [WithTop.coe_natCast]
    exact contDiff_iff_contDiffAt.mpr fun _ => (h.smooth.of_le hl).at trivial,
    fun t => h.per t trivial⟩ h.period h.pos

theorem live_label (h : τ.Live k) (h₁ : 300000 ≤ l) (h₂ : (l:ℕ∞) ≤ k)
    (h₃ : l ≤ θ.xt / 10) :
    Label τ.scene τ.P l τ.u :=
  ⟨h₁, h.one, Hall.shape (h.studio.weaken h₂), h.studio.periodic,
    live_iso h h₃, h.per, h.period⟩

theorem low_label (h : τ.Live 500000) : Label τ.scene τ.P 500000 τ.u :=
  live_label h (by decide) le_rfl (by unfold Turf.xt; upar at h.valid.tower)

variable [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI]

theorem live_seed (h : τ.Live 500000) (p : Props) : Seed .base p τ :=
  have hs : Shelf .base (.unit ∅) 500000 500000 τ.setup p τ :=
    ⟨crate_label (low_label h), _, .of_forall rfl⟩
  hs.seed (a := ∅) (.of_forall (by simp))

theorem basic_stored (h : τ.Basic) (γ : ℕ) :
    Stored .base (.unit ∅) τ.scene (clip γ) τ.u (θ.xt / 10) :=
  (crate_label (live_label h.toLive (by unfold Turf.xt; upar at h.valid.tower)
    le_top le_rfl)).stored γ

end

private theorem basic_class [RegAPI] (hv : θ.Valid)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Ground E} (h : Through .base (.unit ∅) (θ.xt / 10) u) :
    u.Class (θ.xt / 100) univ :=
  ev_const.mp (ev_at.mp
    ((h.iso (by unfold Turf.xt; upar at hv.tower)).al_class le_rfl) ∅ (.of_forall (by simp)))

theorem makeCabinetAPI [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI] [PanelAPI] : CabinetAPI where
  cabinet h := h.storage
  operational h p hr := ev_const.mp ((live_seed h p).operational
    (.of_forall (live_roomy h hr))) h.period
  ready_eventually h :=
    ClipAPI.eventually_ready isCompact_ki (live_cont h) h.pos h.period h.studio.good
  machine_classes h p :=
    have hs := basic_stored h p.γ
    ⟨basic_class h.valid hs.lc, fun i _ =>
      ⟨basic_class h.valid (hs.sensor i), basic_class h.valid (hs.sender i)⟩⟩
  match_clip hs _ hr := Hall.matches_clip hs hr
  real_raw _ _ _ := Bench.raw_eq ..
  free_raw _ _ _ := by
    funext t x
    simp only [Machine.raw, Machine.free, Take.real, Scene.realMach,
      Pi.add_apply, WaveChoice.op_actual, Delay.act, Delay.off, Ha.push, Finset.range_zero,
      Finset.sum_empty, Pi.zero_apply, add_zero]
    rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Almanac.makeCabinetAPI

/-! ## Ordinary profiles -/

theorem familiar_near [Cusp.Engine] {τ : Take θ} {σ : Hy (Take θ)}
    (h : τ.Near σ) (hv : θ.Valid) : τ.Familiar σ where
  period := h.period
  damp := h.damp
  keys := h.setup.keys
  wires := h.setup.wires.map (.of_forall fun _ g => Setup.iso_of_le g (by upar at hv.tower))
  field := h.image.map (.of_forall fun _ g => Iso_of_le g.1 (by upar at hv.tower))

variable [Cusp.Engine] {τ : Take θ} {σ : Hy (Take θ)}

theorem resembles (h : τ.Home σ) : τ.scene.Resemble 500000 σ.scene where
  shape := h.actual.mono fun g => (low_label g).shape
  keys := h.keys
  sheet := by
    have hs := (low_label h.ref).shape.score h.ref.studio.periodic
    obtain ⟨d, hd⟩ := (Edge.pack (x := τ) (y := σ) Setup.iso_valid (fun x => x.setup.wires)
      ⟨_, hs.choose_spec.1⟩ h.wires).exists
    refine Edge.unpack (x := τ) (y := σ) d Score_valid (fun x => x.scene.sheet)
      ((Wiring.score_shrink hd).box_congr ?_)
    exact Edge.at_link (x := τ) (y := σ) d (fun x => x.setup.shrink.sheet = x.scene.sheet)
      (congrArg _ h.ref.shrink.symm) (h.actual.mono fun g => congrArg _ g.shrink.symm)

theorem live_season (h : τ.Live 500000) :
    Season τ.scene τ.P τ.u ki :=
  ⟨(low_label h).shape.of_le (by decide), h.studio.periodic,
    h.smooth.of_le (by unfold Turf.xt; upar at h.valid.tower), h.period, isCompact_ki⟩

theorem live_bichar (h : τ.Live 500000) (z : V 4) (hz : sp z ∈ interior ki) :
    Bichar.Regular τ.I z :=
  ⟨Reduced.decode_cd ((live_season h).field.at trivial),
    (continuous_sp.continuousAt.eventually (eventually_mem_set.mpr
      (mem_interior_iff_mem_nhds.mp hz))).mono fun _ hy =>
        (Reduced.sliced_decode _).mpr (h.studio.good _ _ hy)⟩

theorem tends_decode (h : τ.Home σ) {j k : ℕ}
    (hg : σ.u - τ.u ≺₀g[Iso k univ] 1) (hj : j + 1 ≤ k) (hk : k ≤ θ.xt / 10) :
    TendsCOn j uf (fun i => (@σ i).I) τ.I univ :=
  fun _ hz => (hg.iso_tendsCOn_sub hj (live_iso h.ref hk) _ hz).andThen
    (Reduced.decode_cd contDiffAt_id).tendsCAt

omit [Cusp.Engine] in
private theorem feeling {E : Type} [NormedAddCommGroup E]
    {u : Ground E} {v : Hy (Ground E)} {k : ℕ}
    (h : v - u ≺₀g[Iso k univ] 1) : Feeling u v ki :=
  let ⟨_, he, hb⟩ := h
  fun _ _ _ => (Bound.of_le (.of_forall (norm_nonneg _))
    (he.mono fun g => Iso_eval g trivial _)).trans_little (Budget.little_base.mp hb)

theorem feel_jet (h : τ.Home σ) : Feeling τ.u.j1 σ.u.j1 ki := by
  have hc : τ.u.Class 1 univ := (live_season h.ref).field.of_le (by decide)
  have he : Ev (σ.u.Class 1 univ) :=
    h.actual.mono fun g => (live_season g).field.of_le (by decide)
  refine feeling ((h.field.iso_j1 (k := 499999)
    (he.mono fun g => g.sub hc) (.of_forall .univ)).congr ?_)
  exact he.mono fun g => funext fun _ => funext fun _ =>
    (g.onSpace (X := univ)).j1_sub hc.onSpace trivial trivial

theorem ready_actual [ThermostatAPI] (h : τ.Home σ) {γ : ℕ} (hr : Ready γ ki τ.u) :
    Ev (Ready γ ki σ.u) :=
  ThermostatAPI.ready isCompact_ki (live_cont h.ref) h.ref.pos h.ref.period hr
    (feeling h.field)

theorem dry_actual [ThermostatAPI] [CabinetAPI] [LabelAPI]
    (h : τ.Home σ) (hd : τ.Dry) : Ev σ.Dry := by
  have he : Feeling (τ.scene.env τ.u) (σ.scene.env σ.u) ki := by
    obtain ⟨γ, hr⟩ := h.ref.ready_eventually.exists
    let p : Props := ⟨γ,0,0,0⟩
    refine feeling (((low_label h.ref).env_close γ (resembles h) h.field
      (h.actual.mono fun g => g.per)).1.congr ?_)
    filter_upwards [ready_actual h hr, h.actual] with _ ha g
    rw [← (CabinetAPI.match_clip (p := p) g.studio ha).env,
      ← (CabinetAPI.match_clip (p := p) h.ref.studio hr).env]

  filter_upwards [(live_season h.ref).dry hd he (feeling h.field) (.inl (feel_jet h)), h.period]
    with _ hd hp
  rw [← hp] at hd
  exact hd

section

variable [LabelAPI]

theorem home_seed (h : τ.Home σ) (γ : ℕ) (n₀ len n : Hy ℕ) :
    Seed .base ⟨γ,n₀,len,n⟩ σ ∧
      Crisp (τ.scene.realMach γ 0 0 τ.u).lc (σ.scene.realMach γ 0 0 σ.u).lc := by
  have h₀ := (low_label h.ref).established γ entry_le (by norm_num)
  have he := (low_label h.ref).similar γ entry_le (by norm_num)
    (resembles h) h.field (h.actual.mono fun g => g.per)
  have hm := matter_similar h₀ he
  have hb := bell_similar h₀ he
  exact ⟨⟨⟨hm.iso, hm.per, hm.hyp⟩, _, hb,
    fun i hi => (he.sender_bound h₀ i hi).cake_ws⟩, Cake_mem_iso h₀.lc, he.lc.cake_iso⟩

theorem home_tends (h : τ.Home σ) (p : Props) (z : V 4) :
    TendsCAt 200000 uf (fun i => Ground.uncurry ((@σ i).mach p).w)
      (Ground.uncurry (τ.mach p).w) z :=
  ((home_seed h p.γ p.n0 p.len p.n).2.clm includeComplex).tends z trivial

theorem home_medium (h : τ.Home σ) (p : Props) :
    He.Medium .base τ.P (τ.mach p).w (σ.mach p).w :=
  let ⟨hm, hc⟩ := home_seed h p.γ p.n0 p.len p.n
  hm.para.medium hc

theorem live_reel (h : τ.Live 500000) (p : Props) :
    Reel τ.P (τ.mach p).w :=

  ⟨ev_const.mp (home_seed h.home p.γ p.n0 p.len p.n).1.para.region, fun t =>
    funext fun x => congrArg LC.toComplex
      (congrFun ((Hall.para_period (p := p) h.studio h.period).lc t) x)⟩

variable [CabinetAPI]

theorem live_realizes (h : τ.Live 500000) {p : Props} (hr : Ready p.γ ki τ.u) :
    Realizes τ.P ki (τ.scene.lc τ.u) (τ.mach p).w :=
  Machine.realizes (live_reel h p) (CabinetAPI.match_clip (p := p) h.studio hr).lc

theorem live_rotates (h : τ.Live 500000) {p : Props} (hr : Ready p.γ ki τ.u) :
    Rotates τ.P ki τ.I (τ.mach p).w :=
  have g := live_realizes h hr
  ⟨g.toReel, fun _ hz => (g.value _ hz).trans (Reduced.psym_decode _)⟩

end

theorem makeFamiliarAPI [LabelAPI] [CabinetAPI] [ThermostatAPI] [PanelAPI] [RegAPI] :
    FamiliarAPI where
  familiar := familiar_near
  season := live_season
  realizes h := live_realizes h
  regular_machines {θ τ σ} h p hr := by
    have ht : Ev (Roomy σ p) := filter_all _i => live_roomy ¡(h.actual) ¡hr
    have hs := (home_seed h p.γ p.n0 p.len p.n).1
    obtain ⟨c, hc⟩ := afford_std (p := fun c =>
        (σ.real p).Regular shopI 200000 univ c ∧ (σ.mach p).Regular shopI 200000 univ c)
      (fun _ => hs.regular_entry ht)
    exact ⟨c, ev_and.mp hc⟩
  tends_machine := home_tends
  tends_metric h := tends_decode (j := 200000) h h.field (by decide)
    (by unfold Turf.xt; upar at h.ref.valid.tower)
  ready_actual h := ready_actual h
  dry_actual := dry_actual

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Almanac.makeFamiliarAPI

variable [Climate] [ClimateAPI] [FamiliarAPI]

theorem home_weather (h : τ.Home σ) {r : Rack} (hm : τ.Mellow r) {k : Hy ℝ}
    (ha : Ev (r.Admit θ τ.P k σ.I)) :
    Weather θ τ.P τ.rates.κ τ.red τ.I r k σ.I where
  warm := hm.warm
  tends z _ := h.tends_metric z trivial
  regular z hz := by
    have hd : sp z ∈ interior ki := hm.warm.laws.keep hz

    have he : ∀ᶠ y in 𝓝 z, sp y ∈ interior ki :=
      continuous_sp.continuousAt (isOpen_interior.mem_nhds hd)
    filter_upwards [tendsto_fst.eventually h.actual, tendsto_snd.eventually he] with _ ha hd
    exact live_bichar ha _ hd
  admit := ha

theorem makeHomeAPI [LabelAPI] [CabinetAPI] : HomeAPI where
  medium := home_medium
  weather h _ hm _ ha := home_weather h hm ha
  rotates h := live_rotates h
  label := low_label
  resemble := resembles

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Almanac.makeHomeAPI

/-! ## Mellow geometry persists -/

theorem mellow_actual (h : τ.Home σ) {r : Rack} (hm : τ.Mellow r)
    (hi : σ.u - τ.u ≺₀g[Iso 20000000 univ] 1)
    (hs : ‖σ.frame 0 - τ.frame 0‖ ≺₀ 1)
    (hk : Ev (σ.k = 0)) (hz : Ev (∀ n ∈ r.nodes, r.detune σ.I n = 0)) :
    Ev (σ.Mellow r) := by
  have hw : Ev (Warm θ τ.P σ.rates.κ σ.red σ.I r) := by
    refine ClimateAPI.persists hm.warm
      (tends_decode (j := 10000000) h hi (by decide)
        (by unfold Turf.xt; upar at h.ref.valid.tower))
      (.of_forall (fun _ _ => Reduced.decode_sym _)) ?_ ?_ ?_ hz
    · filter_upwards [h.actual, h.period] with _ ha hp
      rw [← hp]
      exact ha.red.periodic
    · have ho := (h.ref.aligned.good 0).ok
      have hr : Near (𝓝 (τ.frame 0).ray) (σ.frame 0).ray :=
        (near_move (.const _) hs).map_nhds
          (Frame.Slot.cd_ray (contDiffAt_id (n := 0)) ho).continuousAt
      exact hr.map_nhds (Bichar.cd_normed (n := 0) (ho.normal_ne _)).continuousAt
    · filter_upwards [h.actual, h.period] with _ ha hp
      rw [← hp]
      exact ⟨ha.red.lives, ha.red.fixed, ha.red.mult⟩
  filter_upwards [hk, h.dry_actual hm.dry, h.period, hw] with _ hk hd hp hw
  rw [← hp] at hw
  exact ⟨hk, hd, hw⟩

end Stab.Almanac

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
