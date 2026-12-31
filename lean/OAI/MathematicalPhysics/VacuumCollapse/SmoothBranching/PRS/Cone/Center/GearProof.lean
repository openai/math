module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.Soften
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Causal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.GearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Haven
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Density across the two ends

Proof of `GearAPI`, cf. PRS I.G, here on a punctured core.

* Collect: obtaining initial density from gauge projection and a
  physical solver for conserved data. In particular, use the
  causal solving results at steep weights.
* End profiles: compactness for ramps. Geometry of a core with
  two ends (`TwoEnds`): flat vacuum on the left; on the right an anchor
  with good season properties (`RightAnchor`).
* Crossing: the permanent steep weight is good at the left end
  and even buys us global density, but we'd like constant weight
  at the right. We run the parametrix engine on a family with
  slope transitioning gradually, very far to the right. Density
  then follows at some *fixed* transitioning weight. Its gauge
  block is used subsequently; we also allow another change of
  weight.
* Intermediate product (`Passage`): exponent on the left; final weight to
  use for gauge; stock with any further final weight.
* After a nonlinear solve: density via secants; concluding
  that the new vacuum core has the condition in `Dock`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Filter Engine Render.WDZ Ultra Dial Carve
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

/-! ## Getting full density from conserved-source problems -/

-- Some regularity levels: pay charge for controls; requesting
-- physical solutions with source this regular suffices; a reserve
-- of metric regularity.

def charge := 400 + baseLevel
def request := 20 * baseLevel
def reserve := 100 * baseLevel

local macro "level_check" : tactic =>
  `(tactic| (simp only [pay, input, soft, testLevel, charge, reserve, request,
              Stat.D.auxLevel, densityLevel_eq, coreLevel_eq]
             have := baseLevel_eq; omega))

section Initial

section
/-- Regularity and background hypotheses for using weighted gauge
projection. -/
structure Projectable (g : Tensor) (Ω : Weight) : Prop where
  proper : Ω.Proper
  cb : Cb reserve g
  robust : Robust g
  modeled : Modeled g Ω.omega

variable {g : Tensor} {Ω : Weight} {P : Pattern} {c : Mode}

theorem Projectable.b {j : ℕ} (h : Projectable g Ω) (hj : j+1 ≤ reserve) :
    Cb j (block g Ω.omega) :=
  block_mem h.robust (h.cb.lower hj) (h.proper.cd_omega _)

/-- A conserved request at high regularity. -/
def Wants (g : Tensor) (Ω : Weight) (R : Tensor) : Prop :=
  Cb request R ∧ divert g (Ω.val • R) = 0

/-- Meeting the request, working with both input and output
normalized by the weight. -/
def Pays (c : Mode) (P : Pattern) (R : Tensor) (ε : ℝ) (s : Seed) : Prop :=
  (seedC c charge).mem s ∧
  cdGauge testLevel (clothe P.Ω (gravLin P.g) s.1 - P.gas s - R) ε

/-- Use after projection `f` to `R` via `u`. The projected request
is met using a seed. On the original `f` use the same seed and set
the last control to produce exactly the necessary gauge term. -/
def collect (P : Pattern) (s : Seed) (u : VField) : Ctrl :=
  (s, 0, clothe P.Ω (gaugeC P.b) s.1 - u)

variable {f R : Tensor} {u : VField} {s : Seed} {ε : ℝ}

theorem wants_projects (hp : Ω.Proper) (h : Projects request g Ω.omega f u R) : Wants g Ω R :=
  ⟨h.2.1, (h.actual hp.wdzLog (by level_check)).2⟩

theorem Pays.collect_ok (hd : Projectable P.g P.Ω) (hb : P.b = block P.g P.w)
    (h : Pays c P R ε s) (hp : Projects request P.g P.w f u R) :
    (ctrlC c pay).mem (collect P s u) ∧ cdGauge testLevel (stressRow P (collect P s u) - f) ε := by
  constructor
  · refine ctrl_make ((seedC_drop (by level_check : pay ≤ charge)).mem h.1)
      (Cb.sub ?_ (Cb.lower hp.1 (by level_check)))
    rw [hb]
    have hc : Cb (pay+1) s.1 := Cb.lower (mem_seedC.mp h.1).1 (by level_check)
    obtain ⟨_, hh⟩ := clothe_gaugeC (k := pay) hd.proper (hd.b (by level_check))
    obtain ⟨_, hc⟩ := hc
    exact ⟨_, hh.2 hc⟩
  · have he : f = R + clothe P.Ω (gaugeZ P.b) u := by
      apply Weight.val_smul_injective P.Ω
      dsimp only
      rw [smul_add, smul_clothe, hb]
      exact (hp.actual hd.proper.wdzLog (by level_check)).1
    rw [he, stressRow_eq]
    simp only [collect, sub_sub_cancel]
    rw [sub_sub_eq_add_sub, add_sub_right_comm, add_sub_add_right_eq_sub]
    exact h.2

theorem collect_work [WDZ.API] (hd : Projectable P.g P.Ω) (hb : P.b = block P.g P.w)
    (h : ∀ R ε, Wants P.g P.Ω R → 0 < ε → ∃ s, Pays c P R ε s) : Workable c P := by
  intro f hf ε hε
  obtain ⟨u, R, hp⟩ := WDZ.API.project (n := request) (hd.cb.lower (by level_check))
    (hd.proper.cd_omega _) hd.robust hd.modeled (hf _)
  obtain ⟨s, hs⟩ := h R ε (wants_projects hd.proper hp) hε
  exact ⟨_, hs.collect_ok hd hb hp⟩

theorem collect_twist [WDZ.API] [DilationAPI] (hd : Projectable P.g P.Ω)
    (hb : P.b = block P.g P.w) (ha : WindowLocal c P) {p : ℕ} (hl : Loops p P.body)
    {σ : ℝ} (hσ : 0 ≤ σ) (hw : P.Ω = Weight.ofPerm σ)
    (h : ∀ (z : Circle) (R : Fin 2 → Tensor) (ε : ℝ),
      LoopTwist p z R → (∀ i, Wants P.g P.Ω (R i)) → 0 < ε →
      ∃ s, LoopTwist p z s ∧ ∀ i, Pays c P (R i) ε (s i)) :
    TwistDense c p P := by
  refine ha.twist (fun z f ht hf ε hε => ?_)
  obtain ⟨u, R, htu, htr, hp⟩ := WDZ.API.twist (n := request)
    (hd.cb.lower (by level_check)) (hd.proper.cd_omega _) hd.robust hd.modeled
    hl.fst hl.snd.snd ht (fun i => hf i _)
  obtain ⟨s, hts, hs⟩ := h z R ε htr (fun i => wants_projects hd.proper (hp i)) hε
  have hc (i) := (hs i).collect_ok hd hb (hp i)
  refine ⟨fun i => collect P (s i) (u i), ?_, fun i => (hc i).1, fun i => (hc i).2⟩
  have hv : LoopTwist p z (fun i => clothe P.Ω (gaugeC P.b) (s i).1) := by
    rw [hw]
    refine twist_clothe_C hl.snd.fst hσ hts.fst fun i => ?_
    have hh := Cb.lower (mem_seedC.mp (hs i).1).1 (by level_check : 1 ≤ charge)
    exact (CdBall.isCd hh.choose_spec)
  exact hts.prod (LoopTwist.zero.prod (hv.sub htu))

theorem pays_physical {v : Tensor} (hv : Cb charge v) (hε : 0 < ε)
    (he : gravLin P.g (P.Ω.val • v) - P.Ω.val • P.gas (v, 0) = P.Ω.val • R) :
    Pays c P R ε (v, 0) := by
  refine ⟨mem_seedC.mpr ⟨hv, launchC_solid.valid.zero_mem⟩, ?_⟩
  have eq : clothe P.Ω (gravLin P.g) v - P.gas (v, 0) = R := by
    apply Weight.val_smul_injective P.Ω; dsimp only
    rwa [smul_sub, smul_clothe]
  rw [eq, sub_self]
  exact (cdGauge_valid _).mono (cdGauge_valid _).zero hε.le

variable {p : ℕ} {σ : ℝ}

theorem perm_omega_scroll (i : ℤ) (σ : ℝ) :
    scroll i (Weight.ofPerm σ).omega = (Weight.ofPerm σ).omega := by
  funext x
  rw [scroll_apply, Weight.omega_ofPerm, Weight.omega_ofPerm, dy, dir_smul (by positivity)]

theorem clean_loops (he : Echo p g) (σ : ℝ) :
    Loops p (clean (Weight.ofPerm σ) g).body := by
  have hg : Loops p g := funext he
  have hw : Loops p (Weight.ofPerm σ).omega := perm_omega_scroll _ _
  have hb : Loops p (block g (Weight.ofPerm σ).omega) := by
    rw [Loops, ← block_scroll, hg, hw]
  exact hg.prod (hb.prod hw)

theorem projectable_perm (hg : Cb reserve g) (hr : Robust g) (he : ∀ i : ℤ, scroll i g = g)
    (hσ : 0 ≤ σ) (hs : Slant 1 (Weight.ofPerm σ) g) :
    Projectable g (Weight.ofPerm σ) where
  proper := Weight.proper_ofPerm hσ
  cb := hg
  robust := hr
  modeled := by
    have hm := model (hg.lower (by level_check)) hr (Weight.proper_ofPerm hσ) hs
    exact fun _ => ⟨_, _, hm,
      fun x => infinitesimal (by simp only [he]; exact tendsto_const_nhds),
      fun x => infinitesimal (by simp only [perm_omega_scroll]; exact tendsto_const_nhds)⟩

theorem windowLocal_clean (ha : c.α = 2) (hd : Projectable g Ω) :
    WindowLocal c (clean Ω g) :=
  WindowLocal.vac ha hd.proper (hd.cb.lower (by level_check)) (hd.b (by level_check))
    hd.robust (fun _ => rfl)

theorem time_like (hr : Robust g) : Causal.TimeLike g :=
  let ⟨_, hk, hm, hs⟩ := hr
  ⟨_, hk, hs, fun _ hx => hm hx⟩

theorem power_eq (a : ℝ) : Causal.power a = (Weight.ofPerm a).val :=
  funext fun _ => (Weight.val_ofPerm _ _).symm

/-! ### Flat vacuum on the left -/

structure LeftReady (k : ℕ) (g : Tensor) (σ : ℝ) : Prop where
  high : (k : ℝ) < σ
  slant : Slant k (Weight.ofPerm σ) g
  twist (c : Mode) (p : ℕ) : c.α = 2 → TwistDense c p (clean (Weight.ofPerm σ) g)

theorem leftReady [Causal.API] [WDZ.API] [DilationAPI] [SlantAPI]
    (hf : IsFlat g) (hg : Good g) (k : ℕ) :
    ∀ᶠ σ in atTop, LeftReady k g σ := by
  have hr := robust_echo one_pos (hf.echo 1) (hf.mem _) hg
  filter_upwards [eventually_gt_atTop (k : ℝ), SlantAPI.large (hf.mem _) hr (k+1),
    Causal.API.twist (j := charge) (by level_check) (time_like hr) (hf.mem _) hf.vac]
    with σ hh hs ht
  have hσ := (Nat.cast_nonneg _).trans hh.le
  have hd := projectable_perm (hf.mem _) hr hf.scroll_eq hσ (hs.of_le (Nat.le_add_left ..))
  refine ⟨hh, hs.of_le (Nat.le_succ _), fun c p ha =>
    collect_twist hd rfl (windowLocal_clean ha hd) (clean_loops (hf.echo p) σ) hσ rfl
      (fun z R ε hR hw hε => ?_)⟩
  simp only [power_eq] at ht
  obtain ⟨v, htv, hv, he⟩ := ht p z (hf.echo p) R hR
    (fun i => (hw i).1.lower (by level_check)) (fun i => (hw i).2)
  have htv' : LoopTwist p z v := htv
  refine ⟨_, htv'.prod LoopTwist.zero, fun i => pays_physical (hv i) hε ?_⟩
  change _ - _ • (0:Tensor) = _
  rw [smul_zero, sub_zero]
  exact he i

/-! ### Patterns with gas -/

def raw (Ω : Weight) (y : Seed) (b : BlockField) : Pattern :=
  ⟨(y, 0, b), Ω, dg Ω.val y⟩

/-- Gas system with gauge block adapted to the weight. -/
def neat (Ω : Weight) (y : Seed) : Pattern :=
  raw Ω y (block y.1 Ω.omega)

variable {y f' : Seed} {n j : ℕ}

theorem windowLocal_neat [GasTheory] (hy : Haven n n y f') (hn : input ≤ n)
    (hd : Projectable y.1 Ω) : WindowLocal (gasMode 2) (neat Ω y) :=
  WindowLocal.haven hy hn rfl hd.proper (hd.cb.lower (by level_check))
    (hd.b (by level_check)) hd.robust rfl

/-! ### Initial density at steep slope -/

def initial := max (gasBudget request) reserve

open Render.Gas

lemma src_metric {m : ℕ} {h : Tensor} (hh : Cb m h) : (srcG 1 m).mem (h, 0) :=
  let ⟨_, hb⟩ := hh
  ⟨_, hb, phaseGauge_valid.mono phaseGauge_valid.zero ((cdGauge_valid _).nonneg hb)⟩

/-- For using the causal solve, we vary only the metric, not launch.
Note the transport problem then has zero launch; the smoothing
estimate also applies in the version for pure metric variation.
This converts the gas package into hypotheses of `Causal.API`. -/
lemma matter [GasTheory] [SpaceHAPI] (hy : Haven n n y f') (hn : initial ≤ n)
    (he : grav y.1 = stressSeed y) (hσ : 0 ≤ σ) :
    Causal.Matter charge y.1 (output 1 y).1 σ
      (fun h => dg (Weight.ofPerm σ).val y (h, 0)) := by
  have hg : gasBudget request ≤ n := (le_max_left ..).trans hn
  have hr : request ≤ n := (le_gasBudget _).trans hg
  have hp := Weight.proper_ofPerm hσ
  obtain ⟨_, hw⟩ := hp.outward 8
  have hz := hy.response hw
  constructor
  · intro h h' hh hh'
    simpa only [Prod.mk_add_mk, add_zero] using
      hz.add (src_metric (Cb.lower hh (by decide))) (src_metric (Cb.lower hh' (by decide)))
  · intro h hh
    rw [power_eq]
    exact hz.ward (src_metric (Cb.lower hh (by decide))) he
  · intro k hk hk' h hh
    obtain ⟨C, hC⟩ := hp.outward (k-5+8)
    have h8 := src_metric (Cb.lower hh (by omega : 8 ≤ k))
    have hn' : k-5+8 ≤ n := by
      have hh : 10*charge+8 ≤ request := by level_check
      omega
    obtain ⟨_, _, hb⟩ := hy.bound (k-5) hn' hn' C
    have hv := hz.solved h8
    rw [power_eq]
    refine ⟨_, hv.reg, ?_, fun Y => ?_, hv.forced, dg_eq (Weight.pos _) y (h, 0)⟩
    · obtain ⟨_, h3⟩ := src_metric (Cb.lower hh (by omega : k-5+3 ≤ k))
      exact PhaseBall.isPhase (hb _ hC _ _ h8 h3).1
    · have ht := hv.trace Y
      simp only [dInput, dress, ite_eq_left, smul_zero, mul_zero, Pi.zero_apply,
        Pi.smul_apply'] at ht
      exact (smul_eq_zero.mp ht).resolve_left (Weight.pos _ _).ne'
  · intro k hk hk'
    have hk15 : ⌈(k : ℝ)⌉₊ + 15 ≤ request := by
      rw [Nat.ceil_natCast]
      have hb : 10*charge+15 ≤ request := by level_check
      omega
    obtain ⟨C, hC⟩ := hp.outward (⌈(k : ℝ)⌉₊ + 40)
    obtain ⟨B, hB, h⟩ := hy.smoothing k (Nat.cast_nonneg _)
      ((gasBudget_mono (by omega)).trans hg) (hk15.trans hr) C
    have hd : Drop (hLoc (k+1)) (cdGauge 12 : Gauge Tensor) :=
      SpaceHAPI.drop_hLoc_cd (by
        have hk' : (20 : ℝ) ≤ k := by
          exact_mod_cast (show 20 ≤ k from le_trans (by level_check : 20 ≤ charge) hk)
        norm_num; linarith only [hk'])
    refine ⟨B, hB.le, ?_⟩
    intro v r hv
    exact h _ hC _ _ (src_metric (hd.mem ⟨_, hv⟩))
      ⟨hv, phaseGauge_valid.mono phaseGauge_valid.zero (hd.src.nonneg hv)⟩

theorem steep [GasTheory] [SpaceHAPI] [Gas.StabilityAPI] [Causal.API] [WDZ.API] [DilationAPI]
    (hy : Haven n n y f') (hn : initial ≤ n)
    (he : grav y.1 = stressSeed y) (hr : Robust y.1) :
    ∀ᶠ σ in atTop, Projectable y.1 (Weight.ofPerm σ) →
      CompactDense (gasMode 2) (neat (Weight.ofPerm σ) y) := by
  have hrsv : reserve ≤ n := (le_max_right ..).trans hn
  have h8 : 10*charge+8 ≤ n := le_trans (by level_check) hrsv
  have hu := hy.output_mem h8 h8
  have hyg : Cb n y.1 := hy.src.imp fun _ => And.left
  have hg := hyg.lower (by omega : 10*charge ≤ n)
  filter_upwards [Causal.API.solve (by level_check) (time_like hr) hg
    (hu.imp fun _ => And.left), eventually_ge_atTop 0] with σ h hσ hd
  refine Workable.compact (collect_work hd rfl ?_)
    (windowLocal_neat hy (le_trans (by level_check) hrsv) hd)
  intro R ε hw hε
  specialize h _ (matter hy hn he hσ) R (hw.1.lower (by level_check))
  simp only [power_eq] at h
  obtain ⟨v, hv, h⟩ := h hw.2
  exact ⟨_, pays_physical hv hε h⟩

/-! ### Stability on weight families -/

def Clad (W : Hy Weight) : Prop :=
  ∀ k, ∃ C, Ev (W.Control k C)

theorem clad (h : Ω.Proper) : Clad Ω :=
  fun k => let ⟨_, hc⟩ := h.control k
           ⟨_, ev_const.mpr hc⟩

section
variable [GasTheory] {W : Hy Weight} {k : ℕ}

/-- Regularity ensuring enough room for engine's use of gas estimates. -/
def entrance (k : ℕ) := reserve + gasBudget k + k + 15

theorem cool (hy : Haven n n y f') (hn : entrance k ≤ n) (hw : Clad W) :
    Cool k (dg W.val y) := by
  unfold entrance at hn
  constructor
  · obtain ⟨_, hc⟩ := hw 8
    filter_upwards [hc] with _ hc
    have hr := hy.response hc.outward
    exact ⟨srcG_valid, hr.add, fun a _ h => hr.smul h a⟩
  intro s hs e r he hr
  have hk := Nat.ceil_le.mpr hs.2
  obtain ⟨C, hc⟩ := hw (⌈s⌉₊+40)
  obtain ⟨B, _, hB⟩ := hy.smoothing s hs.1 ((gasBudget_mono hk).trans (by omega)) (by omega) C
  obtain ⟨r', hr', hb⟩ := hr
  refine ⟨B*r', ?_, Budget.bound_base.mpr ((Budget.bound_base.mp hb).const_mul B)⟩
  filter_upwards [hc, he, hr'] with _ hc he hr'
  exact hB _ hc.outward _ _ he hr'

theorem transfer {y₀ f₀ : Seed} {i : Hy ℤ}
    (hy : Haven n n y f') (hy₀ : Haven k k y₀ f₀)
    (hw : Clad W) (hp : Ω.Proper) (hm : RaysMatch (scroll i W.val) Ω.val)
    (hf : Near (𝓝 f₀) (scroll i f')) :
    Transfers (dg W.val y) i (dg Ω.val y₀) := by
  intro e e₀ he he₀ hn
  obtain ⟨_, hW⟩ := hw 8
  obtain ⟨_, hΩ⟩ := hp.outward 8
  have hx := hy.locality hy₀ (i := i) (i' := 0)
    (hW.mono fun hw => hw.outward) (ev_const.mpr hΩ)
    (lower_src he (by decide)) (lower_src (srcG_valid.bound_const he₀) (by decide))
  simp only [scroll_zero] at hx
  have hx' := hx (close_seed hf tendsto_const_nhds) hm (close_seed hn tendsto_const_nhds)
  exact tendsto_pi_nhds.mpr fun x => near_iff.mpr (hx' x)

theorem selfTransfer (hy : Haven n n y f') (hp : Ω.Proper) :
    Transfers (dg Ω.val y) 0 (dg Ω.val y) := by
  apply transfer hy hy (clad hp) hp
  · intro x z _ _
    simp [Little.zero]
  · simp only [scroll_zero]
    exact tendsto_const_nhds

end

/-! ### Gas anchor seasons -/

/-- Data about a gas station to be used at the right end. -/
structure RightAnchor (n : ℕ) (y : Seed) : Prop where
  high : reserve ≤ n
  haven : Haven n n y y
  css : IsCSS y
  gentle : Damping.Gentle n y.1
  weighted (σ : ℝ) : 0 ≤ σ → WeightedDense σ y

namespace RightAnchor

variable (h : RightAnchor n y)
include h

theorem fix (i : ℤ) : scroll i y.1 = y.1 := h.css.fst _ (by positivity)

theorem echo : Echo 1 y.1 := congrFun (h.fix 1)

theorem cb : Cb n y.1 := h.haven.src.imp fun _ => And.left

theorem robust : Robust y.1 :=
  robust_echo one_pos h.echo (h.cb.lower (le_trans (by level_check) h.high)) h.haven.base.good

variable [SlantAPI]

theorem slant (hp : Ω.Proper) : Slant n Ω y.1 :=
  SlantAPI.stationary one_pos h.echo (h.cb.lower (le_trans (by level_check) h.high))
    h.gentle.damped hp

theorem projectable (hσ : 0 ≤ σ) : Projectable y.1 (Weight.ofPerm σ) :=
  projectable_perm (h.cb.lower h.high) h.robust h.fix hσ
    ((h.slant (Weight.proper_ofPerm hσ)).of_le (le_trans (by level_check) h.high))

variable [WDZ.API] [DilationAPI] [GasTheory]

theorem twist (hσ : 0 ≤ σ) :
    TwistDense (gasMode 2) 1 (neat (Weight.ofPerm σ) y) := by
  have hd := h.projectable hσ
  refine collect_twist hd rfl (windowLocal_neat h.haven (le_trans (by level_check) h.high) hd)
    (clean_loops h.echo σ) hσ rfl (fun z R ε ht hr hε => ?_)
  obtain ⟨x, T, htx, hx, _, hT, he⟩ := h.weighted σ hσ z R ht
    (fun i => let ⟨_, hc⟩ := (hr i).1.lower (by level_check : 1000000 + baseLevel ≤ request)
              CdBall.isCd hc)
    (fun i => (hr i).2) ε hε
  refine ⟨x, htx, fun i => ⟨(seedC_drop (by level_check : charge ≤ 900 + baseLevel)).mem
    (hx i), ?_⟩⟩
  simp only [dressedLin] at he
  rw [clothe]
  dsimp only [Pattern.g, neat, raw]
  rw [he i, add_sub_cancel_left]
  exact CdBall.lower (hT i) (by level_check)

theorem season {k : ℕ} (hσ : 0 ≤ σ) (hn : entrance k ≤ n) :
    Season (gasMode 2) 1 k (neat (Weight.ofPerm σ) y) := by
  have hp := Weight.proper_ofPerm hσ
  refine ⟨⟨clean_loops h.echo _, ?_⟩, h.twist hσ, cool h.haven hn (clad hp),
    selfTransfer h.haven hp, ?_⟩
  · intro e he
    obtain ⟨_, hw⟩ := hp.outward 8
    have ha : (0 : ℝ) < 2 ^ ((1 : ℕ) : ℤ) := by positivity
    exact ((h.haven.response hw).dilates ha (h.css _ ha)
      (fun _ => Weight.val_ofPerm_smul σ ha) he).symm
  · have hj : 50+baseLevel+8 ≤ n := le_trans (by level_check) h.high
    obtain ⟨C, hC⟩ := hp.outward (50+baseLevel+8)
    obtain ⟨K, hK, hb⟩ := h.haven.log_bound _ hj hj C
    exact ⟨K, hK, fun _ _ _ he h₁ h₂ => hb _ hC _ _ he ⟨h₁, h₂⟩⟩

end RightAnchor

end

/-! ## End profiles -/

open Render.Gas

variable {i : Hy ℤ}

lemma shift_right (hi : Near atTop i) : Near atTop (shift i) :=
  (tendsto_intCast_atTop_atTop.comp hi.tendsto).atTop_mul_const (Real.log_pos one_lt_two)

lemma shift_left (hi : Near atBot i) : Near atBot (shift i) := by
  have ht := shift_right (i := -i) (tendsto_neg_atBot_atTop.comp hi.tendsto)
  simp only [shift_neg] at ht
  exact tendsto_neg_atTop_iff.mp ht

lemma rad_right (hi : Near atTop i) {n : ℕ} {x : V n} (hx : x ≠ 0) :
    Near atTop (rad (dy i x)) := by
  simp only [rad_dy, ← exp_shift]
  exact (Real.tendsto_exp_atTop.comp (shift_right hi).tendsto).atTop_mul_const (rad_pos_iff.mpr hx)

lemma rad_left (hi : Near atBot i) {n : ℕ} (x : V n) :
    Near (𝓝 0) (rad (dy i x)) := by
  simp only [rad_dy, ← exp_shift]
  have ht := (Real.tendsto_exp_atBot.comp (shift_left hi).tendsto).mul_const (rad x)
  rwa [zero_mul] at ht

variable {W : Hy Weight} {σ : ℝ} {Ω : Weight}

/-- Constant slope limit on a window. Gives profile for both
the log derivative (used in local differential operators)
and the relative weight (used in transport). -/
def ShowsSlope (W : Hy Weight) (i : Hy ℤ) (σ : ℝ) : Prop :=
  ∀ (x : Hy ℝ) (a : ℝ), Near (𝓝 a) x → Near (𝓝 σ) (W.slope (shift i + x))

lemma shows_perm : ShowsSlope (Weight.ofPerm σ) i σ := fun _ _ _ => tendsto_const_nhds

lemma shows_left (h : Ω.Final σ) (hi : Near atBot i) : ShowsSlope Ω i σ := by
  intro x a hx
  exact tendsto_const_nhds.congr'
    (((shift_left hi).tendsto.atBot_add hx.tendsto).eventually h.left |>.mono
      (fun _ h => h.symm))

lemma shows_right (h : Ω.Final σ) (hi : Near atTop i) : ShowsSlope Ω i 0 := by
  intro x a hx
  exact tendsto_const_nhds.congr'
    (((shift_right hi).tendsto.atTop_add hx.tendsto).eventually h.right |>.mono
      (fun _ h => h.2.symm))

lemma ShowsSlope.w (h : ShowsSlope W i σ) :
    Near (𝓝 (Weight.ofPerm σ).omega) (scroll i W.omega) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp [hx, scroll_apply]
  have hd (i : ℤ) : dir (dy i x) = dir x := dir_smul (by positivity) x
  have he (i : ℤ) : Real.log (rad (dy i x)) = shift i + ell x :=
    (ell_dy hx i).trans (add_comm ..)
  simp only [scroll_apply, Weight.omega, hd, he]
  exact (h (ell x) _ tendsto_const_nhds).tendsto.smul tendsto_const_nhds

lemma ShowsSlope.val (h : ShowsSlope W i σ) (hp : Ev W.Proper) :
    RaysMatch (scroll i W.val) (Weight.ofPerm σ).val := by
  have lt (a b : ℝ) (hab : a < b) :
      Near (𝓝 (σ*b-σ*a)) (W.log (shift i+b) - W.log (shift i+a)) := by
    have hex : Ev (∃ c ∈ Set.Icc a b, W.slope (shift i+c) * (b-a) =
        W.log (shift i+b) - W.log (shift i+a)) := by
      filter_upwards [hp] with _ hp
      have hl : shift i+a < shift i+b := by gcongr
      obtain ⟨c, ⟨hc, hc'⟩, he⟩ := exists_hasDerivAt_eq_slope _ _ hl
        hp.smooth_log.continuous.continuousOn (fun _ _ => hp.deriv _)
      refine ⟨c-shift i, ⟨by linarith only [hc], by linarith only [hc']⟩, ?_⟩
      rw [add_sub_cancel, he, add_sub_add_left_eq_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    obtain ⟨c, hc⟩ := ev_exists.mp hex
    obtain ⟨_, _, ht⟩ := compact_near isCompact_Icc (ev_and.mp hc).1
    rw [← mul_sub]
    exact ((h c _ ht).tendsto.mul_const _).congr' (ev_and.mp hc).2
  have all (a b : ℝ) :
      Near (𝓝 (σ*b-σ*a)) (W.log (shift i+b) - W.log (shift i+a)) := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact lt a b h
    · simp only [sub_self]
      exact tendsto_const_nhds
    · simpa only [neg_sub] using! (lt b a h).tendsto.neg
  intro x y hx hy
  have he {x : V 4} (hx : x ≠ 0) (W : Weight) (i : ℤ) :
      scroll i W.val x = Real.exp (W.log (shift i + ell x)) := by
    rw [scroll_apply, W.val_of_ne (by simpa using hx), add_comm, ← ell_dy hx]
    rfl
  simp only [he hx, he hy, Weight.val_ofPerm, ← Real.exp_sub]
  have hu := near_iff.mp ((Real.continuous_exp.tendsto _).comp (all (ell y) (ell x)).tendsto)
  exact (abs_same _).2.trans_little hu

/-- Transition over the interval [H, 2H]. -/
def curtain (σ H : ℝ) := Weight.ramp σ (H+H) H

variable {H : Hy ℝ}

lemma clad_curtain (hσ : 0 < σ) (hh : Near atTop H) : Clad (curtain σ H) := by
  intro k
  obtain ⟨C, hc⟩ := Weight.ramp_control hσ k
  exact ⟨C, (hh.tendsto.eventually (eventually_ge_atTop 1)).mono fun _ hh => hc _ _ hh⟩

lemma show_sigma (hh : Near atTop H) (hi : Ev (shift i ≤ 0)) :
    ShowsSlope (curtain σ H) i σ := by
  intro x a hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hi, hx.tendsto.eventually (ge_mem_nhds (lt_add_one a)),
      hh.tendsto.eventually (eventually_ge_atTop (a+1)), hh.tendsto.eventually
      (eventually_gt_atTop 0)] with _ hi hx hh h0
  exact (Weight.ramp_left h0 (by linarith only [hi, hx, hh])).symm

lemma show_some (hσ : 0 < σ) (hh : Near atTop H) (i : Hy ℤ) :
    ∃ a ≥ 0, ShowsSlope (curtain σ H) i a := by
  have hb : Ev ((curtain σ H).slope (shift i) ∈ Set.Icc 0 σ) :=
    .of_forall (Weight.ramp_range hσ.le _)
  obtain ⟨a, ha, ht⟩ := compact_near isCompact_Icc hb
  refine ⟨a, ha.1, fun x b hx => ?_⟩
  obtain ⟨C, hc⟩ := Weight.ramp_slow σ
  refine (tendsto_iff_of_dist (squeeze_zero' ?_ ?_
    ((hx.tendsto.abs.const_mul C).div_atTop hh.tendsto))).mp ht.tendsto
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [hh.tendsto.eventually (eventually_gt_atTop 0)] with _ h0
  rw [dist_comm, Real.dist_eq]
  simpa only [curtain, add_sub_cancel_left] using hc (H+H) _ (shift i+x) (shift i) h0

/-! ## Geometry between two ends -/

structure TwoEnds (n : ℕ) (y yR : Seed) (gL : Tensor) (f : Seed) (B R : ℝ) : Prop where
  stage : Stage n y yR gL
  anchor : RightAnchor n yR
  haven : Haven n n y f
  shoal : Shoal B R y f

variable {y yR f : Seed} {gL : Tensor} {B R : ℝ} {n k : ℕ}

namespace TwoEnds

variable (h : TwoEnds n y yR gL f B R)
include h

theorem high : reserve ≤ n := h.anchor.high

theorem cb : Cb n y.1 := h.haven.src.imp fun _ => And.left

theorem left (hi : Near atBot i) :
    Near (𝓝 gL) (scroll i y.1) := by
  obtain ⟨r, hr, ha, _⟩ := h.stage.left
  refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [(rad_left hi x).tendsto.eventually (ge_mem_nhds hr)] with _ hx
  rw [scroll_apply, ha _ hx]
  exact (congrFun (h.stage.flat.scroll_eq _) x).symm

theorem right (hi : Near atTop i) :
    Near (𝓝 yR) (scroll i y) := by
  obtain ⟨s, C, hs, _, hg, hl⟩ := h.stage.right
  have hu {m : ℕ} (x : V m) (hx : x ≠ 0) :
      Near (𝓝 0) (C * Real.exp (-s * ell (dy i x))) := by
    have ht : Near atTop (ell (dy i x)) :=
      Real.tendsto_log_atTop.comp (rad_right hi hx).tendsto
    have hneg : Near atBot (-s * ell (dy i x)) := by
      simp only [neg_mul]
      exact tendsto_neg_atTop_atBot.comp (ht.tendsto.const_mul_atTop hs)
    simpa only [mul_zero] using! (Real.tendsto_exp_atBot.comp hneg.tendsto).const_mul C
  obtain ⟨_, hc⟩ := h.haven.src
  obtain ⟨_, hc'⟩ := h.anchor.haven.src
  suffices Near (𝓝 yR.1) (scroll i y.1) ∧ Near (𝓝 yR.2) (scroll i y.2) from
    this.1.tendsto.prodMk_nhds this.2
  constructor
  · refine tendsto_pi_nhds.mpr fun x => ?_
    by_cases hx : x = 0
    · simp [scroll_apply, hx, hc.1.1.1, hc'.1.1.1]
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ (hu x hx))
    intro j
    rw [← h.anchor.fix (@i j), dist_eq_norm, scroll_apply, scroll_apply]
    exact hg _ (by simpa)
  · refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun p => ?_
    by_cases hx : x = 0
    · simp [scroll_apply, hx, hc.2.1.at_zero, hc'.2.1.at_zero]
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ (hu x hx))
    intro j
    have he : scroll (@i j) yR.2 = yR.2 := h.anchor.css.snd _ (by positivity)
    rw [← he, Real.dist_eq, scroll_apply, scroll_apply]
    exact hl _ _ (by simpa)

theorem auxRight (hi : Near atTop i) :
    Near (𝓝 yR) (scroll i f) := by
  have ht := (h.right hi).tendsto
  suffices Near (𝓝 yR.1) (scroll i f.1) from
    this.tendsto.prodMk_nhds (show Near _ (scroll i f.2) by
      rw [← h.haven.trace]
      exact ht.snd_nhds)
  refine tendsto_pi_nhds.mpr fun x => (tendsto_pi_nhds.mp ht.fst_nhds x).congr' ?_
  simp only [scroll_fst, scroll_apply]
  by_cases hx : x = 0
  · obtain ⟨_, hc⟩ := h.haven.src
    obtain ⟨_, hc'⟩ := h.haven.src'
    simp [hx, hc.1.1.1, hc'.1.1.1]
  filter_upwards [(rad_right hi hx).tendsto.eventually (eventually_gt_atTop (R/2))] with _ hr
  exact h.shoal.agree _ (hr.trans_le (le_add_of_nonneg_right
    (mul_nonneg h.shoal.speed.nonneg (abs_nonneg _))))

theorem safe : Safe y.1 := by
  refine Safe.of_scroll (h.cb.lower (le_trans (by level_check) h.high)).bounded (fun i => ?_)
  rcases int_cases i with hi | hi | ⟨r, hr⟩
  · exact ⟨_, h.anchor.haven.base.good, (h.right hi).tendsto.fst_nhds⟩
  · exact ⟨_, h.stage.base_left.good, h.left hi⟩
  · exact ⟨scroll r y.1, good_recenter h.haven.base.good r,
      tendsto_const_nhds.congr' (hr.mono fun he => by beta_reduce; rw [he])⟩

theorem robust : Robust y.1 := robust_iff_safe.mpr h.safe

/-- No response visible on left profiles; here even by exact vanishing. -/
theorem blind [GasTheory] (hi : Near atBot i) (hw : Clad W) :
    Transfers (dg W.val y) i (fun _ => 0) := by
  obtain ⟨_, hh⟩ := hw 8
  intro e _ he _ _
  refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ?_
  have hx : Near (𝓝 0) (dy i x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg)
        (fun _ => by rw [dist_zero_right]; exact norm_le_rad _) (rad_left hi x))
  have hc : Continuous (radius B) :=
    continuous_rad.add (continuous_const.mul (continuous_apply _).abs)
  have ht : Near (𝓝 0) (radius B (dy i x)) := by
    simpa [radius] using! (hc.tendsto _).comp hx
  filter_upwards [hh, (lower_src he (by decide : 8 ≤ 50)).mem,
    ht.tendsto.eventually (gt_mem_nhds h.shoal.pos)] with _ hw he hr
  rw [scroll_apply]
  exact ((h.haven.law.silence h.shoal).dg_zero hw.outward he _ hr).symm

end TwoEnds

/-! ## Crossing -/

def stockLevel (k : ℕ) :=
  entrance k + initial + (baseReg (gasMode 2) k + 1)

/-- Choice of a steep slope. Here k is a request level of the engine;
it sets the necessary Slant order even on the flat metric. -/
structure Crossing (n : ℕ) (y yR : Seed) (gL : Tensor) (f : Seed) (B R : ℝ)
    (k : ℕ) (σ : ℝ) : Prop extends TwoEnds n y yR gL f B R where
  floor : 100 + densityLevel ≤ k
  coverage : stockLevel k ≤ n
  leftReady : LeftReady k gL σ

/-- The pattern matrix may be built from a different weight V. -/
def splitPattern (y : Seed) (W V : Weight) := raw W y (block y.1 V.omega)

namespace Crossing
variable (h : Crossing n y yR gL f B R k σ)
include h

lemma pos : 0 < σ := (Nat.cast_nonneg _).trans_lt h.leftReady.high

lemma entered : entrance k ≤ n :=
  le_trans (by unfold stockLevel; omega) h.coverage

lemma kn : k ≤ n := le_trans (by unfold entrance; omega) h.entered

lemma headroom : baseReg (gasMode 2) k + 1 ≤ n := (Nat.le_add_left ..).trans h.coverage

/-- Supply the gauge projection hypotheses by checking profiles at the
two ends. Use for fixed weights; the density supplied by projection
at the steep weight will be input to an argument with weights varying. -/
lemma projectable [SlantAPI] (hp : Ω.Proper)
    (hl : ∀ i : Hy ℤ, Near atBot i → ShowsSlope Ω i σ)
    (hr : ∀ i : Hy ℤ, Near atTop i → ∃ a ≥ 0, ShowsSlope Ω i a) :
    Projectable y.1 Ω ∧ Slant k Ω y.1 := by
  have hh := h.toTwoEnds
  have hg50 : Cb 50 y.1 := hh.cb.lower (le_trans (by level_check) hh.high)
  have hgR50 : Cb 50 yR.1 := h.anchor.cb.lower (le_trans (by level_check) hh.high)
  have hk : 1 ≤ k := le_trans (by omega) h.floor
  have hz : Safe y.1 ∧ Slant k Ω y.1 ∧ Modeled y.1 Ω.omega := by
    refine models_of_ends hg50 h.haven.base.good hp hk (fun i hi => ?_)
    rcases hi with hi | hi
    · exact ⟨gL, Weight.ofPerm σ, h.stage.flat.mem _, h.stage.flat.mem _,
        h.stage.base_left.good, Weight.proper_ofPerm h.pos.le, h.leftReady.slant,
        hh.left hi, (hl i hi).w⟩
    · obtain ⟨a, ha, hshow⟩ := hr i hi
      have hp' := Weight.proper_ofPerm ha
      exact ⟨yR.1, Weight.ofPerm a, hgR50, hgR50.lower (by decide), h.anchor.haven.base.good, hp',
        (h.anchor.slant hp').of_le h.kn, (hh.right hi).tendsto.fst_nhds, hshow.w⟩
  exact ⟨⟨hp, hh.cb.lower hh.high, hh.robust, hz.2.2⟩, hz.2.1⟩

lemma finalProj [SlantAPI] (hΩ : Ω.Final σ) : Projectable y.1 Ω ∧ Slant k Ω y.1 :=
  h.projectable hΩ.proper (fun _ => shows_left hΩ) (fun _ hi => ⟨0, le_rfl, shows_right hΩ hi⟩)

lemma permanent [SlantAPI] :
    Projectable y.1 (Weight.ofPerm σ) ∧ Slant k (Weight.ofPerm σ) y.1 :=
  h.projectable (Weight.proper_ofPerm h.pos.le) (fun _ _ => shows_perm) (fun _ _ => ⟨_, h.pos.le, shows_perm⟩)

end Crossing

lemma omega_bounded (hw : Clad W) (j : ℕ) : Dial.Bounded j W.omega :=
  let ⟨_, hc⟩ := hw j
  Dial.Bounded.of_ball (hc.mono fun hc => hc.cd_omega)

lemma body_bd {g : Tensor} {V : Hy Weight} {j : ℕ}
    (hg : Cb (j+1) g) (hs : Safe g) (hw : Clad W) (hv : Clad V) :
    (g, block g V.omega, W.omega) ≲g[bodyC j] 1 :=
  ((cdGauge_valid _).evValid.prod_iff
    ((cdGauge_valid _).prod (cdGauge_valid _)).evValid).mpr
    ⟨(hg.lower (Nat.le_succ _)).bounded,
      ((cdGauge_valid _).evValid.prod_iff (cdGauge_valid _).evValid).mpr
        ⟨block_bounded hs hg.bounded (omega_bounded hv _), omega_bounded hw _⟩⟩

lemma body_mem {g : Tensor} {Ψ : Weight} {j : ℕ} (hg : Cb (j+1) g)
    (hr : Robust g) (hw : Ω.Proper) (hv : Ψ.Proper) :
    (bodyC j).mem (g, block g Ψ.omega, Ω.omega) :=
  ev_const.mp (body_bd hg (robust_iff_safe.mp hr) (clad hw) (clad hv)).mem

lemma body_near {g G : Tensor} {Ψ : Weight} {V : Hy Weight}
    (hg : Cb 2 g) (hG : Good G) (h : Near (𝓝 G) (scroll i g))
    (hw : Near (𝓝 Ω.omega) (scroll i W.omega))
    (hv : Near (𝓝 Ψ.omega) (scroll i V.omega)) :
    Near (𝓝 (G, block G Ψ.omega, Ω.omega))
      (scroll i (g, block g V.omega, W.omega)) := by
  have hb := block_near (hg.bounded.recenter i) h hv hG
  change Near _ (block (scroll i g) (scroll i V.omega)) at hb
  simp only [← scroll_block] at hb
  exact h.tendsto.prodMk_nhds (hb.tendsto.prodMk_nhds hw)

namespace Crossing

variable {V : Hy Weight} (h : Crossing n y yR gL f B R k σ)
include h

variable [SlantAPI] [WDZ.API] [DilationAPI] [GasTheory]

/-- Obtain Stock provided the central profile passes tests. There
are two weights (one for system, one for gauge). At receding
windows we assume they show a common slope, and verify the
profile tests using LeftReady and RightAnchor.

Two uses: a moving ramp family (single weight; center profile
permanent), and a fixed system with possibly different weights
(center profile itself). -/
theorem stock (hw : Clad W) (hv : Clad V)
    (left : ∀ i : Hy ℤ, Near atBot i → ShowsSlope W i σ ∧ ShowsSlope V i σ)
    (right : ∀ i : Hy ℤ, Near atTop i → ∃ a ≥ 0, ShowsSlope W i a ∧ ShowsSlope V i a)
    {Ψ : Weight} (hp : Ω.Proper) (hp' : Ψ.Proper)
    (nw : Near (𝓝 Ω.omega) (scroll 0 W.omega))
    (nv : Near (𝓝 Ψ.omega) (scroll 0 V.omega))
    (hm : RaysMatch (scroll 0 W.val) Ω.val)
    (hs : Slant k Ω y.1)
    (hc : CompactDense (gasMode 2) (splitPattern y Ω Ψ)) :
    Stock (gasMode 2) 1 k 0 (splitPattern y W V) := by
  have hh := h.toTwoEnds
  have hb := hh.cb.lower h.headroom
  have b2 := hh.cb.lower (show 2 ≤ n from le_trans (by level_check) hh.high)
  refine ⟨rfl, one_pos, h.floor, body_bd hb hh.safe hw hv, hw 3, cool h.haven h.entered hw,
    ⟨splitPattern y Ω Ψ, ⟨hp, body_mem hb hh.robust hp hp', h.haven.base.good,
      block_pos y.1 Ψ.omega, hs,
      by
        dsimp only [Pattern.body, Pattern.g, Pattern.b, Pattern.w, splitPattern, raw]
        exact body_near b2 h.haven.base.good
          (by simp only [scroll_zero]; exact tendsto_const_nhds) nw nv,
      transfer h.haven h.haven hw hp hm (by simp only [scroll_zero]; exact tendsto_const_nhds)⟩,
      .inl hc⟩, fun i hi => ?_⟩
  simp only [Nat.cast_one, mul_one, zero_add]
  rcases int_cases i with ht | ht | ⟨r, hr⟩
  · obtain ⟨a, ha, aw, av⟩ := right i ht
    have hq := Weight.proper_ofPerm ha
    have gg := h.anchor.haven.base.good
    have ep : Ev W.Proper := (hw 0).choose_spec.mono fun hw => hw.proper
    refine ⟨neat (Weight.ofPerm a) yR, ?_, h.anchor.season ha h.entered⟩
    exact ⟨hq, body_mem (h.anchor.cb.lower h.headroom) h.anchor.robust hq hq, gg,
      block_pos yR.1 (Weight.ofPerm a).omega, (h.anchor.slant hq).of_le h.kn,
      by
        dsimp only [Pattern.body, Pattern.g, Pattern.b, Pattern.w, splitPattern, neat, raw]
        exact body_near b2 gg (hh.right ht).tendsto.fst_nhds aw.w av.w,
      transfer h.haven h.anchor.haven hw hq (aw.val ep) (hh.auxRight ht)⟩
  · obtain ⟨aw, av⟩ := left i ht
    have hq := Weight.proper_ofPerm h.pos.le
    have gg := h.stage.base_left.good
    have fe := h.stage.flat.echo 1
    have mr := robust_echo one_pos fe (h.stage.flat.mem _) gg
    exact ⟨clean (Weight.ofPerm σ) gL,
      ⟨hq, body_mem (h.stage.flat.mem _) mr hq hq, gg,
        block_pos gL (Weight.ofPerm σ).omega, h.leftReady.slant,
        by
          dsimp only [Pattern.body, Pattern.g, Pattern.b, Pattern.w, splitPattern, clean, Pattern.vac, raw]
          exact body_near b2 gg (hh.left ht) aw.w av.w, hh.blind ht hw⟩,
      Season.vac (clean_loops fe σ) (h.leftReady.twist _ _ rfl)⟩
  · obtain ⟨_, hn, he⟩ := ((hi r.natAbs).and hr).exists
    exact (hn.ne (congrArg Int.natAbs he.symm)).elim

/-- Transfer density from permanent weight to an actual ramp.
Here we invoke memory via Stock on a family, then can just
specialize using `.exists`. -/
theorem bend [SpaceHAPI] [MeterAPI]
    (hc : CompactDense (gasMode 2) (neat (Weight.ofPerm σ) y)) :
    ∃ Ψ : Weight, Ψ.Final σ ∧ Workable (gasMode 2) (neat Ψ y) := by
  obtain ⟨H, hh, _⟩ := exists_large_scale
  have ht : Near atTop H := tendsto_atTop.mpr hh
  have hw := clad_curtain h.pos ht
  have show₀ := show_sigma (i := 0) (σ := σ) ht (.of_forall (by simp))
  have ef : Ev ((curtain σ H).Final σ) :=
    (hh 1).mono fun hh => Weight.ramp_final h.pos hh
  obtain ⟨hd, hs⟩ := h.permanent
  have stock := h.stock hw hw
    (fun i hi => and_self_iff.mpr (show_sigma ht
      ((shift_left hi).tendsto.eventually (eventually_le_atBot 0))))
    (fun i _ =>
      let ⟨_, ha, h⟩ := show_some h.pos ht i
      ⟨_, ha, h, h⟩)
    hd.proper hd.proper show₀.w show₀.w (show₀.val (ef.mono fun h => h.proper)) hs hc
  obtain ⟨_, ef, h⟩ := (ef.and (memory stock)).exists
  exact ⟨_, ef, h⟩

end Crossing

/-! ### Changing the weight (but not the gauge block) -/

variable {Ψ : Weight} {b : BlockField}

lemma raw_stressRow (x : Ctrl) :
    Ω.val • stressRow (raw Ω y b) x =
      gravLin y.1 (Ω.val • x.1.1) +
        gaugeZ b (gaugeC b (Ω.val • x.1.1) - Ω.val • x.2.2)
      - Ω.val • dg Ω.val y x.1 := by
  simp only [stressRow_eq, Pattern.g, Pattern.b, raw, smul_sub, smul_clothe]
  abel

lemma redress [GasTheory] (hy : Haven n n y f)
    (hΩ : Ω.Final σ) (hΨ : Ψ.Final σ)
    (h : Workable (gasMode 2) (raw Ψ y b)) :
    Workable (gasMode 2) (raw Ω y b) := by
  intro F hf ε hε
  let G := (Ω.val / Ψ.val) • F
  let v := Ψ.val / Ω.val
  obtain ⟨M, hM⟩ := hΨ.ratio_cd (n := 4) hΩ testLevel
  have hvg : cdGauge testLevel (puncture v) (M+1) :=
    CdBall.mono hM (le_add_of_nonneg_right zero_le_one)
  have hm := CdBall.nonneg hM
  have hc : 0 < 2 ^ testLevel * (M+1) := by positivity
  obtain ⟨x, hx, he⟩ := h G (fun m => hΩ.smul_ratio hΨ (hf m)) _ (div_pos hε hc)
  let z := dressCtrl v x
  have hz : (ctrlC (gasMode 2) pay).mem z := dressCtrl_mem (hΨ.ratio_cd hΩ pay) hx
  have hm' : dress Ω.val z.1 = dress Ψ.val x.1 := by
    dsimp only [dress, z, dressCtrl, v]
    rw [Weight.val_smul_div]
    refine Prod.ext rfl ?_
    dsimp only
    funext a
    rw [Pi.smul_apply', Pi.smul_apply', Pi.smul_apply',
      Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Pi.div_apply, smul_smul, mul_div_cancel₀ _ (Ω.pos _).ne']
  have h1 : Ω.val • z.1.1 = Ψ.val • x.1.1 := congrArg Prod.fst hm'
  have h2 : Ω.val • z.2.2 = Ψ.val • x.2.2 := Weight.val_smul_div ..
  have src {w : Ctrl} (hw : (ctrlC (gasMode 2) pay).mem w) : (srcG 1 8).mem w.1 :=
    seedC_srcG.mem ((seedC_drop (by level_check : 8 ≤ pay)).mem (hw.imp fun _ => And.left))
  have hg := hy.law.redress (hΩ.proper.outward 8).choose_spec (hΨ.proper.outward 8).choose_spec
    (src hz) (src hx) hm'
  have eq : stressRow (raw Ω y b) z - F = v • (stressRow (raw Ψ y b) x - G) := by
    apply Weight.val_smul_injective Ω
    dsimp only [v, G]
    rw [Weight.val_smul_div, smul_sub, smul_sub, Weight.val_smul_div,
      raw_stressRow, raw_stressRow, h1, h2, hg]
  refine ⟨z, hz, ?_⟩
  rw [eq]
  have hh := Weight.cdGauge_smul hvg he
  rwa [mul_div_cancel₀ _ hc.ne'] at hh

structure Passage (n : ℕ) (y yR : Seed) (gL : Tensor) (f : Seed) (B R : ℝ)
    (k budget : ℕ) (σ : ℝ) (Ψ : Weight) : Prop extends Crossing n y yR gL f B R k σ where
  saved : LeftReady budget gL σ
  final : Ψ.Final σ
  work : Workable (gasMode 2) (neat Ψ y)

theorem LeftReady.lower {j : ℕ} (h : LeftReady k gL σ) (hj : j ≤ k) : LeftReady j gL σ :=
  ⟨(Nat.cast_le.mpr hj).trans_lt h.high, h.slant.of_le hj, h.twist⟩

variable [SlantAPI] [WDZ.API] [DilationAPI] [GasTheory]

/-- Given TwoEnds and the engine's desired level, one may choose
a slope and a gauge-building weight. -/
theorem TwoEnds.pass [Causal.API] [Gas.StabilityAPI] [SpaceHAPI] [MeterAPI]
    (h : TwoEnds n y yR gL f B R) (hk : 100 + densityLevel ≤ k) (hn : stockLevel k ≤ n)
    (budget : ℕ) :
    ∃ σ Ψ, Passage n y yR gL f B R k budget σ Ψ := by
  obtain ⟨σ, hσ, hc⟩ := ((leftReady h.stage.flat h.stage.base_left.good (max budget k)).and
    (steep h.haven (by unfold stockLevel at hn; omega)
      (h.haven.law.genuine h.stage.genuine) h.robust)).exists
  have hcst : Crossing n y yR gL f B R k σ :=
    ⟨h, hk, hn, hσ.lower (le_max_right ..)⟩
  obtain ⟨Ψ, hp, hw⟩ := hcst.bend (hc hcst.permanent.1)
  exact ⟨_, _, hcst, hσ.lower (le_max_left ..), hp, hw⟩

/-- Completing the stock even if the actual weight of the system
is different. -/
theorem Passage.stock {budget : ℕ} (h : Passage n y yR gL f B R k budget σ Ψ)
    (hΩ : Ω.Final σ) :
    Stock (gasMode 2) 1 k 0 (splitPattern y Ω Ψ) := by
  have hd := (h.toCrossing.finalProj h.final).1
  have ha : WindowLocal (gasMode 2) (splitPattern y Ω Ψ) :=
    WindowLocal.haven h.haven (le_trans (by level_check) h.toTwoEnds.high)
      rfl hΩ.proper (hd.cb.lower (by level_check))
      (hd.b (by level_check)) hd.robust rfl
  have hc := (redress h.haven hΩ h.final h.work).compact ha
  refine h.toCrossing.stock (clad hΩ.proper) (clad h.final.proper)
    (fun _ hi => ⟨shows_left hΩ hi, shows_left h.final hi⟩)
    (fun _ hi => ⟨0, le_rfl, shows_right hΩ hi, shows_right h.final hi⟩)
    hΩ.proper h.final.proper ?_ ?_ ?_ (h.toCrossing.finalProj hΩ).2 hc
  · simp only [scroll_zero]; exact tendsto_const_nhds
  · simp only [scroll_zero]; exact tendsto_const_nhds
  · intro _ _ _ _
    simp [Little.zero]

end Initial

/-!
## Vacuum cores via secant density

Cf. PRS I.G–I. Given a nonlinear solve with exterior convergence, we
upgrade it into an attached core for the exterior station. Compact
density at the new linearization comes from a secant argument,
followed by gauge projection.

The block used in the nonlinear solve can stay fixed even though
the gauge-adapted block to use for density is different. We use
weighted gauge kernel exclusion, which tolerates such a fixed
block amidst rough *metric* variations.
-/

open Stat Stat.D Shell

/-! ## Differentiation along secants -/

section
open Render.Gravity EAlg

variable {g g₁ : Tensor} {v : VField} {b : BlockField}
  {s : Hy ℝ} {j : Hy Tensor} {w : Hy VField}

theorem secant_grav (hg : Good g) (hc : IsCd 2 g)
    (hj : Dial.Bounded 3 j) (hn : Near (𝓝 g₁) j) (hs : Near (𝓝 0) s) (hp : Ev (0 < s)) :
    Near (𝓝 (gravLin g g₁)) (s⁻¹ • (grav (g + s • j) - grav g)) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  simp only [grav, gravLin, puncture_eq _ hx, Pi.smul_apply, Pi.sub_apply]
  have hjet : Near (𝓝 (rj2 g₁ x)) (rj2 j x) :=
    (tends_rj2 (n := 0) hx (cd_ascoli_ultra hj hn (by decide : 2 < 3) x hx)).tendsto_apply
      tendsto_const_nhds
  have ht : Near (𝓝 0) (s • rj2 j x) := by
    simpa only [zero_smul] using! hs.tendsto.smul hjet
  have ht' : Near (𝓝 (rj2 g₁ x)) (s⁻¹ • s • rj2 j x) :=
    hjet.tendsto.congr' (hp.mono fun hp => (inv_smul_smul₀ hp.ne' _).symm)
  have hd : DifferentiableAt ℝ (ein 0) (rj2 g x) := ein_diff (hg x hx).det_ne
  refine ((hasFDerivWithinAt_univ.mpr hd.hasFDerivAt).lim ht
    (.of_forall fun _ => Set.mem_univ _) ht').congr' ?_
  filter_upwards [(hj.lower (by decide : 2 ≤ 3)).cb] with _ hj
  rw [rj2_linear.add hc (hj.cd.const_smul _), rj2_linear.smul]
  rfl

theorem gauge_near (hw : Dial.Bounded 2 w) (hn : Near (𝓝 v) w) :
    Near (𝓝 (gaugeZ b v)) (gaugeZ b w) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  simp only [gaugeZ, puncture_eq _ hx]
  have hz : ContinuousAt (zJet (dir x) (b x)) (rj1 v x) :=
    (zJet_cd (k := 0) contDiffAt_const contDiffAt_const contDiffAt_id).continuousAt
  exact hz.tendsto.comp
    ((tends_rj1 (n := 0) hx (cd_ascoli_ultra hw hn (by decide : 1 < 2) x hx)).tendsto_apply
      tendsto_const_nhds)
end

variable {k : ℕ} {Ω Ψ : Weight} {σ : ℝ} {d : Core} {h g F : Tensor} {v : VField}

theorem slope_extract {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {j : Hy (V 4 → E)} (hΩ : Ω.Final σ)
    (hj : Dial.Bounded densityLevel j) :
    ∃ j₀, Cb charge j₀ ∧ Dial.Bounded 3 (Ω.val • j) ∧ Near (𝓝 (Ω.val • j₀)) (Ω.val • j) := by
  obtain ⟨a, ha, ht⟩ := (cdGauge_localPair (by level_check : charge < densityLevel)).extract hj
  obtain ⟨_, _, hb⟩ := (hj.lower (by level_check : 3 ≤ densityLevel)).ball
  obtain ⟨_, _, hc⟩ := hΩ.smul_cost (E := E) 3
  exact ⟨a, ha, Dial.Bounded.of_ball (hb.mono fun h => hc _ _ h), tendsto_pi_nhds.mpr fun x =>
    tendsto_const_nhds.smul (tendsto_pi_nhds.mp ht x)⟩

theorem snapshot_slope {h' : Tensor} {v' : VField} {B s : ℝ}
    (hz : Snapshot d Ω 0 h v) (hΩ : Ω.Final σ)
    (hg : d.g + Ω.val • h = g)
    (hp : 0 < s)
    (hs : Snapshot d Ω (s • F) h' v') (hm : cdGauge densityLevel (h'-h) (B*s))
    (hw : cdGauge densityLevel (v'-v) (B*s)) :
    ∃ j w, cdGauge densityLevel j B ∧ cdGauge densityLevel w B ∧
      s⁻¹ • (grav (g + s • Ω.val • j) - grav g) + gaugeZ d.block (Ω.val • w) =
        Ω.val • F := by
  have he : |s⁻¹| * (B*s) = B := by rw [abs_of_pos (inv_pos.mpr hp), mul_comm B, inv_mul_cancel_left₀ hp.ne']
  refine ⟨s⁻¹ • (h'-h), s⁻¹ • (v'-v),
    by simpa only [he] using (cdGauge_valid _).smul s⁻¹ hm,
    by simpa only [he] using (cdGauge_valid _).smul s⁻¹ hw, ?_⟩
  have hv := (Cb.lower (hΩ.smul hz.gauge) (by level_check : 1 ≤ densityLevel)).cd
  have hv' := (Cb.lower (hΩ.smul hs.gauge) (by level_check : 1 ≤ densityLevel)).cd
  rw [← hg, smul_comm Ω.val s⁻¹, smul_comm Ω.val s⁻¹, smul_inv_smul₀ hp.ne',
    smul_sub Ω.val, add_assoc, add_sub_cancel, smul_sub Ω.val, (gaugeZ_linear _).smul,
    (gaugeZ_linear _).sub hv' hv, ← smul_add, sub_add_sub_comm, hs.equation, hz.equation,
    smul_zero, sub_zero, smul_comm Ω.val, inv_smul_smul₀ hp.ne']

/-- Secant density gives actual solvability in the normalized
frame (with loss). -/
theorem tangent (hΩ : Ω.Final σ) (hz : Prospect k d Ω h v)
    (hg : d.g + Ω.val • h = g) (hd : Good g) (hc : IsCd 2 g) (hf : Cb request F) :
    ∃ j w, Cb charge j ∧ Cb charge w ∧
      gravLin g (Ω.val • j) + gaugeZ d.block (Ω.val • w) = Ω.val • F := by
  obtain ⟨ε, hε, B, _, hs⟩ := hz.secant F (hf.lower (by level_check))
  obtain ⟨s, ht, hp⟩ : ∃ s : Hy ℝ, Near (𝓝 0) s ∧ Ev (0 < s) :=
    let ⟨N, hN, hp, _⟩ := Gas.exists_large_scale
    ⟨N⁻¹, tendsto_inv_atTop_zero.comp (tendsto_atTop.mpr hN), hp.mono inv_pos.mpr⟩
  have hh : Ev (∃ j w, cdGauge densityLevel j B ∧ cdGauge densityLevel w B ∧
      s⁻¹ • (grav (g + s • Ω.val • j) - grav g) + gaugeZ d.block (Ω.val • w) =
        Ω.val • F) := by
    filter_upwards [hp, ht.tendsto.eventually (ge_mem_nhds hε)] with _ hp hle
    obtain ⟨_, _, hs, hm, hw⟩ := hs _ ⟨hp, hle⟩
    exact snapshot_slope hz.zero hΩ hg hp hs hm hw
  obtain ⟨j, hh⟩ := ev_exists.mp hh
  obtain ⟨w, hh⟩ := ev_exists.mp hh
  obtain ⟨hj, hh⟩ := ev_and.mp hh
  obtain ⟨hw, he⟩ := ev_and.mp hh
  obtain ⟨_, hj, bj, nj⟩ := slope_extract hΩ (Dial.Bounded.of_ball hj)
  obtain ⟨_, hw, bw, nw⟩ := slope_extract hΩ (Dial.Bounded.of_ball hw)
  have hg := secant_grav hd hc bj nj ht hp
  have hv := gauge_near (b := d.block) (bw.lower (by decide)) nw
  exact ⟨_, _, hj, hw, tendsto_nhds_unique ((hg.tendsto.add hv).congr' he) tendsto_const_nhds⟩

/-! ## Gauge clearance -/

/-- Any gauge command in this regularity class producing a
conserved source has zero output. -/
def Clear (g : Tensor) (b : BlockField) (Ω : Weight) : Prop :=
  ∀ v, Cb 3 v → divert g (gaugeZ b (Ω.val • v)) = 0 → gaugeZ b (Ω.val • v) = 0

theorem clear {b : BlockField} (hΩ : Ω.Final σ) (hΨ : Ψ.Final σ) (hb : Cb 1 b)
    (ht : Trivial g Ψ.omega b) : Clear g b Ω := by
  intro v hv he
  have hv' := hΩ.smul_ratio hΨ hv
  rw [← Weight.val_smul_div Ψ Ω] at he ⊢
  rw [ht.kill hΨ.proper.wdzLog (Cb.cd (hΨ.proper.cd_omega 1)) hb.cd hv' he,
    smul_zero, (gaugeZ_linear b).zero]

theorem Clear.strip {b : BlockField} {t u : Tensor}
    (hc : Clear g b Ω) (hv : Cb 3 v)
    (ht : IsCd 1 t) (hu : IsCd 1 u) (dt : divert g t = 0) (du : divert g u = 0)
    (he : t + gaugeZ b (Ω.val • v) = u) : t = u := by
  have hd : divert g (gaugeZ b (Ω.val • v)) = 0 := by
    simpa only [← he, add_sub_cancel_left] using (show divert g (u-t) = 0 by
      rw [(divert_linear g).sub hu ht, dt, du, sub_self])
  rwa [hc _ hv hd, add_zero] at he

/-- The zero-request solution is physical (vacuum). In addition
to this nonlinear gauge clearance, we can remove the gauge from
a tangent solve for a conserved request. Thus the physical solver
for conserved requests functions at the new vacuum, giving density. -/
theorem new_density [Gravity.API] [DilationAPI] [WDZ.API]
    (hz : Prospect k d Ω h v)
    (hg : d.g + Ω.val • h = g) (hΩ : Ω.Final σ)
    (hc : Clear g d.block Ω) (hd : Projectable g Ω) :
    grav g = 0 ∧ CompactDense (vacMode 2) (clean Ω g) := by
  have cg : IsCd 3 g := (hd.cb.lower (by level_check : 3 ≤ reserve)).cd
  have gg := hd.robust.good
  have he := hz.zero.equation
  rw [hg, smul_zero] at he
  have vac := hc.strip (Cb.lower hz.zero.gauge (by level_check)) (grav_isCd gg cg)
    IsCd.zero (Gravity.API.bianchi gg cg) (divert_linear g).zero he
  refine ⟨vac, Workable.compact (collect_work hd rfl ?_) (windowLocal_clean rfl hd)⟩
  intro F ε hf hε
  obtain ⟨j, w, hj, hw, he⟩ := tangent hΩ hz hg gg (cg.of_le (by decide)) hf.1
  have cj : IsCd 3 (Ω.val • j) := (Cb.lower (hΩ.smul hj) (by level_check : 3 ≤ charge)).cd
  have dt := Gravity.API.bianchi_lin gg cg cj
  rw [vac, (divertLin_linear_right ..).map_zero, add_zero] at dt
  have he := hc.strip (hw.lower (by level_check)) (gravLin_isCd gg cg cj)
    (Cb.lower (hΩ.smul hf.1) (by level_check : 1 ≤ request)).cd dt hf.2 he
  refine ⟨_, pays_physical hj hε ?_⟩
  change _ - _ • (0:Tensor) = _
  rw [smul_zero, sub_zero]
  exact he

def Clearance (g : Tensor) (Ψ Ω : Weight) (ε : ℝ) : Prop :=
  ∀ (h : Tensor) (δ m : ℝ), cdGauge 0 h δ → cdGauge 1 h m → δ ≤ ε → δ*m ≤ ε →
    Good (g + Ω.val • h) ∧ Clear (g + Ω.val • h) (block g Ψ.omega) Ω

theorem clearance [WDZ.API] (hd : Projectable g Ψ) (hΨ : Ψ.Final σ) (hΩ : Ω.Final σ) :
    ∃ ε > 0, Clearance g Ψ Ω ε := by
  obtain ⟨a, ha, hg⟩ := (robust_iff_safe.mp hd.robust).threshold 0
  obtain ⟨b, hb, ht⟩ := WDZ.API.rough (hd.cb.lower (by level_check)) (hd.proper.cd_omega _)
    hd.robust hd.modeled
  obtain ⟨C, hC, c⟩ := hΩ.smul_cost (E := EAlg.Ten ℝ) 0
  obtain ⟨D, hD, e⟩ := hΩ.smul_cost (E := EAlg.Ten ℝ) 1
  refine ⟨min (min a b / C) (b / (C*D)), by positivity, fun h δ m hz ho hδ hm => ?_⟩
  obtain ⟨hs, hs'⟩ := le_min_iff.mp ((le_div_iff₀' hC).mp (le_min_iff.mp hδ).1)
  refine ⟨hg _ ?_, clear hΩ hΨ (hd.b (by level_check))
    (ht (c _ _ hz) (e _ _ ho) hs' ?_)⟩
  · rw [add_sub_cancel_left]
    exact CdBall.mono (c _ _ hz) hs
  · rw [mul_mul_mul_comm]
    exact (le_div_iff₀' (mul_pos hC hD)).mp (le_min_iff.mp hm).2

/-! ## Profiles for the new metric -/

variable {n l budget : ℕ} {y yR f : Seed} {gL A : Tensor} {B R r : ℝ}

theorem Stage.join (hs : Stage n y yR gL) (hΩ : Ω.Final σ)
    (hk : k ≤ n) (hh : Cb k h) :
    Cb k (Ω.val⁻¹ • (y.1 + Ω.val • h - gL)) := by
  rw [add_sub_right_comm, smul_add, Weight.inv_val_smul]
  refine Cb.add ?_ hh
  obtain ⟨r, hr, ha, _⟩ := hs.left
  obtain ⟨t, ht, hb⟩ := hΩ.end_value
  have hc : Cb k (y.1 - gL) :=
    (Cb.lower (mem_seedC.mp hs.mem).1 hk).sub (hs.flat.mem _)
  apply Weight.cd_of_ends
  · obtain ⟨_, hw⟩ := hΩ.proper.outward k
    exact ⟨by simp only [Pi.smul_apply', hc.origin, smul_zero],
      fun hx => ((hw.reg _ hx).inv (Ω.pos _).ne').smul (hc.cd.contDiffAt hx)⟩
  · refine ⟨Real.log r, 0, fun x hx hl => ?_⟩
    have hl := (Real.log_lt_log_iff (rad_pos_iff.mpr hx) hr).mp hl
    have he : Ω.val⁻¹ • (y.1 - gL) =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds hl)] with _ ha'
      simp [ha _ ha']
    rw [cnorm_congr he, cnorm_zero_fun]
  · refine ⟨Real.log t, (cdGauge k).norm (y.1 - gL), fun x hx hl => ?_⟩
    have hl := (Real.log_lt_log_iff ht (rad_pos_iff.mpr hx)).mp hl
    have he : Ω.val⁻¹ • (y.1 - gL) =ᶠ[𝓝 x] y.1 - gL := by
      filter_upwards [continuous_rad.continuousAt.eventually (le_mem_nhds hl)] with _ hb'
      simp [(hb _ hb').1]
    rw [cnorm_congr he]
    exact hc.ball.bound hx

variable {i : Hy ℤ}

theorem left_join (hΩ : Ω.Final σ) (hi : Near atBot i)
    (hf : IsFlat gL) (hj : Cb k (Ω.val⁻¹ • (g-gL))) :
    Near (𝓝 gL) (scroll i g) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_sub_nhds_zero_iff.mp ?_
  have e (i) : scroll i g x - gL x = Ω (dy i x) • (Ω.val⁻¹ • (g-gL)) (dy i x) := by
    rw [← Pi.smul_apply', Weight.val_inv_smul, Pi.sub_apply]
    exact congrArg (_ - ·) (congrFun (hf.scroll_eq i) x).symm
  simp only [e]
  by_cases hx : x = 0
  · simp only [hx, dy, hj.origin, smul_zero]
    exact tendsto_const_nhds

  have ht : Near (𝓝[≠] 0) (dy i x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr (by
      simp only [dist_zero_right]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_le_rad _) (rad_left hi x)),
      .of_forall (fun _ => show dy i x ≠ 0 by simpa)⟩
  exact (hΩ.at_zero.comp ht).zero_smul_isBoundedUnder_le
    ⟨_, eventually_map.mpr (.of_forall fun _ => (norm_le_cnorm ..).trans (hj.ball.bound (by simpa)))⟩

theorem right_join {p : ℕ} (hi : Near atTop i) (hg : g 0 = 0)
    (hp : 0 < p) (ha : A 0 = 0) (he : Echo p A) (hr : Fade0 (g - A)) :
    ∃ j : ℤ, Near (𝓝 (scroll j A)) (scroll i g) := by
  have hp : 0 < (p : ℤ) := by positivity
  obtain ⟨j, _, hj⟩ := compact_near isCompact_Icc (x := i % (p : ℤ))
    (.of_forall ⟨Int.emod_nonneg _ hp.ne', (Int.emod_lt_of_pos _ hp).le⟩)
  refine ⟨j, tendsto_pi_nhds.mpr fun x => ?_⟩
  simp only [scroll_apply]
  by_cases hx : x = 0
  · simp [hx, hg, ha]

  have ht : Near (comap rad atTop) (dy i x) := tendsto_comap_iff.mpr (rad_right hi hx)
  refine tendsto_sub_nhds_zero_iff.mp ((Tendsto.comp hr ht).congr' ?_)
  filter_upwards [hj.tendsto.eventually (show ∀ᶠ r in 𝓝 j, r = j by simp)] with _ hj
  have e : i = (i / p) * p + j := by rw [← hj, mul_comm, add_comm, Int.emod_add_mul_ediv]
  rw [Function.comp_apply, Pi.sub_apply, e, dy_add, he.int_mul]

def Sound (A : Tensor) : Prop :=
  Cb 50 A ∧ ∃ p, 0 < p ∧ Echo p A ∧ Damping.Damped coreLevel A

theorem new_projectable [SlantAPI] (hx : Crossing n y yR gL f B R l σ)
    (hΩ : Ω.Final σ) (ha : Sound A) (hc : Cb reserve g) (hg : Good g)
    (hj : Cb k (Ω.val⁻¹ • (g - gL))) (hr : Fade0 (g - A)) :
    Projectable g Ω := by
  suffices Safe g ∧ Slant 1 Ω g ∧ Modeled g Ω.omega from
    ⟨hΩ.proper, hc, robust_iff_safe.mpr this.1, this.2.2⟩
  refine models_of_ends (hc.lower (by level_check)) hg hΩ.proper le_rfl (fun i hi => ?_)
  rcases hi with hi | hi
  · exact ⟨gL, Weight.ofPerm σ, hx.stage.flat.mem _, hx.stage.flat.mem _,
      hx.stage.base_left.good, Weight.proper_ofPerm hx.pos.le,
      hx.leftReady.slant.of_le (le_trans (by omega) hx.floor),
      left_join hΩ hi hx.stage.flat hj, (shows_left hΩ hi).w⟩
  · obtain ⟨ha, p, hp, he, hd⟩ := ha
    obtain ⟨j, hj⟩ := right_join hi hc.origin hp ha.origin he hr
    have hc3 := ha.lower (by decide : 3 ≤ 50)
    have gg := hd.ma.base.good
    have hq := Weight.proper_ofPerm (le_refl 0)
    have hs := SlantAPI.stationary hp he hc3 hd hq
    refine ⟨scroll j A, (Weight.ofPerm 0).roll j, ha.recenter j, hc3.recenter j,
      good_recenter gg _, hq.roll j, SlantAPI.roll hc3 gg hq (hs.of_le (by level_check)) j, hj, ?_⟩
    have eq : ((Weight.ofPerm 0).roll j).omega = _ :=
      (Weight.roll_omega ..).trans (perm_omega_scroll j 0)
    rw [eq]
    exact (shows_right hΩ hi).w

/-! ## Completing gear -/

open Render.Gas

def bridge (y : Seed) (Ψ : Weight) : Core :=
  (y, 0, block y.1 Ψ.omega)

open Matrix in
lemma compact_block {w : VField} (hb : Cb k (block g w)) :
    ∃ S, IsCompact S ∧ S ⊆ {a | Block.Pos a} ∧ ∀ x, x ≠ 0 → block g w x ∈ S := by
  obtain ⟨a, h⟩ := hb
  have hc : IsClosed {b : Block | b.1 = 1 ∧ b.2.1 = 1} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd.fst continuous_const)
  refine ⟨_, (isCompact_closedBall 0 a).inter_right hc,
    fun b hb => ?_, fun x hx => ⟨mem_closedBall_zero_iff.mpr
      ((norm_le_cnorm ..).trans (CdBall.bound h hx)), ?_⟩⟩
  · change Block.Pos b
    simp only [Block.Pos, Block.A, Block.B, hb.2.1, hb.2.2, symmMat_of_isSymm isSymm_one]
    exact ⟨PosDef.one, PosDef.one⟩
  · simp [block, tilt, canonical, puncture_eq _ hx]

namespace Passage

variable (hx : Passage n y yR gL f B R l budget σ Ψ)
include hx

lemma canon : ∃ r, ∀ x, r ≤ rad x → (bridge y Ψ).block x = canonical y.1 x := by
  obtain ⟨a, _, ha⟩ := hx.final.end_value
  refine ⟨a, fun x hh => ?_⟩
  change block _ _ x = _
  rw [block_eq]
  simp [(ha x hh).2]

lemma solo [GasTheory] [StabilityAPI] (hn : 3000+l+1 ≤ n) :
    Calendar.Solo l (bridge y Ψ) := by
  have hr := hx.toTwoEnds.robust
  have hb := block_mem hr (hx.toTwoEnds.cb.lower hn) (hx.final.proper.cd_omega _)
  obtain ⟨_, hk, hm, hs⟩ := hr
  refine ⟨mem_dataC.mpr ⟨(seedC_drop (Nat.le_of_succ_le hn)).mem hx.stage.mem,
    (capG_valid (cdGauge_valid _)).zero_mem, hb⟩, hx.stage.base, ⟨_, hk, fun _ => hs _, fun _ h => hm h⟩,
    compact_block hb, ?_, rfl, hx.haven.lightLaw,
    fun j hj => hx.haven.cost (by omega) (by omega),
    fun s hs h => hx.haven.costH hs ((gasBudget_mono h).trans ?_) (by omega)⟩
  · change stressOp y = 0
    rw [stressOp, hx.haven.law.genuine hx.stage.genuine, sub_self]
  · exact le_trans (by unfold entrance; omega) hx.toCrossing.entered

/-- Use actual weighting transition inside the quiet region. Here
we use that gas response for such a weight coincides with ordinary. -/
lemma hatch [GasTheory]
    (hr : 0 < r) (hh : ∀ x : V 4, rad x ≤ 2*r → radius B x ≤ R/2) :
    ∃ Ω : Weight, Ω.Final σ ∧ HatchOp (bridge y Ψ) Ω r (fun _ => (splitPattern y Ω Ψ).L) := by
  let Ω := Weight.ramp σ (Real.log r) 1
  have hp : Ω.Final σ := Weight.ramp_final hx.toCrossing.pos le_rfl
  have hn (x : V 4) (hrx : r ≤ rad x) : Ω x = 1 := by
    rw [Ω.val_of_ne (rad_pos_iff.mp (hr.trans_le hrx)), Weight.ramp_log one_pos
      (Real.log_le_log hr hrx), Real.exp_zero]
  obtain ⟨_, hf⟩ := hx.shoal.flat
  refine ⟨_, hp, hr, ⟨_, fun x hx' hrx => hf x hx' ((hh _ hrx).trans_lt (half_lt_self hx.shoal.pos))⟩,
    hp.proper, hn, fun c hc => ?_⟩
  have hb := seedC_srcG.mem (show (seedC (gasMode 2) 8).mem c.1 from hc.imp fun _ => And.left)
  have he := (hx.haven.law.silence hx.shoal).dg_eq (hp.proper.outward 8).choose_spec
    (fun x h => hn _ (le_of_not_gt fun h' => h.not_ge (hh x (by linarith only [h', hr])))) hb
  rw [Pattern.L]
  exact congrArg (fun t => (_ - t, 0)) he

variable [SlantAPI] [DilationAPI] [WDZ.API]

lemma outlet [TankAPI] [GasTheory] (hp : Ω.Final σ) :
    Outlet (fun _ => (splitPattern y Ω Ψ).L) (Calendar.one l (bridge y Ψ)) := by
  intro st S hS h20
  obtain ⟨Q, hq, hl, h⟩ := TankAPI.tank (hx.stock hp) rfl st S hS h20 l l
    (le_trans (by level_check) hx.floor) le_rfl (show (0 : ℝ) < 1/32 by norm_num)
  exact ⟨Q, hq, hl, fun d hd => (show d = bridge y Ψ from hd) ▸ h⟩

variable [Gravity.API]

theorem dock {k' : ℕ} (hkn : k ≤ n) (hk : k + reserve ≤ k')
    (hp : Ω.Final σ) (hz : Prospect k' (bridge y Ψ) Ω h v)
    (eq : y.1 + Ω.val • h = g)
    (hg : Good g ∧ Clear g (bridge y Ψ).block Ω)
    (hr : Fade0 (g - A)) (ha : Sound A) :
    Dock budget k A := by
  subst g
  have cb (j) (hj : j ≤ n) (hj' : j ≤ k') :=
    (hx.toTwoEnds.cb.lower hj).add (hp.smul (Cb.lower hz.high hj'))
  have join := hx.stage.join hp hkn (Cb.lower hz.high (by omega))
  have hd := new_projectable hx.toCrossing hp ha (cb _ hx.toTwoEnds.high (by omega)) hg.1 join hr
  obtain ⟨vac, dense⟩ := new_density hz rfl hp hg.2 hd
  exact ⟨_, _, _, _, hp, hx.saved.high, hx.stage.flat, hx.stage.base_left.good, hx.saved.slant,
    fun p _ => hx.saved.twist _ p rfl, cb k hkn (by omega), join, hr, hg.1, vac, dense⟩

theorem ready [TankAPI] [GasTheory] [StabilityAPI]
    (hn : 3000+l+1 ≤ n) (hk : k ≤ n)
    (hr : 0 < r) (hh : ∀ x : V 4, rad x ≤ 2*r → radius B x ≤ R/2) :
    ∃ d Ω op ε, Gear l budget k (k + reserve) y r d Ω op ε := by
  obtain ⟨Ω, hp, hatch⟩ := hx.hatch hr hh
  obtain ⟨ε, hε, h⟩ := clearance (hx.toCrossing.finalProj hx.final).1 hx.final hp
  refine ⟨_, _, _, _, rfl, rfl, hx.canon, hx.solo hn, hatch, hx.haven.gasLocal, hx.outlet hp, hε, ?_⟩
  intro k' g v δ m A hk' hz h0 h1 hδ hm hr hc ha
  exact hx.dock hk hk' hp hz rfl (h g δ m h0 h1 hδ hm) hr ⟨hc, ha⟩

end Passage

lemma anchor (hn : reserve ≤ n) (hc : IsCSS y) (hg : Damping.Gentle n y.1)
    (hm : (seedC (gasMode 2) n).mem y) (hw : ∀ σ : ℝ, 0 ≤ σ → WeightedDense σ y) :
    RightAnchor n y := by
  have hi : 20 ≤ n := le_trans (by level_check) hn
  have hs := seedC_srcG.mem hm
  have cb := Cb.lower (mem_seedC.mp hm).1 (by omega : 3 ≤ n)
  refine ⟨hn, ⟨hi, hi, hg.base, hs, fun i => ⟨y.1, hg, ?_⟩, hs, rfl, .inl rfl⟩, hc, hg, hw⟩
  have fix (i : ℤ) : recenter i y.1 = y.1 := hc.fst _ (by positivity)
  simp only [fix]
  exact cd_ascoli_ultra cb.bounded tendsto_const_nhds (by decide : 2 < 3)

lemma floor_ok : 100 + densityLevel ≤ coreLevel := by level_check

public theorem makeGearAPI [SlantAPI] [DilationAPI] [WDZ.API] [Gravity.API]
    [Causal.API] [StabilityAPI] [GasTheory] [SpaceHAPI] [MeterAPI] [TankAPI] :
    GearAPI where
  gear k := by
    refine ⟨fun l => stockLevel l + reserve + k + (3000+l+1), k + reserve, ?_⟩
    intro budget n l y yR f gL r B R hn hl hc hg hm _ hw hs hy ho hr hh
    beta_reduce at hn
    have ends : TwoEnds n y yR gL f B R :=
      ⟨hs, anchor (by omega) hc hg hm hw, hy, ho⟩
    obtain ⟨_, _, hx⟩ := ends.pass (le_trans floor_ok hl) (by omega) budget
    exact hx.ready (by omega) (by omega) hr hh

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Center.makeGearAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center
