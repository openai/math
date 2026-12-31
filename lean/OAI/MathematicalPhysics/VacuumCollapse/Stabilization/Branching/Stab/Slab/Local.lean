module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SlabLyrics
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoomRepeat
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab

open scoped Names

open_stabilization_methods

/-!
# Qualitative seam theory

Hf. Continues `Lyrics`.

* Identify the equation on `ki` with the machine equation.
* Geometry and locality for smaller disks (`LawMajor`).
* Initial jet recovery and transfer of uniqueness.
* Playback under repetition (`LoomRepeat`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Set Filter Branching.EAlg SmoothBranching.EAlg Branching.Ha SmoothBranching.Ha Branching.Micro SmoothBranching.Micro Branching.WJ SmoothBranching.WJ SmoothBranching.He Branching.Ground SmoothBranching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Cusp.Fast
sb_fix_matrix
open scoped SmoothBranching.Weyl.Fast

section

variable {I : Type} [Fintype I]
  {l : Machine I} {T : Set ℝ} {r : ℝ} {c : Shop} {t : ℝ}
  {u : Ground (I → ℝ)}

private def Tor {E : Type} [TopologicalSpace E] (f : V 3 → E) : Prop :=
  TPer f ∧ Continuous f

omit [Fintype I] in
private lemma Tor.add {f g : V 3 → I → ℝ} (hf : Tor f) (hg : Tor g) :
    Tor (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma wave_five (hu : (Wave 20 T).mem u) (ht : t ∈ T) :
    ∃ C, TorBall (sob 5) (u t) C ∧ TorBall (sob 4) (u.dt t) C := by
  obtain ⟨_, hw⟩ := hu
  have h := (Wave_of_le hw (by norm_num : (5 : ℝ) ≤ 20)).pair t ht
  exact ⟨_, h.1, (by norm_num : (5:ℝ)-1 = 4) ▸ h.2⟩

variable [DampAPI]

private lemma damp_est (h : l.Ready c r T) : l.damp.Est (l.damp.step (I := I)) :=
  let ⟨_, hl⟩ := h
  let ⟨_, hp, hd⟩ := hl.damp
  hd.est hp l.damp.real

variable [DelayAPI]

lemma op_tor (h : l.Ready c r T) (ha : l.choice = .actual)
    (hw : l.Window T) (hT : Span T) (hu : u.Class 2 T)
    (hv : (Wave 20 T).mem u) (ht : t ∈ T) :
    TPer (l.op u t) ∧ Continuous (l.op u t) := by
  rw [l.op_def, LinearMap.add_apply, Pi.add_apply, l.now_apply hu ht, ha]
  apply Tor.add (Tor.add ?_ ?_)
  · obtain ⟨_, hr⟩ := h
    obtain ⟨_, hv⟩ := hv
    obtain ⟨_, hf⟩ := hr.delay.force_mem hw
      ⟨_, Wave_of_le hv (by norm_num : (1:ℝ) ≤ 20)⟩ le_rfl
    have ht' := WS_apply hf.ws ht
    exact ⟨ht'.per, ht'.continuous⟩
  · obtain ⟨_, hv⟩ := hv
    have hp : u.Per T := fun t h => (hv.pair t h).1.per
    rw [show WaveChoice.actual.op l.lc u t =
        (fun x => LC.residL I ℝ (l.lc t x) (u.j2 t x)) from by
      funext x; rw [WaveChoice.op_actual, LC.residL_apply]]
    obtain ⟨_, hl : TorBall ..⟩ := Instant.lc_mem h ht
    refine ⟨fun x k => by simp only [hl.per x k, hp.j2 hu hT _ ht x k], ?_⟩
    exact ((LC.residL I ℝ).continuous.comp hl.continuous).clm_apply
      ((hu.j2 (k := 0)).space ht).continuous
  · obtain ⟨_, _, hbound⟩ := (damp_est h).bound le_rfl
    obtain ⟨_, hu, hv⟩ := wave_five hv ht
    have hd := hbound l.k ((by norm_num : (5:ℝ) = 4+1) ▸ hu) hv
    change Tor (l.damp.pulse t • l.damp.step l.k (u t, u.dt t))
    exact ⟨fun x k => congrArg (l.damp.pulse t • ·) (hd.per x k),
      hd.continuous.const_smul _⟩

end

variable {θ : Turf} {τ : Take θ} {fb : Bool} {p : Props}
  {T : Set ℝ} {a z t : ℝ} {s : Song θ}

/-! ## Solving and comparing at baseline regularity -/

lemma wave_per {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
    {j : ℝ} (hw : (Wave j T).mem u) : u.Per T :=
  let ⟨_, h⟩ := hw
  fun _ ht => (h.pair _ ht).1.per

variable [Cusp.Engine]

lemma tune_wave [RegAPI] (hs : τ.TuneOn fb T s) (h : τ.Basic)
    (hT : Span T) (hc : IsCompact T) :
    (Wave 20 T).mem s.u := by
  have h1 := toOne (hs.voiced.two h)
  obtain ⟨_, hi⟩ := hs.smooth.mem_iso_compact hs.per hT hc
  obtain ⟨_, _, hg⟩ := Iso_tri (E := Ten ℝ) 20
  have ht := hg (Iso_of_le hi (le_trans (by decide) (room h.valid))) hs.per
  exact ⟨_, Wave_iff.mpr ⟨h1, Tri_ws_zero ht, Tri_ws_zero (Tri_dt ht h1 hT)⟩⟩

namespace Backend

variable [CabinetAPI] [RunAPI] [DampAPI] [DelayAPI]
  (b : Backend τ p) (hg : τ.StageOn fb T) (hT : Span T)
include b hg hT

lemma of_sol (hv : Voiced τ T s)
    (hu : (euler τ p fb).Sol shopI 20 T s.force s.u)
    (hf : ∀ t ∈ T, Continuous (s.force t)) :
    τ.TuneOn fb T s := by
  refine b.realizes.tune hg hv (wave_per hu.wave) hu.fits ?_
  intro t ht
  have h := op_tor b.deck.ready (euler_actual ..) (b.deck.window hg) hT hu.smooth hu.wave ht
  exact ((hu.eqn t ht).closure h.2 (hf t ht)).mono
    (subset_copies ki |>.trans (ge_of_eq closure_ballI))

lemma to_sol [RegAPI] (hc : IsCompact T) (hs : τ.TuneOn fb T s)
    (hf : s.force.Per T) :
    (euler τ p fb).Sol shopI 20 T s.force s.u := by
  have hw := tune_wave hs b.basic hT hc
  have h2 := hs.voiced.two b.basic
  refine ⟨hw, hs.fits, h2, ?_⟩
  intro t ht
  have h := op_tor b.deck.ready (euler_actual ..) (b.deck.window hg) hT h2 hw ht
  exact (copies_eqOn h.1 (hf t ht) (b.realizes.op hg hs ht)).mono
    (subset_closure.trans (le_of_eq closure_ballI))

end Backend

/-! ## Localization on a smaller disk -/

namespace Disk

def shop (r : ℝ) : Shop := { shopI with out := ball r }

variable {r : ℝ} (hr : r ∈ Icc 0.132 0.1326)
include hr

omit [Cusp.Engine] in
lemma good [PanelAPI] : (shop r).Good where
  out := PanelAPI.forBall.2 _ (Icc_subset_Icc (by norm_num) (by norm_num) hr)
  inner := PanelAPI.goodI.inner
  sub _ := empty_subset _

lemma pad (h : τ.Basic) : tsupport τ.damp.pad ⊆ ball r := by
  intro x hx
  obtain ⟨k, hk⟩ := exists_grid_cube x
  have he : MapsTo (· + grid k) (Function.support τ.damp.pad) (Function.support τ.damp.pad) :=
    fun y hy => ne_of_eq_of_ne (h.studio.damp.pc y k) hy
  have hs : x + grid k ∈ tsupport τ.damp.pad :=
    he.closure (continuous_id'.add continuous_const) hx
  have hz : rad (x + grid k) < 0.120 := h.studio.pad ⟨hs, hk⟩
  exact ⟨k, hz.trans_le (le_trans (by norm_num) hr.1)⟩

lemma past [PanelAPI] (b : Backend τ p) :
    Shop.Past (τ.real p).g T (fun _ => ball r) := by
  have hr' := hr.2.trans (by norm_num : (0.1326 : ℝ) ≤ 0.133)
  change Shop.Past (panelMet p.γ τ.u) _ _
  refine PanelAPI.past_ball (lt_of_lt_of_le (by norm_num) hr.1)
    (lt_of_le_of_lt hr' (by norm_num)) ?_ (PanelAPI.efflux_panel ?_ ?_)
  · intro t x k
    simp [panelMet, b.basic.per t (mem_univ _) x k]
  · exact fun t x hx => b.clip t x ((mem_singleton_iff.mp hx).trans_le hr')
  · refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact (Reduced.sliced_decode _).mpr
        (b.basic.studio.good _ _ ((mem_singleton_iff.mp hz).trans_le hr'))
    · rw [one_smul]
      exact b.basic.studio.out z (mem_singleton_iff.mp hz ▸
        ⟨le_trans (by norm_num) hr.1, hr'⟩)

lemma blind (h : τ.Basic) (p : Props) (i : ℕ) (t : ℝ) :
    EqOn ((τ.real p).delay.sensor i t) 0 (cube \ ball r) := by
  have he : τ.scene.sensors ⊆ {z | rad (sp z) < 0.120} :=
    union_subset (subset_union_left.trans h.studio.setup.supp) h.studio.recv
  intro x hx
  by_contra hn
  have hw : rad (sp (tx t x)) < 0.120 :=
    he (((clip p.γ).duty τ.scene τ.u).delay_sensor_subset τ.scene i
      (tx_mem_footprint hx.1 hn))
  rw [sp_tx] at hw
  exact hx.2 (subset_copies _ (hw.trans_le (le_trans (by norm_num) hr.1)))

lemma ready [PanelAPI] [CabinetAPI] (b : Backend τ p) :
    (τ.real p).Ready (shop r) Machine.threshold T := by
  obtain ⟨C, h⟩ := b.deck.ready (fb := true) (T := T)
  change (τ.real p).Regular shopI _ _ _ at h
  exact ⟨C, { h with
    shop := good hr
    out := past hr b
    stencil := fun _ _ e => by cases e
    pad := fun hk => ⟨pad hr b.basic, (h.pad hk).2⟩
    delay := { h.delay with sender := fun i hi =>
      let hf := h.delay.sender i hi
      ⟨hf.safe, hf.cont, hf.ws⟩ } }⟩

variable [PanelAPI] [CabinetAPI] [RunAPI] [DampAPI] [DelayAPI] [RegAPI]

lemma field_zero (b : Backend τ p) (hs : τ.TuneOn true univ s)
    (hu : EqOn s.u 0 (Iic a)) (hf : ∀ t x, rad x ≤ r → s.force t x = 0) :
    ∀ t x, rad x ≤ r → s.u t x = 0 := by
  intro t
  rcases le_or_gt t a with ht | ht
  · exact fun x _ => congrFun (hu ht) x
  obtain ⟨n, hn⟩ := exists_int_lt (a / τ.P)
  let A : ℝ := n * τ.P
  have hA : A < a := (lt_div_iff₀ b.basic.pos).mp hn
  have ha : τ.Start true A := .period_mul b.basic n
  have h2 := hs.voiced.two b.basic
  have hx : s.u.dt A = 0 := by
    have e := ((toOne h2).mono (subset_univ _)).dt_congr .zero (.Icc hA)
      (hu.mono Icc_subset_Iic_self)
    rw [e (left_mem_Icc.mpr hA.le)]
    funext x; exact deriv_const _ _
  have hs' := hs.mono (subset_univ (Icc A t))
  have hw := tune_wave hs' b.basic (.Icc (hA.trans ht)) isCompact_Icc
  have hh := hs'.voiced.two b.basic
  have he : (τ.real p).Eqn (shop r) (Icc A t) 0 s.u := by
    intro c hc
    refine copies_eqOn (op_tor b.deck.ready (euler_actual ..)
      (b.deck.window ha.stage) (.Icc (hA.trans ht)) hh hw hc).1 TPer.zero ?_
    intro x hx
    have hr' : rad x ≤ r := le_of_lt hx
    have hx' : x ∈ ki := hr'.trans (hr.2.trans (by norm_num))
    exact (b.realizes.op ha.stage hs' hc hx').trans (hf c x hr')
  have hzero := DelayAPI.vanish (ready hr b) (b.deck.align ha) (hA.trans ht)
    (fun i _ c _ => blind hr b.basic p i c) hh hw (fun x _ => congrFun (hu hA.le) x)
    (fun x _ => congrFun hx x) he t (right_mem_Icc.mpr (hA.trans ht).le)
  have hc := (h2.space (mem_univ t)).continuous
  have hzero' := (hzero.1.mono (subset_copies _)).closure hc continuous_const
  rw [closure_rad_lt (lt_of_lt_of_le (by norm_num) hr.1)] at hzero'
  exact fun _ hx => hzero' hx

end Disk

lemma Disk.slot_zero [Cusp.FlowAPI] [Cusp.LocatorAPI]
    (h : τ.Basic) (hs : τ.TuneOn true univ s) {r : ℝ}
    (hr : 0.12 ≤ r) (hu : ∀ t x, rad x ≤ r → s.u t x = 0)
    (hsr : s.rates = 0) (hq : s.slots a = 0) : s.slots = 0 := by
  refine funext fun t => hs.voiced.slots_zero h .univ hsr ?_ (mem_univ a) hq (mem_univ t)
  intro t _
  refine EqJet.of_eventuallyEq
    ((hs.smooth.of_le (depth_le h.valid)).at (mem_univ _)) ?_
  have hz : rad (sp (τ.tip.tip t)) < r := by
    rw [tip_eq, sp_tx]
    exact (h.foot _ (mem_univ t) _ (loc_foot h t)).1.trans_le hr
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds hz)]
    with z hz using hu _ _ (le_of_lt hz)

/-! ## The local equation at the initial tip

To evaluate initial cusp data (`drift` below), we need the space-time jet
at the tip; but in a **difference of two solutions with fixed drive**
the homogeneous local wave equation holds near the tip. This is because:

* the tip is away from damping (either pulse or pad is off);
* actuators only fire inside a slab, not near initial time.

Thus the difference jet is determined by the ordinary Eulerian wave data
(on the slice). We use the jet recursion proved in `Life`.
-/

section

omit [Cusp.Engine]
variable {I : Type} [Fintype I] {c : Shop} {r : ℝ} {u : Ground (I → ℝ)}

lemma delay_off {d : Delay I} {C : ℝ} (h : d.Regular c r T C) (ha : d.Aligned a) :
    ∀ᶠ t in 𝓝 a, d.act u t = 0 := by
  have hs : ∀ᶠ t in 𝓝 a, ∀ i ∈ Finset.range d.count, d.sender i t = 0 := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hn := (Nat.zero_le i).trans_lt (Finset.mem_range.mp hi)
    obtain ⟨n, rfl⟩ := ha hn.ne'
    obtain ⟨hp, _, hp', ht⟩ := h.schedule hn.ne'
    exact (ht.sender i).eventually_zero_of_first hp hp' (n := n)
      ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  filter_upwards [hs] with t ht
  funext x
  unfold Delay.act Ha.push
  rw [Pi.zero_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [ht i hi, Pi.zero_apply, smul_zero]

variable {l : Machine I}

lemma damp_off [DampAPI] (h : l.Ready c r T)
    (hu : (Wave 20 T).mem u) {x : V 3}
    (hd : a ∉ tsupport l.damp.pulse ∨ x ∉ tsupport l.damp.pad) :
    ∀ᶠ y : V 4 in 𝓝 (tx a x), y 0 ∈ T → l.damp.op l.k u (y 0) (sp y) = 0 := by
  change ∀ᶠ y : V 4 in 𝓝 (tx a x), y 0 ∈ T →
    l.damp.pulse (y 0) • l.damp.step l.k (u (y 0), u.dt (y 0)) (sp y) = 0
  simp only [notMem_tsupport_iff_eventuallyEq] at hd
  rcases hd with hp|hd
  · filter_upwards [(continuous_apply 0).continuousAt.eventually hp] with y hy _
    rw [hy, Pi.zero_apply, zero_smul]
  · have hs : Tendsto sp (𝓝 (tx a x)) (𝓝 x) :=
      sp_tx a x ▸ continuous_sp.continuousAt
    filter_upwards [hs.eventually hd] with y hy ht
    obtain ⟨_, hu, hv⟩ := wave_five hu ht
    rw [(damp_est h).supp _ hu hv hy, smul_zero]

lemma local_eq [RunAPI] [DampAPI] (h : l.Ready c r T)
    (hw : l.Window T) (ha : l.Aligned a) (he : l.choice = .actual)
    (hu : u.Class 2 T) (hv : (Wave 20 T).mem u) {x : V 3}
    (hd : a ∉ tsupport l.damp.pulse ∨ x ∉ tsupport l.damp.pad) :
    ∀ᶠ y : V 4 in 𝓝 (tx a x), y 0 ∈ T →
      (l.lc (y 0) (sp y)).resid (u.j2 (y 0) (sp y)) = l.op u (y 0) (sp y) := by
  have hh : ∀ᶠ t in 𝓝 a, l.delay.act u t = 0 :=
    let ⟨_, hr⟩ := h
    delay_off hr.delay ha
  filter_upwards [(continuous_apply 0).continuousAt.eventually hh, damp_off h hv hd]
    with y hy hz ht
  simp only [h.op_eq hw hu ht, Machine.raw, he, Pi.add_apply, WaveChoice.op_actual, hy, hz ht,
    Pi.zero_apply, add_zero]

end

section
omit [Cusp.Engine]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} {x : E}

private lemma jet_zero (h : EqJet n f 0 x) : jnorm n f x = 0 := by
  refine le_antisymm (jnorm_le_iff.mpr fun i hi => ?_) (jnorm_nonneg ..)
  rw [h.eq i hi]
  exact jnorm_le_iff.mp jnorm_zero_fun.le i hi

private lemma zero_jet (hc : ContDiffAt ℝ n f x) (h : jnorm n f x = 0) :
    EqJet n f 0 x := by
  refine ⟨hc, contDiffAt_const, fun i hi => ?_⟩
  exact (norm_le_zero_iff.mp (jnorm_le_iff.mp h.le i hi)).trans
    (norm_le_zero_iff.mp (jnorm_le_iff.mp jnorm_zero_fun.le i hi)).symm

private lemma jnorm_zero_of_within {S : Set E} (hc : ContDiffAt ℝ n f x)
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    jnorm n f x = 0 :=
  (jnormWithin_eq_jnorm hS hx hc).symm.trans <|
    (jnormWithin_congr (eventually_nhdsWithin_iff.mpr he) hx).trans jnormWithin_zero_fun

end

namespace Backend

omit [Cusp.Engine] in
lemma euler_damp (τ : Take θ) (p : Props) (fb : Bool) :
    (euler τ p fb).damp = τ.damp := by cases fb <;> rfl

variable [CabinetAPI]

lemma lc_smooth (b : Backend τ p) :
    (euler τ p fb).lc.Class (θ.xt / 100) univ := by
  cases fb <;> exact (CabinetAPI.machine_classes b.basic p).1

lemma lc_norm (b : Backend τ p) (t : ℝ) (x : V 3) :
    ((euler τ p fb).lc t x).a 0 0 = -1 :=
  let ⟨_, h⟩ := b.deck.ready (fb := fb) (T := univ)
  (h.path.hyp _ (mem_univ t)).time x

variable [RunAPI] [DampAPI] [RegAPI]

lemma lc_zero (b : Backend τ p) (haz : a < z) (ha : τ.Start fb a)
    (hs : τ.TuneOn fb (Icc a z) s) (hf : s.force = 0) :
    ∀ᶠ y : V 4 in 𝓝 (tx a (loc τ a)), y 0 ∈ Icc a z →
      ((euler τ p fb).lc (y 0) (sp y)).resid (s.u.j2 (y 0) (sp y)) = 0 := by
  obtain ⟨hx, _, hd⟩ := b.basic.foot a (mem_univ _) _ (loc_foot b.basic _)
  have h : rad (sp (tx a (loc τ a))) < 0.133 := by
    rw [sp_tx]
    exact hx.trans (by norm_num)
  rw [← euler_damp τ p fb] at hd
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds h),
    local_eq b.deck.ready (b.deck.window ha.stage) (b.deck.align ha) (euler_actual ..)
      (hs.voiced.two b.basic) (tune_wave hs b.basic (.Icc haz) isCompact_Icc) hd]
    with y hy he ht
  change rad (sp y) < 0.133 at hy
  rw [he ht, b.realizes.op ha.stage hs ht (show sp y ∈ ki from hy.le), hf]
  rfl

lemma recover (b : Backend τ p) (haz : a < z) (ha : τ.Start fb a)
    (hs : τ.TuneOn fb (Icc a z) s) (hf : s.force = 0) (hx : Blank τ a (s.u.pair a)) :
    EqJet (Cusp.depth θ + 2) s.u.uncurry 0 (τ.tip.tip a) := by
  have ht : a ∈ Icc a z := ⟨le_rfl, haz.le⟩
  rw [tip_eq]
  have hk : Cusp.depth θ + 2 ≤ θ.xt / 100 :=
    le_trans (Nat.add_le_add_left (show 2 ≤ 65 by decide) _) (spine_room b.basic.valid)
  have hc := (b.lc_smooth (fb := fb)).of_le (depth_le b.basic.valid) _ (mem_univ a) (loc τ a)
  have hu := hs.smooth.of_le hk _ ht (loc τ a)
  refine zero_jet hu (Life.lc_zero hc (.of_forall fun y => b.lc_norm _ _) hu ?_ ?_ ?_)
  · rw [show s.u.uncurry ∘ tx a = s.u a from funext (Ground.uncurry_tx _ _)]
    exact jet_zero hx.1
  · rw [show pd 0 s.u.uncurry ∘ tx a = s.u.dt a from
      (dt_as_pd (toOne (hs.voiced.two b.basic)) ht).symm]
    exact jet_zero hx.2
  · refine jnorm_zero_of_within (Laser.wc_cd hc hu (by rw [Nat.cast_add, Nat.cast_ofNat]))
      (Span.Icc haz).uniqueDiffOn_slab ht ?_
    rw [← Ground.uncurry_j2]
    exact b.lc_zero haz ha hs hf

end Backend

/-! ## The square-zero correction

Thus we can solve with remainder data by solving twice with Euler data,
correcting after the first solution by the cusp's initial data. Indeed
the correction has zero spatial jet at the tip by `Voiced.blank`,
and we need no estimates here yet. Also gives uniqueness.
-/

/-- Eulerian data. -/
def rawData (t : ℝ) : Song θ →ₗ[ℝ] State θ :=
  (((Ground.trace t).comp Body.u).prod ((LinearMap.proj t).comp Body.slots)).comp Song.body

omit [Cusp.Engine] in
lemma raw_slots (t : ℝ) (s : Song θ) : (rawData t s).slots = s.slots t := rfl

lemma Voiced.raw_pair (hs : Voiced τ T s) (h : τ.Basic) (ht : t ∈ T) :
    (rawData t s).pair = s.u.pair t :=
  (toOne (hs.two h)).trace_eq ht

/-- Cusp deduction. -/
def drift (τ : Take θ) (t : ℝ) : Song θ →ₗ[ℝ] State θ :=
  ((Ground.trace t).comp τ.dcusp).prod 0

lemma drift_slots (τ : Take θ) (t : ℝ) (s : Song θ) : (drift τ t s).slots = 0 := rfl

lemma Voiced.drift_pair [Cusp.EmitAPI] (hs : Voiced τ T s) (h : τ.Basic) (ht : t ∈ T) :
    (drift τ t s).pair = (τ.dcusp s).pair t :=
  (toOne (hs.dcusp_class h)).trace_eq ht

lemma Voiced.slice_sub [Tracks] [LawAPI] [Cusp.EmitAPI]
    (hs : Voiced τ T s) (h : τ.Basic) (ht : t ∈ T) :
    τ.slice t s = rawData t s - drift τ t s := by
  apply State.ext
  · rw [hs.slice_pair h ht, ← (toOne (hs.rem_two h)).trace_eq ht,
      τ.drem_apply, map_sub]
    rfl
  · rw [map_sub, LawAPI.slice_slots, raw_slots, drift_slots, sub_zero]

namespace Backend

variable [CabinetAPI] [RunAPI] [DampAPI] [RegAPI]
  [Cusp.LocatorAPI] [Cusp.FlowAPI] [Cusp.EmitAPI]
  (b : Backend τ p) (haz : a < z) (ha : τ.Start fb a)
include b haz ha

lemma drift_zero (hs : τ.TuneOn fb (Icc a z) s) (hd : s.drive = 0)
    {s₀ : Song θ} (hs₀ : τ.TuneOn fb (Icc a z) s₀)
    (hx : rawData a s = drift τ a s₀) :
    drift τ a s = 0 := by
  have ht : a ∈ Icc a z := ⟨le_rfl, haz.le⟩
  have hq : s.slots a = 0 := congrArg State.slots hx
  have hb : Blank τ a (s.u.pair a) := by
    rw [← hs.voiced.raw_pair b.basic ht, hx, hs₀.voiced.drift_pair b.basic ht]
    exact hs₀.voiced.blank b.basic (.Icc haz) ht
  have hv := b.recover haz ha hs (congrArg Drive.force hd) hb
  have e := dcusp_pair (s' := 0) b.basic (congrArg Drive.rates hd) hv hq
    (congrArg Drive.tape hd) hs.law Cusp.Input.DLaw.zero ht
  refine State.ext ?_ rfl
  rw [hs.voiced.drift_pair b.basic ht, e, map_zero, Ground.pair_zero]
  rfl

variable [Tracks] [LawAPI]

/-- After solving once with raw initial data, we know the exact raw
data needed to realize that as remainder data. -/
lemma correct (hs : τ.TuneOn fb (Icc a z) s)
    {s₀ : Song θ} (hs₀ : τ.TuneOn fb (Icc a z) s₀) (hd : s.drive = s₀.drive) :
    τ.slice a s = rawData a s₀ ↔ rawData a s = rawData a s₀ + drift τ a s₀ := by
  have hu : τ.FlowOn fb (Icc a z) (s - s₀) :=
    Submodule.sub_mem _ (hs.flow b.basic ha.stage) (hs₀.flow b.basic ha.stage)
  have key {v} (hv : τ.TuneOn fb (Icc a z) v)
      (hx : rawData a s = rawData a s₀ + drift τ a v) :
      drift τ a s = drift τ a s₀ := by
    rw [← sub_eq_zero, ← map_sub]
    exact b.drift_zero haz ha (hu.tune b.basic ha.stage) (by rw [map_sub, hd, sub_self])
      hv (by rw [map_sub, hx, add_sub_cancel_left])
  rw [hs.voiced.slice_sub b.basic (left_mem_Icc.mpr haz.le), sub_eq_iff_eq_add]
  exact ⟨fun h => key hs h ▸ h, fun h => (key hs₀ h).symm ▸ h⟩

omit haz ha in
lemma determined [DelayAPI] : Determined τ := by
  intro fb a z s haz ha hs hd hx
  have hT : Span (Icc a z) := .Icc haz
  have ht : a ∈ Icc a z := ⟨le_rfl, haz.le⟩
  have h0 : τ.FlowOn fb (Icc a z) 0 := Submodule.zero_mem _
  have e := b.correct haz ha hs (h0.tune b.basic ha.stage) hd
  rw [map_zero, map_zero, zero_add] at e
  have hf : s.force = 0 := congrArg Drive.force hd
  have hw := b.to_sol ha.stage hT isCompact_Icc hs (by rw [hf]; exact fun _ _ => TPer.zero)
  rw [hf] at hw
  have hu := (b.deck.ready.runs haz (b.deck.align ha)).unique hw .zero
    (by rw [← hs.voiced.raw_pair b.basic ht, e.mp hx, Ground.pair_zero]; rfl)
  exact ⟨hu, hs.voiced.slots_zero_of_u b.basic hT (congrArg Drive.rates hd)
    hu ht (congrArg State.slots (e.mp hx))⟩

end Backend

/-! ## Locality API -/

omit [Cusp.Engine] in
private lemma translate {a z c : ℝ} : MapsTo (· + c) (Icc a z) (Icc (a + c) (z + c)) :=
  fun _ hx => ⟨add_le_add_left hx.1 _, add_le_add_left hx.2 _⟩

theorem makeMajor [Tracks] [LawAPI] [CabinetAPI] [RunAPI] [DampAPI] [DelayAPI]
    [PanelAPI] [RegAPI] [Cusp.LocatorAPI] [Cusp.EmitAPI] [Cusp.FlowAPI] :
    Take.LawMajor where
  silent := silent
  shift h _ ha hs := by
    obtain ⟨_, b⟩ := Backend.from_basic h
    have ht := hs.tune h (ha.add_period h _).stage
    exact (b.realizes.shift (ha.add_period h _).stage ht ha.stage translate).flow h ha.stage
  slice_shift h _ ha hs hp ht :=
    (hs.tune h (ha.add_period h _).stage).voiced.slice_shift h translate hp ht
  disk h hs hr hu hq hd hf := by
    obtain ⟨_, b⟩ := Backend.from_basic h
    have ht := hs.tune h
    have he := Disk.field_zero hd b ht hu hf
    exact ⟨Disk.slot_zero h ht (le_trans (by norm_num) hd.1) he hr (hq self_mem_Iic), he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Slab.makeMajor

end
end

/-! ## Repetition: folding wind variations -/

noncomputable section

section
open SmoothBranching SmoothBranching.Stab
open Take Branching.Cusp SmoothBranching.Cusp Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {τ σ : Take θ} {s : Song θ}

lemma fold_wind (τ : Take θ) (m : ℕ) {z : ℂ} (hz : z ≠ 0) {p : Cx Page}
    (hp : ∀ w, Page.Built θ (p w)) :
    ∃ p' : Cx Page, (∀ w, Page.Built θ (p' w)) ∧
      ∀ w, (Drive.wind (z ^ m) p' w).tape = fold θ τ.rates τ.P m (Drive.wind z p w).tape := by
  let F := fold θ τ.rates τ.P m
  let p' : Cx Page :=
    Cx.map ((LinearMap.proj 0).comp (F.comp Drive.tape)) (Drive.wind z p)
  have hp' (w : ℂ) : p' w = fold θ τ.rates τ.P m (Drive.wind z p w).tape 0 := rfl
  refine ⟨p', fun w => ?_, fun w => ?_⟩
  · rw [hp']
    exact fold_built _ _ _ _ _ (fun _ => hp _) _
  · funext i
    simp only [Drive.tape_wind, hp', fold_apply, mul_zero, zero_add, zpow_add₀ hz, zpow_mul,
      zpow_natCast]
    simp only [mul_assoc]

variable [Engine]

structure Folding (τ σ : Take θ) (m : ℕ) (F : (ℤ → Page) →ₗ[ℝ] (ℤ → Page)) : Prop where
  pos : 0 < m
  period : σ.P = m * τ.P
  gamma : σ.γ = τ.γ
  tip : σ.tip = τ.tip
  op : σ.linF true = τ.linF true
  read {v : Input θ} {p} (hr : v.r = 0) (hp : τ.Spool p) :
    σ.tip.dplay v σ.cut σ.P (fun _ => σ.tape) (F p) =
      τ.tip.dplay v τ.cut τ.P (fun _ => τ.tape) p
  wind {z : ℂ} {p : Cx Page} (hz : z ≠ 0) (hp : ∀ w, Page.Built θ (p w)) :
    ∃ p' : Cx Page, (∀ w, Page.Built θ (p' w)) ∧
      ∀ w, (Drive.wind (z ^ m) p' w).tape = F (Drive.wind z p w).tape

variable {m : ℕ}

lemma rep_folding [EmitAPI] (hm : 0 < m) (h : τ.Basic) :
    Folding τ (τ.rep m) m (fold θ τ.rates τ.P m) where
  pos := hm
  period := rfl
  gamma := rfl
  tip := rfl
  op := rfl
  read hr hp := by
    funext t
    obtain ⟨_, hR, hp₀⟩ := h.tape
    have e := EmitAPI.dplay_fold h.valid h.pos hm (fed_const hR hp₀) (spool_fed h.valid hp)
      (h.reg.toWell.view (mem_univ t)) hr
    rw [fold_const] at e
    exact e
  wind hz hp := fold_wind τ m hz hp

lemma retune_folding (hk : τ.k = 0) (d : He.Damp) :
    Folding τ (τ.retune d) 1 LinearMap.id where
  pos := Nat.one_pos
  period := by simp
  gamma := rfl
  tip := rfl
  op := by
    funext v
    simp [linF, Take.dF, hk]
  read _ _ := rfl
  wind _ hp := ⟨_, hp, fun _ => by rw [pow_one]; rfl⟩

namespace Folding

variable [Tracks] [LawAPI] {F : (ℤ → Page) →ₗ[ℝ] (ℤ → Page)}
variable (f : Folding τ σ m F) (h : τ.Basic) (h' : σ.Basic)

include f h h'

lemma play {T : Set ℝ} (hT : τ.StageOn true T) (hT' : σ.StageOn true T)
    (hs : τ.FlowOn true T s) (hr : s.rates = 0) (hp : τ.Spool s.tape)
    {d' : Drive} (ha : d'.force = s.force) (hp' : d'.tape = F s.tape) (hr' : d'.rates = 0) :
    let s' := Song.mk d' s.body
    σ.FlowOn true T s' ∧ ∀ t ∈ T, σ.slice t s' = τ.slice t s := by
  intro s'
  have hv : s'.tip = s.tip := Prod.ext (hr'.trans hr.symm) rfl
  have ht := hs.tune h hT
  have he : σ.drem s' = τ.drem s := by
    rw [drem_apply, drem_apply, dcusp_apply, dcusp_apply, hv,
      show s'.tape = F s.tape from hp', f.read (v := s.tip) hr hp]
    rfl
  constructor
  · apply TuneOn.flow _ h' hT'
    refine ⟨ht.smooth, ht.per, ht.fits, hv.symm ▸ ht.slots, ?_, ?_⟩
    · rw [f.tip, hv]
      exact ht.law
    · rw [f.op, show s'.force = s.force from ha]
      exact ht.eqn
  · have hc := LawAPI.drem_class h ht hp
    have hc' : (σ.drem s').Class 1 T := he.symm ▸ hc
    intro t ht
    apply State.ext
    · rw [LawAPI.slice_pair hc' ht, LawAPI.slice_pair hc ht, he]
    · rw [LawAPI.slice_slots, LawAPI.slice_slots]
      rfl

lemma replay {d d' : Drive} (hr : d.rates = 0) (hp : τ.Spool d.tape)
    (ha : d'.force = d.force) (hp' : d'.tape = F d.tape) (hr' : d'.rates = 0) :
    τ.Replay σ d d' where
  plays hs hd := by
    subst d
    obtain ⟨hs', ht⟩ := f.play h h' .univ .univ hs.1 hr hp ha hp' hr'
    exact ⟨hs', by rw [ht _ (mem_univ _)]; exact hs.2⟩
  slab hs hd := by
    subst d
    exact f.play h h' .zero .zero hs hr hp ha hp' hr'

lemma reprise [StateAPI] [LawMajor] (v : τ.Ready) :
    τ.Reprise σ m where
  pos := f.pos
  period := f.period
  gamma := f.gamma
  accel := by
    intro s hs hp hr
    have hsp : τ.Spool s.tape := hp.symm ▸ .zero
    obtain ⟨hs', ht⟩ := f.play h h' .univ .univ hs hr hsp (d' := s.drive) rfl
      (show s.tape = F s.tape by rw [hp, map_zero]) hr
    exact ⟨hs', fun _ => ht _ (mem_univ _)⟩
  zero := f.replay h h' rfl .zero rfl (map_zero F).symm rfl
  fold := by
    intro z hz p hp
    obtain ⟨p', hp', hp''⟩ := f.wind (norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)) hp
    refine ⟨p', hp', fun w => f.replay h h' rfl ?_ rfl (hp'' w) rfl⟩
    exact (admit_wind (j := 0) (r := 0) (fun w => (hp w).wrap)
      (by simpa) (by simpa using θ.gain_nonneg) w).spool
  step := by
    intro s hs hp n hn
    have hU : Icc (0 + (n : ℤ) * τ.P) (τ.P + (n : ℤ) * τ.P) ⊆ σ.slab := by
      apply Icc_subset_Icc
      · exact add_nonneg le_rfl (mul_nonneg (by positivity) h.pos.le)
      · rw [add_comm, ← add_one_mul, f.period]
        apply mul_le_mul_of_nonneg_right _ h.pos.le
        exact_mod_cast hn
    have hsu := v.restrict hs hU .zero ((Start.zero.add_period h _).stage)
    have e := v.step (LawMajor.shift h h.pos .zero hsu)
    rw [LawMajor.slice_shift h h.pos .zero hsu hp ⟨h.pos.le, le_rfl⟩,
        LawMajor.slice_shift h h.pos .zero hsu hp ⟨le_rfl, h.pos.le⟩, zero_add] at e
    rw [slices_apply, Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm]
    exact e

end Folding

public theorem makeLoomRepeat [Tracks] [LawAPI] [StateAPI] [EmitAPI] [LawMajor] :
    LoomRepeat where
  rep hm h v h' _ := (rep_folding hm h).reprise h h' v
  retune hk h v h' _ := (retune_folding hk _).reprise h h' v

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Slab.makeLoomRepeat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab
