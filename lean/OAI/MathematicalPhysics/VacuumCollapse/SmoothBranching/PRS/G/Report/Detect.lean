module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.NewsGYMDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Radial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts

/-!
# Detection

First put the input geometric secants into the variation setup.
Obtain the smooth news secant; if there is no signal, obtain
also pinned stationarity of the cap. Then compare in the chamber,
where this stationarity is ruled out by the geometric probe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Coord Cartan NP NP.G Stage
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Lines

variable {ι : Type} (s : Ripple ι)

/-- Paths of linear interpolation, plus one reference path. -/
def stage : Stage := ⟨Option ι, none, pure none ⊔ map some s.l⟩

class Valid : Prop where
  ne : s.l.NeBot
  step : SecantStep s.l s.t

instance [Valid s] : Chords (stage s) where
  net := map some s.l
  step := fun i => Option.elim i 0 s.t
  valid := ⟨Valid.step.ne, tendsto_map'_iff.mpr Valid.step.small⟩
  nontrivial := (Valid.ne (s := s)).map _
  net_le := le_sup_right
  pure_le := le_sup_left

def label (i : (stage s).Ix) : Pair :=
  Option.elim i.i s.root (fun j => if i.t = 0 then s.p j else s.q j)

section
variable {s} [Valid s]

omit [Valid s] in
lemma left (i) : label s ((stage s).left (some i)) = s.p i :=
  ite_eq_left rfl
lemma right : ∀ᶠ i in s.l, label s ((stage s).right (some i)) = s.q i :=
  (Valid.step (s := s)).ne.mono fun _ h => ite_eq_right h

lemma lim (hp : Tendsto s.p s.l (𝓝 s.root)) (hq : Tendsto s.q s.l (𝓝 s.root)) :
    Tendsto (label s) (stage s).ends (𝓝 s.root) :=
  fun A h => ⟨show s.root ∈ A from mem_of_mem_nhds h, hp.congr' (.of_forall fun i => (left i).symm) h,
    hq.congr' (EventuallyEq.symm right) h⟩

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

lemma via_map {κ : Type} {l : Filter ι} {a : ι → κ} {f : κ → E → F} {g}
    (h : TendsCAt ∞ l (f ∘ a) g x) : TendsCAt ∞ (map a l) f g x where
  contDiffAt := h.contDiffAt
  eventually_contDiffAt hk he := by
    rw [prod_map_left]; exact h.eventually_contDiffAt hk he
  tendsto_jet k hk := by
    rw [prod_map_left]; exact tendsto_map'_iff.mpr (h.tendsto_jet k hk)

lemma via_root {l : Filter ι} {i} {f : ι → E → F}
    (h : TendsCAt ∞ l f (f i) x) : TendsCAt ∞ (pure i ⊔ l) f (f i) x where
  contDiffAt := h.contDiffAt
  eventually_contDiffAt hk he := by
    rw [sup_prod, pure_prod]
    exact ⟨(h.contDiffAt.of_le hk).eventually he, h.eventually_contDiffAt hk he⟩
  tendsto_jet k hk := by
    rw [sup_prod, pure_prod, tendsto_sup, tendsto_map'_iff]
    exact ⟨h.contDiffAt.continuousAt_iteratedFDeriv hk, h.tendsto_jet k hk⟩

def line (f : Pair → E → F) (d : E → F) (i : (stage s).Ix) (x : E) :=
  Option.elim i.i (f s.root x + i.t • d x) (fun j =>
    f (s.p j) x + i.t • ((s.t j)⁻¹ • (f (s.q j) x - f (s.p j) x)))

variable {s} {f : Pair → E → F} {d : E → F}

lemma varies (h : s.Varies f d x) : (stage s).Varies (line s f d) x :=
  via_root (via_map (by
    have t := ((tendsCAt_snd (p := (x, (0 : ℝ)))).prodMk tendsCAt_fst).andThen
      (h.tendsCAt_line 0)
    exact t))

variable [Valid s]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ends (f d) : line s (E := E) (F := F) f d =ᶠ[(stage s).ends] f ∘ label s := by
  refine ⟨funext fun x => show f s.root x + (0 : ℝ) • _ = f s.root x by simp,
    ?_, ?_⟩
  · change ∀ᶠ i in s.l,
      line s f d ((stage s).left (some i)) = f (label s ((stage s).left (some i)))
    refine .of_forall fun i => ?_
    rw [left]
    funext x
    change _ + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
  change ∀ᶠ i in s.l,
    line s f d ((stage s).right (some i)) = f (label s ((stage s).right (some i)))
  filter_upwards [(Valid.step (s := s)).ne, right (s := s)] with i hi h
  rw [h]
  funext x
  change _ + s.t i • ((s.t i)⁻¹ • _) = _
  rw [smul_inv_smul₀ hi, add_sub_cancel]

set_option backward.isDefEq.respectTransparency.types false in
lemma transfers : (stage s).Secant (f ∘ label s) d x ↔ s.Varies f d x := by
  constructor
  · intro h
    have k := h.reindex (a := some) (l' := s.l) le_rfl
    refine k.congr_eventually (.of_forall fun z => congrFun (congrArg f (left z.1)) z.2) ?_
    filter_upwards [tendsto_fst.eventually (right (s := s))] with z e using
      congrFun (congrArg f e) z.2
  · intro h
    refine ⟨(stage s).valid, via_map ?_, via_map ?_⟩
    · refine h.base.congr (.of_forall fun z => congrFun (congrArg f (left z.1).symm) z.2) .rfl
    refine h.slope.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually (right (s := s))] with z e
    simp only [Function.comp_apply, left, e]
    rfl

end

/-- Interpolate a wing. Only the metric and conformal factor have to
vary regularly; the other fields aren't used between chord endpoints. -/
def wing (w : Pair → CapWing) (v : Cap) (i : (stage s).Ix) :=
  let e := w (label s i)
  { e with c :=
    { e.c with g := line s (fun p => (w p).c.g) v.g i
               Ω := line s (fun p => (w p).c.Ω) v.Ω i } }

lemma exact_ends [Valid s] (w v) :
    wing s w v =ᶠ[(stage s).ends] w ∘ label s := by
  filter_upwards [ends (fun p => (w p).c.g) v.g, ends (fun p => (w p).c.Ω) v.Ω] with i hg ho
  dsimp only [wing]
  rw [hg, ho]
  rfl

end Lines

variable {X : Type} [TopologicalSpace X]

/-- Test semiwings in one net of chords. -/
structure Trial (a : Car X) (r : Raw X) (T : ℝ) (b : Bool) (v : Probe.Field)
    (S : Stage) [Chords S] (p : S.Ix → Pair) (w : S.Ix → CapWing) : Prop where
  raw : r.Ready T
  spec : r.Spec T
  car : a.Adjust r T
  labels : Tendsto p S.ends (𝓝 (p S.o))
  ends : ∀ᶠ i in S.ends, w i = a.cap b (r.label (p i))
  metric : ∀ y, y ≠ 0 → rad y < T → S.Secant (fun i => r.g (r.label (p i))) v y
  reg : ∀ y ∈ (w S.o).area a.R, y ≠ 0 →
    S.Varies (fun i => (w i).c.g) y ∧ S.Varies (fun i => (w i).c.Ω) y

variable {a : Car X} {r : Raw X} {T : ℝ} {b : Bool} {v : Probe.Field}
  {S : Stage} [Chords S] {p : S.Ix → Pair} {w : S.Ix → CapWing} {z : V 4}

lemma trial {ι : Type} {s : Ripple ι} [Lines.Valid s]
    (hr : r.Ready T) (hs : r.Spec T) (ha : a.Adjust r T) (b)
    (inlet : s.Start r T v) :
    ∃ w, Trial a r T b v (Lines.stage s) (Lines.label s) w := by
  have := Lines.Valid.ne (s := s)
  obtain ⟨u, hu⟩ := ha.ripple b s inlet
  have e := Lines.exact_ends s (a.cap b ∘ r.label) u
  refine ⟨_, hr, hs, ha, Lines.lim inlet.left inlet.right, e,
    fun _ hy ht => (Lines.transfers (f := r.g ∘ r.label)).mpr (inlet.varies _ hy ht), ?_⟩
  rw [(Lines.stage s).here e]
  intro y hy hn
  have h := (hu y hy hn).self_of_nhds
  exact ⟨Lines.varies h.metric, Lines.varies h.scale⟩

namespace Trial

variable (h : Trial a r T b v S p w)
include h

lemma ready : a.Ready r := h.car.prepared.ready
lemma root : w S.o = a.cap b (r.label (p S.o)) := S.here h.ends
lemma sound : (w S.o).Sound a.R := h.root.symm ▸ h.ready.sound _ _

lemma room (hm : z ∈ (w S.o).area a.R) (hn : z ≠ 0) : Room S w z := by
  obtain ⟨g, o⟩ := h.reg _ hm hn
  rw [h.root] at hm
  refine ⟨g, o, ?_⟩
  have l := h.raw.continuous.continuousAt.tendsto.comp h.labels
  have e := eventually_eventually_nhds.mpr ((h.ready.sweep b).vacuum _ z hm hn)
  filter_upwards [tendsto_fst.eventually h.ends, ((l.comp tendsto_fst).prodMk_nhds
    tendsto_snd).eventually e] with y he hy
  rw [he]
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy

variable [ADS.Box.NewsAPI] [Static.API]

lemma plate : Plate (w S.o) a.R := h.root.symm ▸ (actual h.ready _ _).toPlate

lemma story : Story S w a.R :=
  ⟨h.plate, fun hz => (h.reg _ hz.1 (h.plate.face_ne_zero hz)).1,
    fun hz => (h.reg _ hz.1 (h.plate.face_ne_zero hz)).2⟩

def limit (_h : Trial a r T b v S p w) := S.dot (fun i => recount (w i) a.R)

variable [SecondAPI] [GAPI]

lemma output (hz : sp z ≠ 0) :
    S.Secant (fun i => (a.full b (r.label (p i))).news) h.limit z := by
  have e : ∀ᶠ i in S.ends, ∀ y, sp y ≠ 0 →
      recount (w i) a.R y = (a.full b (r.label (p i))).news y := by
    filter_upwards [h.ends] with i hi y hy
    rw [hi]
    exact ((actual h.ready _ _).news_eq hy).symm
  refine (h.story.reg_recount hz).sec.congr ?_ ?_ ((nbhd hz).mono (S.here e)) .rfl
  · filter_upwards [tendsto_fst.eventually (S.left_ends.eventually e),
      tendsto_snd.eventually (nbhd hz)] with z he using he z.2
  · filter_upwards [tendsto_fst.eventually (S.right_ends.eventually e),
      tendsto_snd.eventually (nbhd hz)] with z he using he z.2

variable [CurvatureAPI] [GeometryAPI]

lemma portrait (silent : ∀ d, readout h.limit d = 0) : Portrait S w a.R := by
  refine ⟨h.story, ?_, fun z hz => (h.story.reg_recount (nz hz)).still_iff.mpr ?_⟩
  · filter_upwards [h.ends] with i e
    rw [e]
    exact read (actual h.ready _ _)
  · ext i j
    have t : h.limit (tx (z 0) (sp z)) i j = 0 :=
      silent ((z 0, ⟨sp z, rad_eq_one.mp hz⟩), i, j)
    rw [tx_sp] at t
    exact t

lemma pins [GaugeAPI] [YMAPI] [EnergyAPI] (silent : ∀ d, readout h.limit d = 0) :
    Nonempty (Pinned S w a.R) := by
  have g := h.portrait silent
  obtain ⟨s⟩ := g.reads.straight
  exact Survey.pinned ⟨g, s, fun hp => h.room (.inl hp)⟩

end Trial

/-! ## Chamber comparison -/

namespace Trial

def Ledge (w : S.Ix → CapWing) (z : V 4) : Prop :=
  z ∈ (w S.o).K ∧ z ≠ 0 ∧ ∀ᶠ i in S.ends, (w i).c.g =ᶠ[𝓝 z] (w S.o).c.g

section
variable [Static.API] (h : Trial a r T b v S p w)
include h

lemma bottom {x : V 3} (hx : x ≠ 0) (hx' : rad x ≤ 10 * a.R) : Ledge w (tx 0 x) := by
  have m := h.sound.bottom.mpr hx'
  refine ⟨m, fun e => hx ?_, ?_⟩
  · simpa using congrArg sp e
  filter_upwards [h.ends] with i hi
  rw [hi, h.root]
  by_cases hm : a.R ≤ rad x
  · have out : Static.Outer 1 x :=
      ⟨zero_le_one, by rw [mul_one]; exact h.ready.radius.trans_le hm⟩
    have k : tx 0 x ∈ CapWing.wedge a.R := by
      refine ⟨by rwa [sp_tx], le_rfl, h.sound.depth_nonneg (.inl m), ?_⟩
      rw [Static.bend_zero, sp_tx, tx_zero, sub_zero]
      exact (out.outerFacts.B_nonneg _).mpr hx'
    filter_upwards [h.car.edge b _ k] with y hy using (hy _).1.trans (hy _).1.symm
  · rw [show tx 0 x = CapWing.base a.R x by rw [CapWing.base, CapWing.height, ite_eq_right hm]]
    exact (h.car.bottom b _ _ x hx).mono fun _ hy => hy.1

lemma pinned_seam (σ : Pinned S w a.R) (hz : z ∈ (w S.o).K) (he : z 0 = 0) (hn : z ≠ 0) :
    Ledge w z ∧ σ.fixed z := by
  rw [← tx_sp z, he] at hz hn ⊢
  generalize sp z = x at *
  have hx : x ≠ 0 := fun e => hn (by simp [e])
  have hk := h.sound.bottom.mp hz
  refine ⟨h.bottom hx hk, ?_⟩
  have hr := rad_pos_iff.mpr hx
  nth_rw 1 [← rad_smul_dir x]
  refine σ.reaches (fun s => tx 0 (s • dir x)) (U := Ioc 0 (10 * a.R)) isPreconnected_Ioc
    ?_ ⟨hr.trans_le hk, le_rfl⟩ (σ.rim (rad_dir hx)) ⟨hr, hk⟩
  intro s hs
  have e : rad (s • dir x) = s := by rw [rad_smul, abs_of_pos hs.1, rad_dir hx, mul_one]
  exact ⟨contDiffAt_const.tx (contDiffAt_id.smul contDiffAt_const),
    h.bottom (rad_pos_iff.mp (e.symm ▸ hs.1)) (e.trans_le hs.2)⟩

end
end Trial

open Cabinet

/-! ### Reaching the chamber -/

lemma putAt_time (b : Bool) (hz : rad (sp z) ≤ 0.125) : 0 ≤ sign b * putAt b z 0 := by
  have h := (ofI_sign (taus z)).1.mpr (by rwa [sp_taus])
  rw [putAt, into, turn_time]
  cases b <;> simpa [sign] using h

lemma putAt_small (b : Bool) {P : V 4 → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∃ t, ∀ y : V 4, y 0 < t → rad (sp y) ≤ 0.125 → P (putAt b y) := by
  let f : ℝ × V 3 → V 4 := fun z => z.1 • putAt b (tx 0 z.2)
  have c : Continuous f :=
    continuous_fst.smul ((contDiff_putAt b).continuous.comp (continuous_const.tx continuous_snd))
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp hp
  obtain ⟨A, B, hA, _, hz, hk, h⟩ := generalized_tube_lemma (s := {0})
    isCompact_singleton (isCompact_rad_le 0.125) (ho.preimage c)
      (by rintro ⟨_, x⟩ ⟨rfl, _⟩; simpa [f])
  obtain ⟨t, ht⟩ := eventually_atBot.mp
    (Real.tendsto_exp_atBot.eventually (hA.mem_nhds (hz rfl)))
  refine ⟨t, fun y hy hr => ?_⟩
  rw [show y = tx 0 (sp y) + tx (y 0) 0 by rw [← tx_add, zero_add, add_zero, tx_sp], putAt_shift]
  exact hU (h (a := (_, sp y)) ⟨ht _ hy.le, hk hr⟩)

def compress (m : ℝ) (b : Bool) (z : V 4) := stamp m b (m⁻¹ • z)
def spread (m : ℝ) (b : Bool) (z : V 4) := m • stamp m⁻¹ b z
def enter (m : ℝ) (b : Bool) := compress m b ∘ putAt b
def exit (m : ℝ) (b : Bool) := getAt b ∘ spread m b

variable {m : ℝ}

lemma compress_cd (m b) : ContDiff ℝ ∞ (compress m b) :=
  (stamp_cd m b).comp (contDiff_const.fun_smul contDiff_id)
lemma spread_cd (m b) : ContDiff ℝ ∞ (spread m b) :=
  contDiff_const.fun_smul (stamp_cd _ _)
lemma enter_cd (m b) : ContDiff ℝ ∞ (enter m b) :=
  (compress_cd m b).comp (contDiff_putAt b)

lemma spread_enter (hm : 0 < m) (b z) : spread m b (enter m b z) = putAt b z := by
  simp only [spread, enter, Function.comp_apply, compress, inv_stamp hm, smul_inv_smul₀ hm.ne']

lemma exit_enter (hm : 0 < m) (b z) : exit m b (enter m b z) = z := by
  rw [exit, Function.comp_apply, spread_enter hm, getAt_putAt]

lemma enter_time (hm : 0 < m) (b z) : enter m b z 0 = sign b * putAt b z 0 := by
  rw [enter, Function.comp_apply, compress, stamp, tx_zero, Pi.smul_apply, smul_eq_mul,
    mul_left_comm, mul_inv_cancel_left₀ hm.ne']

lemma enter_ne (hm : 0 < m) (b z) : enter m b z ≠ 0 := fun e =>
  putAt_ne b z (by rw [← spread_enter hm, e, spread, stamp_origin, smul_zero])

lemma exit_cd (hz : spread m b z ∈ port b) : ContDiffAt ℝ ∞ (exit m b) z :=
  (contDiffAt_getAt hz).comp _ (spread_cd m b).contDiffAt

local notation "pullC" => Coord.pullback

lemma zoom_compare (hm : 0 < m) (hz : spread m b z ∈ port b)
    (g f : Probe.Field)
    (eqn : pullC (stamp m b) f (stamp m⁻¹ b z) = g (spread m b z)) :
    pullC (exit m b) (pullC (putAt b) g) z = m^2 • f z := by
  have e : putAt b ∘ exit m b =ᶠ[𝓝 z] spread m b :=
    ((spread_cd m b).continuous.continuousAt.eventually ((isOpen_port b).mem_nhds hz)).mono
      fun _ hy => putAt_getAt hy
  rw [← Coord.pullback_comp ((contDiff_putAt b).differentiable (by decide) _)
    ((exit_cd hz).differentiableAt (by decide)), (Coord.pullback_congr e g).self_of_nhds]
  have j : jacmat (spread m b) z = m • jacmat (stamp m⁻¹ b) z := by
    ext i k
    exact congrFun (pd_const_smul (f := stamp m⁻¹ b) (x := z) (i := k) m) i
  rw [Coord.pullback, j, pull_smul, ← eqn]
  change m^2 • pullC (stamp m⁻¹ b) (pullC (stamp m b) f) z = _
  rw [← Coord.pullback_comp (stamp_da ..) (stamp_da ..),
    show stamp m b ∘ stamp m⁻¹ b = id from funext (stamp_inv hm b), Coord.pullback_id]

namespace Trial

/-- At a point of the cap, we are still in the raw chart; the
chamber metric applies there. -/
structure Window (a : Car X) (r : Raw X) (b : Bool) (z : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ (exit a.m b) z
  one (i : Pair) : (a.cap b (r.label i)).c.Ω z = 1
  zoom (i : Pair) :
    pullC (exit a.m b) (r.face i b) z = a.m^2 • (a.cap b (r.label i)).c.physical z

structure Spot (_ : Trial a r T b v S p w) (y : V 4) : Prop where
  deep : rad (putAt b y) < T
  mem : enter a.m b y ∈ (w S.o).K
  ne : enter a.m b y ≠ 0
  window : ∀ᶠ z in 𝓝 (enter a.m b y), Window a r b z

section
variable (h : Trial a r T b v S p w)
include h

lemma local_window :
    ∀ᶠ z in 𝓝 (0 : V 4), spread a.m b z ∈ port b → z ≠ 0 → Window a r b z := by
  have k := (stamp_cd a.m⁻¹ b).continuous.continuousAt (x := 0)
  rw [ContinuousAt, stamp_origin] at k
  filter_upwards [k.eventually (h.car.prepared.zoom b), h.car.prepared.center b] with z he ho hp hn
  exact ⟨exit_cd hp, fun _ => ho _, fun _ => zoom_compare h.ready.mass hp _ _
    (he _ (.inl (mt (stamp_eq_iff (inv_pos.mpr h.ready.mass)).mp hn)))⟩

def Scope (t : ℝ) :=
  ∀ y : V 4, y 0 < t → rad (sp y) ≤ 0.125 → h.Spot y

lemma scope : ∃ t, h.Scope t := by
  have d := continuous_rad.continuousAt.eventually (gt_mem_nhds
    (show rad (0 : V 4) < T by rw [rad_zero]; exact h.raw.pos))
  have k := (compress_cd a.m b).continuous.continuousAt (x := 0)
  rw [ContinuousAt, compress, smul_zero, stamp_origin] at k
  obtain ⟨t, ht⟩ := putAt_small b (d.and (k.eventually
    (h.car.local_zero.and (eventually_eventually_nhds.mpr h.local_window))))
  refine ⟨t, fun y hy hr => ?_⟩
  obtain ⟨hD, hm, e⟩ := ht y hy hr
  refine ⟨hD, h.root.symm ▸ hm ((putAt_time b hr).trans_eq (enter_time h.ready.mass b y).symm) _ _,
    enter_ne h.ready.mass b y, ?_⟩
  have hp : spread a.m b (enter a.m b y) ∈ port b := by
    rw [spread_enter h.ready.mass]; exact putAt_mem ..
  filter_upwards [e, (spread_cd a.m b).continuous.continuousAt.eventually
    ((isOpen_port b).mem_nhds hp), eventually_ne_nhds (enter_ne h.ready.mass b y)]
      with z hz hp hn using hz hp hn

end

omit [TopologicalSpace X] in
lemma Window.chart (k : Window a r b z) (i : Pair) :
    pullC (exit a.m b) (r.face i b) z = a.m^2 • (a.cap b (r.label i)).c.g z := by
  rw [k.zoom, Cap.physical, k.one]
  simp

variable {h : Trial a r T b v S p w} {y : V 4}

namespace Spot
variable (g : h.Spot y)
include g

lemma here : Window a r b (enter a.m b y) := g.window.self_of_nhds

lemma omega : (w S.o).c.Ω (enter a.m b y) ≠ 0 := by
  rw [h.root, g.here.one]; exact one_ne_zero

lemma collar (hz : rad (sp y) ∈ Ioo 0.120 0.125) : Ledge w (enter a.m b y) := by
  refine ⟨g.mem, g.ne, ?_⟩
  have d := g.here.smooth.continuousAt.tendsto
  rw [exit_enter h.ready.mass] at d
  have c := (continuous_rad.comp continuous_sp).continuousAt.tendsto.comp d
  have l := (continuous_rad.comp (contDiff_putAt b).continuous).continuousAt.tendsto.comp d
  filter_upwards [h.ends] with i hi
  rw [hi, h.root]
  filter_upwards [g.window, c.eventually (isOpen_Ioo.mem_nhds hz),
    l.eventually (gt_mem_nhds g.deep)] with z k hz hd
  apply smul_right_injective _ (pow_ne_zero 2 h.ready.mass.ne')
  dsimp only
  rw [← k.chart, ← k.chart]
  simp only [Raw.face, Coord.pullback]
  rw [h.spec.strip (p i) (p S.o) b _ hz hd]

lemma rim [Static.API] (σ : Pinned S w a.R) (hr : rad (sp y) = 0.125) :
    Ledge w (enter a.m b y) ∧ σ.fixed (enter a.m b y) := by
  refine h.pinned_seam σ g.mem ?_ g.ne
  rw [enter_time h.ready.mass, putAt_rim b hr, tx_zero, mul_zero]

end Spot

variable {t : ℝ}

lemma Scope.spot (k : h.Scope t) (hy : y ∈ Probe.dom t) : h.Spot y :=
  k y hy.1 (hy.2.le.trans (by norm_num))

lemma Scope.strip [Static.API] (k : h.Scope t) (σ : Pinned S w a.R)
    (hy : y ∈ Probe.dom t) (hr : 0.120 < rad (sp y)) : σ.fixed (enter a.m b y) := by
  let c (s : ℝ) := tx (y 0) (s • dir (sp y))
  let U := Ioc (0.120 : ℝ) 0.125
  have right : 0.125 ∈ U := ⟨by norm_num, le_rfl⟩
  have hn : sp y ≠ 0 := rad_pos_iff.mp (lt_trans (by norm_num) hr)
  have rc {s} (hs : s ∈ U) : rad (sp (c s)) = s := by
    rw [sp_tx, rad_smul, rad_dir hn, abs_of_pos (lt_trans (by norm_num) hs.1), mul_one]
  have spot {s} (hs : s ∈ U) : h.Spot (c s) := k _ hy.1 ((rc hs).trans_le hs.2)
  have e : c (rad (sp y)) = y := by simp [c]
  rw [← e]
  refine σ.reaches (enter a.m b ∘ c) (U := U) isPreconnected_Ioc ?_ right
    ((spot right).rim σ (rc right)).2 ⟨hr, hy.2.le.trans (by norm_num)⟩
  intro s hs
  refine ⟨(enter_cd _ _).contDiffAt.comp s
    (contDiffAt_const.tx (contDiffAt_id.smul contDiffAt_const)), ?_⟩
  rcases hs.2.lt_or_eq with hlt | he
  · exact (spot hs).collar (by rw [rc hs]; exact ⟨hs.1,hlt⟩)
  · exact ((spot hs).rim σ ((rc hs).trans he)).1

/-! ### Infinitesimal comparison -/

lemma sec_pull {f : S.Ix → Probe.Field} {q : V 4 → V 4}
    (k : S.Secant f v (q y)) (dq : ContDiffAt ℝ ∞ q y) :
    S.Secant (fun i => pullC q (f i)) (pullC q v) y := by
  have l := k.pre dq.tendsCAt
  have d := (dq.jacmat (r := ∞) (by decide)).tendsCAt (l := S.k)
  refine ⟨S.valid, ?_, ?_⟩
  · have g := (l.base.prodMk d).post (contDiffAt_fst.pull contDiffAt_snd)
    exact g
  · refine ((l.slope.prodMk d).post (contDiffAt_fst.pull contDiffAt_snd)).congr
      (.of_forall fun _ => ?_) .rfl
    rw [smul_pull, sub_pull]
    rfl

lemma lie {f : S.Ix → Probe.Field} {q : S.Ix → V 4 → V 4}
    (k : S.Secant f v y) (dq : S.Varies q y) (e : q S.o =ᶠ[𝓝 y] id)
    (s : S.Still (fun i => pullC (q i) (f i) y)) :
    v y = Probe.Lie (f S.o) (-S.dot q) y := by
  have ey : q S.o y = y := e.self_of_nhds
  have g := dq.has.through (g := f) (w := v) (by rw [ey]; exact k)
  have j : S.Has (fun i => jacmat (q i) y) (jacmat (S.dot q) y) :=
    .mat fun l m => (dq.has_pd m).app l
  have jt : S.Has (fun i => (jacmat (q i) y)ᵀ) (jacmat (S.dot q) y)ᵀ :=
    .mat fun l m => j.elem m l
  have E := ((jt.mm g).mm j).unique s
  rw [ey, e.jacmat_eq, jacmat_id, Matrix.transpose_one, one_mul, one_mul, mul_one] at E
  have n : jacmat (-S.dot q) y = - jacmat (S.dot q) y := by
    ext l m
    exact congrFun (pd_neg (f := S.dot q) (i := m) (x := y)) l
  rw [Probe.Lie, Pi.neg_apply, n, Matrix.transpose_neg, neg_mul, mul_neg, map_neg,
    ← sub_eq_zero, ← E]
  abel

def drift (_ : Trial a r T b v S p w) (σ : Pinned S w a.R) (i) :=
  exit a.m b ∘ σ.move i ∘ enter a.m b

namespace Spot

variable (g : h.Spot y) (σ : Pinned S w a.R)
include g

lemma base : σ.move S.o (enter a.m b y) = enter a.m b y :=
  (σ.base g.mem g.ne).self_of_nhds

lemma regular : S.Varies (h.drift σ) y := by
  have e := (Varies.fix (enter_cd a.m b).contDiffAt).andThen (σ.reg g.mem g.ne)
  refine e.post (g := exit a.m b) ?_
  rw [g.base σ]
  exact g.here.smooth

lemma id_base : h.drift σ S.o =ᶠ[𝓝 y] id := by
  filter_upwards [(enter_cd a.m b).continuous.continuousAt.eventually
    (σ.base g.mem g.ne)] with x hx
  rw [drift, Function.comp_apply, Function.comp_apply, hx, id_eq, exit_enter h.ready.mass]
  rfl

lemma still_pull :
    S.Still (fun i => pullC (h.drift σ i) (r.face (p i) b) y) := by
  have d := σ.reg g.mem g.ne
  have t := d.has.tends
  rw [g.base σ] at t
  have u := (d.ends.eventually_contDiffAt (k := 1) (by decide) (by decide)).curry
  have s := (Still.const (c := a.m^2)).smul (σ.metric g.mem g.ne g.omega)
  refine (s.post (g := fun B => pull B (jacmat (enter a.m b) y))
    (contDiffAt_id.pull contDiffAt_const)).agree ?_
  filter_upwards [t.eventually g.window, u, h.ends] with i k cd e
  have de := (enter_cd a.m b).differentiable (by decide) y
  have dm := cd.self_of_nhds.differentiableAt (by decide)
  have dx := k.smooth.differentiableAt (by decide)
  rw [drift, Coord.pullback_comp (f := σ.move i ∘ enter a.m b) (x := y) dx (dm.comp y de),
    Coord.pullback_comp dm de]
  unfold Coord.pullback
  rw [← smul_pull, e, ← k.zoom]
  rfl

lemma compare :
    pullC (putAt b) v y = Probe.Lie (r.face (p S.o) b) (-S.dot (h.drift σ)) y :=
  lie (sec_pull (h.metric _ (putAt_ne b y) g.deep) (contDiff_putAt b).contDiffAt)
    (g.regular σ) (g.id_base σ) (g.still_pull σ)

lemma fixed (hy : σ.fixed (enter a.m b y)) : S.dot (h.drift σ) y = 0 := by
  refine (g.regular σ).still_iff.mp ((σ.pins hy).post (g := exit a.m b) ?_)
  rw [g.base σ]
  exact g.here.smooth

end Spot

lemma pure [Static.API] (k : h.Scope t) (σ : Pinned S w a.R) :
    Probe.PureLie t (r.face (p S.o) b) (pullC (putAt b) v) := by
  refine ⟨fun y hy => (h.raw.sliced _ _ (k.spot hy).deep (.inl (putAt_ne b y))).isSymm.pull _,
    -S.dot (h.drift σ), fun _ hy => ((k.spot hy).regular σ).dot_cd.neg.of_le (by decide),
    fun y hy hr => ?_, fun _ hy => (k.spot hy).compare σ⟩
  rw [show (0.12:ℝ) = 0.120 by norm_num] at hr
  rw [Pi.neg_apply, (k.spot hy).fixed σ (k.strip σ hy hr), neg_zero]

end Trial

public theorem reciprocalAPI [Static.API] [ADS.Box.NewsAPI] [SecondAPI] [CurvatureAPI]
    [GeometryAPI] [GAPI] : ReciprocalAPI :=
  ⟨compactify⟩

public theorem compareAPI [Static.API] [ADS.Box.NewsAPI] [SecondAPI] [CurvatureAPI]
    [GeometryAPI] [GaugeAPI] [GAPI] [YMAPI] [EnergyAPI] : CompareAPI where
  detect hr hs ha b _ s _ _ inlet := by
    let : Lines.Valid s := ⟨inferInstance, inlet.step⟩
    obtain ⟨_, h⟩ := trial hr hs ha b inlet
    refine ⟨h.limit, fun _ hz => Lines.transfers.mp (h.output hz), fun probe => ?_⟩
    by_contra! silent
    obtain ⟨σ⟩ := h.pins silent
    obtain ⟨t, k⟩ := h.scope
    have u := Trial.pure k σ
    exact (probe t).not_pure u

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Report.compareAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Report.reciprocalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
