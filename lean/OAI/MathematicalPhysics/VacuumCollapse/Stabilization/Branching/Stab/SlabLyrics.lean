module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamMajor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# The equations for the linear evolution

Here we implement the basic seam definitions (`Tracks`, `LawAPI`),
and study the cusp side of the evolution. In particular:

* Fill the slots with a linear evolution driven by a field.
* Cusp play vanishes to high order at the tip, with periodic support
  in a small disk. We don't postulate high temporal regularity on
  variations, so to read the high spatial jets at a given time we
  substitute smoother slots with the same data.
* The velocity of cusp play reads slot velocities, which are
  determined by slot values and the field jet at the tip.
  This is used in transferring the IVP to remainder data.

Besides these lemmas and implementing the definitions, we establish
an overlap-gluing result (`through`) that constructs bilateral trajectories.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Slab
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set Filter Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Cusp.Fast
sb_fix_matrix
open scoped SmoothBranching.Weyl.Fast
open Branching.Cusp SmoothBranching.Cusp

variable {θ : Turf}

/-- A jet order comfortably covering the slot law, with room
for displacement/velocity jets and deriving the law itself. -/
def spine (θ : Turf) := depth θ + 64

section

variable (hv : θ.Valid)
include hv

lemma spine_le : spine θ + depth θ + 1 ≤ buffer θ := by
  unfold spine depth buffer N
  upar at hv.tower

lemma buffer_le : buffer θ ≤ θ.xt / 100 := by
  unfold buffer N Turf.xt
  upar at hv.tower

lemma playback (P : ℝ) (p) : Cusp.Plays θ P (spine θ + 1) p := by
  left
  refine ⟨by norm_num, le_rfl, ?_⟩
  unfold spine depth N
  upar at hv.tower

end

lemma spine_min : 64 ≤ spine θ := Nat.le_add_left ..

lemma spine_small (hv : θ.Valid) : spine θ + 1 ≤ buffer θ :=
  (Nat.succ_le_succ (Nat.le_add_right ..)).trans (spine_le hv)

lemma spine_room (hv : θ.Valid) : spine θ + 1 ≤ θ.xt / 100 :=
  (spine_small hv).trans (buffer_le hv)

lemma depth_le (hv : θ.Valid) : depth θ ≤ θ.xt / 100 :=
  (Nat.le_add_right _ 64).trans (Nat.le_of_succ_le (spine_room hv))

lemma room (hv : θ.Valid) : 64 ≤ θ.xt / 100 :=
  spine_min.trans (Nat.le_of_succ_le (spine_room hv))

local notation "Field" => Ground (Ten ℝ)

def loc (τ : Take θ) (t : ℝ) : V 3 := (τ.frame t).X 0

lemma tip_eq (τ : Take θ) (t : ℝ) : τ.tip.tip t = tx t (loc τ t) := rfl

def reslot (s : Song θ) (f : ℝ → Cusp.Slots θ) : Song θ :=
  Song.mk s.drive (Body.mk s.u f)

variable {τ : Take θ} {T : Set ℝ} {t : ℝ}
variable {s : Song θ} {fb : Bool}

section Cusp
open SmoothBranching.Extensions

variable [Engine]

/-- The part of `TuneOn` required to control the cusp. -/
structure Voiced (τ : Take θ) (T : Set ℝ) (s : Song θ) : Prop where
  smooth : s.u.Class (θ.xt / 100) T
  slot : s.tip.QClass 2 T
  law : τ.tip.DLaw s.tip T

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TuneOn.voiced (hs : τ.TuneOn fb T s) :
    Voiced τ T s :=
  ⟨hs.smooth, hs.slots, hs.law⟩

lemma loc_foot (h : τ.Basic) (t : ℝ) : loc τ t ∈ τ.tip.footprint τ.cut t :=
  ⟨0, Metric.mem_closedBall_self h.reg.pos.le, rfl⟩

private lemma base_slots (h : τ.Basic) : τ.tip.QClass (spine θ) T :=
  (h.slots.of_le
    ((Nat.le_of_succ_le (spine_room h.valid)).trans
      (Nat.div_le_div_left (by decide) (by decide)))).mono (subset_univ T)

lemma fill_slots [FlowAPI] (h : τ.Basic) (hT : Ground.Span T)
    (hu : s.u.Class (θ.xt / 100) T)
    (ht : t ∈ T) (w : Cusp.Slots θ) :
    ∃ f, f t = w ∧ Voiced τ T (reslot s f) ∧
      (reslot s f).tip.QClass (spine θ) T := by
  have hv : s.tip.Class (spine θ + depth θ) T :=
    ⟨Ground.Class.zero, hu.of_le
      ((Nat.le_of_succ_le (spine_le h.valid)).trans (buffer_le h.valid))⟩
  have hb := h.reg.mono (subset_univ T)
  obtain ⟨f, hf, hd, hq⟩ := FlowAPI.linear h.valid hT hb.toFine
    (hb.base.of_le (spine_le h.valid)) (base_slots h) hv ht w
  refine ⟨f, hf, ⟨hu, hq.of_le ?_, hd⟩, hq.of_le (Nat.le_succ _)⟩
  exact le_trans (by decide : 2 ≤ 64) (spine_min.trans (Nat.le_succ _))

lemma slots_unique [FlowAPI] (h : τ.Basic) (hT : Ground.Span T)
    (hs : τ.tip.DLaw s.tip T)
    {f} (hf : τ.tip.DLaw (reslot s f).tip T)
    (ht : t ∈ T) (he : f t = s.slots t) :
    EqOn f s.slots T := by
  have hb := h.reg.mono (subset_univ T)
  exact FlowAPI.linear_unique (v := s.tip) h.valid hT hb.toFine
    (hb.base.of_le ((Nat.succ_le_succ (Nat.le_add_left ..)).trans (spine_le h.valid)))
    ((base_slots h).of_le (Nat.zero_le _))
    ht hf hs he

/-! ## Cusp regularity, flatness and support -/

namespace Voiced

variable [EmitAPI]

lemma dcusp_class (hs : Voiced τ T s) (h : τ.Basic) :
    (τ.dcusp s).Class 2 T := by
  have hr := h.reg.mono (subset_univ T)
  have h2 : 2 ≤ spine θ := le_trans (by decide) spine_min
  rw [τ.dcusp_apply]
  exact (EmitAPI.class_dplay h.valid h.pos (plays_three h.valid _ _)
    ((plays_three h.valid _ _).mono (by decide : 2 ≤ 3)) hr.toWell
    (hr.base.u.of_le ((Nat.succ_le_succ h2).trans (spine_small h.valid)))
    ((base_slots h).of_le h2)
    (hs.smooth.of_le (le_trans (by decide) (room h.valid))) hs.slot).1

end Voiced

lemma dcusp_foot [EmitAPI] (h : τ.Basic) (s : Song θ) :
    τ.tip.Foot τ.cut T (τ.dcusp s) :=
  (EmitAPI.foot h.valid h.pos
    (h.reg.toWell.mono (subset_univ T)) s.tip _ _).2

variable {s' : Song θ}

omit [Engine] in
lemma dview_congr
    (hr : s.rates = s'.rates)
    (hu : s.u.uncurry (τ.tip.tip t) = s'.u.uncurry (τ.tip.tip t))
    (hq : s.slots t = s'.slots t)
    : τ.tip.dview s.tip t = τ.tip.dview s'.tip t := by
  change s.tip.r = s'.tip.r at hr
  change s.tip.u.uncurry _ = s'.tip.u.uncurry _ at hu
  change s.tip.q _ = s'.tip.q _ at hq
  dsimp only [Input.dview, Input.frame]
  rw [hr, hq, hu]

lemma dcusp_value [EmitAPI] (h : τ.Basic)
    (hr : s.rates = s'.rates)
    (hu : s.u.uncurry (τ.tip.tip t) = s'.u.uncurry (τ.tip.tip t))
    (hq : s.slots t = s'.slots t)
    (hp : s.tape = s'.tape) :
    τ.dcusp s t = τ.dcusp s' t := by
  have hd := dview_congr hr hu hq
  have hw := h.reg.toWell.view (mem_univ t)
  funext x
  rw [τ.dcusp_apply, τ.dcusp_apply, EmitAPI.dplay h.valid h.pos _ _ hw,
    EmitAPI.dplay h.valid h.pos _ _ hw, hd, hp]

lemma Voiced.replace_dcusp [EmitAPI] [FlowAPI] (hs : Voiced τ T s) (h : τ.Basic)
    (hT : Ground.Span T) :
    ∃ u : Field, EqOn u (τ.dcusp s) T ∧ u.Class (spine θ) T ∧
      ∀ t ∈ T, EqJet (spine θ) u.uncurry 0 (τ.tip.tip t) := by
  obtain ⟨t, ht⟩ := hT.nonempty
  obtain ⟨f, hf, hf', hq⟩ := fill_slots h hT hs.smooth ht (s.slots t)
  have he := slots_unique h hT hs.law hf'.law ht hf
  refine ⟨τ.dcusp (reslot s f), fun t ht => dcusp_value h rfl rfl (he ht) rfl, ?_⟩
  have hr := h.reg.mono (subset_univ T)
  rw [τ.dcusp_apply]
  exact EmitAPI.class_dplay h.valid h.pos (playback h.valid _ _)
    ((playback h.valid _ _).mono (Nat.le_succ _))
    hr.toWell (hr.base.u.of_le (spine_small h.valid))
    (base_slots h)
    (hf'.smooth.of_le (Nat.le_of_succ_le (spine_room h.valid))) hq

omit [Engine] in
lemma dt_as_pd {u : Field} (hu : u.Class 1 T) (ht : t ∈ T) :
    u.dt t = fun x => pd 0 u.uncurry (tx t x) := by
  funext x
  rw [← Ground.uncurry_tx u.dt, Ground.dt_eq_fderiv ((hu _ ht x).differentiableAt (by simp)),
    tx_single_zero, pd]

def Blank (τ : Take θ) (t : ℝ) (p : Ground.Phase (Ten ℝ)) : Prop :=
  EqJet (depth θ + 2) p.1 0 (loc τ t) ∧ EqJet (depth θ + 1) p.2 0 (loc τ t)

lemma Voiced.blank [EmitAPI] [FlowAPI] (hs : Voiced τ T s) (h : τ.Basic)
    (hT : Ground.Span T) (ht : t ∈ T) : Blank τ t ((τ.dcusp s).pair t) := by
  obtain ⟨u, he, hu, hj⟩ := hs.replace_dcusp h hT
  have h1 := hu.of_le (show 1 ≤ spine θ from le_trans (by decide) spine_min)
  have hed := h1.dt_congr ((hs.dcusp_class h).of_le (by decide)) hT he ht
  change EqJet _ (τ.dcusp s t) _ _ ∧ EqJet _ ((τ.dcusp s).dt t) _ _
  rw [← hed, ← he ht, dt_as_pd h1 ht]
  have hv := (hj _ ht).of_le
    (show depth θ + 2 ≤ spine θ from Nat.add_le_add_left (by decide) _)
  rw [tip_eq] at hv
  have hc : EqJet (depth θ + 2) (tx t) (tx t) (loc τ t) :=
    EqJet.refl (contDiffAt_const.tx contDiffAt_id)
  constructor
  · simpa only [Ground.uncurry_tx] using! hv.comp hc
  · simpa only [pd, fderiv_zero, zero_apply] using! (hv.pd 0).comp (hc.of_le (Nat.le_succ _))

/-! ## Dependence on jets -/

omit [Engine] in
private lemma tip_g {k : ℕ} {x : V 4} (hu : EqJet k s.u.uncurry s'.u.uncurry x) :
    EqJet k s.tip.g s'.tip.g x :=
  (EqJet.const 0).prodMk hu

omit [Engine] in
private lemma dlens_congr {k : ℕ} (hr : s.rates = s'.rates)
    (hu : EqJet k s.u.uncurry s'.u.uncurry (τ.tip.tip t))
    (hq : s.slots t = s'.slots t) :
    τ.tip.dlens s.tip k t = τ.tip.dlens s'.tip k t := by
  change s.tip.r = s'.tip.r at hr
  change s.tip.q _ = s'.tip.q _ at hq
  dsimp only [Input.dlens, Input.frame]
  rw [hr, hq, (tip_g hu).jar_eq]

variable [LocatorAPI]

lemma dfield_congr (hr : s.rates = s'.rates)
    (hu : EqJet (depth θ) s.u.uncurry s'.u.uncurry (τ.tip.tip t))
    (hq : s.slots t = s'.slots t) :
    τ.tip.dfield s.tip t = τ.tip.dfield s'.tip t := by
  rw [LocatorAPI.dfield (tip_g hu).left, LocatorAPI.dfield (tip_g hu).right,
    dlens_congr hr hu hq]

lemma dcusp_pair [EmitAPI] (h : τ.Basic)
    (hr : s.rates = s'.rates)
    (hu : EqJet (depth θ + 2) s.u.uncurry s'.u.uncurry (τ.tip.tip t))
    (hq : s.slots t = s'.slots t) (hp : s.tape = s'.tape)
    (hs : τ.tip.DLaw s.tip T) (hs' : τ.tip.DLaw s'.tip T) (ht : t ∈ T) :
    (τ.dcusp s).pair t = (τ.dcusp s').pair t := by
  have hw := h.reg.toWell.view (mem_univ t)
  have hb : 2 ≤ spine θ := le_trans (by decide) spine_min
  have h2 : ContDiffAt ℝ 2 τ.tip.g (τ.tip.tip t) :=
    (h.reg.base.of_le (hb.trans (Nat.le_of_succ_le (spine_small h.valid)))).tip (mem_univ t)
  have hq0 : DifferentiableAt ℝ τ.tip.q t :=
    ((base_slots h).of_le hb _ (mem_univ t)).differentiableAt (by simp)
  have hdq : deriv s.tip.q t = deriv s'.tip.q t := by
    rw [(hs _ ht).deriv, (hs' _ ht).deriv]
    exact dfield_congr hr (hu.of_le (Nat.le_add_right ..)) hq
  have hu1 := hu.of_le (by omega : 1 ≤ depth θ + 2)
  refine Prod.ext (dcusp_value h hr hu.value hq hp) ?_
  change (τ.dcusp s).dt t = (τ.dcusp s').dt t
  funext x
  rw [τ.dcusp_apply, τ.dcusp_apply,
    Input.dplay_dt h.valid h.pos hw h2 (tip_g hu1).left hq0 (hs _ ht).differentiableAt,
    Input.dplay_dt h.valid h.pos hw h2 (tip_g hu1).right hq0 (hs' _ ht).differentiableAt,
    hp]
  unfold Input.delta Input.dspeed
  rw [dview_congr hr hu.value hq, dlens_congr hr hu1 hq, hdq]

omit [Engine] [LocatorAPI] in
lemma jet_eq {k : ℕ} {u v : Field} {z : V 4}
    (hT : Ground.Span T) (hu : u.Class k T) (hv : v.Class k T)
    (he : EqOn u v T) (hz : z 0 ∈ T) :
    EqJet k u.uncurry v.uncurry z :=
  ⟨hu.at hz, hv.at hz, fun _ hi =>
    (hu.of_le hi).iteratedFDeriv_congr (hv.of_le hi) hT he hz⟩

lemma Voiced.congr (hs : Voiced τ T s)
    (h : τ.Basic) (hT : Ground.Span T)
    (hsu : s'.u.Class (θ.xt / 100) T) (hsq : s'.tip.QClass 2 T)
    (hr : s'.rates = s.rates)
    (hu : EqOn s'.u s.u T) (hq : EqOn s'.slots s.slots T) :
    Voiced τ T s' := by
  refine ⟨hsu, hsq, fun t ht => ?_⟩
  have hd := depth_le h.valid
  have hz : (τ.tip.tip t) 0 ∈ T := by rwa [tip_eq, tx_zero]
  have hj := jet_eq hT (hsu.of_le hd) (hs.smooth.of_le hd) hu hz
  rw [dfield_congr hr hj (hq ht)]
  have hw := ((hsq _ ht).differentiableAt (by simp)).hasDerivAt
  have he := UniqueDiffWithinAt.eq_deriv T (hT.uniqueDiffOn _ ht)
    hw.hasDerivWithinAt
    ((hs.law _ ht).hasDerivWithinAt.congr (fun _ hx => hq hx) (hq ht))
  rwa [← he]

lemma Voiced.slots_zero [FlowAPI] (hs : Voiced τ T s)
    (h : τ.Basic) (hT : Ground.Span T)
    (hr : s.rates = 0)
    (hu : ∀ t ∈ T, EqJet (depth θ) s.u.uncurry 0 (τ.tip.tip t))
    (ht : t ∈ T) (hq : s.slots t = 0) :
    EqOn s.slots 0 T := by
  have hz : τ.tip.DLaw (reslot s 0).tip T := by
    intro t ht
    have he := dfield_congr (s := reslot s 0) (s' := 0) hr (hu t ht) rfl
    rw [he]
    exact Input.DLaw.zero _ ht
  exact (slots_unique h hT hs.law hz ht hq.symm).symm

lemma Voiced.slots_zero_of_u [FlowAPI] (hs : Voiced τ T s)
    (h : τ.Basic) (hT : Ground.Span T) (hr : s.rates = 0)
    (hu : EqOn s.u 0 T) (ht : t ∈ T) (hq : s.slots t = 0) :
    EqOn s.slots 0 T :=
  hs.slots_zero h hT hr (fun _ ht =>
    jet_eq hT (hs.smooth.of_le (depth_le h.valid)) .zero hu
      (by rwa [tip_eq, tx_zero])) ht hq

/-! ## Shifting -/

omit [LocatorAPI] in
lemma tip_shift (h : τ.Basic) (n : ℤ) : τ.tip.shift (n * τ.P) = τ.tip := by
  rw [← zsmul_eq_mul]
  exact Input.Periodic.shift_eq
    ⟨h.periodic.s.zsmul _, h.periodic.u.zsmul _, h.periodic.q.zsmul _⟩

lemma Voiced.shift (hs : Voiced τ T s) (h : τ.Basic)
    (n : ℤ) {T' : Set ℝ} (hm : MapsTo (· + n * τ.P) T' T) :
    Voiced τ T' (Song.shift τ.P n s) := by
  refine ⟨hs.smooth.advance hm, fun t ht => ?_, fun t ht => ?_⟩
  · have hc : ContDiffAt ℝ ↑(2 : ℕ) (· + n * τ.P) t :=
      contDiffAt_id.add contDiffAt_const
    exact ContDiffAt.comp (g := s.tip.q) (f := (· + n * τ.P)) t (hs.slot _ (hm ht)) hc
  · have hz : (τ.tip.tip (t + n * τ.P)) 0 ∈ T := by
      rw [tip_eq, tx_zero]
      exact hm ht
    have hv := (tip_g (s := s) (s' := s)
      (EqJet.refl ((hs.smooth.of_le (depth_le h.valid)).at hz))).left
    change HasDerivAt _ (τ.tip.dfield (s.tip.shift (n * τ.P)) t) t
    rw [← tip_shift h n, Input.dfield_shift _ _ _ _ hv]
    exact HasDerivAt.comp_add_const _ _ (hs.law _ (hm ht))

omit [Engine] [LocatorAPI] in
lemma spool_fed {p} (hv : θ.Valid) (hp : τ.Spool p) : Fed θ τ.P p := by
  obtain ⟨_, hR, _, hp⟩ := hp
  refine fed hp hR ?_
  unfold Turf.gain
  upar at hv.tower

omit [LocatorAPI]
variable [EmitAPI]

lemma dcusp_shift (h : τ.Basic) (hp : τ.Spool s.tape) (n : ℤ) :
    τ.dcusp (Song.shift τ.P n s) =
      Ground.advance (n * τ.P) (τ.dcusp s) := by
  obtain ⟨_, hR, hp₀⟩ := h.tape
  funext t
  have e := EmitAPI.dshift h.valid h.pos (fed_const hR hp₀) (spool_fed h.valid hp)
    n (v := s.tip) (t := t) (h.reg.toWell.view (mem_univ _))
  rw [tip_shift h] at e
  exact e

lemma drem_shift (h : τ.Basic) (hp : τ.Spool s.tape) (n : ℤ) :
    τ.drem (Song.shift τ.P n s) =
      Ground.advance (n * τ.P) (τ.drem s) := by
  rw [τ.drem_apply, dcusp_shift h hp]
  rfl

end Cusp

/-! ## The seam objects -/

@[instance_reducible]
def tracks [Engine] : Tracks where
  stGauge _ j := (Ha.shopI.state j 0).prod Gauge.ofNorm
  flowSpace τ fb T := Submodule.span ℝ {s | τ.TuneOn fb T s}
  slice τ t := ((Ground.trace t).comp τ.drem).prod
    ((LinearMap.proj t).comp (Body.slots.comp Song.body))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Slab.tracks

/-! ## State gauge -/

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

private lemma prod_complete (hp : p.Valid) (hc : p.Complete) :
    (p.prod (Gauge.ofNorm (E := F))).Complete := by
  intro f hf h
  have hF := (Gauge.ofNorm_valid (E := F)).complete_of_compact fun r =>
    show IsCompact {x : F | ‖x‖ ≤ r} from by
      simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : F) r
  obtain ⟨x, ⟨r, hx⟩, ex⟩ := hc (fun i => (f i).1)
    (fun i => (hf i).imp fun _ => And.left)
    fun ε hε => (h ε hε).imp fun _ h i hi j hj => (h i hi j hj).1
  obtain ⟨y, _, ey⟩ := hF (fun i => (f i).2)
    (fun i => (hf i).imp fun _ => And.right)
    fun ε hε => (h ε hε).imp fun _ h i hi j hj => (h i hi j hj).2
  exact ⟨(x, y), ⟨max r ‖y‖, hp.mono hx (le_max_left ..), le_max_right ..⟩,
    fun ε hε => (ex ε hε).and (ey ε hε)⟩

omit [NormedSpace ℝ F] in
private lemma prod_compact (hp : p.Valid) {K : Set E} (hc : p.Compact K) (r : ℝ) :
    (p.prod Gauge.ofNorm).Compact (K ×ˢ {y : F | ‖y‖ ≤ r}) where
  mem := fun _ ⟨h, hy⟩ =>
    let ⟨b, hb⟩ := hc.mem h
    ⟨max b r, hp.mono hb (le_max_left ..), le_trans hy (le_max_right ..)⟩
  limit_id u h := by
    change ∀ᶠ z in (u : Filter (E × F)), z.1 ∈ K ∧ ‖z.2‖ ≤ r at h
    obtain ⟨x, hx, ex⟩ := hc.lim (f := Prod.fst) (h.mono fun _ => And.left)
    have hF : IsCompact {x : F | ‖x‖ ≤ r} := by
      simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : F) r
    obtain ⟨y, hy, ey⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hF (u.map Prod.snd)
      (h.mono fun _ => And.right)
    refine ⟨(x, y), ⟨hx, hy⟩, fun ε hε => (ex ε hε).and ?_⟩
    exact (Metric.tendsto_nhds.mp (show Tendsto Prod.snd (u : Filter (E × F)) (𝓝 y) from ey) ε hε).mono
      fun z hz => le_trans (dist_eq_norm z.2 y).ge hz.le

end

open Branching.Ground SmoothBranching.Ground Branching.Ha SmoothBranching.Ha

section
attribute [local instance] tracks

theorem stateAPI [Engine] [PanelAPI] [Ha.StateAPI] : @Stab.StateAPI tracks where
  st_valid := Shop.state_valid.prod Gauge.ofNorm_valid
  st_down hx h := ⟨Shop.state_of_le hx.1 h, hx.2⟩
  st_sep hx := Prod.ext (Shop.state_sep hx.1) (norm_le_zero_iff.mp hx.2)
  st_complete hj :=
    prod_complete Shop.state_valid (Ha.StateAPI.state_complete PanelAPI.goodI hj)
  st_compact hk h c :=
    prod_compact Shop.state_valid
      (Ha.StateAPI.state_compact PanelAPI.goodI (hk.trans h.le) h) c

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Slab.stateAPI

variable {u v : Field}

lemma fits_zero : shopI.FitsOn T (0 : Field) := by
  intro t _
  change shopI.Fits t ((0 : Field).pair t).1 ∧ shopI.Fits t ((0 : Field).pair t).2
  rw [pair_zero]
  exact ⟨Shop.fits_zero, Shop.fits_zero⟩

lemma fits_add (hu : u.Class 1 T) (hv : v.Class 1 T)
    (fu : shopI.FitsOn T u) (fv : shopI.FitsOn T v) :
    shopI.FitsOn T (u + v) := by
  intro t ht
  rw [hu.dt_add hv ht]
  exact ⟨(fu _ ht).1.add (fv _ ht).1, (fu _ ht).2.add (fv _ ht).2⟩

lemma fits_smul (hu : u.Class 1 T) (fu : shopI.FitsOn T u) (a : ℝ) :
    shopI.FitsOn T (a • u) := by
  intro t ht
  rw [hu.dt_smul a ht]
  exact ⟨(fu _ ht).1.smul _, (fu _ ht).2.smul _⟩

lemma fits_sub (hu : u.Class 1 T) (hv : v.Class 1 T)
    (fu : shopI.FitsOn T u) (fv : shopI.FitsOn T v) :
    shopI.FitsOn T (u - v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    fits_add hu (hv.smul (-1)) fu (fits_smul hv fv (-1))

lemma fits_congr (hT : Span T) (hu : u.Class 1 T) (hv : v.Class 1 T)
    (fu : shopI.FitsOn T u) (he : EqOn u v T) :
    shopI.FitsOn T v := by
  intro t ht
  rw [← he ht, ← hu.dt_congr hv hT he ht]
  exact fu _ ht

lemma toOne (h : u.Class 2 T) : u.Class 1 T :=
  h.of_le (by decide)

lemma toTwo (hv : θ.Valid) (h : u.Class (θ.xt / 100) T) : u.Class 2 T :=
  h.of_le (le_trans (by decide) (room hv))

/-! ## Machine realization of the Eulerian equation -/

structure Deck (τ : Take θ) (fb : Bool) (l : Machine SymIx) : Prop where
  low : l.Ready shopI Machine.threshold univ
  period : l.Periodic τ.P
  align {a : ℝ} (ha : τ.Start fb a) : l.Aligned a
  free : fb = false → l.NoDelay

/-- A chamber wave machine realizes the equation, giving time-locality
(within stages) and translation by a period, even with feedback. -/
structure Realizes [Engine] (τ : Take θ) (fb : Bool) (l : Machine SymIx)
    : Prop extends Deck τ fb l where
  basic : τ.Basic
  eqn {T : Set ℝ} (hT : τ.StageOn fb T) {v : Field} (hv : v.Class 2 T) :
    ∀ t ∈ T, EqOn (τ.linF fb v t) (l.op v t) ki

variable {l : Machine SymIx}

lemma Deck.ready (d : Deck τ fb l) : l.Ready shopI Machine.threshold T :=
  d.low.mono (subset_univ T)

lemma Deck.window (d : Deck τ fb l) (hT : τ.StageOn fb T) :
    l.Window T := by
  cases fb
  · exact (d.free rfl).window
  · rcases hT rfl with rfl | ⟨a, z, rfl, ha⟩
    · exact d.low.window_univ
    · exact Delay.window_Icc (d.align ha)

variable [Engine]

lemma Voiced.two (hs : Voiced τ T s) (h : τ.Basic) : s.u.Class 2 T :=
  toTwo h.valid hs.smooth

lemma Voiced.rem_two [EmitAPI] (hs : Voiced τ T s) (h : τ.Basic) :
    (τ.drem s).Class 2 T :=
  (hs.two h).sub (hs.dcusp_class h)

namespace Realizes

variable (b : Realizes τ fb l) (hT : τ.StageOn fb T) {s' : Song θ}
include b hT

lemma op (hs : τ.TuneOn fb T s) (ht : t ∈ T) :
    EqOn (l.op s.u t) (s.force t) ki :=
  (b.eqn hT (hs.voiced.two b.basic) _ ht).symm.trans (hs.eqn _ ht)

lemma tune (hv : Voiced τ T s) (hp : s.u.Per T) (hf : shopI.FitsOn T s.u)
    (he : ∀ t ∈ T, EqOn (l.op s.u t) (s.force t) ki) :
    τ.TuneOn fb T s :=
  ⟨hv.smooth, hp, hf, hv.slot, hv.law, fun _ ht =>
    (b.eqn hT (hv.two b.basic) _ ht).trans (he _ ht)⟩

lemma zero : τ.TuneOn fb T 0 := by
  refine b.tune hT ⟨.zero, fun _ _ => contDiffAt_const, ?_⟩
    (fun _ _ => .zero) fits_zero ?_
  · rw [map_zero]
    exact Input.DLaw.zero
  · rw [show (0 : Song θ).u = 0 from rfl, map_zero]
    exact fun _ _ _ _ => rfl

lemma add (hs : τ.TuneOn fb T s) (hs' : τ.TuneOn fb T s') :
    τ.TuneOn fb T (s + s') := by
  refine b.tune hT ⟨hs.smooth.add hs'.smooth, ?_, ?_⟩
    (fun _ ht => (hs.per _ ht).add (hs'.per _ ht))
    (fits_add (toOne (hs.voiced.two b.basic)) (toOne (hs'.voiced.two b.basic))
      hs.fits hs'.fits) ?_
  · exact fun _ ht => (hs.slots _ ht).add (hs'.slots _ ht)
  · rw [map_add]
    exact hs.law.add hs'.law
  · rw [show (s + s').u = s.u + s'.u from rfl, map_add]
    exact fun _ ht _ hx => congrArg₂ (· + ·) (b.op hT hs ht hx) (b.op hT hs' ht hx)

lemma smul (hs : τ.TuneOn fb T s) (a : ℝ) :
    τ.TuneOn fb T (a • s) := by
  refine b.tune hT ⟨hs.smooth.smul a, ?_, ?_⟩
    (fun _ ht => (hs.per _ ht).const_smul a)
    (fits_smul (toOne (hs.voiced.two b.basic)) hs.fits a) ?_
  · exact fun _ ht => (contDiffAt_const (c := a)).smul (hs.slots _ ht)
  · rw [map_smul]
    exact hs.law.smul a
  · rw [show (a • s).u = a • s.u from rfl, map_smul]
    exact fun _ ht _ hx => congrArg (a • ·) (b.op hT hs ht hx)

lemma span : s ∈ Submodule.span ℝ {s | τ.TuneOn fb T s} ↔ τ.TuneOn fb T s := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem => assumption
  | zero => exact b.zero hT
  | add _ _ _ _ hs hs' => exact b.add hT hs hs'
  | smul _ _ _ hs => exact b.smul hT hs _

variable [RunAPI]

lemma op_congr (h : Span T) (hu : u.Class 2 T) (hv : v.Class 2 T)
    (he : EqOn u v T) : EqOn (l.op u) (l.op v) T :=
  b.ready.op_congr (b.window hT) hu hv (hu.j2_congr hv h he)

variable [LocatorAPI]

lemma congr (hs : τ.TuneOn fb T s) (h : Span T)
    (hsu : s'.u.Class (θ.xt / 100) T) (hsq : s'.tip.QClass 2 T)
    (hd : s'.drive = s.drive) (hu : EqOn s'.u s.u T) (hq : EqOn s'.slots s.slots T) :
    τ.TuneOn fb T s' := by
  have hv := hs.voiced.congr b.basic h hsu hsq (congrArg Drive.rates hd) hu hq
  have c := hs.voiced.two b.basic
  have c' := hv.two b.basic
  refine b.tune hT hv ?_ (fits_congr h (toOne c) (toOne c') hs.fits hu.symm)
    fun t ht => ?_
  · intro t ht
    rw [hu ht]
    exact hs.per _ ht
  · rw [b.op_congr hT h c' c hu ht, Song.force, hd]
    exact b.op hT hs ht

lemma shift (hs : τ.TuneOn fb T s) {T' : Set ℝ} {n : ℤ}
    (hT' : τ.StageOn fb T') (hm : MapsTo (· + n * τ.P) T' T) :
    τ.TuneOn fb T' (Song.shift τ.P n s) := by
  refine b.tune hT' (hs.voiced.shift b.basic n hm)
    (fun _ ht => hs.per _ (hm ht)) (hs.fits.advance hm) ?_
  have p := b.period.int_mul n
  have e := b.ready.advance_op p.aligned hm (b.window hT') (hs.voiced.two b.basic)
  rw [p.advance] at e
  intro t ht
  change EqOn (l.op (advance _ s.u) t) _ _
  rw [e ht]
  exact b.op hT hs (hm ht)

end Realizes

/-! ## Locality and translation of slices -/

section

variable [Tracks] [LawAPI] [EmitAPI]

namespace Voiced

lemma slice_pair (hs : Voiced τ T s) (h : τ.Basic) (ht : t ∈ T) :
    (τ.slice t s).pair = (τ.drem s).pair t :=
  LawAPI.slice_pair (toOne (hs.rem_two h)) ht

lemma slice_eq (hs : Voiced τ T s) (h : τ.Basic) (ht : t ∈ T) :
    (τ.slice t s).pair = s.u.pair t - (τ.dcusp s).pair t := by
  rw [hs.slice_pair h ht, eq_sub_iff_add_eq,
    ← (toOne (hs.rem_two h)).pair_add (toOne (hs.dcusp_class h)) ht, τ.drem_add]

lemma slice_shift (hs : Voiced τ T s) (h : τ.Basic) {T' : Set ℝ} {n : ℤ}
    (hm : MapsTo (· + n * τ.P) T' T)
    (hp : τ.Spool s.tape) (ht : t ∈ T') :
    τ.slice t (Song.shift τ.P n s) = τ.slice (t + n * τ.P) s := by
  have hc := (toOne (hs.rem_two h)).advance hm
  rw [← drem_shift h hp] at hc
  apply State.ext
  · rw [LawAPI.slice_pair hc ht, drem_shift h hp, pair_advance, hs.slice_pair h (hm ht)]
  · rw [LawAPI.slice_slots, LawAPI.slice_slots]
    rfl

end Voiced

omit [Tracks] [LawAPI] in
lemma drem_congr (h : τ.Basic) {s' : Song θ}
    (hr : s.rates = s'.rates) (hp : s.tape = s'.tape)
    (hu : EqOn s.u s'.u T) (hq : EqOn s.slots s'.slots T) :
    EqOn (τ.drem s) (τ.drem s') T := by
  intro t ht
  have e := dcusp_value h hr (by rw [tip_eq, uncurry_tx, uncurry_tx, hu ht]) (hq ht) hp
  exact congrArg₂ (· - ·) (hu ht) e

lemma slice_congr (h : τ.Basic) (hT : Span T) {s' : Song θ}
    (hs : Voiced τ T s) (hs' : Voiced τ T s') (hd : s.drive = s'.drive)
    (hu : EqOn s.u s'.u T) (hq : EqOn s.slots s'.slots T) (ht : t ∈ T) :
    τ.slice t s = τ.slice t s' := by
  apply State.ext
  · rw [hs.slice_pair h ht, hs'.slice_pair h ht]
    exact (toOne (hs.rem_two h)).pair_congr (toOne (hs'.rem_two h)) hT
      (drem_congr h (congrArg Drive.rates hd) (congrArg Drive.tape hd) hu hq) ht
  · rw [LawAPI.slice_slots, LawAPI.slice_slots, hq ht]

lemma silent (h : τ.Basic) (hs : τ.TuneOn fb T s) (hT : Span T)
    (hr : s.rates = 0) (hp : s.tape = 0)
    (hu : EqOn s.u 0 T) (hq : EqOn s.slots 0 T) (ht : t ∈ T) :
    τ.slice t s = 0 := by
  have e := drem_congr (s' := 0) h hr hp hu hq
  rw [map_zero] at e
  apply State.ext
  · rw [hs.voiced.slice_pair h ht,
      (toOne (hs.voiced.rem_two h)).pair_congr .zero hT e ht, pair_zero, map_zero]
  · rw [LawAPI.slice_slots, map_zero]
    exact hq ht

end

/-! ## Gluing two-period solutions to a global solution

A patch on two periods reads both the initial and the middle state (`patch`),
after translating the seam problem on the first period. By uniqueness two
adjacent patches agree on their overlap. Thus one gets a global solution,
agreeing even in a neighborhood of any seam with a solution regular there.
Then on each patch the equations hold by locality (`Realizes.congr`).
This argument doesn't require repeating the uniqueness proof on infinite
slabs or imposing growth conditions on the bilateral states. -/

section Through

omit [Engine] in
private lemma stitch {g : ℤ → ℝ} (hg : StrictMono g)
    (hc : ∀ t, ∃ i, t ∈ Ioo (g i) (g (i+2)))
    {α : Type} (f : ℤ → ℝ → α)
    (h : ∀ i, EqOn (f i) (f (i+1)) (Icc (g (i+1)) (g (i+2)))) :
    ∃ F : ℝ → α, ∀ i, EqOn F (f i) (Icc (g i) (g (i+2))) := by
  choose j hj using hc
  refine ⟨fun t => f (j t) t, fun i t ht => ?_⟩
  change f (j t) t = f i t
  generalize hjt : j t = k
  have hk := hj t
  rw [hjt] at hk
  have e := hg.lt_iff_lt.mp (hk.1.trans_le ht.2)
  have e' := hg.lt_iff_lt.mp (lt_of_le_of_lt ht.1 hk.2)
  rcases show k = i ∨ k = i+1 ∨ i = k+1 by omega with rfl|rfl|rfl
  · rfl
  · exact (h i ⟨hk.1.le, ht.2⟩).symm
  · exact h k ⟨ht.1, hk.2.le⟩

def stamp (τ : Take θ) (i : ℤ) : ℝ := i * τ.P

private lemma stamp_mono (h : τ.Basic) : StrictMono (stamp τ) :=
  fun _ _ e => mul_lt_mul_of_pos_right (Int.cast_lt.mpr e) h.pos

private lemma stamp_cover (h : τ.Basic) (t : ℝ) :
    ∃ i, t ∈ Ioo (stamp τ i) (stamp τ (i+2)) := by
  let i := ⌊t / τ.P⌋
  refine ⟨i-1, lt_of_lt_of_le (stamp_mono h (show i-1 < i by omega))
    ((le_div_iff₀ h.pos).mp (Int.floor_le _)), (div_lt_iff₀ h.pos).mp ?_⟩
  rw [show i-1+2 = i+1 by omega, Int.cast_add, Int.cast_one]
  exact Int.lt_floor_add_one _

variable [Tracks]

/-- Consequence of local Euler IVP uniqueness and reconstruction of
the Euler data from remainder data. -/
def Determined (τ : Take θ) : Prop :=
  ∀ {fb a z} {s : Song θ}, a < z → τ.Start fb a →
    τ.TuneOn fb (Icc a z) s → s.drive = 0 → τ.slice a s = 0 →
    EqOn s.u 0 (Icc a z) ∧ EqOn s.slots 0 (Icc a z)

variable [LawAPI]

lemma Determined.pair (q : Determined τ) (h : τ.Basic)
    {a z : ℝ} {s' : Song θ} (haz : a < z) (ha : τ.Start fb a)
    (hs : τ.TuneOn fb (Icc a z) s)
    (hs' : τ.TuneOn fb (Icc a z) s') (hd : s.drive = s'.drive)
    (hx : τ.slice a s = τ.slice a s') :
    EqOn s.u s'.u (Icc a z) ∧ EqOn s.slots s'.slots (Icc a z) := by
  have hs0 : τ.FlowOn fb (Icc a z) (s - s') :=
    Submodule.sub_mem _ (hs.flow h ha.stage) (hs'.flow h ha.stage)
  obtain ⟨hu, hq⟩ := q haz ha (hs0.tune h ha.stage)
    (by rw [map_sub, hd, sub_self]) (by rw [map_sub, hx, sub_self])
  exact ⟨fun _ ht => sub_eq_zero.mp (hu ht), fun _ ht => sub_eq_zero.mp (hq ht)⟩

variable [EmitAPI]

lemma Determined.step (q : Determined τ) (h : τ.Basic)
    (hs : τ.TuneOn true τ.slab s) :
    τ.slice τ.P s = τ.A (τ.slice 0 s) + τ.kick s.drive := by
  refine Take.step_eq ?_ (hs.flow h .zero)
  intro s hs hx hd
  have ht := hs.tune h .zero
  obtain ⟨hu, hq⟩ := q h.pos .zero ht hd hx
  exact silent h ht (.Icc h.pos) (by rw [Song.rates, hd, map_zero])
    (by rw [Song.tape, hd, map_zero]) hu hq ⟨h.pos.le, le_rfl⟩

variable [LocatorAPI] [RunAPI] {d : Drive} {x : ℤ → State θ}

def interval (τ : Take θ) (i : ℤ) := Icc (stamp τ i) (stamp τ (i+2))

private lemma patch (b : Realizes τ true l) (q : Determined τ)
    (hp : τ.Spool d.tape) (i : ℤ)
    (hx : x (i+1) = τ.A (x i) + τ.kick (Drive.shift τ.P i d))
    (hs : τ.TuneOn true (Icc 0 (2 * τ.P)) s)
    (hd : s.drive = Drive.shift τ.P i d) (hi : τ.slice 0 s = x i) :
    ∃ s, τ.TuneOn true (interval τ i) s ∧ s.drive = d ∧
      τ.slice (stamp τ i) s = x i ∧ τ.slice (stamp τ (i+1)) s = x (i+1) := by
  have hm : MapsTo (· + ((-i : ℤ) : ℝ) * τ.P) (interval τ i) (Icc 0 (2 * τ.P)) := by
    simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    exact fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (ht.2.trans_eq (by
      rw [stamp, Int.cast_add, Int.cast_ofNat, add_mul, add_comm]))⟩
  have hg := stamp_mono b.basic
  have hs' := hs.mono (Icc_subset_Icc le_rfl (show τ.P ≤ 2 * τ.P from
    le_mul_of_one_le_left b.basic.pos.le (by norm_num)))
  have hp' : τ.Spool s.tape := by
    rw [Song.tape, hd]
    exact hp.shift i
  have hT : τ.StageOn true (interval τ i) := (Take.Start.period_mul b.basic i).stage
  refine ⟨_, b.shift .zero hs hT hm, ?_, ?_, ?_⟩
  · change Drive.shift τ.P (-i) s.drive = _
    rw [hd, Drive.shift_shift, neg_add_cancel, Drive.shift_zero]
  · have ht : stamp τ i ∈ interval τ i := ⟨le_rfl, (hg (by omega)).le⟩
    rw [hs.voiced.slice_shift b.basic hm hp' ht, stamp, Int.cast_neg, neg_mul,
      add_neg_cancel, hi]
  · have ht : stamp τ (i+1) ∈ interval τ i := ⟨(hg (by omega)).le, (hg (by omega)).le⟩
    have e : stamp τ (i+1) + ((-i : ℤ) : ℝ) * τ.P = τ.P := by
      rw [stamp, ← add_mul, ← Int.cast_add, show i+1+ -i = 1 by omega, Int.cast_one, one_mul]
    rw [hs.voiced.slice_shift b.basic hm hp' ht, e, q.step b.basic hs', hi, hd, hx]

private lemma all (b : Realizes τ true l) (q : Determined τ)
    (f : ℤ → Song θ)
    (hf : ∀ i, τ.TuneOn true (interval τ i) (f i))
    (hd : ∀ i, (f i).drive = d)
    (hx : ∀ i, τ.slice (stamp τ i) (f i) = x i)
    (hx' : ∀ i, τ.slice (stamp τ (i+1)) (f i) = x (i+1)) :
    ∃ s, τ.Flows s ∧ s.drive = d ∧ τ.slices s = x := by
  have hg := stamp_mono b.basic
  have hc := stamp_cover b.basic
  have ha (i : ℤ) : τ.Start true (stamp τ i) := Take.Start.period_mul b.basic _
  have ht (i : ℤ) : stamp τ i < stamp τ (i+2) := hg (by omega)
  have hp (i : ℤ) : EqOn (f i).u (f (i+1)).u (Icc (stamp τ (i+1)) (stamp τ (i+2))) ∧
      EqOn (f i).slots (f (i+1)).slots (Icc (stamp τ (i+1)) (stamp τ (i+2))) :=
    q.pair b.basic (hg (by omega)) (ha _)
      ((hf i).mono (Icc_subset_Icc (hg (by omega)).le le_rfl))
      ((hf _).mono (Icc_subset_Icc le_rfl (hg (by omega)).le))
      ((hd i).trans (hd _).symm) ((hx' i).trans (hx _).symm)
  obtain ⟨u, eu⟩ := stitch hg hc (fun i => (f i).u) fun i => (hp i).1
  obtain ⟨w, ew⟩ := stitch hg hc (fun i => (f i).slots) fun i => (hp i).2
  let s := Song.mk d (Body.mk u w)
  have hu : s.u.Class (θ.xt / 100) univ := by
    intro t _ x
    obtain ⟨i, ht⟩ := hc t
    refine ((hf i).smooth t (Ioo_subset_Icc_self ht) x).congr_of_eventuallyEq ?_
    have ha : Tendsto (fun z => z 0) (𝓝 (tx t x)) (𝓝 t) := by
      simpa only [tx_zero] using (continuous_apply (0 : Fin 4)).tendsto (tx t x)
    exact (ha.eventually_mem (Icc_mem_nhds ht.1 ht.2)).mono fun z hz =>
      congrFun (eu i hz) _
  have hw : s.tip.QClass 2 univ := by
    intro t _
    obtain ⟨i, ht⟩ := hc t
    exact ((hf i).slots t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun _ hz => ew i hz)
  have hs (i) : τ.TuneOn true (interval τ i) s :=
    b.congr (ha i).stage (hf i) (.Icc (ht i))
      (hu.mono (subset_univ _)) (hw.mono (subset_univ _))
      (hd i).symm (eu i) (ew i)
  have hpw (t) : τ.TuneOn true {t} s :=
    let ⟨i, ht⟩ := hc t
    (hs i).mono (singleton_subset_iff.mpr (Ioo_subset_Icc_self ht))
  have h : τ.TuneOn true univ s :=
    ⟨hu, fun t _ => (hpw t).per _ rfl, fun t _ => (hpw t).fits _ rfl,
      hw, fun t _ => (hpw t).law _ rfl, fun t _ => (hpw t).eqn _ rfl⟩
  refine ⟨s, h.flow b.basic .univ, rfl, funext fun i => ?_⟩
  exact (slice_congr b.basic (.Icc (ht i)) (hs i).voiced (hf i).voiced
    (hd i).symm (eu i) (ew i) ⟨le_rfl, (ht i).le⟩).trans (hx i)

/-- Cauchy problem with given remainder data. -/
def IVP (τ : Take θ) (fb : Bool) (a z j R : ℝ) : Prop :=
  ∀ {d x}, (τ.vol j (Icc a z) R).mem d → (stGauge θ j).mem x →
    ∃ s, τ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ τ.slice a s = x

lemma through (b : Realizes τ true l) (q : Determined τ)
    {j : ℝ} (ivp : ∀ R > 0, IVP τ true 0 (2 * τ.P) j R)
    (hd : τ.Admit j d) (hx : ∀ i, (stGauge θ j).mem (x i))
    (he : ∀ i, x (i+1) = τ.A (x i) + τ.kick (Drive.shift τ.P i d)) :
    ∃ s, τ.Flows s ∧ s.drive = d ∧ τ.slices s = x := by
  have p (i) : ∃ s, τ.TuneOn true (interval τ i) s ∧ s.drive = d ∧
      τ.slice (stamp τ i) s = x i ∧ τ.slice (stamp τ (i+1)) s = x (i+1) := by
    have hp := hd.spool
    obtain ⟨R, hR, he'⟩ := hd
    obtain ⟨_, hm⟩ := he' i
    obtain ⟨_, hs, hd, hx⟩ := ivp R hR ⟨_, volume_restrict hm
      (Icc_subset_Icc (neg_nonpos.mpr b.basic.pos.le) le_rfl)⟩ (hx i)
    exact patch b q hp i (he i) (hs.tune b.basic .zero) hd hx
  choose f hf hd hx hx' using p
  exact all b q f hf hd hx hx'

end Through

/-! ## Machines from the studio -/

def euler (τ : Take θ) (p : Props) (fb : Bool) : Machine SymIx :=
  if fb then τ.real p else (τ.real p).free

omit [Engine] in
lemma euler_actual (τ : Take θ) (p : Props) (fb : Bool) :
    (euler τ p fb).choice = .actual := by
  cases fb <;> rfl

/-- The studio and props suffice for the chamber machines. -/
structure Backend (τ : Take θ) (p : Props) : Prop where
  basic : τ.Basic
  clip : Ready p.γ ki τ.u

namespace Backend

variable {p : Props}

omit [Engine] in
lemma align {a : ℝ} (ha : τ.Start fb a) : (euler τ p fb).Aligned a := by
  cases fb
  · exact Machine.free_aligned
  · exact fun _ => ha rfl

variable [CabinetAPI]

lemma from_basic (h : τ.Basic) : ∃ p : Props, Backend τ p :=
  let ⟨γ, hg⟩ := h.ready_eventually.exists
  ⟨⟨γ, 0, 1, 0⟩, h, hg⟩

lemma op (b : Backend τ p) : Almanac.Operational τ p :=
  CabinetAPI.operational (b.basic.of_le le_top) b.clip

lemma deck (b : Backend τ p) : Deck τ fb (euler τ p fb) := by
  have h := b.op.real.of_le le_rfl b.op.real.reg
  cases fb
  · exact ⟨h.free, b.op.period_real.free, align, fun _ => rfl⟩
  · exact ⟨h, b.op.period_real, align, by simp⟩

lemma para (b : Backend τ p) : Deck τ fb (τ.mach p) where
  low := b.op.para.of_le le_rfl b.op.para.reg
  period := b.op.period_para
  align _ := (τ.mach_para p).2.aligned
  free _ := (τ.mach_para p).2

variable [RunAPI]

lemma clip_op (b : Backend τ p) (hT : τ.StageOn fb T) (hv : v.Class 2 T) :
    EqOn (τ.clinF p fb v) ((euler τ p fb).op v) T := by
  refine EqOn.trans ?_ (b.deck.ready.op_eq (b.deck.window hT) hv).symm
  cases fb
  · exact fun _ _ => congrFun (τ.free_raw p v).symm _
  · exact fun _ _ => congrFun (τ.real_raw p v).symm _

lemma realizes (b : Backend τ p) : Realizes τ fb (euler τ p fb) where
  toDeck := b.deck
  basic := b.basic
  eqn hT _ hv t ht := by
    rw [← b.clip_op hT hv ht]
    exact ((CabinetAPI.match_clip b.basic.studio b.clip).clinF _ _ _).symm

end Backend

/-! ## The canonical representative of the cusp and the remainder -/

variable [PanelAPI] [FlowAPI] [EmitAPI]

omit [Engine] [PanelAPI] [FlowAPI] [EmitAPI] in
private lemma compact_piece (h : Span T) (ht : t ∈ T) :
    ∃ K ⊆ T, t ∈ K ∧ IsCompact K ∧ Span K := by
  obtain ⟨z, hz, hn⟩ := h.nontrivial.exists_ne t
  rcases hn.lt_or_gt with l|l
  · exact ⟨Icc z t, h.convex.ordConnected.out hz ht, ⟨l.le, le_rfl⟩,
      isCompact_Icc, .Icc l⟩
  · exact ⟨Icc t z, h.convex.ordConnected.out ht hz, ⟨le_rfl, l.le⟩,
      isCompact_Icc, .Icc l⟩

lemma Voiced.dcusp_fits (hs : Voiced τ T s) (h : τ.Basic) (hT : Span T) :
    shopI.FitsOn T (τ.dcusp s) := by
  obtain ⟨u, he, hc, _⟩ := hs.replace_dcusp h hT
  have hc8 := hc.of_le (show 8 ≤ _ from le_trans (by decide) spine_min)
  have hc1 := hc8.of_le (show 1 ≤ 8 by decide)
  have hf := dcusp_foot (T := T) h s
  apply fits_congr hT hc1 (toOne (hs.dcusp_class h)) _ he
  intro t ht
  obtain ⟨K, hK, ht, hKc, hKs⟩ := compact_piece hT ht
  have hp : u.Per K := by
    intro t ht
    rw [he (hK ht)]
    exact hf.per _ (hK ht)
  refine PanelAPI.fitsOnI hKs ((hc8.mono hK).mem_iso_compact hp hKs hKc) hp
    (hc1.mono hK) ?_ t ht
  intro z hz x hx hr
  rw [he (hK hz)]
  apply hf.small _ (hK hz) _ ((mem_cube.mp hx).trans (by norm_num))
  intro hf
  exact ((h.foot _ (mem_univ _) _ hf).1.trans (by norm_num : (0.12 : ℝ) < 0.132)).not_gt hr

lemma drem_fits (hs : τ.TuneOn fb T s) (h : τ.Basic) (hT : Span T) :
    shopI.FitsOn T (τ.drem s) :=
  fits_sub (toOne (hs.voiced.two h)) (toOne (hs.voiced.dcusp_class h))
    hs.fits (hs.voiced.dcusp_fits h hT)

section

attribute [local instance] tracks

theorem lawAPI [RunAPI] [CabinetAPI] : @LawAPI _ tracks where
  st_iff := .rfl
  flow_iff h hT :=
    let ⟨_, b⟩ := Backend.from_basic h
    b.realizes.span hT
  drem_class h hs _ := toOne (hs.voiced.rem_two h)
  drem_fits h hs _ := drem_fits hs h
  slice_slots _ _ _ := rfl
  slice_pair hs ht := hs.trace_eq ht

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Slab.lawAPI

end Slab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
