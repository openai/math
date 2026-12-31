module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Display
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Fades
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-! # Construction through focus -/

/-!
## Launch geometry

Two rides:

* `leg`, the regular WKB on the lanes in each end overlap, and
on the outgoing side until the end of the chamber.
* `span`, WKB for the *integrand* throughout the short region.

All are run in both directions from their cut times. These also
identify the central-ray transport law chosen in advance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser.Ray Bichar Lamp Current

structure Layout (ι : Type) where
  L : Lamp
  P : L.Plan
  l : V 4 → LC ι ℝ

variable {ι : Type}

namespace Layout

variable (d : Layout ι)

def crossing : Crossing ι := ⟨d.L.f, d.L.D, d.l, d.L.h⟩

variable [Fintype ι]

structure Good (ε : ℝ) : Prop where
  v : d.P.Valid ε
  smooth : ∀ x ∈ d.L.D, ContDiffAt ℝ ∞ d.l x
  principal : ∀ x ∈ d.L.D, ∃ c : ℝ, c ≠ 0 ∧ (d.l x).a = c • (d.L.f.g x)⁻¹

def leg (s : Half) (I : Set ℝ) : Ride (V 4) ι :=
  ⟨d.P.lane s I, flat, d.L.ψ, d.l, fun x => x 0 - d.P.cut s,
    fun x t => d.L.f.place 0 (d.L.f.label x) (t + d.P.cut s)⟩

def span : Ride (V 4 × V 4) ι :=
  ⟨d.P.tube, front, d.P.p.φ, d.l ∘ Prod.fst, fun q => q.1 0 - d.P.s,
    fun q t => d.L.path (t+d.P.s) (d.P.address q)⟩

def port (s : Half) : Bench :=
  ⟨d.P.lane s (d.P.window s), d.P.p.φ, d.L.ψ, d.L.sectionTag, d.P.S s⟩

def center := d.L.f.place 0 0
def tag := d.L.tag 0
def left := d.center d.P.s
def right := d.center d.P.t

namespace Good

variable {d} {ε} (h : d.Good ε)
include h

omit h in
private lemma symbol (a : Mat 4 4) (ξ : V 4) : symb a ξ = ξ ⬝ᵥ (a *ᵥ ξ) := by
  simp only [symb, boxJet, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [mul_left_comm]

private lemma test {x : V 4} (hx : x ∈ d.L.D) {p : V 3}
    (hp : p ≠ 0) (hs : Sliced (d.L.f.g x))
    {b : ℝ} (hb : b ≠ 0) {ξ} (eq : ξ = b • wav (d.L.f.g x) p) :
    (d.l x).tc ξ ≠ 0 ∧ symb (d.l x).a ξ = 0 ∧
    (d.l x).vel ξ = tang (d.L.f.g x) p := by
  obtain ⟨c,hc,e⟩ := h.principal x hx
  have s : (d.l x).a.IsSymm := by rw [e]; exact hs.isSymm.inv.smul _
  let m := c * (b * aff (d.L.f.g x) p)
  have hm : -2*m ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hc
    (mul_ne_zero hb (aff_neg hs hp).ne))
  have mul : (d.l x).a *ᵥ ξ = m • tang (d.L.f.g x) p := by
    rw [eq,e, Matrix.smul_mulVec, Matrix.mulVec_smul, raise_wav hs hp, smul_smul b, smul_smul]
  have tv : (d.l x).vec ξ = (-2*m) • tang (d.L.f.g x) p := by
    rw [LC.vec_eq _ s, mul, smul_smul]
  have tc : (d.l x).tc ξ = -2*m := by simp [LC.tc,tv]
  rw [LC.vel, tv, tc, inv_smul_smul₀ hm]
  refine ⟨hm, ?_, rfl⟩
  rw [symbol, mul, eq, smul_dotProduct, dotProduct_smul, wav_tang hs hp, smul_zero, smul_zero]

variable {s : Half} {I : Set ℝ}

lemma leg_ray {a t} (hp : d.L.f.Pass 0 s a t)
    (hx : d.L.f.place 0 a t ∈ d.P.lane s I) :
    let x := d.L.f.place 0 a t
    ContDiffAt ℝ ∞ d.L.ψ x ∧
    (d.leg s I).tc x ≠ 0 ∧
    symb (d.l x).a (grad d.L.ψ x) = 0 ∧
    HasDerivAt (d.L.f.place 0 a) ((d.leg s I).vel x) t := by
  intro x
  obtain ⟨c,r⟩ := h.v.regular hx.2.2
  refine ⟨c.comp x (h.v.ok.base.smoothD.phase hp.on.lanes hx.1.1), ?_⟩
  have k := h.v.ok.grad_lane hx.1.1 hp.on.lanes c
  rw [h.v.ok.base.k_fly hp.on, Fleet.place_time] at k
  have g := hp.through.lives.finish
  obtain ⟨tc,sy,v⟩ := h.test hx.1.1 g.2 g.1.sliced r k
  refine ⟨tc, sy, ?_⟩
  change (d.leg s I).vel x = _ at v
  rw [v]
  exact hp.through.lives.base_deriv

lemma leg_self {x} (hx : x ∈ d.P.lane s I) :
    ContDiffAt ℝ ∞ d.L.ψ x ∧
    (d.leg s I).tc x ≠ 0 ∧
    symb (d.l x).a (grad d.L.ψ x) = 0 := by
  have a : d.L.f.On .. := hx.2.1
  rw [← a.eq]
  obtain ⟨p,q,r,-⟩ := h.leg_ray a.toPass (I := I) (by rw [a.eq]; exact hx)
  exact ⟨p,q,r⟩

omit h in
lemma shift {x t k : ℝ} (ht : t ∈ uIcc 0 (x-k)) : t+k ∈ uIcc k x := by
  rw [mem_uIcc] at *
  rcases ht with h | h
  · exact .inl ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · exact .inr ⟨by linarith only [h.1], by linarith only [h.2]⟩

private def time : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

lemma leg_runs (hi : d.P.Zone s I) : (d.leg s I).Runs := by
  intro n
  refine ⟨h.v.lane_open hi, fun _ hx => (h.leg_self hx).1.of_le (WithTop.coe_le_coe.mpr le_top),
    fun _ hx => (h.smooth _ hx.1.1).of_le (WithTop.coe_le_coe.mpr le_top),
    fun _ _ => time.contDiff.contDiffAt.sub contDiffAt_const,
    fun _ hx => (h.leg_self hx).2.1, fun _ hx => (h.leg_self hx).2.2, ?_, ?_, ?_⟩
  · intro x hx
    have dh : HasFDerivAt (d.leg s I).age time x := time.hasFDerivAt.sub_const _
    rw [dh.fderiv]
    exact LC.vel_zero _ _ (h.leg_self hx).2.1
  · intro x hx
    change d.L.f.place _ _ (x 0 - d.P.cut s + d.P.cut s) = x
    rw [sub_add_cancel]
    exact hx.2.1.eq
  · intro x hx t ht
    obtain ⟨hp,hx⟩ := h.v.follow hi hx (shift ht)
    exact ⟨hx,(HasDerivAt.comp_add_const _ _ (h.leg_ray hp hx).2.2.2).hasDerivWithinAt⟩

lemma port_set (s) : (d.port s).SetUp where
  op := h.v.lane_open (.endcap s)
  station x hx := by
    have a : d.L.f.On .. := hx.2.1
    rw [← a.eq]
    exact (h.v.port hx.2.2 hx.1.2).2.2.2

omit h [Fintype ι] in
lemma slice_cov {q} (hq : q ∈ d.P.tube) :
    jCov (fun x => d.P.p.φ (x,q.2)) q.1 = d.span.cov q :=
  front.cov_realize (g := fun x => (x,q.2))
    ((d.P.p.phase_cd hq.2.1).of_le (by decide)) (fun x => front_d x _)

lemma span_ray {b t} (ht : t ∈ d.P.short) (hb : b ∈ d.P.room) :
    let q := d.L.path t b
    d.span.tc q ≠ 0 ∧ symb (d.l q.1).a (d.span.cov q).1 = 0 ∧
    HasDerivAt (fun t => d.L.path t b) (d.span.vel q) t := by
  intro q
  have hz := (h.v.safe ht hb).1
  have g := d.P.p.good _ hz
  have r := g.through.lives.finish
  have k : (d.span.cov q).1 = d.L.factor (start t b) • d.L.final (start t b) := by
    rw [← slice_cov (h.v.in_tube ht hb)]
    exact d.P.p.grad_x hz
  obtain ⟨p,sy,v⟩ := h.test g.through.finish r.2 r.1.sliced g.nonzero k
  refine ⟨p,sy,?_⟩
  change HasDerivAt _ (front ((d.l q.1).vel _)) _
  change (d.l q.1).vel (d.span.cov q).1 = _ at v
  rw [v]
  have e : (fun u => d.L.path u b) = fun u =>
      (event d.L.f.g (d.L.axis (b.2 0) 0) (d.L.launch (start t b)) u,b.2) := by
    funext u
    simp [path,feed,start,launch]
  rw [e]
  exact g.through.lives.base_deriv.prodMk (hasDerivAt_const t b.2)

open Lamp.Plan.Valid

lemma span_self {q} (hq : q ∈ d.P.tube) :
    d.span.tc q ≠ 0 ∧ symb (d.l q.1).a (d.span.cov q).1 = 0 := by
  rw [← waypoint hq]
  obtain ⟨p,k,-⟩ := h.span_ray hq.1 hq.2.2
  exact ⟨p,k⟩

private def hand : V 4 × V 4 →L[ℝ] ℝ := time.comp (ContinuousLinearMap.fst ℝ _ _)

lemma span_time {q} (hq : q ∈ d.P.tube) {t} (ht : t ∈ uIcc 0 (d.span.age q)) :
    t+d.P.s ∈ d.P.short :=
  ordConnected_Ioo.uIcc_subset (h.v.window_short (h.v.cut .back)) hq.1 (shift ht)

lemma span_runs : d.span.Runs := by
  intro n
  refine ⟨h.v.tube_open, fun _ hx =>
    (d.P.p.phase_cd hx.2.1).of_le (WithTop.coe_le_coe.mpr le_top), ?_,
    fun _ _ => hand.contDiff.contDiffAt.sub contDiffAt_const,
    fun _ hx => (h.span_self hx).1, fun _ hx => (h.span_self hx).2, ?_, ?_, ?_⟩
  · intro x hx
    exact ((h.smooth _ (h.v.tube_data hx).1).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      x contDiffAt_fst
  · intro x hx
    have dh : HasFDerivAt d.span.age hand x := hand.hasFDerivAt.sub_const _
    rw [dh.fderiv]
    exact LC.vel_zero _ _ (h.span_self hx).1
  · intro x hx
    change d.L.path (x.1 0 - d.P.s + d.P.s) _ = x
    rw [sub_add_cancel]
    exact waypoint hx
  · intro x hx t ht
    have tm := h.span_time hx ht
    exact ⟨h.v.in_tube tm hx.2.2,
      (HasDerivAt.comp_add_const _ _ (h.span_ray tm hx.2.2).2.2).hasDerivWithinAt⟩

variable [DecidableEq ι]

lemma span_quiet : d.span.c.Quiet {q ∈ d.P.tube | ¬ d.P.Bead q} where
  op := isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (h.v.tube_open.mem_nhds hx.1) (h.v.off_bead hx.1.1 hx.2)
  sub := fun _ hx => hx.1
  track x hx t ht := by
    have tm := h.span_time hx.1 ht
    have hb := hx.1.2.2
    refine ⟨h.v.in_tube tm hb, ?_⟩
    intro e
    apply hx.2
    refine ⟨hx.1.2.1,?_⟩
    have b : d.P.address (d.L.path (t+d.P.s) (d.P.address x)) ∈ d.P.core := e.2
    rwa [h.v.address tm hb] at b

lemma leg_quiet (hi : d.P.Zone s I) :
    (d.leg s I).c.Quiet {x ∈ d.P.lane s I | ¬ d.L.Mark s d.P.aperture x} where
  op := isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem ((h.v.lane_open hi).mem_nhds hx.1) (h.v.off hi hx.1.1 le_rfl hx.2)
  sub := fun _ hx => hx.1
  track x hx t ht := by
    obtain ⟨p,z⟩ := h.v.follow hi hx.1 (shift ht)
    refine ⟨z, fun e => hx.2 ⟨_,hx.1.2.1,?_⟩⟩
    rw [← h.v.ok.base.on_label p.on]
    exact (h.v.ok.mark_iff.mp e).2

end Good

variable [DecidableEq ι]

private theorem follow_slice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {r : Ride X ι} (h : r.Runs) (p : X →L[ℝ] V 4) (a : V 4 → X)
    (hp : ∀ v, p (r.P v) = v)
    (pa : ∀ y, p (a y) = y)
    (ca : ContDiff ℝ 2 a)
    (da : ∀ y, HasFDerivAt a r.P y)
    (u : ∀ x ∈ r.U, p x ∈ d.L.D)
    (l : ∀ x, d.l (p x) = r.l x)
    {x} (hx : x ∈ r.U)
    (ax : ∀ t ∈ uIcc 0 (r.age x), a (p (r.track x t)) = r.track x t) :
    let φ := r.φ ∘ a
    Follows d.L.D d.l (p (r.track x 0)) (grad φ (p (r.track x 0)))
      (p x) (grad φ (p x)) (r.c.frame x) := by
  intro φ
  have hr := h 0
  have hl := h.live
  have cd (y) (hy : y ∈ r.U) : ContDiffAt ℝ 2 r.φ y := hr.φ y hy
  have cov (y) (hy : a y ∈ r.U) : jCov φ y = r.cov (a y) := r.P.cov_realize (cd _ hy) da
  have eq (t) (ht : t ∈ uIcc 0 (r.age x)) :
      a (p (r.c.ray x t)) = r.c.ray x t := by
    rw [hl.matches_track hx ht]
    exact ax t ht
  have here : r.c.ray x (r.age x) = x := by
    erw [hl.matches_track hx right_mem_uIcc]
    exact hl.here x hx
  have mem t (ht : t ∈ uIcc 0 (r.age x)) : r.c.ray x t ∈ r.U :=
    hl.mem (hl.segment hx ht)
  have ay t ht : a (p (r.c.ray x t)) ∈ r.U := (eq t ht).symm ▸ mem t ht
  have cv t (ht : t ∈ uIcc 0 (r.age x)) : jCov φ (p (r.c.ray x t)) = r.cov (r.c.ray x t) := by rw [cov _ (ay t ht), eq t ht]
  suffices Follows d.L.D d.l (p (r.c.ray x 0)) (grad φ (p (r.c.ray x 0)))
    (p (r.c.ray x (r.age x))) (grad φ (p (r.c.ray x (r.age x)))) (r.c.frame (r.c.ray x (r.age x))) by
    rwa [here, hl.matches_track hx left_mem_uIcc] at this
  refine .along 0 (r.age x) (fun t => p (r.c.ray x t)) φ (fun t => r.c.frame (r.c.ray x t))
    (fun t ht => ?_) (fun t ht => ?_) ?_ (fun t ht => ?_)
  · rw [l]
    refine ⟨u _ (mem t ht), (cd _ (ay t ht)).comp _ ca.contDiffAt, ?_, ?_⟩
    · filter_upwards [ca.continuous.continuousAt.eventually_mem (hr.open'.mem_nhds (ay t ht))]
        with y hy
      have e : d.l y = r.l (a y) := by rw [← l,pa]
      rw [e, show grad φ y = _ from congrArg Prod.fst (cov y hy)]
      exact hr.eik _ hy
    · rw [show grad φ _ = _ from congrArg Prod.fst (cv t ht)]
      exact hr.tc _ (mem t ht)
  · rw [l, show grad φ _ = _ from congrArg Prod.fst (cv t ht)]
    rw [← hp ((r.l _).vel _)]
    exact p.hasFDerivAt.comp_hasDerivAt t (hl.deriv (hl.segment hx ht))
  · rw [hl.frame_eq (hl.start hx)]
    exact Micro.ampAlong_self _ _
  · rw [l, cv t ht]
    exact (hl.frame_deriv (hl.segment hx ht)).hasDerivWithinAt

def late := d.leg .out d.P.long

def entry := (d.port .back).factor d.left
def exit := (d.port .out).factor d.right
def focusMap := d.span.c.frame (d.right,d.tag)
def outMap (τ : ℝ) := d.late.c.frame (d.center τ)

def plan : d.crossing.Plan where
  s := d.P.s
  t := d.P.t
  δ := d.P.δ
  agree := d.P.δ / 4
  width := d.P.seed
  aperture := d.P.aperture
  scale _ := d.exit * d.entry⁻¹
  map τ := d.outMap τ * d.focusMap

namespace Good

variable {d} {ε} (h : d.Good ε)
include h

section
omit [DecidableEq ι]

lemma at_center (s) :
    d.L.f.Pass 0 s 0 (d.P.cut s) ∧
    d.center (d.P.cut s) ∈ (d.port s).U ∧
    (d.port s).p (d.center (d.P.cut s)) = d.tag ∧
    grad (fun y => d.P.p.φ (y,d.tag)) (d.center (d.P.cut s)) =
      grad d.L.ψ (d.center (d.P.cut s)) := by
  have ht := h.v.cut s
  have hp := (h.v.port h.v.zero ht).1
  exact ⟨hp, h.v.in_window h.v.zero ht (.endcap s),
    congrArg d.L.tag (h.v.ok.base.on_label hp.on),
    h.v.ok.grad_spoke _ hp (h.v.safe (h.v.window_short ht) (h.v.core_sub h.v.focus)).1⟩

lemma across_tube : (d.right,d.tag) ∈ d.P.tube := by
  have m := h.v.in_tube (h.v.window_short (h.v.cut .out)) (h.v.core_sub h.v.focus)
  rwa [focus_path] at m

lemma across_track (t) :
    d.span.track (d.right,d.tag) t = (d.center (t+d.P.s),d.tag) := by
  have e := h.v.address (h.v.window_short (h.v.cut .out)) (h.v.core_sub h.v.focus)
  rw [focus_path] at e
  change d.P.address (d.right,d.tag) = _ at e
  change d.L.path _ (d.P.address _) = _
  rw [e]
  exact focus_path _ _

lemma across_foot : d.span.track (d.right,d.tag) 0 = (d.left,d.tag) := by
  rw [h.across_track,zero_add]
  rfl

lemma late_foot {τ} (hp : d.L.f.Pass 0 .out 0 τ) : d.late.track (d.center τ) 0 = d.right := by
  have e : d.L.f.label (d.center τ) = 0 := h.v.ok.base.on_label hp.on
  change d.L.f.place _ (d.L.f.label (d.center τ)) (0+d.P.cut .out) = _
  rw [zero_add,e]
  rfl

end

lemma late_target : d.plan.endRegion ⊆ d.L.slab d.P.long :=
  fun _ hx => ⟨hx.1, (sub_lt_self d.P.t h.v.δ_pos).trans_le hx.2⟩

lemma late_center {τ} (hp : d.L.f.Pass 0 .out 0 τ) (ht : d.center τ ∈ d.plan.endRegion) :
    d.center τ ∈ d.late.U :=
  h.v.lane_of_mark (h.late_target ht)
    ⟨0,hp.on,by rw [size_zero]; exact h.v.pos.le⟩

omit [DecidableEq ι] in
lemma late_runs : d.late.Runs := h.leg_runs .late

lemma across :
    Follows d.L.D d.l d.left (grad d.L.ψ d.left) d.right (grad d.L.ψ d.right) d.focusMap := by
  have f := d.follow_slice h.span_runs (ContinuousLinearMap.fst ℝ _ _) (fun x => (x,d.tag))
    (fun _ => rfl) (fun _ => rfl) (contDiff_id.prodMk contDiff_const) (fun x => front_d _ _)
    (fun _ hx => (h.v.tube_data hx).1) (fun _ => rfl)
    h.across_tube (fun t _ => by rw [h.across_track]; rfl)
  dsimp only at f
  rw [h.across_foot] at f
  have ml : grad (fun y => d.P.p.φ (y,d.tag)) d.left = grad d.L.ψ d.left :=
    (h.at_center .back).2.2.2
  have mr : grad (fun y => d.P.p.φ (y,d.tag)) d.right = grad d.L.ψ d.right :=
    (h.at_center .out).2.2.2
  rw [← ml, ← mr]
  exact f

lemma onward {τ} (hp : d.L.f.Pass 0 .out 0 τ) (ht : d.center τ ∈ d.plan.endRegion) :
    Follows d.L.D d.l d.right (grad d.L.ψ d.right)
      (d.center τ) (grad d.L.ψ (d.center τ)) (d.outMap τ) := by
  have f := d.follow_slice h.late_runs (ContinuousLinearMap.id ℝ _) id
    (fun _ => rfl) (fun _ => rfl) contDiff_id (fun x => hasFDerivAt_id _)
    (fun _ hx => hx.1.1) (fun _ => rfl) (h.late_center hp ht) (fun _ _ => rfl)
  dsimp only at f
  rw [h.late_foot hp] at f
  exact f

lemma valid : d.plan.Valid ε where
  s_mem := h.v.s_mem
  t_mem := h.v.t_mem
  agree_pos := div_pos h.v.δ_pos (by norm_num)
  agree_le := div_le_self h.v.δ_pos.le (by norm_num)
  width_pos := h.v.seed_pos
  aperture_pos := h.v.pos
  narrow := h.v.seed_le.trans_lt (h.v.twice.trans h.v.width)
  small := h.v.twice.trans h.v.width
  gap ha := by
    have k := h.v.clock (ha.trans_lt (max_lt (h.v.seed_le.trans_lt h.v.twice) h.v.twice))
    exact ⟨k.1,k.2.trans (sub_lt_self _ h.v.δ_pos)⟩
  scale_ne _ _ _ := mul_ne_zero (Bench.ne _ _) (inv_ne_zero (Bench.ne _ _))
  follows _ hp ht := h.across.trans (h.onward hp ht)

end Good

end Layout

lemma layout_exists [Fintype ι] {c : Crossing ι} (hc : c.OK) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Layout ι, d.crossing = c ∧ d.Good ε := by
  let L : Lamp := ⟨c.f,c.D,c.h⟩
  have ok : L.OK := ⟨hc.fleet,hc.phase⟩
  obtain ⟨P,v⟩ := ok.plan he
  exact ⟨⟨L,P,c.l⟩, rfl, v,
    fun _ hx => hc.l.contDiffAt (hc.fleet.openD.mem_nhds hx), hc.principal⟩

end

/-!
## Lighting the prism

A `Panel` extends a regular ride by a silence region. It solves
on the full domain, still with the support control. We use the
same solver for primary waves and variations: the residual target
can come from an auxiliary wave at amplitude cost reduced by K.
(This can be zero; or, for variations, the primary wave.)

To launch the span ride we use a pilot display: cutoff amplitude
displayed at an input slice. Its endpoint symbol is nonzero in the
narrow lane by stationary phase. Dividing the input amplitude
by this pilot symbol leads to exact agreement on the cut.
-/

section
open scoped Ultra.Auction

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser.Ray Lamp Current

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype ι] [DecidableEq ι]

def Shaded (S : Set X) (m : X → Prop) (u : Hy (SectionC X ι)) :=
  Ev (∀ x ∈ S, u x ≠ 0 → m x)

structure LitWave (S : Set X) (m : X → Prop) (φ : X → ℝ) (B : Hy ℝ)
    (u : Hy (SectionC X ι)) : Prop where
  support : Shaded S m u
  amp : Amp S B (demod φ u)

structure Panel (r : Ride X ι) (S : Set X) (m : X → Prop) : Prop where
  runs : r.Runs
  op : IsOpen S
  sub : r.U ⊆ S
  lit {x} : x ∈ S → m x → x ∈ r.U
  off {x} : x ∈ S → ¬ m x → ∀ᶠ y in 𝓝 x, ¬ m y
  quiet : r.c.Quiet {x ∈ r.U | ¬ m x}

variable {r : Ride X ι} {S : Set X} {m : X → Prop} {φ : X → ℝ}
  {B B' : Hy ℝ} {u v : Hy (SectionC X ι)}

omit [DecidableEq ι] in
lemma LitWave.zero : LitWave (ι := ι) S m φ B (fun _ => 0) :=
  ⟨Ev.of_forall fun _ _ hn => (hn rfl).elim,
    Amp.zero.congr (fun _ _ => .of_forall (smul_zero _))⟩

omit [DecidableEq ι] in
lemma LitWave.mono (hu : LitWave S m φ B u) (hb : B ≲ B') : LitWave S m φ B' u :=
  ⟨hu.support, hu.amp.mono hb⟩

namespace Panel

variable (p : Panel r S m)
include p

lemma zero_zone {x} (hx : x ∈ S) (hm : ¬ m x) (hu : Shaded S m u) :
    Ev (∀ᶠ y in 𝓝 x, u y = 0) := by
  apply Ev.mono hu
  intro i h
  filter_upwards [p.op.mem_nhds hx, p.off hx hm] with y hy hz
  exact by_contra fun hn => hz (h y hy hn)

lemma shadow_wave (hu : Shaded S m u) (l) : Shaded S m (r.P.wave l u) := by
  refine Ev.mono hu ?_
  intro i h x hx hn
  by_contra hm
  apply hn
  apply r.P.wave_zero
  filter_upwards [p.op.mem_nhds hx, p.off hx hm] with y hy hz
  exact by_contra fun hn => hz (h y hy hn)

lemma dichotomy {z : Hy X} (hz : InRegion S z) (hu : Shaded S m u) :
    InRegion r.U z ∨ Ev (∀ᶠ y in 𝓝 z, u y = 0) := by
  obtain ⟨x,hx,hz⟩ := hz
  by_cases hm : m x
  · exact .inl ⟨x,p.lit hx hm,hz⟩
  right
  have e := hz.ev ((eventually_mem_set.mpr (p.op.mem_nhds hx)).and (p.off hx hm))
  filter_upwards [e,hu] with i he h
  filter_upwards [p.op.mem_nhds he.1, p.off he.1 he.2] with y hy hz
  exact by_contra fun hn => hz (h y hy hn)

lemma light (hu : Shaded S m u) (h : Amp r.U B (demod r.φ u)) : LitWave S m r.φ B u := by
  refine ⟨hu, fun z hz => ?_⟩
  rcases p.dichotomy hz hu with hr | he
  · exact h z hr
  exact AllJetAt.zero.congr (he.mono fun h => h.mono fun y hy => by simp [demod,hy])

lemma mild (hu : LitWave S m r.φ B u) (hb : PriceOK B) : Mild S u := by
  intro z hz
  rcases p.dichotomy hz hu.support with hr | he
  · exact remod_mild p.runs.phase (hu.amp.restrict p.sub) hb z hr
  exact AllJetAt.zero.congr he

lemma dust (hu : Shaded S m u) (h : Dust r.U u) : Dust S u := by
  intro z hz
  rcases p.dichotomy hz hu with hr | he
  · exact h z hr
  exact quick.mpr fun _ => AllJetAt.zero.congr he

variable {l : X → LC ι ℝ}

lemma solve [FiniteDimensional ℝ X]
    (hl : Amp S 1 l) (hb : PriceOK B)
    (hv : LitWave S m r.φ (B/K) v) {g : Hy (SectionC X ι)}
    (sg : Shaded {x ∈ S | r.age x = 0} m g) (hg : Amp r.c.slice B g) :
    ∃ u : Hy (SectionC X ι), LitWave S m r.φ B u ∧
      Dust S (r.P.wave r.l u + r.P.wave l v) ∧
      Ev (∀ x ∈ S, r.age x = 0 → demod r.φ u x = g x) := by
  have hf : Amp r.U (K*B) (demod r.φ (r.P.wave l v)) := by
    intro z hz k
    have hz' := hz.mono p.sub
    have j := r.P.acc_jet (p.runs.phase z hz _) (hl z hz' k) (hv.amp z hz' _)
    simp only [Physical.acc,modulate_demod] at j
    exact j.mono (by aprice [])
  have sf := p.shadow_wave hv.support l
  obtain ⟨a, ha, hd, mute, seed⟩ := p.runs.solve hb p.quiet hg
    (Ev.mono sg fun h x hx e => by_contra fun hn => hx.2 (h x ⟨p.sub hx.1,e⟩ hn)) hf
    (Ev.mono sf fun h x hx => by_contra fun hn => hx.2 (h x (p.sub hx.1) hn))
  let u : Hy (SectionC X ι) := r.U.indicator a
  have hu : Shaded S m u := mute.mono fun h x _ hn => by
    by_contra hm
    apply hn
    by_cases hx : x ∈ r.U
    · exact (indicator_of_mem hx a).trans (h x ⟨hx,hm⟩)
    exact indicator_of_notMem hx a
  have op : IsOpen r.U := (p.runs 0).open'
  refine ⟨u,p.light hu (ha.congr ?_),p.dust ?_ (hd.congr ?_), ?_⟩
  · intro z hz
    filter_upwards [hz.mem op] with i hz
    simp [u,demod,hz]
  · filter_upwards [p.shadow_wave hu r.l,sf] with i ha hb
    intro x hx hn
    by_contra h
    apply hn
    rw [Pi.add_apply, show r.P.wave r.l u x = 0 from by_contra fun hn => h (ha x hx hn),zero_add]
    exact by_contra fun hn => h (hb x hx hn)
  · intro z hz
    filter_upwards [hz.mem op] with i hz
    have e : u =ᶠ[𝓝 z] a := Eventually.mono (op.mem_nhds hz) fun _ hy => indicator_of_mem hy a
    rw [Pi.add_apply, r.P.wave_congr _ e]
    rfl
  · filter_upwards [seed,sg] with i seed sg
    intro x hx e
    by_cases ha : x ∈ r.U
    · simpa [demod,u,ha] using seed x e
    have g0 : g x = 0 := by_contra fun hn => ha (p.lit hx (sg x ⟨hx,e⟩ hn))
    simp [u,demod,ha,g0]

lemma compare [CompleteSpace X] (hb : PriceOK B) (hu : LitWave S m r.φ B u) (hv : LitWave S m r.φ B v)
    {f g : Hy (SectionC X ι)}
    (du : Dust S (r.P.wave r.l u + f)) (dv : Dust S (r.P.wave r.l v + g))
    (df : Dust S (f-g)) (hs : Ev (∀ x ∈ S, r.age x = 0 → u x = v x)) :
    Dust S (u-v) := by
  refine p.dust ?_ (p.runs.compare hb (hu.amp.restrict p.sub) (hv.amp.restrict p.sub)
    (du.restrict p.sub) (dv.restrict p.sub) (df.restrict p.sub)
    (hs.mono fun h _ hx => h _ (p.sub hx)))
  filter_upwards [hu.support,hv.support] with i ha hb
  intro x hx hn
  by_contra h
  exact hn (sub_eq_zero.mpr ((show u x = 0 from by_contra fun hn => h (ha x hx hn)).trans
    (show v x = 0 from by_contra fun hn => h (hb x hx hn)).symm))

lemma clear {x} (hx : x ∈ r.U) : ContDiffAt ℝ ∞ r.φ x ∧ fderiv ℝ r.φ x ≠ 0 := by
  constructor
  · exact contDiffAt_infty.mpr fun n => ((p.runs n).φ x hx).of_le (by exact_mod_cast Nat.le_add_right n 2)
  · intro e
    have h : (r.cov x).1 = 0 := funext fun i => by change r.P.d i _ _ = 0; rw [Physical.d,e]; rfl
    apply (p.runs 0).tc x hx
    simp [Ride.tc,h,LC.tc,LC.vec]

lemma shadow_compact {T} (hc : IsCompact T) (hs : T ⊆ S) :
    IsCompact {x ∈ T | m x} :=
  hc.of_isClosed_subset (isClosed_iff_frequently.mpr fun x h => by
    have hx := hc.isClosed.mem_of_frequently_of_tendsto (h.mono fun _ hz => hz.1) tendsto_id
    exact ⟨hx,by_contra fun hn => h ((p.off (hs hx) hn).mono fun _ k h => k h.2)⟩)
    (fun _ hx => hx.1)

end Panel

lemma Panel.fades {r : Ride (V 4) ι} {S m} (p : Panel r S m)
    {u : Hy (Wave ι)} (hb : PriceOK B) (hu : LitWave S m r.φ B u)
    {x} (hx : x ∈ S) : Fades u x := by
  obtain ⟨T,⟨ht,hc⟩,hs⟩ := (compact_basis_nhds x).mem_iff.mp (p.op.mem_nhds hx)
  exact ⟨T,ht, ((p.mild hu hb).restrict hs |>.cont_ev hc).mono
    (fun h _ hx => (h _ hx).continuousWithinAt), fun t h _ st =>
    test_small MeasureTheory.volume (p.shadow_compact hc hs) (Ev.mono hu.support fun h y hy hn =>
      let k := st (subset_tsupport t hy); ⟨k,h y (hs k) hn⟩)
      (fun _ hx => p.clear (p.lit (hs hx.1) hx.2)) h hb.poly
      (hu.amp.restrict (fun _ hx => hs hx.1))⟩

namespace Layout

variable (d : Layout ι)

def band (I) := d.L.slab I
def lip (s) := d.band (d.P.window s)
def bridge := d.band d.P.short
def bundle : Set (V 4 × V 4) := Prod.fst ⁻¹' d.bridge
def tint (s) := d.L.Mark s d.P.aperture

abbrev bundleWave := LitWave d.bundle d.P.Bead d.P.p.φ (ι := ι)
abbrev laneWave (s I) := LitWave (d.band I) (d.tint s) d.L.ψ (ι := ι)
abbrev windowWave (s) := d.laneWave s (d.P.window s)
abbrev seedWave := LitWave (d.lip .back) (d.L.Mark .back d.P.seed) d.L.ψ (ι := ι)

def mark := d.L.Mark .back d.P.seed

def pilot [UIdx] := (d.port .back).pilot d.P.χ

def divided [UIdx] (u : Wave ι) (x : V 4) :=
  (d.pilot x)⁻¹ • demod d.L.ψ u x

def input [UIdx] (u : Wave ι) (q : V 4 × V 4) :=
  d.P.χ q.2 • d.divided u q.1

namespace Good

variable {d} {ε} (h : d.Good ε) {s : Half} {I : Set ℝ}
include h

omit [DecidableEq ι] in
lemma lip_sub : d.lip s ⊆ d.bridge := fun _ hx => ⟨hx.1,h.v.window_short hx.2⟩

lemma piece : Panel d.span d.bundle d.P.Bead :=
  ⟨h.span_runs,(h.v.ok.slab_open isOpen_Ioo).preimage continuous_fst,
    (fun _ hx => ⟨(h.v.tube_data hx).1, hx.1⟩),fun hx => h.v.tube_of_bead hx.2,
    fun hx => h.v.off_bead hx.2,h.span_quiet⟩

lemma strip (hi : d.P.Zone s I) : Panel (d.leg s I) (d.band I) (d.tint s) :=
  ⟨h.leg_runs hi,h.v.ok.slab_open hi.open,(fun _ hx => hx.1),
    h.v.lane_of_mark,fun hx => h.v.off hi hx le_rfl,h.leg_quiet hi⟩

section
open Ultra.Extensions
omit [DecidableEq ι]

lemma tint_left {x} (hm : d.mark x) : d.tint .back x :=
  let ⟨_,ho,hb⟩ := hm
  ⟨_,ho,hb.trans h.v.seed_le⟩

lemma lit_pilot {x} (hx : x ∈ d.lip .back) (hm : d.mark x) :
    x ∈ (d.port .back).U ∧
    d.P.χ ((d.port .back).p x) = 1 ∧
    ∀ w, d.P.χ w ≠ 0 → d.P.Bead (x,w) := by
  refine ⟨h.v.lane_of_mark hx (h.tint_left hm), ?_⟩
  obtain ⟨a,ho,hb⟩ := hm
  obtain ⟨e,sh⟩ := h.v.launch hb
  exact ⟨show d.P.χ (d.L.tag _) = 1 from (h.v.ok.base.on_label ho).symm ▸ e,
    fun w hw => ho.eq ▸ sh _ hx.2 w hw⟩

lemma pilot_law :
    Amp (d.port .back).U 1 d.pilot ∧
    ∀ x ∈ d.lip .back, d.mark x → ∀ z : Hy (V 4), Near (𝓝 x) z →
      Near (𝓝 ((d.port .back).factor x)) (d.pilot z) :=
  let ⟨a,b⟩ := (h.port_set .back).pilot_info h.v.χ_cd (fun _ hw => h.v.χ_support _ hw)
  ⟨a,fun _ hx hm => b _ (h.lit_pilot hx hm).1 (h.lit_pilot hx hm).2.1⟩

lemma pilot_ne :
    Ev (∀ x, x 0 = d.P.s → d.mark x → d.pilot x ≠ 0) := by
  let F (a) := d.L.f.place 0 a d.P.s
  suffices e : Ev (∀ a, d.L.f.size a ≤ d.P.seed → d.pilot (F a) ≠ 0) by
    apply e.mono
    rintro i h x hx ⟨a,ho,hb⟩
    rw [← ho.eq,hx]
    exact h a hb
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
  obtain ⟨y,hy,hay⟩ := (d.L.f.compact_labels h.v.ok.base.width_pos d.P.seed).exists_near ha
  change d.L.f.size y ≤ d.P.seed at hy
  have ht := h.v.cut .back
  have p := h.v.port ((hy.trans h.v.seed_le).trans_lt h.v.twice) ht
  have c : ContinuousAt F y :=
    (h.v.ok.base.smoothD.place p.1 p.2.1).continuousAt.comp
      (f := fun a => (a,d.P.cut .back)) (continuousAt_id.prodMk continuousAt_const)
  have j := h.pilot_law.2 (F y) ⟨p.2.1,ht⟩ ⟨_,p.1.on,hy⟩ _ (hay.map c)
  exact j.ev (eventually_ne_nhds (Bench.ne _ _))

end

variable {u : Hy (Wave ι)}

omit [DecidableEq ι] in
lemma widen (hu : d.seedWave B u) : d.windowWave .back B u :=
  ⟨Ev.mono hu.support fun k _ hx hn => h.tint_left (k _ hx hn), hu.amp⟩

lemma divide (hu : d.seedWave B u) : Amp (d.lip .back) B (d.divided u) := by
  rintro z ⟨x,hx,hz⟩
  by_cases hm : d.mark x
  · have hi : ContDiffAt ℝ ∞ (fun t : ℂ => t⁻¹) ((d.port .back).factor x) :=
      contDiffAt_id.inv (Bench.ne _ _)
    have q := (h.pilot_law.1 z ⟨_,(h.lit_pilot hx hm).1,hz⟩).comp_left
      (.of_near hi (h.pilot_law.2 x hx hm z hz))
    exact fun k => (Physical.csmulJet (q k) (hu.amp z ⟨_,hx,hz⟩ k)).mono (by aprice [])
  refine AllJetAt.zero.congr ?_
  have op := (h.strip (.endcap .back)).op
  have e : ∀ᶠ y in 𝓝 x, y ∈ d.lip .back ∧ ¬d.mark y :=
    (eventually_mem_set.mpr (op.mem_nhds hx)).and (h.v.off (.endcap _) hx h.v.seed_le hm)
  filter_upwards [hz.ev (eventually_eventually_nhds.mpr e),hu.support] with i hn shade
  filter_upwards [hn] with y hy
  rw [divided,demod,show u y = 0 from by_contra fun h => hy.2 (shade y hy.1 h),
      smul_zero,smul_zero]

omit [DecidableEq ι] in
lemma at_cut {x} (hx : x ∈ d.L.D) (e : x 0 = d.P.cut s) : x ∈ d.lip s :=
  ⟨hx,e.symm ▸ h.v.cut s⟩

lemma input (hu : d.seedWave B u) :
    Shaded {x ∈ d.bundle | d.span.age x = 0} d.P.Bead (d.input u) ∧
    Amp d.span.c.slice B (d.input u) := by
  constructor
  · refine Ev.mono hu.support ?_
    intro i shade x hx hn
    have hw : d.P.χ x.2 ≠ 0 := fun e => hn (by simp only [Layout.input,e,zero_smul])
    have nu : u x.1 ≠ 0 := fun e => hn (by simp [Layout.input,divided,demod,e])
    have k := h.at_cut (s := .back) hx.1.1 (sub_eq_zero.mp hx.2)
    exact (h.lit_pilot k (shade x.1 k nu)).2.2 _ hw
  · rintro z ⟨x,hx,hz⟩
    have k := h.at_cut (s := .back) (h.piece.sub hx.1).1 (sub_eq_zero.mp hx.2)
    have a := h.divide hu z.1 ⟨_,k,hz.fst⟩
    exact ((AllJetAt.of_near (h.v.χ_cd.comp contDiff_snd).contDiffAt hz).smul
      ((AllJetAt.of_near contDiffAt_fst hz).comp_left a)).mono (by aprice [])

end Good

def showWave [UIdx] := display (E := ι → ℂ) (d.P.S .back) normalization

def Start (u : Hy (Wave ι)) (v : Hy (SectionC (V 4 × V 4) ι)) :=
  Ev (∀ z ∈ d.bundle, d.span.age z = 0 → demod d.span.φ v z = d.input u z)

namespace Good

variable {d} {ε} (h : d.Good ε)
  {u : Hy (Wave ι)} {v v₀ : Hy (SectionC (V 4 × V 4) ι)}
include h

omit [DecidableEq ι] in
lemma compact (s) : IsCompact (d.P.S s) := (h.v.center_station s).compact

lemma show_mild (hb : PriceOK B) (hv : d.bundleWave B v) : Mild d.bridge (d.showWave v) :=
  ((h.piece.mild hv hb).restrict (fun _ hx => hx.1)).display (h.compact _) normalization_cost

lemma show_support (hv : d.bundleWave B v) :
    Ev (∀ x ∈ d.bridge, d.showWave v x ≠ 0 → ∃ w, (x,w) ∈ d.P.tube) := by
  refine Ev.mono hv.support ?_
  intro i shade x hx hn
  by_contra! e
  have q : ∀ w, v (x,w) = 0 := fun w => by_contra fun h' =>
    e w (h.piece.lit hx (shade (x,w) hx h'))
  exact hn (by simp [showWave,display,q])

lemma compact_support (hv : d.bundleWave B v) :
    Ev (∀ x ∈ d.bridge, ∀ w, v (x,w) ≠ 0 → ∀ s, w ∈ d.P.S s) :=
  Ev.mono hv.support fun shade x hx w hn =>
    (h.v.tube_data (h.piece.lit hx (shade (x,w) hx hn))).2.2

lemma show_port (hv : d.bundleWave B v) (s) :
    d.windowWave s B (d.showWave v) ∧
    (B ≲ 1 → ∀ b : ι → ℂ,
      Near (𝓝 b) (demod d.P.p.φ v (d.center (d.P.cut s),d.tag)) →
      Near (𝓝 ((d.port s).factor (d.center (d.P.cut s)) • b))
        (demod d.L.ψ (d.showWave v) (d.center (d.P.cut s)))) := by
  obtain ⟨a,n⟩ := (h.port_set s).display_info (S := d.P.S .back)
    (hv.amp.restrict (fun _ hx => h.lip_sub hx.1.1))
    ((h.compact_support hv).mono fun k _ hx w hn =>
      ⟨k _ (h.lip_sub hx.1) w hn s,k _ (h.lip_sub hx.1) w hn .back⟩)
  refine ⟨(h.strip (.endcap s)).light ?_ a,fun hb _ hin =>
    n hb _ (h.at_center s).2.1 _ (by rw [(h.at_center s).2.2.1]; exact hin)⟩
  refine (h.show_support hv).mono ?_
  intro i k x hx hn
  obtain ⟨w,m⟩ := k x (h.lip_sub hx) hn
  exact h.v.tube_mark m hx.2

omit [DecidableEq ι] in
lemma show_coupled {m : V 4 → LC ι ℝ}
    (hv : Mild d.bundle v) (hv₀ : Mild d.bundle v₀)
    (hr : Dust d.bundle (frontWave d.l v + frontWave m v₀)) :
    Dust d.bridge (emit d.l (d.showWave v) + emit m (d.showWave v₀)) :=
  coupled_display (h.compact _) (hv.restrict (fun _ hx => hx.1))
    (hv₀.restrict (fun _ hx => hx.1)) (hr.restrict (fun _ hx => hx.1)) normalization_cost

lemma show_fades (hb : PriceOK B) (hv : d.bundleWave B v)
    {x} (hx : x ∈ d.bridge) : Fades (d.showWave v) x := by
  obtain ⟨U,⟨hx,hc⟩,hs⟩ := (compact_basis_nhds x).mem_iff.mp
    ((h.v.ok.slab_open isOpen_Ioo).mem_nhds hx)
  have sub : U ×ˢ d.P.S .back ⊆ d.bundle := fun _ hz => hs hz.1
  refine fades_display hc hx (h.compact _) normalization_cost
    ((h.piece.mild hv hb).restrict sub) (h.piece.shadow_compact (hc.prod (h.compact _)) sub)
    ?_ (fun _ hz => h.piece.clear (h.piece.lit (sub hz.1) hz.2)) hb.poly
    (hv.amp.restrict (fun _ hz => sub hz.1))
  exact Ev.mono hv.support fun shade z hz hn =>
    let b := shade z (hs hz) hn
    let m := (h.v.tube_data (h.piece.lit (hs hz) b)).2.2 .back
    ⟨m, ⟨hz,m⟩, b⟩

lemma show_cut (hu : d.seedWave B u) (hv : d.bundleWave B v) (hs : d.Start u v) :
    Ev (∀ x ∈ d.lip .back, x 0 = d.P.s → d.showWave v x = u x) := by
  filter_upwards [hu.support,h.compact_support hv,h.pilot_ne,hs] with i shade supp ne seed
  intro x hx e
  have br := h.lip_sub hx
  have y := (d.port .back).read_display x v (fun w hn => supp x br w hn .back)
  have q := (d.port .back).read_pilot (x := x) (a := demod d.span.φ v) d.P.χ (d.divided u x)
    (fun w => seed (x,w) br (sub_eq_zero.mpr e))
  have out : demod d.L.ψ (d.showWave v) x = demod d.L.ψ u x := by
    refine y.trans (q.trans ?_)
    change d.pilot x • ((d.pilot x)⁻¹ • _) = _
    by_cases ux : u x = 0
    · simp [demod,ux]
    exact smul_inv_smul₀ (ne x e (shade x hx ux)) _
  rw [← modulate_demod d.L.ψ (d.showWave v),modulate,out,← modulate,modulate_demod]

omit [DecidableEq ι] in
lemma entry_near {b} (hin : Near (𝓝 b) (demod d.L.ψ u d.left)) (hs : d.Start u v) :
    Near (𝓝 (d.entry⁻¹ • b)) (demod d.P.p.φ v (d.left,d.tag)) := by
  obtain ⟨hp,hx,-⟩ := h.at_center .back
  have m : d.L.f.size 0 ≤ d.P.seed := by rw [size_zero]; exact h.v.seed_pos.le
  have vl := h.pilot_law.2 d.left hx.1 ⟨_,hp.on,m⟩ d.left (.const _)
  have k := vl.map (continuousAt_inv₀ (Bench.ne _ _))
  refine (k.smul hin).congr (Ev.mono hs ?_)
  intro i seed
  have y := seed (d.left,d.tag) (h.lip_sub hx.1) (sub_self _)
  have a : d.P.χ d.tag = 1 := (h.v.launch m).1
  change _ = d.P.χ d.tag • _ at y
  rw [a,one_smul] at y
  exact y.symm

lemma exit_near (hv : d.bundleWave 1 v) (hr : Dust d.bundle (frontWave d.l v)) (hs : d.Start u v)
    {b} (hin : Near (𝓝 b) (demod d.L.ψ u d.left)) :
    Near (𝓝 ((d.exit*d.entry⁻¹) • (Current.up d.focusMap *ᵥ b)))
      (demod d.L.ψ (d.showWave v) d.right) := by
  have k := h.span_runs.leading (hv.amp.restrict h.piece.sub)
    (hr.restrict h.piece.sub) h.across_tube (b := d.entry⁻¹ • b) (by
      rw [h.across_foot]; exact h.entry_near hin hs)
  rw [mul_smul, ← Matrix.mulVec_smul]
  exact (h.show_port hv .out).2 .rfl _ k

end Good

structure Reel (ι : Type) where
  src : Hy (Wave ι)
  span : Hy (SectionC (V 4 × V 4) ι)
  dst : Hy (Wave ι)

instance : Zero (Reel ι) := ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0⟩⟩

def last := d.band d.P.long
abbrev finalWave := d.laneWave .out d.P.long
def mid (r : Reel ι) : Hy (Wave ι) := d.showWave r.span

/-- A three-piece solution before blending. -/
structure Ready (B : Hy ℝ) (r : Reel ι) : Prop where
  cost : PriceOK B
  src : d.seedWave B r.src
  span : d.bundleWave B r.span
  dst : d.finalWave B r.dst
  first : Dust (d.lip .back) (r.src - d.mid r)
  second : Dust (d.lip .out) (r.dst - d.mid r)

/-- Equations in the three stages, with an optional carrier z as
source of a variation. -/
structure Developed (m : V 4 → LC ι ℝ) (z : Reel ι) (B : Hy ℝ) (r : Reel ι)
    : Prop extends d.Ready B r where
  in_dust : Dust (d.lip .back) (emit d.l r.src + emit m z.src)
  prism : Dust d.bundle (frontWave d.l r.span + frontWave m z.span)
  post : Dust d.last (emit d.l r.dst + emit m z.dst)
  entry : d.Start r.src r.span
  exit : Ev (∀ x ∈ d.last, x 0 = d.P.t → r.dst x = d.mid r x)

omit [DecidableEq ι] in
lemma mid_zero : Ev (∀ x, d.mid 0 x = 0) := by
  refine .of_forall fun x => ?_
  change display _ _ (fun _ => 0) x = 0
  simp [display]

omit [DecidableEq ι] in
lemma ready_zero : d.Ready 1 0 := by
  have j (s) : Dust (d.lip s) ((0 : Reel ι).src - d.mid 0) :=
    Dust.zero.congr fun x _ => d.mid_zero.mono fun h => by
      rw [Pi.sub_apply,h,sub_zero]
      rfl
  exact ⟨.one, .zero, .zero, .zero, j _, j _⟩

namespace Good

variable {d} {ε} (h : d.Good ε)
include h

lemma window (s) : Panel (d.leg s (d.P.window s)) (d.lip s) (d.tint s) := h.strip (.endcap s)
lemma outgoing : Panel d.late d.last (d.tint .out) := h.strip .late

omit h [Fintype ι] [DecidableEq ι] in
lemma lip_last : d.lip .out ⊆ d.last :=
  fun _ hx => ⟨hx.1,Lamp.Plan.Zone.late.sub hx.2⟩

variable {z : Reel ι}

lemma mild_src (hz : d.Ready B z) : Mild (d.lip .back) z.src :=
  (h.window .back).mild (h.widen hz.src) hz.cost

lemma mild_mid (hz : d.Ready B z) : Mild d.bridge (d.mid z) := h.show_mild hz.cost hz.span
lemma mild_dst (hz : d.Ready B z) : Mild d.last z.dst :=
  h.outgoing.mild hz.dst hz.cost

omit h [DecidableEq ι] in
lemma window_dst {u : Hy (Wave ι)} (hu : d.finalWave B u) : d.windowWave .out B u :=
  ⟨Ev.mono hu.support fun k x hx => k x (lip_last hx),hu.amp.restrict lip_last⟩

variable {m : V 4 → LC ι ℝ}

lemma restart {s : Hy (Wave ι)} (hb : PriceOK B) (hs : d.windowWave .out B s)
    (hm : Amp d.L.D 1 m)
    {w : Hy (Wave ι)} (hw : d.finalWave (B/K) w) :
    ∃ u : Hy (Wave ι), d.finalWave B u ∧ Dust d.last (emit d.l u + emit m w) ∧
      Ev (∀ x ∈ d.last, x 0 = d.P.t → u x = s x) := by
  have sub : {x ∈ d.last | d.late.age x = 0} ⊆ d.lip .out :=
    fun _ hx => h.at_cut hx.1.1 (sub_eq_zero.mp hx.2)
  obtain ⟨u,p,e,f⟩ := h.outgoing.solve (hm.restrict fun _ hx => hx.1) hb hw
    (g := demod d.L.ψ s) (Ev.mono hs.support fun k x hx hn =>
      k x (sub hx) (fun he => hn (by simp only [demod,he,smul_zero])))
    (hs.amp.restrict fun _ hx => sub ⟨h.outgoing.sub hx.1,hx.2⟩)
  refine ⟨u,p,e,f.mono ?_⟩
  intro i h x hx e
  change u x = s x
  rw [← modulate_demod d.late.φ u, modulate,h x hx (sub_eq_zero.mpr e)]
  exact congrFun (modulate_demod d.L.ψ s) _

omit h [DecidableEq ι] in
lemma lift_coeff (hm : Amp d.L.D 1 m) : Amp d.bundle 1 (m ∘ Prod.fst) := by
  rintro z ⟨x,hx,hz⟩
  exact (AllJetAt.of_near contDiffAt_fst hz).comp_left (hm z.1 ⟨_,hx.1,hz.fst⟩)

lemma develop {u : Hy (Wave ι)} (hm : Amp d.L.D 1 m) (hb : PriceOK B)
    (hz : d.Ready 1 z) (hz' : z = 0 ∨ 1 ≲ B/K)
    (hu : d.seedWave B u) (du : Dust (d.lip .back) (emit d.l u + emit m z.src)) :
    ∃ r, d.Developed m z B r ∧ @r.src = @u := by
  obtain ⟨zv,zw⟩ : d.bundleWave (B/K) z.span ∧ d.finalWave (B/K) z.dst := by
    rcases hz' with e | h
    · rw [e]
      exact ⟨.zero,.zero⟩
    · exact ⟨hz.span.mono h,hz.dst.mono h⟩
  obtain ⟨v,hv,dv,seed⟩ := h.piece.solve (lift_coeff hm) hb zv (h.input hu).1 (h.input hu).2
  change d.bundleWave _ _ at hv
  have dm := h.show_coupled (m := m) (h.piece.mild hv hb) (h.piece.mild hz.span .one) dv
  obtain ⟨w,hw,dw,exit⟩ := h.restart hb (h.show_port hv .out).1 hm zw
  refine ⟨⟨u,v,w⟩, ⟨⟨hb,hu,hv,hw,?_,?_⟩,du,dv,dw,seed,exit⟩, rfl⟩
  · exact (h.window .back).compare hb (h.widen hu) (h.show_port hv .back).1
      du (dm.restrict h.lip_sub) (hz.first.wave_diff (h.mild_src hz)
        ((h.mild_mid hz).restrict h.lip_sub) flat (hm.restrict fun _ hx => hx.1))
      (Ev.mono (h.show_cut hu hv seed) fun k x hx e => (k x hx (sub_eq_zero.mp e)).symm)
  · exact (h.window .out).compare hb (window_dst hw) (h.show_port hv .out).1
      (dw.restrict lip_last) (dm.restrict h.lip_sub)
      (hz.second.wave_diff ((h.mild_dst hz).restrict lip_last)
        ((h.mild_mid hz).restrict h.lip_sub) flat (hm.restrict fun _ hx => hx.1))
      (exit.mono fun k _ hx e => k _ (lip_last hx) (sub_eq_zero.mp e))

lemma mid_eqn (hz : d.Ready 1 z) {r} (hr : d.Developed m z B r) :
    Dust d.bridge (emit d.l (d.mid r) + emit m (d.mid z)) :=
  h.show_coupled (h.piece.mild hr.span hr.cost) (h.piece.mild hz.span .one) hr.prism

omit h [DecidableEq ι] in
lemma emit_zero (m : V 4 → LC ι ℝ) : emit m (fun _ => 0) = 0 :=
  funext fun _ => flat.wave_zero m (.of_forall fun _ => rfl)

lemma propagate {r} (hr : d.Developed m 0 1 r) {τ} (hp : d.L.f.Pass 0 .out 0 τ)
    (ht : d.center τ ∈ d.plan.endRegion) {b}
    (hin : Near (𝓝 b) (demod d.L.ψ r.src d.left)) :
    Near (𝓝 (d.plan.scale τ • (Current.up (d.plan.map τ) *ᵥ b)))
      (demod d.L.ψ r.dst (d.center τ)) := by
  have dx : Dust d.bundle (frontWave d.l r.span) :=
    hr.prism.congr (fun x _ => .of_forall (by
      intro i
      dsimp only [Pi.add_apply]
      rw [show frontWave m (0 : Reel ι).span x = 0 from front.wave_zero _ (.of_forall fun _ => rfl),add_zero]))
  have dy : Dust d.last (emit d.l r.dst) :=
    hr.post.congr (fun x _ => .of_forall (by
      intro i
      change _ = _ + emit m (fun _ => 0) x
      rw [emit_zero,Pi.zero_apply,add_zero]))
  rw [show d.plan.map τ = d.outMap τ * d.focusMap from rfl,
    Current.up_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  refine h.late_runs.leading (hr.dst.amp.restrict h.outgoing.sub)
    (dy.restrict h.outgoing.sub) (h.late_center hp ht) ?_
  rw [h.late_foot hp]
  refine (h.exit_near hr.span dx hr.entry hin).congr (hr.exit.mono ?_)
  have rt : d.right ∈ d.last := lip_last (h.at_center .out).2.1.1
  intro i e
  rw [demod,demod,e _ rt rfl]
  rfl

end Good
end Layout
end

/-!
## Completing the through-focus construction

Blend the three stages in overlap strips. On the whole short slab
we differ rapidly from the middle stage, by the two persistence
arguments. Thus residuals, decay against tests etc. apply immediately
from the display analysis. Off the short slab we use the third stage.
-/

section

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser.Ray

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Layout

variable (d : Layout ι)

def back (x : V 4) :=
  Real.smoothTransition ((d.P.s + d.P.δ / 2 - x 0) / (d.P.δ / 4))

def out (x : V 4) :=
  Real.smoothTransition ((x 0 - d.P.t + d.P.δ / 2) / (d.P.δ / 4))

def blend (r : Reel ι) : Hy (Wave ι) :=
  d.mid r + d.back • (r.src - d.mid r) + d.out • (r.dst - d.mid r)

namespace Good
variable {d} {ε : ℝ} (h : d.Good ε)
include h

section
omit [DecidableEq ι]
variable {x : V 4}

lemma back_off (hx : d.P.s+d.P.δ/2 ≤ x 0) : d.back x = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith only [h.v.δ_pos]))

lemma out_off (hx : x 0 ≤ d.P.t-d.P.δ/2) : d.out x = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) (by linarith only [h.v.δ_pos]))

lemma back_in (hx : x ∈ d.bridge) :
    x ∈ d.lip .back ∨ ∀ᶠ y in 𝓝 x, d.back y = 0 := by
  by_cases k : d.P.s + d.P.δ / 2 < x 0
  · exact .inr (((continuous_apply _).continuousAt.eventually (lt_mem_nhds k)).mono
      fun _ hy => h.back_off hy.le)
  left
  refine ⟨hx.1, ?_⟩
  rw [Lamp.Plan.window,Real.ball_eq_Ioo]
  exact ⟨hx.2.1, show x 0 < d.P.s + d.P.δ by linarith only [k,h.v.δ_pos]⟩

lemma out_in (hx : x ∈ d.bridge) :
    x ∈ d.lip .out ∨ ∀ᶠ y in 𝓝 x, d.out y = 0 := by
  by_cases k : x 0 < d.P.t - d.P.δ / 2
  · exact .inr (((continuous_apply _).continuousAt.eventually (gt_mem_nhds k)).mono
      fun _ hy => h.out_off hy.le)
  left
  refine ⟨hx.1, ?_⟩
  rw [Lamp.Plan.window,Real.ball_eq_Ioo]
  exact ⟨show d.P.t-d.P.δ < x 0 by linarith only [k,h.v.δ_pos],hx.2.2⟩

lemma blend_agree [UIdx] (r : Reel ι) (hx : x 0 < d.P.s + d.P.δ/4) :
    d.blend r x = r.src x := by
  have b : d.back x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith only [h.v.δ_pos])).mpr
      (by linarith only [hx]))
  have e : d.out x = 0 := h.out_off (by linarith only [hx,h.v.δ_pos,h.v.gap])
  simp [blend,b,e]

lemma blend_late [UIdx] (r : Reel ι) (hx : d.P.t-d.P.δ/4 < x 0) :
    d.blend r x = r.dst x := by
  have b : d.out x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith only [h.v.δ_pos])).mpr
      (by linarith only [hx]))
  have e : d.back x = 0 := h.back_off (by linarith only [hx,h.v.δ_pos,h.v.gap])
  simp [blend,b,e]

lemma lip_near {s} (hx : x ∈ d.lip s) (hm : d.tint s x) :
    dist x (d.L.axis 0) ≤ ε := by
  obtain ⟨a,ha,k⟩ := hm
  rw [← ha.eq]
  exact (h.v.port (k.trans_lt h.v.twice) hx.2).2.2.1

end

variable {r z : Reel ι} {B : Hy ℝ}

lemma support (hr : d.Ready B r) :
    Ev (∀ x ∈ d.bridge, d.blend r x ≠ 0 → dist x (d.L.axis 0) ≤ ε) := by
  filter_upwards [h.show_support hr.span, (h.widen hr.src).support, (window_dst hr.dst).support]
    with i mid src dst x hx hn
  by_contra bad
  apply hn
  have mute : d.mid r x = 0 := by
    by_contra m
    obtain ⟨_,k⟩ := mid x hx m
    exact bad (h.v.tube_data k).2.1
  have l : d.back x • r.src x = 0 := by
    rcases h.back_in hx with k|k
    · rw [show r.src x = 0 from by_contra fun m => bad (h.lip_near k (src x k m)),smul_zero]
    · rw [k.self_of_nhds,zero_smul]
  have r : d.out x • r.dst x = 0 := by
    rcases h.out_in hx with k|k
    · rw [show r.dst x = 0 from by_contra fun m => bad (h.lip_near k (dst x k m)),smul_zero]
    · rw [k.self_of_nhds,zero_smul]
  simp [blend,mute,l,r]

omit h [DecidableEq ι] in
private lemma slip {U V} {u : Hy (Wave ι)} (hu : Dust U u) {f : SmoothBranching.V 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∈ V, x ∈ U ∨ ∀ᶠ y in 𝓝 x, f y = 0) :
    Dust V (f • u) := by
  rintro z ⟨x,hx,hz⟩
  refine quick.mpr fun k => ?_
  rcases hs x hx with kx | h
  · simpa only [one_mul] using! (AllJetAt.of_near hf.contDiffAt hz).smul (hu.amp k z ⟨x,kx,hz⟩)
  exact AllJetAt.zero.congr ((hz.ev (eventually_eventually_nhds.mpr h)).mono fun e =>
    e.mono fun y hy => by simp [hy])

omit [DecidableEq ι] in
lemma near_mid (hr : d.Ready B r) : Dust d.bridge (d.blend r - d.mid r) := by
  have b : ContDiff ℝ ∞ d.back := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_apply ℝ ℝ (0:Fin 4))).div_const _)
  have o : ContDiff ℝ ∞ d.out := Real.smoothTransition.contDiff.comp
    ((((contDiff_apply ℝ ℝ (0:Fin 4)).sub contDiff_const).add contDiff_const).div_const _)
  simp only [blend,add_assoc,add_sub_cancel_left]
  exact (slip hr.first b (fun _ => h.back_in)).add (slip hr.second o (fun _ => h.out_in))

lemma late_pt {x} (hx : x ∈ d.plan.endRegion) [UIdx] (r : Reel ι) :
    d.blend r x = r.dst x :=
  h.blend_late _ ((sub_lt_self d.P.t (div_pos h.v.δ_pos (by norm_num))).trans_le hx.2)

lemma late_germ {y : Hy (V 4)} (hy : InRegion d.plan.endRegion y) (r : Reel ι) :
    Ev (d.blend r =ᶠ[𝓝 y] r.dst) := by
  obtain ⟨x,hx,hy⟩ := hy
  have e := (sub_lt_self d.P.t (div_pos h.v.δ_pos (show 0 < (4:ℝ) by norm_num))).trans_le hx.2
  exact (hy.ev (eventually_eventually_nhds.mpr
    ((continuous_apply _).continuousAt.eventually (lt_mem_nhds e)))).mono
    fun k => k.mono fun _ hy => h.blend_late _ hy

lemma near_dst (r : Reel ι) : Dust d.plan.endRegion (d.blend r - r.dst) :=
  Dust.zero.congr fun _ hx => (h.late_germ hx r).mono fun e => sub_eq_zero.mpr e.self_of_nhds

omit h [DecidableEq ι] in
/-- Local stability of fading under a rapid perturbation.
Here we recycle the nonstationary-phase result: a rapidly
small wave has any phase we choose. -/
lemma stable {S} {x : V 4} (hx : S ∈ 𝓝 x) {u v : Hy (Wave ι)}
    (hd : Dust S (u-v)) (hv : Fades v x) : Fades u x := by
  let φ : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have p : ∀ y ∈ S, ContDiffAt ℝ ∞ φ y ∧ fderiv ℝ φ y ≠ 0 := fun y _ =>
    ⟨φ.contDiff.contDiffAt, by
      rw [φ.fderiv]
      intro e
      exact one_ne_zero (α := ℝ) (congrArg (fun f : V 4 →L[ℝ] ℝ => f 1) e)⟩
  have d := (hd.demod (Amp.fixed fun y hy => (p y hy).1)).amp 0
  have h : Fades (u-v) x := fades_simple hx p (by simp only [pow_zero,inv_one]; rfl) d
  simpa only [sub_add_cancel] using h.add hv

omit h [DecidableEq ι] in
private lemma gain_mild {S} {u v : Hy (Wave ι)} (hd : Dust S (u-v)) (hv : Mild S v) : Mild S u :=
  fun _ hx => by simpa only [Pi.sub_apply,sub_add_cancel] using (hd.mild _ hx).add (hv _ hx)

omit h [DecidableEq ι] in
private lemma keep {S} {l m : V 4 → LC ι ℝ} {u v w z : Hy (Wave ι)}
    (hl : Amp S 1 l) (hm : Amp S 1 m)
    (hu : Dust S (u-w)) (hv : Dust S (v-z)) (hw : Mild S w) (hz : Mild S z)
    (he : Dust S (emit l w + emit m z)) :
    Crossing.Quality S u (emit l u + emit m v) := by
  have a := gain_mild hu hw
  have b := gain_mild hv hz
  have du : Dust S (emit l u - emit l w) := hu.wave_diff a hw flat hl
  have dv : Dust S (emit m v - emit m z) := hv.wave_diff b hz flat hm
  have d : Dust S (emit l u + emit m v) := ((du.add dv).add he).congr fun _ _ =>
    .of_forall (by intro; simp only [Pi.add_apply,Pi.sub_apply]; abel)
  exact ⟨fun _ hx _ hy => a _ ⟨_,hx,hy⟩,fun _ hx _ hy => d _ ⟨_,hx,hy⟩⟩

lemma cover {x} (hx : x ∈ d.plan.target) :
    d.bridge ∈ 𝓝 x ∨ d.plan.endRegion ∈ 𝓝 x := by
  by_cases k : d.P.t < x 0
  · right
    exact ((eventually_mem_set.mpr (h.v.ok.base.openD.mem_nhds hx.1)).and
      ((continuous_apply _).continuousAt.eventually (lt_mem_nhds k))).mono fun y hy => ⟨hy.1,hy.2.le⟩
  left
  exact (h.v.ok.slab_open isOpen_Ioo).mem_nhds ⟨hx.1,(sub_lt_self _ h.v.δ_pos).trans_le hx.2,
    (le_of_not_gt k).trans_lt (lt_add_of_pos_right _ h.v.δ_pos)⟩

lemma fading (hr : d.Ready B r)
    {x} (hx : x ∈ d.plan.target) : Fades (d.blend r) x := by
  rcases h.cover hx with k | k
  · exact stable k (h.near_mid hr) (h.show_fades hr.cost hr.span (mem_of_mem_nhds k))
  · exact stable k (h.near_dst r)
      (h.outgoing.fades hr.cost hr.dst (h.late_target (mem_of_mem_nhds k)))

omit [DecidableEq ι] in
lemma coeff : Amp d.L.D 1 d.l := Amp.fixed h.smooth

lemma quality {m : V 4 → LC ι ℝ} (hm : Amp d.L.D 1 m)
    (hz : d.Ready 1 z) (hr : d.Developed m z B r) :
    Crossing.Quality d.plan.target (d.blend r)
      (emit d.l (d.blend r) + emit m (d.blend z)) := by
  have bb : d.bridge ⊆ d.L.D := fun _ hx => hx.1
  have ee : d.plan.endRegion ⊆ d.L.D := fun _ hx => hx.1
  have e := keep (h.coeff.restrict ee) (hm.restrict ee) (h.near_dst r) (h.near_dst z)
    ((h.mild_dst hr.toReady).restrict h.late_target) ((h.mild_dst hz).restrict h.late_target)
    (hr.post.restrict h.late_target)
  have b := keep (h.coeff.restrict bb) (hm.restrict bb) (h.near_mid hr.toReady) (h.near_mid hz)
    (h.mild_mid hr.toReady) (h.mild_mid hz) (h.mid_eqn hz hr)
  constructor
  · intro x hx
    rcases h.cover hx with k|k
    · exact b.regular x (mem_of_mem_nhds k)
    · exact e.regular x (mem_of_mem_nhds k)
  · intro x hx
    rcases h.cover hx with k|k
    · exact b.residual x (mem_of_mem_nhds k)
    · exact e.residual x (mem_of_mem_nhds k)

lemma output {m : V 4 → LC ι ℝ} (hm : Amp d.L.D 1 m)
    (hz : d.Ready 1 z) (hr : d.Developed m z B r) :
    d.plan.Out ε B r.src (d.blend r) (emit d.l (d.blend r) + emit m (d.blend z)) where
  quality := h.quality hm hz hr
  fades _ hx := h.fading hr.toReady hx
  agree := Ev.of_forall fun _ _ hx => h.blend_agree r (by
    change |_ - d.P.s| < d.P.δ/4 at hx
    linarith only [(abs_lt.mp hx).2])
  support := (h.support hr.toReady).mono fun k _ hx ht =>
    k _ ⟨hx,(sub_lt_self _ h.v.δ_pos).trans_le ht.1, ht.2.trans_lt (lt_add_of_pos_right _ h.v.δ_pos)⟩
  symbol := by
    constructor
    · filter_upwards [hr.dst.support] with i sp x hx hn
      exact sp x (h.late_target hx) (by rwa [← h.late_pt hx])
    · intro x hx y hy
      have g := h.late_germ ⟨x,hx,hy⟩ r
      exact (hr.dst.amp _ ⟨x,h.late_target hx,hy⟩).congr
        (g.mono fun e => e.mono fun y ey => by rw [demod,demod,ey];rfl)

omit h [DecidableEq ι] in
lemma blend_zero (d : Layout ι) [UIdx] : d.blend 0 = (fun _ => 0) := by
  funext x
  have g : d.mid 0 x = 0 := by
    change display _ _ (fun _ => 0) x = 0
    simp [display]
  change d.mid 0 x + d.back x • (0-d.mid 0 x) + d.out x • (0-d.mid 0 x) = 0
  simp [g]

omit h in
lemma source : d.plan.source = d.lip .back := by
  ext x
  change (_ ∧ |_ - _| < _) ↔ (_ ∧ x 0 ∈ _)
  rw [Lamp.Plan.window, Metric.mem_ball,Real.dist_eq]
  rfl

omit h in
lemma unpack {u f : Hy (Wave ι)} (hu : d.plan.In B u f) :
    d.seedWave B u ∧ Dust (d.lip .back) f := by
  have q := hu.quality
  have s := hu.symbol
  rw [source] at q s
  exact ⟨⟨s.support,fun y ⟨x,hx,hy⟩ => s.symbol x hx y hy⟩,
    fun y ⟨x,hx,hy⟩ => q.residual x hx y hy⟩

lemma works : d.plan.Works ε := by
  intro u hu
  obtain ⟨p,w⟩ := unpack hu
  obtain ⟨z,hz,ez⟩ := h.develop h.coeff PriceOK.one d.ready_zero (.inl rfl) p
    (w.congr fun x _ => Ev.of_forall (by
      intro i
      change _ + emit d.l (fun _ => 0) x = _
      rw [emit_zero,Pi.zero_apply,add_zero]
      rfl))
  subst u
  refine ⟨d.blend z, ?_, ?_, ?_⟩
  · have a := h.output h.coeff d.ready_zero hz
    simp only [blend_zero,emit_zero,add_zero] at a
    exact a
  · intro τ hp ht b hb
    exact (h.propagate hz hp ht hb).congr (.of_forall (by
      intro i
      change demod d.L.ψ z.dst (d.center τ) = demod d.L.ψ (d.blend z) (d.center τ)
      erw [demod,demod,h.late_pt ht]; rfl))
  · intro k hk m hm u hu
    obtain ⟨p,w⟩ := unpack hu
    have m' := Amp.fixed fun x hx => hm.contDiffAt (h.v.ok.base.openD.mem_nhds hx)
    have one : 1 ≲ K^k/K := by
      have e : Ev (1 ≤ K^k/K) := .of_forall ((le_div_iff₀ K_pos).mpr
        (by rw [one_mul]; simpa only [pow_one] using pow_le_pow_right₀ one_le_K hk))
      exact .of_le (.of_forall zero_le_one) e
    obtain ⟨r,hr,e⟩ := h.develop m' (PriceOK.pow k) hz.toReady (.inr one) p w
    subst u
    exact ⟨_,h.output m' hz.toReady hr⟩

end Good
end Layout

theorem provider : FocusAPI where
  plan hc _ he := by
    obtain ⟨d,rfl,h⟩ := layout_exists hc he
    exact ⟨d.plan,h.valid,h.works⟩

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Waves.Focus.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
