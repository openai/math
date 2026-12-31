module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.StabLaserRayDeployment
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Radio.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Transmitter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Sun
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Radio

open scoped Names

open_stabilization_methods

/-!
# Recovery by the beat

We now combine

* visibility, privacy and open-sky arguments,
* forcing by finite stacks of probes,
* persistence of the dark field,
* the resonance identity.

This yields recovery away from the tents (`SunAPI`). We start with some
final geometric details, namely the nonstationarity conditions including
those at the past end. Then we fix a configuration of an arc and two probes,
show that in the presence of a suitable packet report we win (the resonance
identity holds for it), and rule out private stacks of losing configurations.
This gives a thin blacklist off which we win. Finally we check all the
availability conditions to run `ChallengeAPI`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Beat

open _root_.Set _root_.Filter Topology SmoothBranching.Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

-- Internal to recovery: carry common geometric contracts throughout.

set_option linter.unusedSectionVars false

variable [Cal.SiteCore]
variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
variable {v w z : Sky} {x : V 4} {s t : ℝ} {d : Side}

open SmoothBranching.Ultra SmoothBranching.Distr

/-! ## Vertical tests -/

lemma bump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    ∃ p, p 0 = x ∧ HasDerivAt p v (0:ℝ) :=
  ⟨fun t => x + t • v, by simp, by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x⟩

lemma transverse {g : Met} {f : V 4 → ℝ}
    (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) (hb : DifferentiableAt ℝ (speed g f) z)
    (he : speed g f z = 0)
    (hpos : 0 < bil (g z.1)⁻¹ (grad f z.1) (grad f z.1)) :
    VerticalTest (speed g f) z ∧
      ∃ y, z.2 ⬝ᵥ y = 0 ∧ fderiv ℝ f z.1 (tx 0 y) ≠ 0 := by
  let G := g z.1
  let r := grad f z.1
  obtain ⟨p,h0,hp⟩ := bump z.2 (sp r)
  have hne : p 0 ≠ 0 := h0.symm ▸ hn
  have ht : r ⬝ᵥ tang G (p 0) = 0 := by
    rw [speed, Sky.fst_rayGen] at he
    rw [h0, grad_dot]; exact he
  have htime : -(sp r ⬝ᵥ Bichar.vel G (p 0)) = r 0 := by
    rw [tang, dot_tx, mul_one] at ht
    exact neg_eq_of_add_eq_zero_left ht
  have hg := hasDerivAt_const (0:ℝ) G
  have hall := Eventually.of_forall (f := 𝓝 (0:ℝ)) (fun _ => hs)
  have hw : HasDerivAt (fun t => wav G (p t)) r 0 := by
    have d := ((deriv_ham hg hp hall hne).neg.tx hp)
    rw [hamVar_zero, zero_add, htime, tx_sp] at d
    exact d
  have hgp := hg.prodMk hp
  obtain ⟨y,hy⟩ : ∃ y, HasDerivAt (fun t => Bichar.vel G (p t)) y 0 := by
    have h := ((cd_vel (n := 1) hs hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 hgp
    exact ⟨_, h⟩
  have hty : HasDerivAt (fun t => tang G (p t)) (tx 0 y) 0 :=
    (hasDerivAt_const (0:ℝ) 1).tx hy
  have hp' := hp.continuousAt.eventually (eventually_ne_nhds hne)
  have hyne : fderiv ℝ f z.1 (tx 0 y) ≠ 0 := by
    have hl := (hasDerivAt_const (0:ℝ) (G⁻¹)).matrix_mulVec hw
    rw [Matrix.zero_mulVec, zero_add] at hl
    have hd := ((((cd_aff (n := 1) hs hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 hgp).smul hty)
    have eq := hl.unique (hd.congr_of_eventuallyEq (hp'.mono fun t ht => raise_wav hs ht))
    intro hnan
    apply hpos.ne'
    change r ⬝ᵥ (G⁻¹ *ᵥ r) = 0
    rw [eq, dotProduct_add, dotProduct_smul, dotProduct_smul, ht, grad_dot, hnan]; simp
  refine ⟨⟨sp r, ?_⟩, y, ?_, hyne⟩
  · have hb' : HasFDerivAt (speed g f) (fderiv ℝ (speed g f) z) (z.1,p 0) :=
      h0.symm ▸ hb.hasFDerivAt
    have hpz := (hasDerivAt_const (0:ℝ) z.1).prodMk hp
    have h := hb'.comp_hasDerivAt 0 hpz
    -- expand just the function
    have heq : speed g f ∘ (fun x => (z.1,p x)) =
        fun t => fderiv ℝ f z.1 (tang G (p t)) := by
      ext t; rw [Function.comp_apply,speed,Sky.fst_rayGen]
    rw [heq] at h
    rw [h.unique ((fderiv ℝ f z.1).hasFDerivAt.comp_hasDerivAt 0 hty)]
    exact hyne
  · simpa only [h0,hamVar_zero] using dot_deriv_vel hg hall hp' hy

/-- The phase sees a spatial variation transverse to the momentum. -/
structure Stir (f : V 4 → ℝ) (z : Sky) : Prop where
  sm : Sm f z.1
  visible : ∃ y, z.2 ⬝ᵥ y = 0 ∧ fderiv ℝ f z.1 (tx 0 y) ≠ 0

variable {f : V 4 → ℝ}

lemma Stir.test (h : Stir f z) {R : Phase → Phase} {l : Phase}
    (hr : DifferentiableAt ℝ R l) (he : R l = z.phase)
    (hs : ∀ y, z.2 ⬝ᵥ y = 0 → ∃ p, (fderiv ℝ R l (0,p)).1 = y) :
    ∃ p, fderiv ℝ (fun i => f (tx z.t (R i).1)) l (0,p) ≠ 0 := by
  obtain ⟨y,hy,hn⟩ := h.visible
  obtain ⟨p,rfl⟩ := hs y hy
  have hd := (hasFDerivAt_const z.t l).prodMk hr.hasFDerivAt.fst
  have hd' := (txCLE 3).hasFDerivAt.comp l hd
  have ho : txCLE 3 (z.t,(R l).1) = z.1 := by rw [he]; exact tx_sp z.1
  have hf : HasFDerivAt f (fderiv ℝ f z.1) (txCLE 3 (z.t,(R l).1)) := by
    rw [ho]
    exact h.sm.diff.hasFDerivAt
  refine ⟨p, ?_⟩
  have df := hf.comp l hd'
  change HasFDerivAt (fun i => f (tx z.t (R i).1)) _ _ at df
  rw [df.fderiv]
  exact hn

lemma on_slice {F : Sky → ℝ} (hf : DifferentiableAt ℝ F z)
    (hp : ∃ p, fderiv ℝ (F ∘ Sky.ofPhase z.t) z.phase (0,p) ≠ 0) :
    VerticalTest F z := by
  obtain ⟨p,hp⟩ := hp
  have hz := hasFDerivAt_id (𝕜 := ℝ) z.phase
  have h₁ := (hasFDerivAt_const z.t z.phase).prodMk hz.fst
  have h₂ := ((txCLE 3).hasFDerivAt.comp z.phase h₁).prodMk hz.snd
  change HasFDerivAt (Sky.ofPhase z.t) _ _ at h₂
  rw [((show DifferentiableAt ℝ F (Sky.ofPhase z.t z.phase) by simpa using hf).hasFDerivAt.comp
    z.phase h₂).fderiv] at hp
  change fderiv ℝ F (Sky.ofPhase z.t z.phase) (tx 0 0,p) ≠ 0 at hp
  exact ⟨p, by simpa using hp⟩

variable [Lor.PathTheory] [Cal.HeaderFace] [Cal.BeamAPI]
  [Geometry.Sheet.ArenaAPI] [Geometry.Sheet.LabelAPI] [Geometry.Sheet.BasinAPI]
variable [Geometry.Sheet.RayAPI]

variable [Cal.HeaderWeak] [Cal.PortAPI]

variable {m : ℕ} {side : Side}

variable [LensAPI]

lemma Stir.slide_aux (h : Stir f z) (j : Look b d v z) (k : Look b d v w)
    (hne : w.t ≠ z.t) (he : w.t + s = z.t) :
    VerticalTest (fun y => f (flow b.g s y).1) w := by
  have arr := k.arrives.symm.trans j.arrives
  have hl : Bichar.Lives b.g w.t w.phase z.t := arr.lives
  have hr : w.LivesFor b.g s := by rw [Sky.LivesFor,he]; exact hl
  apply on_slice
  · have hx : w.advance b.g s = z := by rw [Sky.advance,he]; exact arr.eq
    exact (show DifferentiableAt ℝ f (w.advance b.g s).1 from hx.symm ▸ h.sm.diff).comp w
      hr.diff.fst
  · let R := fun l => ray b.g w.t l z.t
    have eq : (fun y => f (flow b.g s y).1) ∘ Sky.ofPhase w.t =
        fun l => f (tx z.t (R l).1) := by
      ext l
      change f (Sky.advance ..).1 = _
      rw [Sky.advance,Sky.atTime,Sky.phase_ofPhase,Sky.t_ofPhase,he]
      rfl
    have hd : DifferentiableAt ℝ (fun p : Phase => (w.t,p,z.t)) w.phase :=
      (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
    rw [eq]
    have hd' := (hl.cd1.differentiableAt (by simp)).comp w.phase hd
    refine h.test hd' arr.phase fun y hy => (LensAPI.lens_surj_iff hl).mp (k.lens j hne) y ?_
    rw [arr.phase]; exact hy

lemma Stir.slide (h : Stir f z) (j : Look b d v z) (k : Look b d v (z.advance b.g s))
    (hne : s ≠ 0) :
    VerticalTest (fun y => f (flow b.g (-s) y).1) (z.advance b.g s) :=
  h.slide_aux j k (by simpa using hne) (by simp)

variable [Geometry.Sheet.ZoomGentleAPI] [Frame.ZoomAPI]

lemma onto {L : Phase →L[ℝ] Phase} {p : V 3} (hp : p ≠ 0)
    (hi : ∀ v, (L (0,v)).1 = 0 → p ⬝ᵥ (L (0,v)).2 = 0 → v = 0)
    (ht : ∀ v, p ⬝ᵥ (L (0,v)).1 = 0) (y : V 3) (hy : p ⬝ᵥ y = 0) :
    ∃ v, (L (0,v)).1 = y := by
  let M : V 3 →ₗ[ℝ] V 3 := {
    toFun := fun v => (L (0,v)).1 + (p ⬝ᵥ (L (0,v)).2) • p
    map_add' := by
      intro u v
      rw [show ((0 : V 3),u+v) = (0,u)+(0,v) by ext <;> simp, map_add, Prod.fst_add,
        Prod.snd_add,dotProduct_add,add_smul]
      exact add_add_add_comm ..
    map_smul' := by
      intro a v
      rw [show ((0 : V 3),a • v) = a • (0,v) by ext <;> simp, map_smul, Prod.smul_fst,
        Prod.smul_snd,dotProduct_smul,smul_eq_mul,mul_smul,smul_add]
      rfl }
  have readback {v w} (hw : p ⬝ᵥ w = 0) (he : M v = w) :
      (L (0,v)).1 = w ∧ p ⬝ᵥ (L (0,v)).2 = 0 := by
    change (L (0,v)).1 + (p ⬝ᵥ (L (0,v)).2) • p = w at he
    rw [← he, dotProduct_add, ht, zero_add, dotProduct_smul, smul_eq_mul] at hw
    have h := (mul_eq_zero.mp hw).resolve_right (by simpa using hp)
    rw [h,zero_smul,add_zero] at he
    exact ⟨he,h⟩
  have hm : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro v hv
    obtain ⟨h₁,h₂⟩ := readback (dotProduct_zero p) hv
    exact hi v h₁ h₂
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hm y
  exact ⟨v,(readback hy hv).1⟩

abbrev Name (b : Scope e n) := Frame.Label b.g b.τ.rates b.slots

lemma Deck.name (h : Deck b) (hz : z ∈ b.recv) : Name b z.t z.phase (b.label z) := by
  have ha := hz.2.2.1
  apply Frame.HasLabel.spec
  refine h.matched.zoom.ray.mpr ⟨ha, ?_⟩
  change hue b z ≠ _
  intro he
  apply hz.2.2.2.2
  change tint b z = _
  rw [← h.tint_eq ha, he, h.matched.ns.sinkPole.orbit.step]

lemma Deck.decode (h : Deck b) {q l : Phase} (hN : Name b s q l) :
    b.sheet.label b.g s q =
      b.sheet.step b.g 0 (b.sheet.toA b.g b.τ.rates b.slots (sp l.1)) s := by
  obtain ⟨ha,hn⟩ := h.matched.zoom.ray.mp hN.hasLabel
  rw [h.matched.zoom.angular hN, h.matched.zoom.toA_toY _ hn]
  · exact (h.raw.step_inv _ (h.labels.label_unit ha) 0).symm
  · simp [Geometry.Sheet.labelAt]

lemma Stir.land (h : Stir f z) (p : Deck b) (hz : z ∈ b.recv) (hk : Rank b z) :
    ∃ v, fderiv ℝ (f ∘ b.landmark z.t) (b.label z) (0,v) ≠ 0 := by
  let l := b.label z
  let R := Frame.ofLabel b.g b.τ.rates b.slots z.t
  let L := Frame.label b.g b.τ.rates b.slots z.t
  have facts := (p.name hz).facts p.ready
  have stand (x : Phase) : DifferentiableAt ℝ (fun y => (z.t,y)) x :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hR : DifferentiableAt ℝ R l := by
    have d := (facts.cd_ofLabel.differentiableAt (by simp)).comp l (stand l)
    exact d
  have hL : DifferentiableAt ℝ L z.phase := by
    have d := (facts.cd_label.differentiableAt (by simp)).comp z.phase (stand _)
    exact d
  have he : R l = z.phase := facts.ofLabel_eq
  apply h.test hR he
  apply onto hz.2.1
  · intro v hd hp
    obtain ⟨q,hq,hq'⟩ := bump l.2 v
    let c (t) := (l.1,q t)
    have hc : HasDerivAt c (0,v) 0 := (hasDerivAt_const (0:ℝ) l.1).prodMk hq'
    have c0 : c 0 = l := Prod.ext rfl hq
    have ec : R (c 0) = z.phase := by rw [c0,he]
    have st : Tendsto c (𝓝 0) (𝓝 l) := c0 ▸ hc.continuousAt
    have hr : ∀ᶠ t in 𝓝 0, Name b z.t (R (c t)) (c t) :=
      (st.eventually ((stand l).continuousAt.eventually facts.eventually_reaches)).mono
        fun _ ht => ht.spec
    let w := (fderiv ℝ R l (0,v)).2
    have d : HasDerivAt (R ∘ c) (0,w) 0 := by
      have der :=
        (show DifferentiableAt ℝ R (c 0) by rw [c0]; exact hR).hasFDerivAt.comp_hasDerivAt 0 hc
      rw [c0, show fderiv ℝ R l (0,v) = (0,w) from Prod.ext hd rfl] at der
      exact der
    have hw : w = 0 := by
      apply hk w hp
      have d' := p.tint_diff hz.2.2.1
      have d'' : HasFDerivAt (b.sheet.label b.g z.t)
          (fderiv ℝ (b.sheet.label b.g z.t) z.phase) ((R ∘ c) 0) := by
        rw [Function.comp_apply,ec]
        exact d'.hasFDerivAt
      exact (d''.comp_hasDerivAt 0 d).unique ((hasDerivAt_const (0:ℝ)
        (b.sheet.step b.g 0 (b.sheet.toA b.g b.τ.rates b.slots (sp l.1)) z.t))
        |>.congr_of_eventuallyEq (hr.mono fun t ht => p.decode (l := c t) ht))
    rw [hw, Prod.mk_zero_zero] at d
    have d' : DifferentiableAt ℝ L ((R ∘ c) 0) := by rw [Function.comp_apply,ec]; exact hL
    have d'' := d'.hasFDerivAt.comp_hasDerivAt 0 d
    rw [map_zero] at d''
    exact congrArg Prod.snd (hc.unique (d''.congr_of_eventuallyEq
      (hr.mono fun _ ht => ht.label_eq.symm)))
  · intro v
    exact (facts.ofLabel_taut (0,v)).trans (dotProduct_zero _)

lemma Stir.sweep (h : Stir f z) (j : Look b .receive v z) (hz : z ∈ b.recv)
    (hs : s < 0) : b.Sweeps f z s := by
  have hk := j.rank j.wide (.inl (j.recv rfl).le)
  exact ⟨h.sm, fun t ht =>
    let ht' := ht.trans_lt hs
    h.slide j (j.tail ht'.le).1 ht'.ne, h.land j.toDeck hz hk⟩

/-! ## Persistent fields under probe waves -/

open Generic.Waves

variable [Tracks] [Stage]
variable {a : Shade} {γ : Hy (Grid Shade)} {g : Hy (Grid Met)}
variable {q : Bool → V 4} {W : Bool → Window} {φ : Phases}

structure Persistent (b : Scope e n) (side : Side) (a : Shade) (g : Hy (Grid Met))
    (γ : Hy (Grid Shade)) : Prop where
  day : Day b side a
  cont : Continued b side a g γ

lemma Persistent.lit (h : Persistent b side a g γ) (hz : z ∈ b.region side) :
    Lit a γ z := ⟨h.day.good hz,h.day.clear hz,h.cont.fine hz⟩

lemma Persistent.fieldAt (h : Persistent b side a g γ) (hz : z ∈ b.region side) :
    Field b.g (metrics γ) z :=
  h.day.g ▸ field h.cont.base (h.lit hz)

/-! ### Tracking the packets to the probe centers -/

def scale (b : Scope e n) (m : ℕ) (l : Pose) :=
  deriv l.f 0 / l.rate (house b m)

variable {l : Pose} {δ : ℝ}

lemma Look.cov (h : Look b d l.source z) (m) :
    l.q (house b m) z.1 = scale b m l • z.cov b.g :=
  congrArg (fun w : Sky => scale b m l • w.cov b.g) h.arrives.eq

lemma graph_scale {r : ℝ} (he : grad f z.1 = r • z.cov b.g) :
    graph f z.1 = z.dilate r := by rw [graph,he,sp_smul,Sky.sp_cov]; rfl

def Observed (b : Scope e n) (side d : Side) (m : ℕ) (l : Pose) (z : Sky) (δ : ℝ) : Prop :=
  ∃ t, t ≠ 0 ∧ z.advance b.g t ∈ b.eligible ∧ ∀ s ∈ uIcc 0 t,
    Stroke b side d l.source (z.advance b.g s) ∧
    (z.advance b.g s).1 ∈ l.look (house b m) δ

lemma observed (h : Stroke b side d l.source z) (m) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Observed b side d m l z δ := by
  obtain ⟨t,ht,hs,hc⟩ := h.central
  let f (s) := |z.t + s - l.source.t|
  have hpos (s) (hu : s ∈ uIcc 0 t) : 0 < f s := by
    have ne := (h.during h.zero ht _ hu).distinct
    simpa [f] using abs_pos.mpr (sub_ne_zero.mpr ne)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hf.continuousOn
    (s := uIcc 0 t)
  obtain ⟨y,hy,hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hf.continuousOn
    (s := uIcc 0 t)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hpos x hx)),
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (f y))] with δ hlo hhi
  refine ⟨t,right_ne_zero_of_mul hs.ne,hc,fun s hu => ?_⟩
  have k := h.during h.zero ht s hu
  refine ⟨k,Or.inr ⟨k.wide.reaches,k.closed,?_⟩⟩
  change |(z.advance b.g s).t - l.source.t| ∈ _
  simp only [Sky.t_advance]
  exact ⟨le_trans hlo (hmin hu),(hmax hu).trans hhi⟩

lemma Persistent.segment (h : Persistent b side a g γ)
    (hb : Broadcast b.g (metrics γ) w q W) (i)
    (hp : Stroke b side d l.source z) (hl : l.e = z.1) (hpos : 0 < deriv l.f 0)
    (ho : Observed b side d m l z δ)
    (hw : Window.Ready (house b m) l δ (W i)) :
    ∃ t, Segment a γ (sounds W) z.1 i t := by
  obtain ⟨t,hn,hc,ht⟩ := ho
  let r := scale b m l
  have hr : 0 < r := div_pos hpos hw.rate
  have he : graph (sounds W i) z.1 = z.dilate r :=
    graph_scale ((hw.grad (hl ▸ l.event_mem_look ..)).trans (hp.cov m))
  have eq (s) : flow a.g s (graph (sounds W i) z.1) = (z.advance b.g s).dilate r := by
    rw [he,h.day.g]
    exact Sky.atTime_dilate hr
  have hc' := (ht t right_mem_uIcc).1
  refine ⟨t,hn,?_,?_,?_⟩
  · rw [he,h.day.g]
    exact (Sky.livesTo_dilate hr).mpr (hp.lives hc'.toLook)
  · intro s hs
    rw [eq,h.day.g]
    obtain ⟨k,hk⟩ := ht s hs
    have hcℓ := hw.cloud hk
    refine ⟨h.lit (region_dilate hp.toDeck k.region hr), ready_phase (s := house b m) hw hcℓ, ?_,
      hb.packet (h.fieldAt k.region) i hcℓ⟩
    exact graph_scale ((hw.grad hk).trans (k.cov m))
  · rw [eq]
    exact h.cont.black (region_dilate hp.toDeck hc'.region hr) (hp.zone.eligible.dilate hc hr)

/-! ### The arc -/

structure Signal (b : Scope e n) (side : Side) (a : Shade) (g : Hy (Grid Met))
    (γ : Hy (Grid Shade)) (v z : Sky) (W : Bool → Window) (φ : Phases)
    (R : Set (V 4)) : Prop extends Persistent b side a g γ where
  arc : Stroke b side side v z
  air : Air b.g z W φ
  broadcast : ∃ q, Broadcast b.g (metrics γ) z q W
  probes (i) : ∃ t, Segment a γ (sounds W) z.1 i t
  shield : Shield b side v z (halo W φ) R
  silent {x : V 4} : x ∈ b.heart → x ∉ closure R → Muted (metrics γ) x
  sealed : side = .receive → b.Seal g z (-2)
  resonant : speed b.g (Beat.diff (sounds W)) z = 0
  space : 0 < bil (b.g z.1)⁻¹ (grad (Beat.diff (sounds W)) z.1) (grad (Beat.diff (sounds W)) z.1)

def Bound (a : Shade) (γ : Hy (Grid Shade)) (φ : Phases) (w : Sky) : Prop :=
  Lit a γ w ∧ Holds (metrics γ) φ w

lemma Bound.near (h : Bound a γ φ w) : ∀ᶠ z in 𝓝 w, Bound a γ φ z := by
  filter_upwards [h.1.good.eventually,h.1.clear.eventually,h.1.fine.eventually,h.2.eventually]
    with _ hg hc hf hb
  exact ⟨⟨hg,hc,hf⟩,hb⟩

namespace Signal

variable {R : Set (V 4)} (h : Signal b side a g γ v z W φ R)
include h

lemma bound (j : Stroke b side side v (z.advance b.g s)) : Bound a γ φ (z.advance b.g s) := by
  obtain ⟨_,hb⟩ := h.broadcast
  exact ⟨h.lit j.region,h.air.holds hb (h.arc.lives j.toLook) (h.fieldAt j.region)
    fun hn => h.silent j.heart fun hcl => hn (h.shield.shadow j.toLook hcl).1⟩

def End (g : Met) (γ : Hy (Grid Shade)) (z : Sky) (W : Bool → Window) (s : ℝ) : Prop :=
  Nearby (flow g s z) (fun t => ∀ i j, (γ i j).y =ᵈ[t] 0) ∨
  (Fades g γ z s (Beat.diff (sounds W)) ∧
    ∀ i, Tiny (profileH 0 (some i) (metrics γ)) (flow g s z))

lemma path (hs : Stir (Beat.diff (sounds W)) z) :
    ∃ c r, 0 ∈ uIoo c r ∧ Black γ (z.advance b.g c) ∧ End b.g γ z W r ∧
      ∀ s ∈ uIcc c r, Look b side v (z.advance b.g s) ∧ Bound a γ φ (z.advance b.g s) := by
  obtain ⟨c,j,hc,he⟩ := h.arc.central
  have hblk := h.cont.black j.region he
  cases side with
  | receive =>
    have k := h.arc.past rfl (show (-2:ℝ) ≤ 0 by norm_num)
    refine ⟨c,-2, ?_, hblk, Or.inr ⟨?_,?_⟩,?_⟩
    · have hc' : 0 < c := by simpa [orient] using hc
      exact ⟨lt_of_le_of_lt (min_le_right ..) (by norm_num),hc'.trans_le (le_max_left ..)⟩
    · exact h.cont.fades rfl z h.arc.region (-2) (by norm_num) (h.sealed rfl) _
        (hs.sweep h.arc.toLook h.arc.region (by norm_num))
    · apply (h.fieldAt k.region).thin
      apply h.silent k.heart
      intro hn
      have ht := (h.shield.shadow k.toLook hn).2
      rw [Sky.t_advance] at ht
      linarith only [ht]
    · intro s hmem
      have l := h.arc.during j k s hmem
      exact ⟨l.toLook,h.bound l⟩
  | send =>
    obtain ⟨u,hu,k,hout⟩ := h.arc.finish rfl
    have hc' : c < 0 := by simpa [orient] using hc
    have hcst : ContinuousAt (z.advance b.g) u :=
      (h.arc.lives k.toLook).cd1.continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    have hall := hout.and ((hcst.eventually (h.bound k).near).filter_mono nhdsWithin_le_nhds)
    obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
    obtain ⟨⟨-,hr₁,hr₂⟩,-⟩ := @hr' r ⟨hr,le_rfl⟩
    have hr₀ := hu.trans_lt hr
    refine ⟨c,r,?_,hblk,Or.inl (h.cont.exterior rfl _ hr₁ hr₂),?_⟩
    · exact ⟨lt_of_le_of_lt (min_le_left ..) hc',hr₀.trans_le (le_max_right ..)⟩
    · rw [uIcc_of_le (hc'.trans hr₀).le]
      intro s hmem
      rcases le_or_gt s u with hsu | hus
      · have l := h.arc.during j k s (Icc_subset_uIcc ⟨hmem.1,hsu⟩)
        exact ⟨l.toLook,h.bound l⟩
      · obtain ⟨⟨hl,-⟩,hb⟩ := @hr' s ⟨hus,hmem.2⟩
        exact ⟨hl,hb⟩

lemma listen [HitAPI] : OnPath a (sounds W) z := by
  obtain ⟨q,hb⟩ := h.broadcast
  have sm : Sm (Beat.diff (sounds W)) z.1 :=
    (hb.phase _ (hb.event false)).sub (hb.phase _ (hb.event true))
  have hf := h.fieldAt h.arc.region
  have sd : Sm (speed b.g (Beat.diff (sounds W))) z :=
    (sm.fderiv.comp sm_fst).clm_apply (sm_fst.comp hf.gen)
  obtain ⟨ht,hs⟩ := transverse hf.sliced hf.ne sd.diff h.resonant h.space
  have stir : Stir (Beat.diff (sounds W)) z := ⟨sm,hs⟩
  obtain ⟨c,r,hcr,hc,hr,hj⟩ := h.path stir
  apply HitAPI.onPath (γ := γ) (c := c) (r := r)
  refine ⟨h.cont.base,hcr,?_,⟨φ,h.air.eq,?_⟩,?_,?_,?_,?_,?_,?_,h.probes⟩
  all_goals rw [h.day.g]
  · intro s hs
    exact ⟨h.arc.lives (hj s hs).1,(hj s hs).2.1⟩
  · exact h.air.profiles hb hf fun s hs => ⟨h.arc.lives (hj s hs).1,(hj s hs).2.2⟩
  · exact h.resonant
  · exact h.space
  · exact ht
  · exact fun s hs => stir.slide h.arc.toLook (hj s hs).1
  · exact hc
  · exact hr

end Signal

/-! ## The shortlist argument -/

/-- An arc from `v`, two probes from pose sources; meetings at `z.1`. -/
structure Trial where
  z : Sky
  v : Sky
  d : Side
  p : Bool → V 3
  l : Bool → Pose

variable {c : Trial}

def Trial.y (c : Trial) (i : Bool) : Sky := (c.z.1,c.p i)

def Trial.pitch (b : Scope e n) (m : ℕ) (c : Trial) (i : Bool) : V 4 :=
  (c.l i).q (house b m) c.z.1

def Trial.support (c : Trial) : Option Bool → Sky
  | none => c.v
  | some i => (c.l i).source

def Win (b : Scope e n) (a : Shade) (c : Trial) : Prop :=
  ∀ ψ : Phases, (∀ i, Emits b.g (c.l i).z (c.l i).p (c.l i).f (ψ i) c.z.1) →
    OnPath a ψ c.z

structure Resonant (g : Met) (z : Sky) (q : Bool → V 4) : Prop where
  wav (i) : Wav (g z.1) (q i)
  space : 0 < bil (g z.1)⁻¹ (q false - q true) (q false - q true)
  positive (i) : 0 < q i ⬝ᵥ (z.rayGen g).1
  resonant : (q false - q true) ⬝ᵥ (z.rayGen g).1 = 0

structure Legal (b : Scope e n) (side : Side) (m : ℕ) (c : Trial) : Prop where
  arc : Stroke b side side c.v c.z
  probe (i) : Stroke b side c.d (c.l i).source (c.y i)
  valid (i) : (c.l i).Valid e.farm (Cal.cap false) (house b m)
  event (i) : (c.l i).e = c.z.1
  safe (i) : Safe b m side c.v c.z (c.l i).source
  pair : Pose.Pair (house b m) (c.l false) (c.l true)
  resonant : Resonant b.g c.z (c.pitch b m)

structure Live (b : Scope e n) (side : Side) (m : ℕ) (c : Trial)
    (W : Bool → Window) (δ : ℝ) : Prop extends Legal b side m c where
  track (i) : Observed b side c.d m (c.l i) (c.y i) δ
  ready (i) : Window.Ready (house b m) (c.l i) δ (W i)

variable [EAlg.Reduced.Interaction.Cd4API]

lemma Legal.aim (h : Legal b side m c) :
    ∃ t, Aim b.g c.z (c.pitch b m) t :=
  let z := h.arc.arrives
  (green z.regular.sliced z.ne h.resonant.wav h.resonant.space.ne'
    (h.resonant.positive false).ne' h.resonant.resonant).aim

namespace Live

variable (h : Live b side m c W δ)
include h

lemma look (i) : c.z.1 ∈ (c.l i).look (house b m) δ :=
  h.event i ▸ (c.l i).event_mem_look ..

lemma grad_pitch (i) : grad (sounds W i) c.z.1 = c.pitch b m i :=
  (h.ready i).grad (h.look i)

lemma cloud (i) : c.z.1 ∈ (W i).cloud := (h.ready i).cloud (h.look i)

lemma smooth (i) : Sm (sounds W i) c.z.1 := (ready_phase (h.ready i) (h.cloud i)).sm

lemma spread : ∃ φ, Air b.g c.z W φ := by
  apply air h.smooth _ (fun i => (h.ready i).isOpen.mem_nhds (h.cloud i)) (h.arc.sm _ h.arc.heart)
  · exact h.arc.lives h.arc.zero.toLook
  · intro i
    rw [speed, ← grad_dot, carrierOf, grad_signed, h.grad_pitch, smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero (by cases i <;> simp [signOf]) (h.resonant.positive i).ne'

variable [HitAPI]

lemma win (hp : Persistent b side a g γ) (ha : Air b.g c.z W φ)
    (hb : Broadcast b.g (metrics γ) c.z (c.pitch b m) W)
    {R} (hs : Shield b side c.v c.z (halo W φ) R)
    (hm : ∀ x ∈ b.heart, x ∉ closure R → Muted (metrics γ) x)
    (he : side = .receive → b.Seal g c.z (-2)) :
    Win b a c := by
  have hn : Signal b side a g γ c.v c.z W φ R := by
    refine ⟨hp, h.arc, ha, ⟨_,hb⟩, ?_, hs, hm _, he, ?_, ?_⟩
    · exact fun i => hp.segment (z := c.y i) hb i (h.probe i) (h.event i)
        (h.valid i).pos (h.track i) (h.ready i)
    · rw [speed, ← grad_dot, grad_diff h.smooth, h.grad_pitch, h.grad_pitch]
      exact h.resonant.resonant
    · rw [grad_diff h.smooth, h.grad_pitch, h.grad_pitch]
      exact h.resonant.space
  intro ψ hψ
  exact hn.listen.congr fun i => (hψ i).unique ((h.ready i).emits (h.look i))

end Live

variable [HitAPI] [ProbeAPI]

lemma sealed_report {N : ℕ} {s : Stack N} {windows : Fin N → Bool → Window}
    {U : Set (V 4)} {ε} {i}
    (hs : Shield b side v z U (s.region (house b m) ε))
    (hr : s.Report (house b m) windows ε g i) (hd : side = .receive) :
    b.Seal g z (-2) := by
  intro y hy t ht d hsub hne r c
  refine (hr.quiet ?_ d hsub hne r c).2
  filter_upwards [hy (hs.tail hd), ht] with _ hle hlt
  exact hle _ hlt

abbrev RepeatOK (b : Scope e n) (m : ℕ) := Rendered e false (b.s.rep m)

lemma select (hd : Day b side a) (hp : Showplace b m) (hm : 0 < m) (hr : RepeatOK b m) :
    ∃ B, Thin B ∧ ∀ c, Legal b side m c → (∀ r, Public b B (c.support r)) → Win b a c := by
  obtain ⟨N,hN⟩ := ProbeAPI.reports hr
  let fail (c : Trial) := Legal b side m c ∧ ¬Win b a c
  suffices h : ∃ B, Thin B ∧ ∀ c : Trial, (∀ r, Public b B (c.support r)) → ¬fail c by
    obtain ⟨B,hb,hg⟩ := h
    exact ⟨B,hb,fun c hl hpub => Classical.byContradiction fun hn => hg c hpub ⟨hl,hn⟩⟩
  -- Rule out N mutually private failures.
  apply shortlist hp Trial.support fail (N := N)
  intro c hc hf
  have leg := fun i => (hc i).1
  choose t ht using fun i => (leg i).aim
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ho⟩ := (pos.and (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => observed ((leg i).probe j) m)).exists
  let s : Stack N := ⟨fun i => (c i).l,t,δ⟩
  have hs : s.Valid e.farm (Cal.cap false) (house b m) := by
    refine ⟨hδ, fun i => (leg i).valid, ?_,
      fun i => ((leg i).event false).trans ((leg i).event true).symm, fun i => (leg i).pair, ?_⟩
    · intro i j
      change (t i j).Valid (house b m) ((c i).l j)
      rw [Target.Valid,(leg i).event]
      exact (ht i).valid j
    · intro i k hne j l
      exact Far.privacy hp ((leg i).probe j).toLook ((leg k).probe l).toLook
        (hf i k hne (some j) (some l))
  -- Pick windows, then sufficiently small aperture.
  obtain ⟨W,hw,hrep⟩ := hN s hs
  change s.Ready (house b m) W at hw
  have live i : Live b side m (c i) (W i) δ := ⟨leg i,ho i,hw i⟩
  choose φ ha using fun i => (live i).spread
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, Shield b side (c i).v (c i).z (halo (W i) (φ i))
      (s.region (house b m) ε) := by
    refine eventually_all.mpr fun i => shield hp (leg i).arc.toLook ?_ (leg i).arc.ok
      (fun k j => ((leg k).probe j).ok) (ha i).near
    intro k j
    rcases eq_or_ne i k with rfl | hne
    · exact (leg i).safe j
    · exact (hf i k hne none (some j)).safe
  obtain ⟨ε,hε,hs⟩ := (pos.and
    (small.filter_mono nhdsWithin_le_nhds)).exists
  -- Now some replica must win.
  obtain ⟨σ,i,hσ,hreport⟩ := hrep ε hε
  change s.Report (house b m) W ε (siteGrid σ) i at hreport
  obtain ⟨γ,hγ⟩ := hd.continueGrid hm hr hσ
  have bc := broadcast hreport (hw i) (leg i).event
    (fun _ => rfl) (ht i) hγ.metric
  refine (hc i).2 ((live i).win ⟨hd,hγ⟩ (ha i) bc (hs i) ?_ (sealed_report (hs i) hreport))
  exact fun _ hx => muted hreport hγ.metric hx.1 hx.2

variable [Cal.SiteData] [StoryAPI] [GeometryAPI] [HutAPI]

structure Exhibition (b : Scope e n) (side : Side) (a : Shade) (B : Set Sky) : Prop
    extends Deck b where
  day : Day b side a
  thin : Thin B
  poles_sub : poles b ⊆ B
  wins {m : ℕ} {c : Trial} : 0 < m → Legal b side m c →
    (∀ r, Public b B (c.support r)) → Win b a c

lemma exhibit (hd : Day b side a) : ∃ B, Exhibition b side a B := by
  have p : Deck b := ⟨hd.ok.hut,GeometryAPI.geom hd.ok⟩
  have aux (m) (hm : 0 < m) := hd.ok.render.rep hm
  choose B ht hw using fun m hm =>
    select hd ⟨p,(aux m hm).bare.story.posture.header⟩ hm (aux m hm)
  refine ⟨poles b ∪ ⋃ m, ⋃ hm, B m hm, p, hd,
    (thin_poles b).union (thin_iUnion fun m => thin_iUnion (ht m)), subset_union_left, ?_⟩
  exact fun {m} {c} hm hl hp => hw m hm c hl
    (fun r => (hp r).mono (subset_trans (subset_iUnion₂ (s := B) m hm) subset_union_right))

/-! ## Making trials -/

variable {p p' : V 3} {k k' : V 4}

/-- Probe frequency at the meeting. -/
structure Note (b : Scope e n) (x : V 4) (p : V 3) (k : V 4) : Prop where
  sliced : Sliced (b.g x)
  ne : p ≠ 0
  along : ∃ r > (0:ℝ), k = r • Sky.cov b.g (x,p)

namespace Note

variable (h : Note b x p k)
include h

lemma wav : Wav (b.g x) k := by
  obtain ⟨r,hr,rfl⟩ := h.along
  exact (wav_spec h.sliced h.ne).smul hr

lemma sound (hn : p' ≠ 0) (ht : tint b (x,p) ≠ tint b (x,p')) :
    0 < k ⬝ᵥ tang (b.g x) p' := by
  have hs := h.sliced
  obtain ⟨r,hr,rfl⟩ := h.along
  rw [smul_dotProduct,smul_eq_mul]
  refine mul_pos hr (lt_of_le_of_ne ?_ ?_)
  · exact (wav_spec hs h.ne).mono hs _ (tang_causal hs hn)
  · exact Ne.symm ((wav_tang_zero_iff hs h.ne hn).not.mpr
      (tint_dir (z := (x,p)) (w := (x,p')) rfl h.ne hn ht))

lemma pitch_pos (hn : p' ≠ 0) (ht : tint b (x,p) ≠ tint b (x,p')) :
    0 < k ⬝ᵥ (Sky.rayGen b.g (x,p')).1 := by
  rw [Sky.fst_rayGen]; exact h.sound hn ht

lemma pair (h' : Note b x p' k') (ht : tint b (x,p) ≠ tint b (x,p')) :
    bil (b.g x)⁻¹ k k' < 0 := by
  obtain ⟨r,hr,rfl⟩ := h'.along
  rw [bil_smul_right]
  apply mul_neg_of_pos_of_neg hr
  change k ⬝ᵥ ((b.g x)⁻¹ *ᵥ Bichar.wav (b.g x) p') < 0
  rw [raise_wav h.sliced h'.ne, dotProduct_smul, smul_eq_mul]
  exact mul_neg_of_neg_of_pos (aff_neg h.sliced h'.ne) (h.sound h'.ne ht)

lemma space (h' : Note b x p' k') (ht : tint b (x,p) ≠ tint b (x,p')) :
    0 < bil (b.g x)⁻¹ (k-k') (k-k') := by
  rw [bil_sub_left,bil_sub_right,bil_sub_right,h.wav.null,h'.wav.null]
  linarith only [h.pair h' ht,h'.pair h ht.symm]

end Note

open scoped _root_.ContDiff

def Tuned (u : ℝ → ℝ) := ContDiff ℝ ∞ u ∧ 0 < deriv u 0

lemma tune_id : Tuned id := ⟨contDiff_id, by simp⟩

def pose (v : Sky) (x : V 4) (u : ℝ → ℝ) : Pose :=
  ⟨v.1,v.2,u,x⟩

variable {u : ℝ → ℝ}

lemma Stroke.pose_valid (h : Stroke b side d v z) (hu : Tuned u) :
    ∀ᶠ m in atTop, (pose v z.1 u).Valid e.farm (Cal.cap false) (house b m) :=
  (h.eventually_clear h.ok).mono fun m hm =>
    ⟨h.safety.tube_patch v.1 h.eligible.1.1, house_beam m h.ok, hm, hu.1, hu.2, h.wide.reaches,
      fun he => h.distinct (congr_fun he 0), h.closed⟩

variable [DeployAPI]
variable {B : Set Sky}

/-- Untuned probe phase. -/
structure Voice (b : Scope e n) (side d : Side) (B : Set Sky) (v : Sky)
    (x : V 4) (p : V 3) (f : V 4 → ℝ) : Prop where
  stroke : Stroke b side d v (x,p)
  common : Public b B v
  zero : f x = 0
  eik : Eik b.g f x
  emits : Emits b.g v.1 v.2 id f x
  grad_q : grad f x = (pose v x id).q b.shell x
  note : Note b x p (grad f x)

lemma Exhibition.voice (hd : Exhibition b side a B) (h : Stroke b side d v (x,p))
    (hv : Public b B v) :
    ∃ f, Voice b side d B v x p f := by
  let l := pose v x id
  obtain ⟨m,hm,hvld⟩ := ((eventually_gt_atTop 0).and (h.pose_valid tune_id)).exists
  obtain ⟨win,hw⟩ := DeployAPI.solo (hd.day.ok.render.rep hm) hvld zero_lt_one
  change Window.Ready (house b m) l 1 win at hw
  have look := l.event_mem_look (house b m) 1
  refine ⟨win.phase, h,hv,hw.value look, ready_phase (s := house b m) hw hw.event, hw.emits look,
    hw.grad look, h.arrives.regular.sliced, h.arrives.ne, scale b m l, div_pos hvld.pos hw.rate, ?_⟩
  exact (hw.grad look).trans (Look.cov (l := l) h.toLook m)

lemma Voice.tune (h : Voice b side d B v x p f) (hu : Tuned u) :
    Sm (u ∘ f) x ∧ grad (u ∘ f) x = (pose v x u).q b.shell x ∧
      Note b x p (grad (u ∘ f) x) := by
  refine ⟨?_,?_⟩
  · exact Sm.comp (Eventually.of_forall fun _ => hu.1.contDiffAt) h.eik.sm
  rw [Chord.grad_after h.eik.sm hu.1,h.zero]
  constructor
  · rw [h.grad_q,Pose.q,Pose.q,smul_smul,← mul_div_assoc]
    rw [show deriv (pose v x id).f 0 = 1 by simp [pose],mul_one]
    rfl
  · obtain ⟨r,hr,he⟩ := h.note.along
    exact ⟨h.note.sliced,h.note.ne,_,mul_pos hu.2 hr,by rw [he,mul_smul]⟩

lemma Exhibition.test (hd : Exhibition b side a B)
    (h : Stroke b side side v (x,p)) (hv : Public b B v)
    {w : Bool → Sky} {r : Bool → V 3} {F : Bool → ℝ → ℝ} {ψ : Phases}
    (hp : ∀ i, Voice b side d B (w i) x (r i) (ψ i))
    (hf : ∀ i, Tuned (F i))
    (ht : tint b (x,r false) ≠ tint b (x,r true))
    (ht' : ∀ i, tint b (x,p) ≠ tint b (x,r i)) :
    let φ : Phases := fun i => F i ∘ ψ i
    speed a.g (Beat.diff φ) (x,p) = 0 → OnPath a φ (x,p) := by
  intro φ hres
  let c : Trial := ⟨(x,p), v, d, r, fun i => pose (w i) x (F i)⟩
  have j i : Stroke b side d (c.l i).source (x,r i) := (hp i).stroke
  have htune := fun i => (hp i).tune (hf i)
  have hn i : Note b x (r i) (grad (φ i) x) := (htune i).2.2
  have hz (m) : Resonant b.g (x,p) (c.pitch b m) := by
    rw [show c.pitch b m = fun i => grad (φ i) x from funext fun i => (htune i).2.1.symm]
    refine ⟨fun i => (hn i).wav, (hn false).space (hn true) ht,
      fun i => (hn i).pitch_pos h.arrives.ne (ht' i).symm, ?_⟩
    rw [hd.day.g, speed, ← grad_dot, grad_diff (ψ := φ) (fun i => (htune i).1)] at hres
    exact hres
  have often : ∀ᶠ m in atTop, Legal b side m c := by
    filter_upwards [eventually_all.mpr fun i => (hp i).stroke.pose_valid (hf i),
      eventually_all.mpr fun i => h.eventually_safe (j i) rfl (ht' i),
      (j false).eventually_safe (j true) rfl ht,
      (j true).eventually_safe (j false) rfl ht.symm] with m hl hs h₁ h₂
    exact ⟨h, j, hl, fun _ => rfl, hs, Safe.pair (j false).toLook (j true).toLook h₁ h₂, hz m⟩
  obtain ⟨_,hm,hl⟩ := ((eventually_gt_atTop 0).and often).exists
  refine hd.wins hm hl ?_ φ ?_
  · rintro (_|i)
    · exact hv
    · exact (hp i).common
  · exact fun i => (hp i).emits.comp (F i)

lemma Exhibition.challenge (hd : Exhibition b side a B)
    (hx : x ∈ b.area side) (ht : x ∉ e.safety.tent) (hne : Dense {p | (x,p) ∉ B})
    {arcs : Finset (V 3)}
    (harc : ∀ p ∈ arcs, ∃ v, Stroke b side side v (x,p) ∧ Public b B v) :
    Challenge a x arcs := by
  obtain ⟨d,w,r,hk,hpair,hdet⟩ := hd.basis hx ht
    (arcs.finite_toSet.image fun p => tint b (x,p)) hd.poles_sub hne
  choose ψ hp using fun i => hd.voice (hk i).1 (hk i).2.1
  choose s hs he using fun i => (hp i).note.along
  refine ⟨ψ, fun i => ⟨(hp i).zero, ?_⟩, ?_, ?_, ?_⟩
  · rw [hd.day.g]
    exact (hp i).eik
  · intro i u hu
    rw [graph_scale (z := (x,r i)) (he i)]
    have hr := region_dilate hd.toDeck (region_dilate hd.toDeck (hp i).stroke.region (hs i)) hu
    exact ⟨hd.day.good hr,hd.day.clear hr⟩
  · have eq : (Matrix.of fun i => grad (ψ i) x) =
        Matrix.diagonal s * (Matrix.of fun i => Sky.cov b.g (x,r i)) := by
      ext i j
      rw [Matrix.of_apply,he,Matrix.diagonal_mul]; rfl
    rw [eq, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hs i).ne') hdet
  · intro p hp'
    obtain ⟨v,j,pub⟩ := harc p hp'
    have ht' (i) : tint b (x,p) ≠ tint b (x,r i) := fun he' => (hk i).2.2 ⟨p,hp',he'⟩
    constructor
    · intro i
      rw [hd.day.g,speed,← grad_dot]
      exact (hp i).note.pitch_pos j.arrives.ne (ht' i).symm
    · intro l hne F hF
      exact hd.test j pub (fun i => hp (l i)) hF (hpair _ _ hne) (fun i => ht' (l i))

/-! ## Open visibility and conclusion -/

def door (b : Scope e n) : Side → Set Sky
  | .receive => b.recv
  | .send => b.send

def visible (b : Scope e n) (side : Side) (a : Shade) : Set Sky :=
  {z | z.1 ∉ e.safety.tent ∧ z ∈ door b side ∧ (∃ v, Look b side v z) ∧
    a.Good z ∧ a.Clear z}

namespace Exhibition

variable (h : Exhibition b side a B)
include h

lemma open_vis : IsOpen (visible b side a) := by
  have ho : IsOpen (door b side) := by
    cases side
    · exact h.zone.recv.isOpen
    · exact h.zone.send.isOpen
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨ht,hd,⟨v,j⟩,hg,hc⟩
  exact ((continuous_fst.tendsto z).eventually (h.safety.closed_tent.isOpen_compl.eventually_mem ht))
    |>.and ((ho.eventually_mem hd).and (j.near.and (hg.eventually.and hc.eventually)))

lemma vis (j : Look b side v z) (hz : z ∈ b.region side) (ht : z.1 ∉ e.safety.tent) :
    z ∈ visible b side a := by
  refine ⟨ht, ?_, ⟨v,j⟩, h.day.good hz, h.day.clear hz⟩
  cases side
  · exact hz
  · exact hz.1

lemma cover (hx : x ∈ b.area side) (ht : x ∉ e.safety.tent) :
    ∃ p, (x,p) ∈ visible b side a := by
  cases side
  · obtain ⟨_,_,j,hd⟩ := h.cover_recv hx ht
    exact ⟨_, h.vis j hd ht⟩
  · obtain ⟨_,_,j,hd⟩ := h.cover_send hx ht
    exact ⟨_, h.vis j ⟨hd,hx⟩ ht⟩

lemma outside (hz : z ∈ visible b side a) (hx : z.1 ∉ b.area side) :
    a.y =ᵈ[z] 0 := by
  cases side
  · exact absurd hz.2.1.1 hx
  · have hs := hz.2.1
    apply h.day.exterior rfl z hs
    obtain ⟨t,-,hp,-⟩ := hs.2
    exact fun hc => hx ⟨hc, (arr (v := z) hp).symm.mem.1⟩

lemma offers : Offers a (visible b side a) B where
  open_vis := h.open_vis
  good := fun _ hz => hz.2.2.2
  thin := h.thin
  challenge x hv hd := by
    by_cases hx : x ∈ b.area side
    · obtain ⟨_,hk⟩ := hv
      refine Or.inr fun _ ha => h.challenge hx hk.1 hd fun p hp => ?_
      obtain ⟨hz,hn⟩ := ha p hp
      obtain ⟨v,j⟩ := hz.2.2.1
      exact ⟨v, ⟨j, j.ordinary j.wide (fun hb => hn (h.poles_sub hb)),
        (h.area_heart hx).1, id⟩, side, (x,p), j, hn⟩
    · exact Or.inl fun _ hz => h.outside hz hx

end Exhibition

open Branching.EAlg SmoothBranching.EAlg

lemma weak_trace (ha : a.Good z) : Distr.Weak (tracePart a.g a.w) z.1 := by
  have sm := (((ha.vacuum.sm.clm ten).clm mat).beat_matrix_inv
    (det_ten ha.slice)).clm dualTen
  have hw := ha.vacuum.weak_w.clm_apply (sm.clm dotDual.toContinuousLinearMap)
  apply (hw.beat_smul (Sm.const (4:ℝ)⁻¹)).congr
  exact Eventually.of_forall fun y _ => (show _ = (4:ℝ)⁻¹ * tr (ten (a.g y)) (a.w y) from
    div_eq_inv_mul ..)

def residual (a : Shade) (X : Sq (V 4 → V 4)) : Sq (V 4 → ℝ) :=
  tracePart a.g (subGauge a X).w

variable [GaugeAPI] [ChallengeAPI]

lemma result (hd : Day b side a) :
    ∃ X : Sq (V 4 → V 4), ∃ f : Sq (V 4 → ℝ), Sunlight b side a X f := by
  obtain ⟨_,h⟩ := exhibit hd
  obtain ⟨X,hX⟩ := ChallengeAPI.rigid h.offers
  refine ⟨X,residual a X,?_,?_,?_⟩
  · intro x hx ht
    obtain ⟨p,hv⟩ := h.cover hx ht
    obtain ⟨hw,hy,-⟩ := hX _ hv
    have hg := GaugeAPI.good_sub hv.2.2.2.1 hw
    rw [← hd.g]
    refine ⟨hw,weak_trace hg,(GaugeAPI.conformal hg ?_).congr_sub ?_⟩
    · exact hy.congr_sub (Eventually.of_forall fun _ _ => sub_zero _)
    · exact Eventually.of_forall fun _ _ => (sub_sub ..).symm
  · rintro rfl x hx ht
    obtain ⟨p,hv⟩ := h.cover hx ht
    filter_upwards [(continuous_id.prodMk (continuous_const (y := p))).continuousAt.eventually
      (h.open_vis.eventually_mem hv)] with y hy hn
    exact (hX _ hy).2.2 (hd.exterior rfl _ hy.2.1 hn)
  · rintro rfl v hv t ht hz
    have hr := h.zone.recv_past (h.zone.O_recv hv) ht.le
    simpa only [hd.g] using (hX _ (h.vis ((h.launch hv).look_past ht) hr hz)).2.1

lemma sunAPI : SunAPI where
  recover := result

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Beat.Radio.sunAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Radio
