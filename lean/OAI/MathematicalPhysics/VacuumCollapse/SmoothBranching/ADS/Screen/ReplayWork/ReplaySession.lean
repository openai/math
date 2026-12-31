module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ReplayWork.ReplayTransit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Sea
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory

/-!
# Replay sessions

ADS qscreen/qpre.

Fix axes of the solver's choice, and rerun at some common finer
width around the existing solution. This includes the ordinary solve
(use zero changes). We provide a calculus for paths of these sessions:
across plans, through control perturbations, and through momentum
space at the finer width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ReplayWork

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow

open ZoomCalc Ext Wave Wave.Lab Echo Kin Kiosk
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

structure Desk where
  q : Pilot
  k : ℝ
  σ : Speed
  M : Option Marks
  Z : Plan

variable (d : Desk)

structure Session (d : Desk) where
  plan : Plan
  p : WallTen
  χ : Signal
  dp : WallTen
  dχ : Signal

def Desk.raw (P : Plan) (p : WallTen) (χ : Signal) : Session d :=
  ⟨P, p, χ, 0, 0⟩

variable {d}

namespace Session

variable (a : Session d)

def pitch : WallTen := a.p + a.dp

def song : Signal := a.χ + a.dχ

/-- Admissibility everywhere in this file uses the coarsest
allowed bound on perturbations. -/
structure OK [Tidy] : Prop where
  enable : Enabled d.q d.k a.plan d.σ a.p d.M a.χ
  change : Change d.k (s 819) a.plan d.Z d.M a.dp a.dχ

end Session

def Rises (χ : K → Signal) : Prop := ∀ t, Arc (fun z => χ z t)

/-- A path of sessions. Movement of the plan localizes to an
equivalent width; the common finer plan always stays fixed. -/
structure Take [Tidy] (a : K → Session d) : Prop where
  ok : ∀ z ∈ delta, (a z).OK
  slide : Sliding d.k (fun z => (a z).plan)
  p : Arises (fun z => (a z).p)
  χ : Rises (fun z => (a z).χ)
  dp : Arises (fun z => (a z).dp)
  dχ : Rises (fun z => (a z).dχ)

section
variable [Solo]

abbrev Desk.N (d : Desk) := panel d.q d.M

namespace Session
variable (a : Session d)

def axes : KMat 3 3 := (lead d.q a.plan.s d.σ a.p).Q

def state : Act := rerun d.q a.plan.s d.σ a.p d.M a.χ d.Z.s a.dp a.dχ

abbrev b : Burden := a.state.sound

def D : WallTen := drive d.σ a.b.1

end Session

def Skinny (a : K → Session d) : Prop :=
  ∀ z ∈ delta, High d.q.width ((a z).axes - (a 0).axes)

end

section
variable {q : Pilot} {k v : ℝ} {P Z : Plan} {σ : Speed} {p : WallTen}
  {M : Option Marks} {χ : Signal}

theorem enabled_pitch [Tidy] (h : Enabled q k P σ p M χ) :
    P.Signal k (lumen/2 - PredMeter) p :=
  ⟨h.signal, h.face, h.cost⟩

theorem change_lifts (h : Change k v P Z M p χ) : Lifts χ := by
  cases M with
  | none => rw [h.absent rfl]; exact LiftsOn.const 0
  | some μ => exact (h.present μ rfl).1.lifts

variable {B : K → Plan}

theorem tone_drift (h : Lifts χ) : UseTone (drift k B) (fun _ => χ) :=
  ⟨(LiftsOn.snd .id).post h, fun h => h.elim⟩

theorem grow_drift [Tidy] (hv : (drift k B).Valid)
    (h : ∀ t, Enabled q k (B t) σ p M χ) :
    UseGrow q (drift k B) (fun _ => σ) (fun _ => p) M (fun _ => χ) :=
  ⟨hv, fun t _ => h t, item_speed (h 0).speed, drift_face (fun t => enabled_pitch (h t)),
    fun _ h => h.elim, tone_drift (h 0).lifts⟩

theorem change_drift (h : ∀ t, Change k v (B t) Z M p χ) :
    UseChange (drift k B) v Z M (fun _ => p) (fun _ => χ) :=
  ⟨fun t _ => h t, fun h => h.elim, tone_drift (change_lifts (h 0)),
    drift_face (B := fun _ => Z) (fun _ => (h 0).signal)⟩

theorem tone_snap {χ : K → Signal} (h : ∀ z ∈ delta, Lifts (χ z)) (ha : Rises χ) :
    UseTone (snap k B) (fun z => χ z.val) :=
  ⟨snap_lifts χ h (fun _ h => h.1), by rintro _ _ ⟨rfl, rfl⟩; exact ha⟩

end

/-- Arising data reparametrized at zero. -/
theorem Sliding.reparam [ArcTheory] {k : ℝ} {B : K → Plan}
    (hs : Sliding k B) {f} (hf : Arc f) (hm : Set.MapsTo f delta delta)
    (hf0 : f 0 = 0) :
    Sliding k (fun z => B (f z)) where
  step := hs.step
  arcL x := (hs.arcL x).comp hf hm
  width x _ hz := by change Price 20 (_ / (B (f 0)).s.L x - 1); rw [hf0]; exact hs.width x (hm hz)
  arcR x := (hs.arcR x).comp hf hm
  gauge x _ hz := by change Price _ (_ - (B (f 0)).s.r x); rw [hf0]; exact hs.gauge x (hm hz)

namespace Take

variable [Tidy] {a : K → Session d}

theorem pitch (h : Take a) : Arises (fun z => (a z).pitch) :=
  fun _ _ => (h.p _ _).add (h.dp _ _)

theorem song (h : Take a) : Rises (fun z => (a z).song) :=
  fun _ => (h.χ _).add (h.dχ _)

theorem zero (h : Take a) : (a 0).OK := h.ok 0 zero_mem_delta

theorem reparam [ArcTheory] (h : Take a) {f} (hf : Arc f) (hm : Set.MapsTo f delta delta)
    (hs : Sliding d.k (fun z => (a (f z)).plan)) :
    Take (fun z => a (f z)) :=
  ⟨fun _ hz => h.ok _ (hm hz), hs, fun _ _ => (h.p _ _).comp hf hm,
    fun _ => (h.χ _).comp hf hm, fun _ _ => (h.dp _ _).comp hf hm,
    fun _ => (h.dχ _).comp hf hm⟩

theorem grow (h : Take a) :
    UseGrow d.q (snap d.k (fun z => (a z).plan)) (fun _ => d.σ)
      (fun z => (a z.val).p) d.M (fun z => (a z.val).χ) :=
  ⟨h.slide.valid (fun _ hz => (h.ok _ hz).enable.valid), fun _ hz => (h.ok _ hz).enable,
    item_speed h.zero.enable.speed,
    snap_face (fun _ hz => enabled_pitch (h.ok _ hz).enable) h.p,
    fun _ hp => hp.2, tone_snap (fun _ hz => (h.ok _ hz).enable.lifts) h.χ⟩

theorem change (h : Take a) :
    UseChange (snap d.k (fun z => (a z).plan)) (s 819) d.Z d.M
      (fun z => (a z.val).dp) (fun z => (a z.val).dχ) :=
  ⟨fun _ hz => (h.ok _ hz).change, fun hp => hp.2,
    tone_snap (fun _ hz => change_lifts (h.ok _ hz).change) h.dχ,
    snap_face (B := fun _ => d.Z) (fun _ hz => (h.ok _ hz).change.signal) h.dp⟩

variable [Portal] [Solo] [Feedback] [SoloTheory]

theorem arises (h : Take a) : Arises (fun z => (a z).D) :=
  arises_snap (B := fun _ => d.Z) (SoloTheory.tracks_rerun h.grow h.change).2

theorem sound (h : Take a) (hs : Skinny a) : Act.SoundArc (fun z => (a z).state) :=
  (SoloTheory.tracks_rerun h.grow h.change).1.arc (snap_path _ _) hs

theorem axes (h : Take a) : Arc (fun z => (a z).axes) :=
  (SoloTheory.tracks h.grow).axes.arc (snap_path _ _)

theorem axes_price (h : Take a) {z} (hz : z ∈ delta) : Price 0 (a z).axes :=
  (SoloTheory.tracks h.grow).axes.price ⟨z⟩ hz

/-- After scaling down, the axes move sufficiently little; this is where
we put a path into the form needed for trimming. -/
theorem shrink [ArcTheory] (h : Take a) :
    ∃ r : K, r ≠ 0 ∧ Take (fun z => a (z*r)) ∧ Skinny (fun z => a (z*r)) := by
  obtain ⟨w, hw, he⟩ : ∃ w, 0 < w ∧ d.q.width < w :=
    (exists_gt (max 0 d.q.width)).imp (fun _ => max_lt_iff.mp)
  have hp (z) (hz : z ∈ delta) : Price w (z * mon w) := by
    simpa only [zero_add] using (High.price hz).mul (.mon w)
  have hm : Set.MapsTo (fun z => z * mon w) delta delta := fun z hz => (hp z hz).high hw
  have ha := Arc.id.mul (.const (mon w))
  refine ⟨_, (mon_pos w).ne', h.reparam ha hm (h.slide.reparam ha hm (zero_mul _)), ?_⟩
  intro z hz
  exact (h.axes.price_sub (fun _ => h.axes_price) (hm hz) (hm zero_mem_delta)
    ((hp _ hz).sub (hp _ zero_mem_delta))).high ((zero_add w).symm ▸ he)

end Take

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

omit [Loom] in
theorem dif_scale [ArcTheory] {f : K → A} (hf : Arc f) (r : K) :
    difZ (fun z => f (z*r)) 0 1 = r • difZ f 0 1 := by
  have h := hasDifZ_line_iff.mpr ((hf.hasDifZ zero_mem_delta 1).dir_smul r)
  simpa only [smul_eq_mul, mul_one, zero_add] using h.difZ

end

theorem dFace_scale [ArcTheory] {p : K → WallTen} (h : Arises p) (r : K) :
    dFace (fun z => p (z*r)) = r • dFace p :=
  funext fun θ => funext fun x => dif_scale (h θ x) r

section State

open Hear

theorem cost_knows {R : Range} {v : ℝ} {a : Dials} (h : R.Knows v a) : CostK v a := by
  rintro ⟨T, n⟩
  have hp := (h.bell n).price (T*ftn)
  rw [mul_div_cancel_right₀ _ (mon_pos _).ne'] at hp
  exact hp

theorem wideFull [HearTheory] {R : Range} {j v} {g : LabTen}
    (h : R.Full j v g) (hr : R.Valid j) :
    RegularZ (s 840) (Function.uncurry g) (Set.univ ×ˢ fieldShell ftn) :=
  ((h.regularZ hr).weaken (by zprice [hr.width_hi])).mono
    (Set.prod_mono (Set.Subset.refl _) (fieldSet_ftn.ge.trans (R.field_subset _)))

variable [Tidy] [Portal] [Solo] [Feedback] [SoloTheory]

namespace Session

def base (a : Session d) : Act := solo d.q a.plan.s d.σ a.p d.M a.χ

def plates (a : Session d) : Range := spanRange d.q d.k d.Z a.axes

namespace OK

variable {a : Session d}

theorem reran (h : a.OK) :
    Reran d.q d.k (s 819) d.Z d.σ a.pitch d.M a.song a.axes a.base a.state :=
  SoloTheory.reran h.enable h.change

theorem quiet (h : a.OK) : Quiet d.N d.σ a.axes a.b a.song := h.reran.quiet

theorem drive (h : a.OK) : d.Z.Signal d.k 0 a.D := h.reran.drive

theorem plates (h : a.OK) : a.plates.Valid 14 :=
  { (SoloTheory.soloed h.enable).cast.picture.valid with
    plan := h.change.valid
    cold := h.change.cold
    heat := ⟨by norm_num, by norm_num⟩ }

theorem wide [HearTheory] (h : a.OK) :
    RegularZ (s 840) (Function.uncurry a.b.1) (Set.univ ×ˢ fieldShell ftn) := by
  have hp := (SoloTheory.soloed h.enable).cast.picture
  simpa only [Function.uncurry, base, Pi.sub_apply, sub_add_cancel] using!
    (wideFull h.reran.full h.plates).add (wideFull hp.full hp.valid)

theorem price [HearTheory] (h : a.OK) (θ x) (hx : x ∈ fieldShell ftn) : Price 0 (a.b.1 θ x) := by
  have hf := fieldSet_ftn.ge hx
  simpa only [base, Pi.sub_apply, sub_add_cancel] using ((h.reran.full.price θ x hf).mono (by zprice [])).add
    ((SoloTheory.soloed h.enable).cast.picture.full.price θ x hf)

theorem cost (h : a.OK) : CostK 0 a.b.2 := by
  intro p
  have h₁ := cost_knows (SoloTheory.soloed h.enable).cast.picture.knows p
  have h₂ := cost_knows h.reran.knows p
  change Price _ (readK a.b.2 p - readK a.base.sound.2 p) at h₂
  simpa only [base, sub_add_cancel] using (h₂.mono (by zprice [])).add h₁

end OK

end Session

end State

/-! ## Versions for bounded changes -/

section
open Hear

/-- Extract a full matched profile for the pointwise derivative.
The derivative is required to be that of the total field; through
both halos this agrees with differentiating the increment instead. -/
theorem vary_full [ArcTheory] [HearTheory] {R : Range} {j v}
    {g : LabTen} {f : K → LabTen} (hr : R.Valid j)
    (hd : ∀ z ∈ delta, R.Full j v (f z - g))
    (ha : ∀ θ x, x ∈ shell gate 1 → Arc (fun z => f z θ x))
    {σ : Speed} (hp : Price 0 σ) :
    R.Full j v (fun θ x => difZ (fun z => f z θ x) 0 1) := by
  have hv := hr.valid_single hp
  have hm : Mass ftn := .inl rfl
  have ha' : ∀ θ x, x ∈ fieldSet ftn → Arc (fun z => (f z - g) θ x) :=
    fun _ _ h => (ha _ _ (fieldSet_ftn.le h)).sub (.const _)
  have h : (R.single σ).Full j v (fun _ θ x => difZ (fun z => f z θ x) 0 1) := by
    apply (Scope.FieldOK.difZ (u := fun z _ => f z - g) hv hm
      (fun _ h => (hd _ h).field_single hr hm _) (fun _ _ => ha')).congr hv hm
    intro _ _ θ x hx
    have e := (Range.FieldOK.arc_thru hr hm hd ha' θ x hx).hasDifZ zero_mem_delta 1
    have e' := (e.add (HasDifZ.const (g θ x))).difZ
    simpa only [Pi.sub_apply, sub_add_cancel, add_zero] using e'.symm
  exact h.eval hv hm () trivial

omit [Loom] in
/-- A remainder estimate on the original path from legality of
a larger perturbation. -/
theorem unit_error [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f : K → A} {r : ℝ}
    (hr : 0 < r) (ha : Arc (fun z => f (z / mon r)))
    (hp : ∀ z ∈ delta, Price 0 (f (z / mon r))) :
    Price (2*r) (f 1 - f 0 - difZ f 0 1) := by
  have hne := (mon_pos r).ne'
  have e := dif_scale ha (mon r)
  simp only [mul_div_cancel_right₀ _ hne] at e
  rw [e, sub_sub]
  simpa only [Nat.cast_ofNat, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, pow_one, coeffZ_one, coeffZ_zero, zero_div, div_self hne, one_smul] using
      ha.price_sub_sum_range hp hr (.mon r) 2

end

lemma same_refl (f : Burden) : SameB ftn f f := ⟨fun _ _ _ => rfl, rfl⟩

lemma same_zero {f g : Burden} (e : SameB ftn f g) (h : SameB ftn f 0) :
    SameB ftn g 0 :=
  ⟨fun _ _ hx => (e.1 _ _ hx).symm.trans (h.1 _ _ hx), e.2.symm.trans h.2⟩

lemma same_neg {f g : Burden} (e : SameB ftn (f+g) 0) : SameB ftn f (-g) :=
  ⟨fun _ _ hx => eq_neg_of_add_eq_zero_left (e.1 _ _ hx), eq_neg_of_add_eq_zero_left e.2⟩

lemma same_var_zero {f : K → Burden} (h : ∀ z ∈ delta, SameB ftn (f z) 0) :
    SameB ftn (varB f) 0 := by
  constructor
  · intro θ x hx
    exact (difZ_congr (ev_delta.mono fun _ hz => (h _ hz).1 θ x hx) _).trans (difZ_const ..)
  · funext T
    have e := ev_delta.mono fun _ hz => congrFun (h _ hz).2 T
    apply Prod.ext
    · funext n
      exact (difZ_congr (e.mono fun _ hh => congrArg (fun a : Knob => a.1 n) hh) _).trans
        (difZ_const ..)
    · exact Prod.ext
        ((difZ_congr (e.mono fun _ hh => congrArg (fun a : Knob => a.2.1) hh) _).trans (difZ_const ..))
        ((difZ_congr (e.mono fun _ hh => congrArg (fun a : Knob => a.2.2) hh) _).trans (difZ_const ..))

lemma weigh_ops [BridgeTheory] : BurdenOps ftn :=
  burden_ops (mon_pos _) (by kgrow [])

lemma weigh_same [BridgeTheory] {f g : Burden} (e : SameB ftn f g) (h : Burden) :
    weigh ftn f h = weigh ftn g h :=
  weigh_ops.weigh_congr e (same_refl h)

section Signal
variable {μ : Marks} {P : Plan} {κ χ : Signal}

lemma sync_zero : μ.Sync P 0 :=
  ⟨.const 0, fun _ _ _ => rfl, fun _ => Hol.const 0⟩

lemma sync_add (h : μ.Sync P κ) (h' : μ.Sync P χ) : μ.Sync P (κ+χ) :=
  ⟨h.lifts.add h'.lifts, fun _ _ hn => congrArg₂ (· + ·) (h.periodic _ _ hn) (h'.periodic _ _ hn),
    fun t => (h.wide t).add (h'.wide t)⟩

lemma sync_smul (h : μ.Sync P κ) (c : K) : μ.Sync P (c • κ) :=
  ⟨LiftsOn.smul (.const c) h.lifts, fun _ _ hn => congrArg (c • ·) (h.periodic _ _ hn),
    fun t => Hol.smul (.const c) (h.wide t)⟩

lemma sync_tone [Solo] (h : μ.Sync P κ) (q) : Tone (panel q (some μ)) κ :=
  ⟨h.lifts, h.periodic, fun e => (nomatch e),
    by rintro _ e t; cases e; exact (h.wide t).mono fun _ hv => Or.inr hv⟩

omit [Loom] in
lemma var_const (κ) : variation (fun _ => κ) = 0 := funext fun _ => difZ_const ..

omit [Loom] in
lemma var_ray (χ κ) : variation (fun z => χ + z • κ) = κ :=
  funext fun _ => (hasDifZ_line_iff.mpr HasDifZ.id).difZ

variable {k v w u : ℝ} {p p' : WallTen}

lemma pitch_mono (h : P.Signal k v p) (hw : w ≤ v) : P.Signal k w p :=
  ⟨h.signal, h.face, fun _ _ => (h.price _ _).mono hw⟩

variable [PhasePaletteTheory]

lemma pitch_add (h : P.Signal k v p) (h' : P.Signal k v p') :
    P.Signal k v (p+p') :=
  ⟨h.signal.add h'.signal, h.face.add h'.face, fun _ _ => (h.price _ _).add (h'.price _ _)⟩

lemma pitch_smul (h : P.Signal k v p) {c : K} (hc : Price w c) (hw : u ≤ w+v) :
    P.Signal k u (c • p) :=
  ⟨h.signal.smul c, h.face.const_smul c, fun _ _ => (hc.smul (h.price _ _)).mono hw⟩

lemma pitch_zero : P.Signal k v 0 := ⟨.zero, Plan.Face.zero, fun _ _ => Price.zero⟩

end Signal

/-! ## Trimmed paths and reciprocity -/

section
variable [Solo] [Feedback]

def Session.reading (a : Session d) : Signal → K :=
  record d.N (here a.axes a.b)

abbrev Session.load (a : Session d) := dLoad d.N d.σ a.axes a.b a.song

abbrev Session.feed (a : Session d) := Kiosk.feed d.N d.σ a.axes a.b

structure Test (a : Session d) (h : Burden) (η : WallTen) : Prop where
  tangent : Tangent d.N d.σ a.axes a.b h
  mom : dmom d.σ a.b.1 h.1 = η
  van : SameB ftn (a.load h) 0

structure Cut (a : K → Session d) (h : Burden) : Prop where
  tangent : Tangent d.N d.σ (a 0).axes (a 0).b h
  mom : dmom d.σ (a 0).b.1 h.1 = dFace (fun z => (a z).pitch)
  drive : dDrive d.σ h.1 = dFace (fun z => (a z).D)
  load : SameB ftn ((a 0).load h) (-(a 0).feed (variation (fun z => (a z).song)))
  reading {κ} : Tone d.N κ →
    dRecord d.N (here (a 0).axes (a 0).b) κ (here (a 0).axes h) =
      difZ (fun z => (a z).reading κ) 0 1

def speedFactor (d : Desk) : K := 3*(1+d.σ.d0)

end

/- Uniform dependency set for the path calculus. -/

set_option linter.unusedSectionVars false

variable [Tidy] [Portal] [Solo] [Feedback]
  [ArcTheory] [PhasePaletteTheory]
  [SoloTheory] [HearTheory] [CollarTheory] [BridgeTheory]

section

namespace Session.OK
variable {a : Session d}

theorem ledger (h : a.OK) : Ledger d.N d.σ a.axes a.b :=
  CollarTheory.ledger h.quiet.toInside

theorem residual (h : a.OK) : Residual d.N d.σ a.axes a.b a.song :=
  h.ledger.residual h.quiet.tone

theorem ne (h : a.OK) : speedFactor d ≠ 0 := (mul_pos (by norm_num) h.quiet.fit.pos).ne'

theorem song_cost (h : a.OK) : SigCost PierceCost a.song := by
  intro t
  cases e : d.M with
  | none => simp only [Session.song, h.enable.absent e, h.change.absent e, add_zero]; exact Price.zero
  | some μ =>
    exact ((h.enable.present μ e).2.2 t).add (((h.change.present μ e).2 t).mono (by zprice []))

end Session.OK

theorem Test.green {a : Session d} {η : WallTen} {h j : Burden}
    (ht : Test a h η) (ha : a.OK) (hj : Tangent d.N d.σ a.axes a.b j) :
    speedFactor d *
        (pairW η (dDrive d.σ j.1) - pairW (dmom d.σ a.b.1 j.1) (dDrive d.σ h.1)) =
      -weigh ftn (a.load j) h := by
  rw [speedFactor, ← ht.mom, ← ha.residual.green ht.tangent hj,
    weigh_same ht.van, weigh_ops.weigh_zero, zero_sub]

theorem Test.respond {a : Session d} {η : WallTen} {h j F : Burden}
    (ht : Test a h η) (ha : a.OK) (hj : Tangent d.N d.σ a.axes a.b j)
    (hm : dmom d.σ a.b.1 j.1 = 0) (hl : SameB ftn (a.load j) (-F)) :
    speedFactor d * pairW η (dDrive d.σ j.1) = weigh ftn F h := by
  have e := ht.green ha hj
  rwa [hm, PairWork.pw_zero', sub_zero, weigh_same hl, weigh_ops.weigh_neg, neg_neg] at e

theorem Test.swap {a : Session d} {η κ : WallTen} {h j : Burden}
    (ht : Test a h η) (ha : a.OK) (hj : Test a j κ) :
    pairW η (dDrive d.σ j.1) = pairW κ (dDrive d.σ h.1) := by
  have e := ht.green ha hj.tangent
  rw [hj.mom, weigh_same hj.van, weigh_ops.weigh_zero, neg_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha.ne)

variable {a : K → Session d} {h : Burden}

theorem Cut.test (c : Cut a h) (ha : (a 0).OK)
    (hc : variation (fun z => (a z).song) = 0) :
    Test (a 0) h (dFace (fun z => (a z).pitch)) := by
  refine ⟨c.tangent, c.mom, ?_⟩
  have e := c.load
  rw [hc] at e
  constructor
  · intro θ x hx
    change _ = 0
    rw [e.1 θ x hx]
    exact neg_eq_zero.mpr (ha.ledger.feed_zero.1 _ _ hx)
  · rw [e.2]
    exact neg_eq_zero.mpr ha.ledger.feed_zero.2

namespace Take

theorem path (c : Take a) (hs : Skinny a) : PathB ftn (fun z => (a z).b) :=
  ⟨(c.sound hs).arc, fun p => (c.sound hs).knob p.1 p.2⟩

theorem trail (c : Take a) (hs : Skinny a) :
    Trail d.N d.σ (fun z => (a z).axes) (fun z => (a z).b) where
  inside z hz := (c.ok z hz).quiet.toInside
  path := c.path hs
  arc := c.axes
  small := hs
  width := ⟨_, fun z hz => (c.ok z hz).wide⟩
  price := ⟨0, fun _ hz => ⟨(c.ok _ hz).price, (c.ok _ hz).cost⟩⟩
  collar := by
    have hm := rim_mem (k := d.k) (by zprice [c.zero.change.valid.lower])
    have hlo : gate < rim d.k := lt_trans (by kgrow []) hm.1
    exact ⟨_, ⟨hlo, hm.2⟩, fun z hz θ x hx =>
      (c.ok z hz).reran.radialCollar θ x ⟨hlo.le.trans hx.1, hx.2⟩
        (rim_collar c.zero.change.valid.strip hx)⟩

theorem tone (c : Take a) : PathTone d.N (fun z => (a z).song) :=
  ⟨fun _ hz => (c.ok _ hz).quiet.tone, ⟨_, fun _ hz => (c.ok _ hz).song_cost⟩, c.song⟩

theorem of_trim (c : Take a) (t : Trim d.N d.σ (fun z => (a z).axes) (fun z => (a z).b) h)
    (van : SameB ftn ((a 0).load h + (a 0).feed (variation (fun z => (a z).song))) 0) :
    Cut a h where
  tangent := t.tangent
  mom := by
    funext θ x
    exact (t.mom θ x).symm.trans (difZ_congr (ev_delta.mono fun _ hz =>
      congrFun (congrFun (c.ok _ hz).reran.mom θ) x) _)
  drive := funext fun _ => funext fun _ => (t.drive ..).symm
  load := same_neg van
  reading hκ := (t.reading hκ).symm

theorem cut (c : Take a) (hs : Skinny a) : ∃ h, Cut a h := by
  obtain ⟨h, t, v⟩ := CollarTheory.trim (c.trail hs) c.tone (fun _ hz => (c.ok _ hz).quiet)
  exact ⟨h, c.of_trim t v⟩

end Take

theorem skinny_fixed (h : ∀ z, (a z).axes = (a 0).axes) : Skinny a := by
  intro z _
  rw [h z, sub_self]
  exact High.zero

theorem Take.fixed (c : Take a) (h : ∀ z, (a z).axes = (a 0).axes) :
    Cut a (varB (fun z => (a z).b)) := by
  have t := c.trail (skinny_fixed h)
  rw [funext h] at t
  apply c.of_trim
  · rw [funext h]
    exact CollarTheory.fixed t
  · apply same_zero (CollarTheory.var_load t c.tone)
    apply same_var_zero
    intro z hz
    rw [← h z]
    exact (c.ok _ hz).quiet.van

end

namespace Session

def probe (a : Session d) (η : WallTen) (z : K) : Session d :=
  { a with dp := a.dp + z • η }

def test (a : Session d) (η : WallTen) : Burden :=
  varB (fun z => (a.probe η z).b)

variable {a : Session d} {η : WallTen}

theorem OK.probe (h : a.OK) (he : d.Z.Signal d.k (s 819) η) :
    Take (a.probe η) where
  ok _ hz := ⟨h.enable, { h.change with
    signal := pitch_add h.change.signal (pitch_smul he (High.price hz) (zero_add _).ge) }⟩
  slide := .const h.enable.valid
  p _ _ := .const _
  χ _ := .const _
  dp _ _ := .add (.const _) (.smul .id (.const _))
  dχ _ := .const _

theorem OK.test (h : a.OK) (he : d.Z.Signal d.k (s 819) η) :
    Test a (a.test η) η := by
  have c := h.probe he
  have t := (c.fixed (fun _ => rfl)).test c.zero (var_const a.song)
  have e : (fun z => (a.probe η z).pitch) = (fun z => a.pitch + z • η) :=
    funext fun _ => (add_assoc ..).symm
  rw [e, dFace_ray, show a.probe η 0 = a by simp [Session.probe]] at t
  exact t

end Session

namespace Take

open PairWork

variable {a : K → Session d}

/-- Along a take with fixed target data, the drive does not vary.
Test against a tiny multiple of its own derivative as momentum
variation, after shrinking if necessary. -/
theorem stationary_small [DetuneTheory] [PairDefiniteTheory]
    (c : Take a) (hs : Skinny a)
    (hp : dFace (fun z => (a z).pitch) = 0)
    (hc : variation (fun z => (a z).song) = 0) :
    dFace (fun z => (a z).D) = 0 := by
  obtain ⟨h, t⟩ := c.cut hs
  have hv := c.zero.change.valid
  have he : d.Z.Signal d.k 0 (dFace (fun z => (a z).D)) := by
    constructor
    · rw [← t.drive]
      exact DetuneTheory.dDrive_signal t.tangent.fit
    · exact face_diff hv (fun _ hz => (c.ok _ hz).drive.face) c.arises
    · intro θ x
      rw [← zero_add (0 : ℝ)]
      exact (c.arises θ x).price_difZ (fun _ hz => (c.ok _ hz).drive.price θ x) zero_mem_delta Price.one
  have e := (c.zero.test (pitch_smul he (Price.mon _) (add_zero _).ge)).swap c.zero (t.test c.zero hc)
  rw [hp, pw_zero', pw_smul', t.drive] at e
  exact PairDefiniteTheory.definite_face he.face ((smul_eq_zero_iff_right (mon_pos _).ne').mp e)

theorem stationary [DetuneTheory] [PairDefiniteTheory] (c : Take a)
    {p χ} (hp : ∀ z, (a z).pitch = p) (hc : ∀ z, (a z).song = χ) :
    Stalled (fun z => (a z).D) := by
  obtain ⟨r, hr, t, s⟩ := c.shrink
  have e := t.stationary_small s (by simp only [hp]; exact dFace_const _)
    (by simp only [hc]; exact var_const _)
  exact ⟨c.arises, (smul_eq_zero_iff_right hr).mp ((dFace_scale c.arises r).symm.trans e)⟩

theorem tester (c : Take a) {χ} (hc : ∀ z, (a z).song = χ) :
    ∃ (r : K) (h : Burden), r ≠ 0 ∧
      Test (a 0) h (r • dFace (fun z => (a z).pitch)) ∧
      dDrive d.σ h.1 = r • dFace (fun z => (a z).D) ∧
      ∀ κ, Tone d.N κ → Arc (fun z => (a z).reading κ) →
        dRecord d.N (here (a 0).axes (a 0).b) κ (here (a 0).axes h) =
          r • difZ (fun z => (a z).reading κ) 0 1 := by
  obtain ⟨r, hr, t, s⟩ := c.shrink
  obtain ⟨h, e⟩ := t.cut s
  refine ⟨r, h, hr, ?_, e.drive.trans (dFace_scale c.arises r), fun _ hk ha => ?_⟩
  · rw [← dFace_scale c.pitch]
    simpa only [zero_mul] using e.test t.zero (by simp only [hc]; exact var_const _)
  · simpa only [zero_mul] using (e.reading hk).trans (dif_scale ha r)

variable {b : K → Session d} {χ : Signal}

theorem green (c : Take a) (c' : Take b) (he : a 0 = b 0)
    (hc : ∀ z, (a z).song = χ) (hc' : ∀ z, (b z).song = χ) :
    pairW (dFace (fun z => (a z).D)) (dFace (fun z => (b z).pitch)) =
      pairW (dFace (fun z => (b z).D)) (dFace (fun z => (a z).pitch)) := by
  obtain ⟨r, h, hr, t, D, _⟩ := c.tester hc
  obtain ⟨r', h', hr', t', D', _⟩ := c'.tester hc'
  rw [he] at t
  have e := t'.swap c'.zero t
  rw [D, D', pw_smul', pw_smul, pw_smul', pw_smul, smul_comm r r', pw_comm,
    pw_comm (dFace (fun z => (a z).pitch))] at e
  exact mul_left_cancel₀ hr (mul_left_cancel₀ hr' e)

theorem insertion (c : Take a) (c' : Take b) (he : a 0 = b 0)
    (hc : ∀ z, (a z).song = χ) (hs : Skinny b)
    (hp : dFace (fun z => (b z).pitch) = 0)
    {κ} (hc' : variation (fun z => (b z).song) = κ)
    (hk : Tone d.N κ) (ha : Arc (fun z => (a z).reading κ)) :
    pairW (dFace (fun z => (b z).D)) (dFace (fun z => (a z).pitch)) =
      difZ (fun z => (a z).reading κ) 0 1 := by
  obtain ⟨r, h, hr, t, _, rd⟩ := c.tester hc
  rw [he] at t rd
  obtain ⟨j, t'⟩ := c'.cut hs
  have e := t.respond c'.zero t'.tangent (t'.mom.trans hp) t'.load
  rw [t'.drive, pw_smul', hc', (c'.zero.ledger.residual hk).weigh_feed t.tangent,
    rd κ hk ha, pw_comm] at e
  exact mul_left_cancel₀ hr (mul_left_cancel₀ c'.zero.ne e)

end Take

/-! ## Ordinary solves -/

variable {q : Pilot} {k : ℝ} {P Q : Plan} {σ : Speed} {p : WallTen}
    {μ : Marks} {M : Option Marks} {χ κ : Signal}

lemma ok_raw (h : Enabled d.q d.k P d.σ p d.M χ) (hv : d.Z.Valid d.k)
    (hc : d.Z.heat = none) (hr : d.Z.Refines P) :
    (d.raw P p χ).OK :=
  ⟨h, le_rfl, hv, hc, hr, pitch_zero, fun _ => rfl, fun _ _ => ⟨sync_zero, fun _ => Price.zero⟩⟩

lemma pitch_raw : (d.raw P p χ).pitch = p := add_zero _

lemma song_raw : (d.raw P p χ).song = χ := add_zero _

lemma b_raw : (d.raw P p χ).b = (solo d.q P.s d.σ p d.M χ).sound :=
  congrArg Act.sound (SoloTheory.rerun_zero ..)

lemma D_raw : (d.raw P p χ).D = growDrive d.q P.s d.σ p d.M χ := by
  rw [growDrive, SoloTheory.grow_eq, Session.D, b_raw]

lemma reading_raw :
    ((Desk.mk q k σ (some μ) Q).raw P p χ).reading = reading q P.s σ p μ χ := by
  rw [SoloTheory.reading_eq, Session.reading, b_raw]
  rfl

lemma self_refines (h : P.Valid k) : P.Refines P :=
  ⟨rfl, fun t => by rw [div_self (h.strip.pos t).ne']; exact Price.one, .refl _, fun a => a⟩

lemma take_raw {p : K → WallTen} {χ : K → Signal}
    (h : ∀ z ∈ delta, Enabled q k P σ (p z) M (χ z)) (ha : Arises p) (hc : Rises χ) :
    Take (fun z => (Desk.mk q k σ M P).raw P (p z) (χ z)) := by
  have h0 := h 0 zero_mem_delta
  exact ⟨fun _ hz => ok_raw (h _ hz) h0.valid h0.cold (self_refines h0.valid),
    .const h0.valid, ha, hc, fun _ _ => .const _, fun _ => .const _⟩

lemma re_song (h : Enabled q k P σ p (some μ) χ) (hs : μ.Sync P κ)
    (hc : ∀ t, Price PierceCost (κ t)) : Enabled q k P σ p (some μ) κ :=
  { h with
    absent := fun e => nomatch e
    present := by rintro _ e; cases e; exact ⟨(h.present μ rfl).1, hs, hc⟩ }

theorem grow_green {p₁ p₂ : K → WallTen}
    (h : ∀ z ∈ delta, Enabled q k P σ (p₁ z) M χ)
    (h' : ∀ z ∈ delta, Enabled q k P σ (p₂ z) M χ)
    (a : Arises p₁) (a' : Arises p₂) (e : p₁ 0 = p₂ 0) :
    pairW (dFace (fun z => growDrive q P.s σ (p₁ z) M χ)) (dFace p₂) =
      pairW (dFace (fun z => growDrive q P.s σ (p₂ z) M χ)) (dFace p₁) := by
  have hc : Rises (fun _ => χ) := fun _ => .const _
  simpa only [D_raw, pitch_raw] using
    (take_raw h a hc).green (take_raw h' a' hc) (by rw [e]) (fun _ => song_raw) (fun _ => song_raw)

variable [PortalTheory]

theorem insertion {p : K → WallTen}
    (h : ∀ z ∈ delta, Enabled q k P σ (p z) (some μ) 0)
    (ha : Arises p) (hs : μ.Sync P κ) (hc : ∀ t, Price PierceCost (κ t)) :
    pairW (dFace (fun z => growDrive q P.s σ (p 0) (some μ) (z • κ))) (dFace p) =
      difZ (fun z => reading q P.s σ (p z) μ 0 κ) 0 1 := by
  have h' (z) (hz : z ∈ delta) : Enabled q k P σ (p 0) (some μ) (z • κ) :=
    re_song (h 0 zero_mem_delta) (sync_smul hs z) fun t => ((High.price hz).smul (hc t)).mono
      (zero_add _).ge
  have a := take_raw h ha (fun _ => .const _)
  have b := take_raw h' (fun _ _ => .const _) (fun _ => .smul .id (.const _))
  have arc : Arc (fun z => reading q P.s σ (p z) μ 0 κ) :=
    ((PortalTheory.growth a.grow).readings (μ := μ) rfl
      (tone_snap (χ := fun _ => κ) (fun _ _ => hs.lifts) (fun _ => .const _))
      (fun _ _ => ⟨hs, hc⟩)).arc (snap_path _ _)
  simpa only [D_raw, pitch_raw, reading_raw] using
    a.insertion b (by rw [zero_smul]) (fun _ => song_raw) (skinny_fixed (fun _ => rfl))
      (by simp only [pitch_raw]; exact dFace_const _)
      (by simp only [song_raw]; simpa only [zero_add] using var_ray 0 κ)
      (sync_tone hs q) (by simp only [reading_raw]; exact arc)

theorem ward_of_balance {L : WallTen} (h : Balance σ p L) : Ward σ p L := by
  constructor
  · intro b; rw [PairWork.pw_comm, h.phase]
  · rw [PairWork.pw_comm, h.time]
  · intro b hb; rw [PairWork.pw_comm, h.axle b hb]

theorem grow_ward (h : Enabled q k P σ p M χ) : Ward σ p (growDrive q P.s σ p M χ) := by
  apply ward_of_balance
  have hb := CollarTheory.balance (SoloTheory.soloed h).quiet
  rwa [← SoloTheory.grow_eq, (PortalTheory.grown h).fill.mom] at hb

theorem grow_across [IntegrationTheory] [Box.MotionTheory]
    [DetuneTheory] [PairDefiniteTheory]
    (h : Across k P Q (fun R => Enabled q k R σ p M χ)) :
    growDrive q P.s σ p M χ = growDrive q Q.s σ p M χ := by
  obtain ⟨B, c⟩ := transit h
  rw [← c.path.left, ← c.path.right]
  refine stalled (p := fun t => growDrive q (B t).s σ p M χ) k
    (PortalTheory.growth (grow_drift c.drift c.ok)).drive.face.joint (fun t => ?_)
  have a : Take (fun z => (Desk.mk q k σ M (B t)).raw (B (hop k t z)) p χ) :=
    ⟨fun _ hz => ok_raw (c.ok _) (c.valid t) (c.ok t).cold (c.nearby t hz),
      c.slide t, fun _ _ => .const _, fun _ => .const _, fun _ _ => .const _, fun _ => .const _⟩
  simpa only [D_raw] using a.stationary (fun _ => pitch_raw) (fun _ => song_raw)

theorem slow (h : Enabled q k P σ p M χ) : Price 0 σ :=
  h.speed.mono (by zprice [])

theorem grow_pose [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
    (h : Enabled q k P σ p M χ) :
    ReachPose q.width (getQ (centerConn (regular P.s σ p))) σ.ν (grow q P.s σ p M χ) := by
  have c := (SoloTheory.soloed h).cast
  rw [SoloTheory.grow_eq, ← c.axes]
  exact c.picture.full.reach c.picture.valid (slow h).2.2

/-! ## Anchor comparison

First change the base plan, keeping all four inputs (base pitch
and song, and changes to each) fixed. Then, when both plans agree,
trade the perturbation for a change of base. This proves equality
of the endpoint drives. Finally differentiate in the perturbation
at zero, with the two plans and the base kept fixed; use a larger
perturbation to bound the error.
-/

variable [IntegrationTheory] [Box.MotionTheory] [DetuneTheory] [PairDefiniteTheory]
variable {η : WallTen} {v : ℝ}

lemma crossed {B : K → Plan}
    (c : Transit d.k P d.Z (fun R => Enabled d.q d.k R d.σ p d.M χ) B)
    (h : Change d.k (s 819) P d.Z d.M η κ) :
    Session.D (d := d) ⟨P, p, χ, η, κ⟩ = Session.D (d := d) ⟨d.Z, p, χ, η, κ⟩ := by
  let a (t) : Session d := ⟨B t, p, χ, η, κ⟩
  have hc (t) : Change d.k (s 819) (B t) d.Z d.M η κ :=
    { h with refines := c.refined h.refines t }
  have e : (a 0).D = (a 1).D := by
    refine stalled d.k
      (SoloTheory.tracks_rerun (grow_drift c.drift c.ok) (change_drift hc)).2.joint (fun t => ?_)
    have j : Take (fun z => a (hop d.k t z)) :=
      ⟨fun _ _ => ⟨c.ok _, hc _⟩, c.slide _, fun _ _ => .const _, fun _ => .const _,
        fun _ _ => .const _, fun _ => .const _⟩
    exact j.stationary (p := p+η) (χ := χ+κ) (fun _ => rfl) (fun _ => rfl)
  simpa only [Session.D, Session.b, Session.state, a, c.path.left, c.path.right] using e

lemma Take.eq {a : K → Session d} (c : Take a)
    (he : ∀ z, (a z).plan = P)
    (hp : ∀ z, (a z).pitch = p) (hc : ∀ z, (a z).song = χ)
    {z} (hz : z ∈ delta) : (a 0).D = (a z).D := by
  funext θ x
  symm
  refine (c.arises θ x).eq_of_difZ_zero (fun t ht => ?_) hz
  have s : Take (fun u : K => a (t + u • (1 : K))) := by
    simp only [smul_eq_mul, mul_one]
    apply c.reparam (.add (.const _) .id) (fun _ hu => High.add ht hu)
    simp only [he]
    rw [← he 0]
    exact .const c.zero.enable.valid
  rw [← difZ_line]
  exact congrFun (congrFun (s.stationary (fun _ => hp _) (fun _ => hc _)).2 θ) x

lemma change_mono (h : Change k v P Q (some μ) η κ) :
    Change k (s 819) P Q (some μ) η κ :=
  { h with size := le_rfl
           signal := pitch_mono h.signal h.size
           present := fun _ e => ⟨(h.present _ e).1, fun _ => ((h.present _ e).2 _).mono h.size⟩ }

lemma change_smul (h : Change k v P Q (some μ) η κ)
    {c : K} {w u : ℝ} (hc : Price w c) (hu : (s 819 : ℝ) ≤ u) (hw : u ≤ w+v) :
    Change k u P Q (some μ) (c • η) (c • κ) :=
  { h with
    size := hu
    signal := pitch_smul h.signal hc hw
    absent := fun e => nomatch e
    present := fun _ e =>
      ⟨sync_smul (h.present _ e).1 c, fun _ => (hc.smul ((h.present _ e).2 _)).mono hw⟩ }

lemma enabled_add (he : Enabled q k P σ p (some μ) χ)
    (h : Change k v P P (some μ) η κ) :
    Enabled q k P σ (p+η) (some μ) (χ+κ) := by
  have g := PortalTheory.stable he (pitch_mono h.signal (by zprice [h.size]))
  obtain ⟨_, s, c⟩ := he.present μ rfl
  obtain ⟨s', c'⟩ := h.present μ rfl
  exact re_song g (sync_add s s') (fun _ => (c _).add ((c' _).mono (by zprice [h.size])))

lemma tilt (he : Enabled q k P σ p (some μ) χ)
    (h : Change k v P P (some μ) η κ) (hv : (s 819 : ℝ) < v) :
    Session.D (d := Desk.mk q k σ (some μ) P) ⟨P, p, χ, η, κ⟩ =
      growDrive q P.s σ (p+η) (some μ) (χ+κ) := by
  let d := Desk.mk q k σ (some μ) P
  let r := v - s 819
  let f z := z / mon r
  let a z : Session d :=
    ⟨P, p + f z • η, χ + f z • κ, (1-f z) • η, (1-f z) • κ⟩
  have hr : 0 < r := sub_pos.mpr hv
  have fa : Arc f := by unfold f; simp only [div_eq_mul_inv]; exact .mul .id (.const _)
  have fb := (Arc.const 1).sub fa
  have c : Take a := by
    refine ⟨fun z hz => ?_, .const he.valid,
      fun _ _ => .add (.const _) (.smul fa (.const _)), fun _ => .add (.const _) (.smul fa (.const _)),
      fun _ _ => .smul fb (.const _), fun _ => .smul fb (.const _)⟩
    have cost : Price (-r) (f z) := by unfold f; zprice [hz]
    have hw : (s 819 : ℝ) ≤ -r + v := by unfold r; linarith
    exact ⟨enabled_add he (change_smul h cost le_rfl hw),
      change_smul h ((Price.one.mono (by linarith)).sub cost) le_rfl hw⟩
  have hp (z) : (a z).pitch = p+η := by simp only [a, Session.pitch, sub_smul, one_smul]; abel
  have hc (z) : (a z).song = χ+κ := by simp only [a, Session.song, sub_smul, one_smul]; abel
  have e := c.eq (P := P) (fun _ => rfl) hp hc ((Price.mon r).high hr)
  simp only [a, f, zero_div, zero_smul, add_zero, sub_zero, one_smul,
    div_self (mon_pos _).ne', sub_self] at e
  exact e.trans D_raw

variable [TorusTheory] [SmoothBranching.ADS.Cal.ZoomTheory] [Collar.Theory] [FG.Theory]

lemma Cut.outer {a : K → Session d} {h} (t : Cut a h)
    (ha : (a 0).OK) (hk : Tone d.N (variation (fun z => (a z).song)))
    (θ x) (hx : x ∈ shell (Pose.edge d.q.width 6) 1) :
    dB d.σ.ν (a 0).b.1 h.1 θ x = 0 := by
  have e : gate ≤ Kiosk.rim d.N 1 := by
    unfold gate Kiosk.rim
    nlinarith [mul_pos (show 0 < ftn from mon_pos _) (mon_pos d.N.q.width)]
  have hx' : x ∈ shell (Kiosk.rim d.N 1) 1 := by
    refine ⟨le_trans ?_ hx.1, hx.2⟩
    change Kiosk.rim d.N 1 ≤ Kiosk.rim d.N 6
    unfold Kiosk.rim
    nlinarith [mul_pos (show 0 < ftn from mon_pos _) (mon_pos d.N.q.width)]
  have hx0 : x ∈ shell gate 1 := ⟨e.trans hx'.1, hx'.2⟩
  rw [← add_zero (dB _ _ _ _ _)]
  refine sea_res (f := 0) ha.quiet.fit ha.quiet.cleanG t.tangent.fit t.tangent.cleanH
    hx0 ?_ ?_ (fun _ => rfl)
  · rw [← ha.residual.outer θ x hx']
    exact ha.quiet.van.1 _ _ hx0
  · rw [← ha.residual.dLoad_outer t.tangent θ x hx', t.load.1 θ x hx0]
    simp [Session.feed, (ha.ledger.residual hk).feed_outer θ x hx', Pulse.toRes, EE.raise]

variable [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]

theorem anchor {X : Plan} {δp : WallTen} {δχ : Signal}
    (h : Across k P X (fun R => Enabled q k R σ p (some μ) χ))
    (hr : X.Refines P) (hv : (s 821 : ℝ) ≤ v)
    (hf : X.Face k δp) (hs : SignalW δp) (hp : ∀ θ x, Price v (δp θ x))
    (ht : μ.Sync X δχ) (hc : ∀ t, Price v (δχ t)) :
    let g := grow q P.s σ p (some μ) χ
    ∃ h : LabTen,
      FitH σ gate h ∧
      ReachPose q.width (getQ (centerConn (regular P.s σ p))) σ.ν h ∧
      (∀ θ x, x ∈ shell gate 1 → Price (v - s 820) (h θ x)) ∧
      (∀ θ x, x ∈ shell (Pose.edge q.width 6) 1 → dB σ.ν g h θ x = 0) ∧
      dmom σ g h = δp ∧
      (∀ θ x, Price (2 * v - s 822)
        (growDrive q X.s σ (p + δp) (some μ) (χ + δχ) θ x -
         growDrive q P.s σ p (some μ) χ θ x - dDrive σ h θ x)) := by
  obtain ⟨B, c⟩ := transit h
  have hv' : (s 819 : ℝ) < v := by zprice [hv]
  have m : Change k v P X (some μ) δp δχ :=
    ⟨hv'.le, h.right, c.right.cold, hr, ⟨hs, hf, hp⟩, (fun e => nomatch e),
      by rintro _ e; cases e; exact ⟨ht, hc⟩⟩
  let d := Desk.mk q k σ (some μ) X
  let a (z : K) : Session d := ⟨P, p, χ, z • δp, z • δχ⟩
  have e0 : a 0 = d.raw P p χ := by simp [a, Desk.raw]
  have ev (z) (hz : z ∈ delta) := change_smul m (High.price hz) m.size (zero_add _).ge
  have small : Take a :=
    ⟨fun _ hz => ⟨c.left, change_mono (ev _ hz)⟩, .const h.left,
      fun _ _ => .const _, fun _ => .const _,
      fun _ _ => .smul .id (.const _), fun _ => .smul .id (.const _)⟩
  let j := varB (fun z => (a z).b)
  have t : Cut a j := small.fixed (fun _ => rfl)
  have hvld := small.zero.plates
  have full : (a 0).plates.Full 14 (v - s 818) j.1 :=
    vary_full hvld (f := fun z => (a z).b.1) (g := (a 0).base.sound.1)
      (fun _ hz => (SoloTheory.reran c.left (ev _ hz)).full)
      (small.path (skinny_fixed (fun _ => rfl))).bulk (slow c.left)
  have base : (a 0).b.1 = grow q P.s σ p (some μ) χ := by
    rw [e0, b_raw, SoloTheory.grow_eq]
  dsimp only
  rw [← base, ← (SoloTheory.soloed c.left).cast.axes]
  refine ⟨j.1, t.tangent.fit, full.reach hvld (slow c.left).2.2,
    fun θ x hx => ?_, t.outer small.zero ?_, t.mom.trans (dFace_ray p δp), ?_⟩
  · exact (full.price θ x (Hear.fieldSet_ftn.ge hx)).mono (by zprice [])
  · change Tone d.N (variation (fun z => χ + z • δχ))
    rw [var_ray]; exact sync_tone ht _
  · have D0 : (a 0).D = growDrive q P.s σ p (some μ) χ := by rw [e0]; exact D_raw
    have D1 : (a 1).D = growDrive q X.s σ (p+δp) (some μ) (χ+δχ) := by
      simp only [a, one_smul]
      exact (crossed (d := d) c (change_mono m)).trans
        (tilt c.right {m with refines := self_refines h.right} hv')
    let r := v - s 819
    have big : Take (fun z => a (z / mon r)) := by
      have u : Arc (fun z => z / mon r) := by simp only [div_eq_mul_inv]; exact .mul .id (.const _)
      refine ⟨fun z hz => ⟨c.left, ?_⟩, .const h.left,
        fun _ _ => .const _, fun _ => .const _, fun _ _ => .smul u (.const _),
        fun _ => .smul u (.const _)⟩
      exact change_smul m (show Price (-r) (z / mon r) by zprice [hz]) le_rfl (by unfold r; linarith)
    intro θ x
    rw [← D0, ← D1, show σ = d.σ from rfl, t.drive]
    exact (unit_error (r := r) (f := fun z => (a z).D θ x) (sub_pos.mpr hv')
      (big.arises θ x) (fun _ hz => (big.ok _ hz).drive.price θ x)).mono (by unfold r; zprice [])

variable [TidyTheory] [SecNorm] [SolverOps] [SolverTheory] [PaletteTheory] [Box.StepTheory]

theorem replay_theory : ReplayTheory where
  tidy_ward := tidy_ward
  tidy_across := tidy_across
  tidy_pass := tidy_pass
  tidy_green := tidy_green
  grow_pose := grow_pose
  grow_ward := grow_ward
  grow_across := grow_across
  grow_green := grow_green
  insertion := insertion
  anchor := anchor

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.ReplayWork.replay_theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ReplayWork
