module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Motion

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

/-!
# Working with partially constructed coils

Refactor `Coil.Spec` into conditions with flexible coverage. In
particular we can maintain regularity, matching and support while
postponing some equations and the final projection to real fields.

* Front slot conditions `Stamp`, their through-a-tick version `Cast`
  (also on the background fields).
* `Layout` on a pair (`Span`) of tick domains: includes matching.
  `Scene` adds reality and equations. Bridge `Scene.spec`, `Coil.Spec.toScene`.
* Locality in the tick domains (`Coincide`, `Scene.congr`).
* One step at a positive-order tick (row or column, i.e. outer or
  inner half of the tick): `Stage` and its edits.
  The stage has a layout through the face at this tick and all
  equations up to but excluding that face and tick. In
  particular, for the inner stage we need even the usually
  pending outer mean equation at this tick.
* Finally some shared helpers and contract (`Drive`, `Sound`) for
  the solvers used in that step.
-/

open ER Veil Focus Focus.Rows Filter Topology
open scoped Accelerate

variable {h : Hub} {K : Scale} {f : Face} {n m : ℕ} {z y : Tick} {i : Tone}
  {c d : ℋ Coil} {u v : ℋ W} {l : Front} {B : Branch} {e : ℝ}

/-- Off-duty zone. On inner face this is `Idle`. -/
def Face.idle (f : Face) (h : Hub) (e : ℝ) :=
  {x ∈ f.zone h | e < |x 0 - h.t|}

def Hub.skirt (h : Hub) (e : ℝ) :=
  {x ∈ h.punct | e < rad x}

/-- Where a front field must vanish. -/
inductive Hole (h : Hub) : Face → Front → Set Pt → Prop
  | sing {f : Face} {l : IdS} {e : ℝ} (he : h.b < e) : Hole h f (.sing l) (f.idle h e)
  | skirt {l : IdS} {e : ℝ} (he : 0 < e) : Hole h .outer (.sing l) (h.skirt e)
  | fog {l : IdS} {e : ℝ} (he : h.b < e) : Hole h .outer (.amp l) (h.fog e)
  | idle {l : IdS} {e : ℝ} (he : h.b < e) : Hole h .inner (.amp l) (Idle h e)

theorem Hole.sub {S} (p : Hole h f l S) : S ⊆ f.zone h := by
  cases p <;> exact fun _ x => x.1

inductive Backlit : Face → Front → Prop
  | amp {l : IdS} : Backlit .inner (.amp l)

/-- Single coefficient: PH, holes, also (inner amplitude) expansion support. -/
structure Imprint (h : Hub) (K : Scale) (f : Face) (l : Front) (n : ℕ)
    (u : ℋ W) : Prop where
  ph : PH K.g h f n u
  hole {S} : Hole h f l S → Ev (Set.EqOn u 0 S)
  dark {e : ℝ} : Backlit f l → h.b < e → Ev (∀ x ∈ h.dark e, EndAt h f n x u)

namespace Imprint

theorem zero : Imprint h K f l n 0 :=
  ⟨PH.zero, fun _ => Ev.all (fun _ => rfl),
    fun _ _ => Ev.all (by intro _ x _ j; rw [term_zero]; rfl)⟩

theorem congr (p : Imprint h K f l n u) (e : Ev (Set.EqOn u v (f.zone h))) :
    Imprint h K f l n v where
  ph := p.ph.congr e
  hole s := by
    evt [p.hole s, e] with a e
    exact (e.symm.mono s.sub).trans a
  dark s le := by
    evt [p.dark s le, p.ph.plain, e] with a q e
    intro x hx j; rw [q.term_congr e]; exact a x hx j

theorem add (p : Imprint h K f l n u) (q : Imprint h K f l n v) :
    Imprint h K f l n (u+v) where
  ph := p.ph.add q.ph
  hole s := by
    evt [p.hole s, q.hole s] with a b
    intro x hx; simp [a hx, b hx]
  dark s le := by
    evt [p.dark s le, q.dark s le, p.ph.plain, q.ph.plain] with a b c d
    exact fun x hx => (a x hx).add (b x hx) c d

private theorem mapAux (p : Imprint h K f l n u) (L : ℋ (ℂ →L[ℝ] ℂ))
    (q : PH K.g h f n (fun x => L (u x))) :
    Imprint h K f l n (fun x => L (u x)) where
  ph := q
  hole s := by
    evt [p.hole s] with a
    intro x hx; simp [a hx]
  dark s le := by
    evt [p.dark s le, p.ph.plain] with a c
    exact fun x hx => (a x hx).clm c L

theorem clm (p : Imprint h K f l n u) (L : ℂ →L[ℝ] ℂ) :
    Imprint h K f l n (fun x => L (u x)) := p.mapAux L (p.ph.clm L)

theorem smul (p : Imprint h K f l n u) (hh : h.Good)
    {b : ℋ ℂ} (hb : K.g.Dom b 1) :
    Imprint h K f l n (b • u) :=
  p.mapAux (timesCLM b) (by simpa only [zero_add] using! (Series.const hh 0 hb).ph.mul p.ph hh)

theorem later (p : Imprint h K f l n u) (hh : h.Good) (le : n ≤ m) :
    Imprint h K f l m u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have q := p.ph.series.delay hh k
  refine ⟨q.ph, p.hole, fun s le => ?_⟩
  evt [p.dark s le, q.terms] with a b
  intro x hx j; rw [b, delay]; split
  · rfl
  · exact a x hx _

theorem sum {α : Type*} (s : Finset α) {r : ℋ (α → W)}
    (p : ∀ a, Imprint h K f l n (r a)) :
    Imprint h K f l n (∑ a ∈ s, r a) :=
  seq_sum_induction _ add zero (fun a _ => p a)

theorem chi (q : PH K.g h f n u) : Imprint h K f (.chi B) n u :=
  ⟨q, fun s => (by cases s), fun s => by cases s⟩

end Imprint

/-- Pin to `v` on `S`, including unused slots. -/
inductive Pin (h : Hub) (i : Tone) : Face → Front → Set Pt → W → Prop
  | mute {f : Face} {l : Front} (_ : ¬(Strand.front f l).used i.k) :
    Pin h i f l (f.zone h) 0
  | sing {f : Face} {l : IdS} (_ : i.n = 0) :
    Pin h i f (.sing l) (f.zone h) 0
  | outer {B : Branch} (_ : i.n = 0) :
    Pin h i .outer (.chi B) h.punct (fun x => if i.δ then 0 else h.chi B x)
  | inner {B : Branch} (_ : i = 0) :
    Pin h i .inner (.chi B) (Face.inner.rim h) (fun _ => -B.sgn)

variable {S : Set Pt} {r : W}

theorem Pin.sub (p : Pin h i f l S r) : S ⊆ f.zone h := by
  cases p
  any_goals exact Set.Subset.rfl
  exact fun _ x => x.1

theorem zero_tickδ (hi : i.n = 0) (ne : i ≠ 0) : i.δ = true :=
  Bool.eq_true_of_not_eq_false (fun e => ne (Tone.tick_eq_zero.mp (Tick.ext hi e)))

theorem Pin.hom (p : Pin h i f l S r) (q : i ≠ 0) : r = 0 := by
  cases p with
  | outer e =>
    simp [zero_tickδ e q]; rfl
  | inner e => exact (q e).elim
  | _ => rfl

theorem Pin.high (p : Pin h i f l S r) (pos : 0 < i.n) :
    ¬(Strand.front f l).used i.k := by
  cases p with
  | mute e => exact e
  | inner e => simp [e] at pos
  | _ => omega

/-- One front slot at a tone; no reality requirement yet. -/
structure Stamp (h : Hub) (K : Scale) (f : Face) (l : Front) (i : Tone) (u : ℋ W) :
    Prop extends Imprint h K f l i.n u where
  pin {S : Set Pt} {r : W} : Pin h i f l S r → Ev (Set.EqOn u r S)

namespace Stamp

theorem congr (p : Stamp h K f l i u) (e : Ev (Set.EqOn u v (f.zone h))) :
    Stamp h K f l i v where
  toImprint := p.toImprint.congr e
  pin s := by
    evt [p.pin s, e] with a e
    exact (e.symm.mono s.sub).trans a

theorem zero (ne : i ≠ 0) : Stamp h K f l i 0 :=
  ⟨.zero, fun s => by rw [s.hom ne]; exact Ev.all (fun _ => rfl)⟩

theorem add (p : Stamp h K f l i u) (q : Stamp h K f l i v) (ne : i ≠ 0) :
    Stamp h K f l i (u+v) where
  toImprint := p.toImprint.add q.toImprint
  pin s := by
    evt [p.pin s, q.pin s] with a b
    intro x hx
    simp [a hx, b hx, s.hom ne]

theorem high (pos : 0 < i.n) (p : Imprint h K f l i.n u)
    (q : ¬(Strand.front f l).used i.k → Ev (Set.EqOn u 0 (f.zone h))) :
    Stamp h K f l i u :=
  ⟨p, fun s => by
    rw [s.hom (by rintro rfl; simp at pos)]
    exact (q (s.high pos)).mono fun w => w.mono s.sub⟩

end Stamp

def Stamps (h : Hub) (K : Scale) (f : Face) (i : Tone) (c : ℋ Coil) :=
  ∀ l, Stamp h K f l i (coef i (c (.front f l)))

/-- Reality requirement on front fields. -/
def Honest (h : Hub) (f : Face) (i : Tone) (c : ℋ Coil) :=
  ∀ l, Ev (RealTone (f.zone h) (c (.front f l)) i)

/-- Slot conditions through a tick, not yet requiring honest fronts. -/
structure Cast (h : Hub) (K : Scale) (f : Face) (z : Tick) (c : ℋ Coil) : Prop where
  bg (i : Tone) : i.tick ≤ z → Coil.Background h K c i
  stamps (i : Tone) : i.tick ≤ z → Stamps h K f i c

attribute [local instance] branchFinite

theorem evIf {p : Prop} {q : ℋ Prop} (h : p → Ev q) : Ev (p → q) :=
  Ev.imp_iff.mpr fun e => h (Ev.const_iff.mp e)

namespace Cast
variable (p : Cast h K f z c)
include p

theorem mono (le : y ≤ z) : Cast h K f y c :=
  ⟨fun _ h => p.bg _ (h.trans le), fun _ h => p.stamps _ (h.trans le)⟩

theorem fabric : Fabric K.g h f z c :=
  ⟨fun l _ hi => (p.bg _ hi).regular l, fun l _ hi => (p.stamps _ hi l).ph⟩

theorem read (hh : h.Good) (r : Read) : Coat K.g h f z (c.read h f r) :=
  p.fabric.read hh r

theorem bhush (l : BG) : Ev (Slow h.dom z (c (.bg l))) := by
  refine gather fun i hi => ?_
  evt [(p.bg i hi).slot l] with q
  exact q.2

theorem truth (l : BG) : Ev (TrueTo h.dom z (c (.bg l))) :=
  gather fun i hi => ((p.bg i hi).slot l).mono fun q => q.1

theorem bg0 (l : BG) : Ev (Set.EqOn (coef 0 (c (.bg l))) (h.backField l) h.dom) :=
  ((p.bg 0 (Tick.zero_le _)).base l rfl).mono fun q _ hx => q _ hx

theorem hush (l : Front) :
    Ev (Muted (f.zone h) z (fun k _ => ¬(Strand.front f l).used k) (c (.front f l))) :=
  gather fun i hi => evIf fun s =>
    ((p.stamps i hi l).pin (.mute s)).mono fun q _ hx => q hx

theorem sing0 (l : IdS) : Ev (Set.EqOn (coef 0 (c.sing f l)) 0 (f.zone h)) :=
  (p.stamps 0 (Tick.zero_le _) _).pin (.sing rfl)

theorem phase0 (B : Branch) :
    Ev (Set.EqOn (coef 0 (c.chi f B)) (f.staticPhase h B) (f.far h)) := by
  have q := p.stamps 0 (Tick.zero_le _) (.chi B)
  cases f with
  | outer => exact q.pin (.outer rfl)
  | inner => exact (q.pin (.inner rfl)).mono fun s => fun _ hx => s ⟨hx.1, hx.2.le⟩

theorem sharp : Ev (Sharp h f z c) := by
  evt [p.fabric.bare, Ev.forall_finite.mpr p.bhush, Ev.forall_finite.mpr p.hush,
    Ev.forall_finite.mpr p.bg0, Ev.forall_finite.mpr p.sing0, Ev.forall_finite.mpr p.phase0]
    with a b q d e r
  exact ⟨a, b, fun l => q (.sing l), fun B => q (.chi B),
    fun l i hi k => q (.amp l) i hi (fun n => n k), d, e, r⟩

end Cast

theorem Cast.mist (p : Cast h K .outer z c) (he : h.b < e) :
    Ev (Mist h e z c) :=
  gather fun i hi => Ev.forall_finite.mpr fun l =>
    ((p.stamps i hi (.amp l)).hole (.fog he)).mono fun q _ hx => q hx

theorem Cast.dim (p : Cast h K .inner z c) (he : h.b < e) :
    Ev (Dim h e z c) :=
  gather fun i hi => Ev.forall_finite.mpr fun l =>
    (p.stamps i hi (.amp l)).dark .amp he

theorem Cast.active (p : Cast h K .inner z c) (he : h.b < e) :
    Ev (Active h e z c) :=
  gather fun i hi => Ev.forall_finite.mpr fun l => by
    evt [(p.stamps i hi (.sing l)).hole (.sing he),
      (p.stamps i hi (.amp l)).hole (.idle he)] with s a
    exact ⟨fun _ hx => s hx, fun _ hx => a hx⟩

/-- Required accuracy (also for deleted wave at inner matching stage). -/
def Win (h : Hub) (f : Face) (n : ℕ) (w : W) :=
  match f with
  | .outer => Set.EqOn w 0 h.punct
  | .inner => Blank h .inner n w

def Eik (h : Hub) (f : Face) (i : Tone) (c : ℋ Coil) :=
  ∀ B, Ev (Win h f i.n (coef i (c.read h f (.eik B))))

/-- Wave for the final equations (inner: reinstated). -/
def Face.live (f : Face) (l : IdS) : Read :=
  match f with
  | .outer => .wave l
  | .inner => .reinst l

def Wave (h : Hub) (f : Face) (i : Tone) (c : ℋ Coil) :=
  ∀ l, Ev (Vanishes (f.zone h) (c.read h f (f.live l)) i)

theorem Wave.solved (p : Wave h .inner i c) : Ev (Solved h c i) :=
  Ev.forall_finite.mpr p

variable {w v' : W}

namespace Win

theorem blank (e : Win h f n w) (p : Plain h f n w) : Blank h f n w := by
  cases f with
  | inner => exact e
  | outer => exact funext fun _ => funext fun _ => EndAt.rim p e _

theorem vanish (p : Plain h f n w) (e : Set.EqOn w 0 (f.zone h)) : Win h f n w := by
  cases f with
  | outer => exact e
  | inner =>
    have h := p.term_congr e
    rw [term_zero] at h
    exact h.symm

theorem congr (s : Win h f n w) (p : Plain h f n w) (e : Set.EqOn w v' (f.zone h)) :
    Win h f n v' := by
  cases f with
  | outer => exact e.symm.trans s
  | inner => exact (p.term_congr e).trans s

theorem add (s : Win h f n w) (t : Win h f n v') (p : Plain h f n w)
    (q : Plain h f n v') : Win h f n (w+v') := by
  cases f with
  | outer => intro x hx; simp [s hx, t hx]
  | inner =>
    unfold Win Blank at *
    rw [p.term_add q, s, t, add_zero]

theorem clm (s : Win h f n w) (p : Plain h f n w) (L : ℂ →L[ℝ] ℂ) :
    Win h f n (fun x => L (w x)) := by
  cases f with
  | outer => intro x hx; simp [s hx]
  | inner =>
    unfold Win Blank at *
    funext j x; simp [p.term_clm, s]

end Win

/-- Tick domains on each face. -/
structure Span where
  has : Face → Tick → Prop
  down {f : Face} {i j : Tick} : has f i → j ≤ i → has f j
  row {f : Face} {i : Tick} : has f i → has .outer i

def Span.total : Span := ⟨fun _ _ => True, fun _ _ => trivial, id⟩

def through (z : Tick) : Span :=
  ⟨fun _ x => x ≤ z, fun a b => b.trans a, id⟩

def prior (z : Tick) : Span :=
  ⟨fun _ x => x < z, fun a b => lt_of_le_of_lt b a, id⟩

def middle (z : Tick) : Span where
  has
    | .outer => fun x => x ≤ z
    | .inner => fun x => x < z
  down {f} _ _ a b := by
    cases f
    · exact b.trans a
    · exact lt_of_le_of_lt b a
  row {f} _ a := by
    cases f
    · exact a
    · exact le_of_lt a

/-- Slot conditions and matching. -/
structure Layout (h : Hub) (K : Scale) (R : Span) (c : ℋ Coil) : Prop where
  bg (i : Tone) : R.has .outer i.tick → Coil.Background h K c i
  stamps (f : Face) (i : Tone) : R.has f i.tick → Stamps h K f i c
  seam (n m : ℕ) (δ : Bool) : R.has .outer ⟨n, δ⟩ → R.has .inner ⟨m, δ⟩ →
    ∀ (k : ℤ) (l : Front), Ev (Joint h (stepSize K.val) n m
      (cell n k δ (c (.front .outer l))) (cell m k δ (c (.front .inner l))))

/-- Represents `Coil.Spec`; outer mean equation only through inner ticks. -/
structure Scene (h : Hub) (K : Scale) (R : Span) (c : ℋ Coil) :
    Prop extends Layout h K R c where
  honest (f : Face) (i : Tone) : R.has f i.tick → Honest h f i c
  eik (f : Face) (i : Tone) : R.has f i.tick → Eik h f i c
  wave (f : Face) (i : Tone) : R.has f i.tick →
    i.k ≠ 0 ∨ R.has .inner i.tick → Wave h f i c

variable {R R' : Span}

namespace Layout

variable (p : Layout h K R c)
include p

theorem mono (le : ∀ f i, R'.has f i → R.has f i) : Layout h K R' c :=
  ⟨fun _ s => p.bg _ (le _ _ s), fun _ _ s => p.stamps _ _ (le _ _ s),
    fun _ _ _ s t => p.seam _ _ _ (le _ _ s) (le _ _ t)⟩

theorem cast (hz : R.has f z) : Cast h K f z c :=
  ⟨fun _ l => p.bg _ (R.down (R.row hz) l), fun _ l => p.stamps _ _ (R.down hz l)⟩

theorem read (hh : h.Good) (hi : R.has f i.tick) (r : Read) :
    PH K.g h f i.n (coef i (c.read h f r)) :=
  (p.cast hi).read hh r _ le_rfl

theorem lock (hz : R.has .outer z) (hy : R.has .inner y) :
    Ev (Lock h (stepSize K.val) z y c) := by
  refine Ev.forall_finite.mpr fun l => gather_match fun n m δ a b k => ?_
  evt [p.seam n m δ (R.down hz a) (R.down hy b) k l] with s
  exact s.cross

end Layout

theorem step_pos (K : Scale) [Cur] : 0 < stepSize K.val :=
  Real.rpow_pos_of_pos (one_pos.trans K.one_lt) _

theorem Layout.matching (p : Layout h K R c) (hh : h.Good)
    (hz : R.has .outer z) (hy : R.has .inner y) (r : Read) :
    Ev (Match h (stepSize K.val) z y (c.read h .outer r) (c.read h .inner r)) := by
  evt [p.lock hz hy, (p.cast hz).fabric.bare, (p.cast hy).fabric.bare] with t s q
  exact t.read hh (step_pos K) s q r

theorem Scene.mono (p : Scene h K R c) (le : ∀ f i, R'.has f i → R.has f i) :
    Scene h K R' c :=
  ⟨p.toLayout.mono le, fun _ _ s => p.honest _ _ (le _ _ s),
    fun _ _ s => p.eik _ _ (le _ _ s),
    fun _ _ s t => p.wave _ _ (le _ _ s) (t.imp_right (le _ _))⟩

theorem Scene.fullWave (p : Scene h K (through z) c) (f : Face) (hi : i.tick ≤ z) :
    Wave h f i c := p.wave _ _ hi (.inr hi)

/-! ### Bridge -/

theorem Coil.Common.honest (p : Coil.Common h K c f i) : Honest h f i c :=
  fun l => (p.slot l).mono fun q => q.1

theorem Coil.Common.mute (p : Coil.Common h K c f i) (s : ¬(Strand.front f l).used i.k) :
    Ev (Set.EqOn (coef i (c (.front f l))) 0 (f.zone h)) :=
  (p.slot l).mono fun q _ hx => q.2 s _ hx

theorem Coil.OuterGood.stamps (p : Coil.OuterGood h K c i) : Stamps h K .outer i c := by
  refine fun l => ⟨⟨p.ph l, ?_, fun s => by cases s⟩, ?_⟩
  · intro S s
    cases s with
    | sing he =>
      exact (p.sing _ _ he).mono fun q _ hx => by_contra fun n => hx.2.not_ge (q _ hx.1 n)
    | skirt he =>
      exact (p.localized _ _ he).mono fun q _ hx => by_contra fun n => hx.2.not_ge (q _ hx.1 n)
    | fog he =>
      exact (p.rays _ _ he).mono fun q _ hx => by_contra fun n => hx.2 (q _ hx.1 n)
  · intro S r s
    cases s with
    | mute e => exact p.mute e
    | sing e => exact (p.base _ e).mono fun q _ hx => q _ hx
    | outer e => exact (p.phase _ e).mono fun q _ hx => q _ hx

theorem Coil.InnerGood.stamps (p : Coil.InnerGood h K c i) : Stamps h K .inner i c := by
  refine fun l => ⟨⟨p.ph l, ?_, ?_⟩, ?_⟩
  · intro S s
    cases s with
    | sing he =>
      exact (p.sing _ _ he).mono fun q _ hx => by_contra fun n => hx.2.not_ge (q _ hx.1 n)
    | idle he =>
      exact (p.active _ _ he).mono fun q _ hx => by_contra fun n => hx.2.not_ge (q _ hx.1 n)
  · rintro e ⟨⟩ he
    exact (p.caps _ _ he).mono fun q _ hx _ => by_contra fun n => hx.2 (q _ _ n)
  · intro S r s
    cases s with
    | mute e => exact p.mute e
    | sing e => exact (p.base _ e).mono fun q _ hx => q _ hx
    | inner e => exact (p.phase _ e).mono fun q _ hx => q _ hx.1 hx.2

theorem inner_live_iff {c : Coil} (l : IdS) :
    Vanishes h.cyl (c.read h .inner (Face.inner.live l)) i ↔
      Vanishes h.cyl (c.innerWave h l) i := by
  unfold Vanishes Face.live
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [c.reinst_inner]
  have hp : ((rho x)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (rho_pos x).ne'
  exact mul_eq_zero.trans (or_iff_right (by exact_mod_cast hp))

theorem stamps_cell
    (p : ∀ i : Tone, i.tick = z → Stamps h K f i c)
    (k : ℤ) (l : Front) :
    PH K.g h f z.n (cell z.n k z.δ (c (.front f l))) := by
  obtain ⟨n, δ⟩ := z
  change PH _ _ _ n (cell n k δ _)
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
  · simpa only [cell_self] using (p i rfl l).ph
  · simp only [cell_nil bad]
    exact .zero

theorem Coil.Spec.toScene (R : Span)
    (p : Coil.Spec h K c (R.has .outer) (R.has .inner)) : Scene h K R c := by
  have stamps : ∀ f (i : Tone), R.has f i.tick → Stamps h K f i c
    | .outer, i, s => (p.outer i s).stamps
    | .inner, i, s => (p.inner i s).stamps
  refine ⟨⟨p.bg, stamps, ?_⟩, ?_, ?_, ?_⟩
  · intro n m δ s t k l
    evt [(stamps_cell (z := ⟨n, δ⟩) (fun i e => stamps .outer i (e.symm ▸ s)) k l).plain,
      (stamps_cell (z := ⟨m, δ⟩) (fun i e => stamps .inner i (e.symm ▸ t)) k l).plain,
      p.matching n m δ s t l k] with a b q
    exact ⟨a, b, q⟩
  · intro f i s
    cases f
    · exact (p.outer i s).honest
    · exact (p.inner i s).honest
  · intro f i s B
    cases f
    · exact ((p.outer i s).eik B).mono fun q _ hx => q _ hx
    · exact ((p.inner i s).eik B).mono fun q => funext q
  · intro f i s t l
    cases f
    · by_cases k : i.k = 0
      · exact p.mean _ (t.resolve_left (not_not_intro k)) i rfl k l
      · exact (p.outer i s).fast l k
    · exact ((p.inner i s).wave l).mono fun q => (inner_live_iff l).2 q

theorem Coil.Works.scene (p : Coil.Works h K c z) : Scene h K (through z) c :=
  p.toScene (through z)

theorem Coil.Open.scene (p : Coil.Open h K c z) : Scene h K (middle z) c :=
  p.toScene (middle z)

theorem Coil.Before.scene (p : Coil.Before h K c z) : Scene h K (prior z) c :=
  p.toScene (prior z)

namespace Scene
variable (p : Scene h K R c)
include p

theorem common (s : R.has f i.tick) : Coil.Common h K c f i where
  slot l := by
    evt [p.honest f i s l,
        evIf fun t => (p.stamps f i s l).pin (.mute t)] with a b
    exact ⟨a, fun t _ hx => b t hx⟩
  ph l := (p.stamps f i s l).ph
  sing l _ he := ((p.stamps f i s (.sing l)).hole (.sing he)).mono
    fun q _ hx n => le_of_not_gt fun b => n (q ⟨hx, b⟩)
  base l t := ((p.stamps f i s (.sing l)).pin (.sing t)).mono fun q _ hx => q hx

theorem outer (s : R.has .outer i.tick) : Coil.OuterGood h K c i where
  toCommon := p.common s
  localized l _ he := ((p.stamps _ i s (.sing l)).hole (.skirt he)).mono
    fun q _ hx n => le_of_not_gt fun b => n (q ⟨hx, b⟩)
  rays l _ he := ((p.stamps _ i s (.amp l)).hole (.fog he)).mono
    fun q _ hx n => by_contra fun b => n (q ⟨hx, b⟩)
  phase B t := ((p.stamps _ i s (.chi B)).pin (.outer t)).mono fun q _ hx => q hx
  eik B := (p.eik _ i s B).mono fun q _ hx => q hx
  fast l k := p.wave _ i s (.inl k) l

theorem inner (s : R.has .inner i.tick) : Coil.InnerGood h K c i where
  toCommon := p.common s
  active l _ he := ((p.stamps _ i s (.amp l)).hole (.idle he)).mono
    fun q _ hx n => le_of_not_gt fun b => n (q ⟨hx, b⟩)
  caps l _ he := by
    have a := p.stamps _ i s (.amp l)
    evt [a.ph.plain, a.dark .amp he] with b q
    intro n x ne
    by_cases hx : x ∈ h.cone
    · exact by_contra fun t => ne (q x ⟨hx, t⟩ n)
    · exact (ne (b.term_out hx)).elim
  phase B t := ((p.stamps _ i s (.chi B)).pin (.inner t)).mono fun q _ hx w => q ⟨hx, w⟩
  eik B := (p.eik _ i s B).mono fun q n => congrFun q n
  wave l := (p.wave _ i s (.inr s) l).mono fun q => (inner_live_iff l).1 q

theorem spec : Coil.Spec h K c (R.has .outer) (R.has .inner) where
  bg := p.bg
  outer _ := p.outer
  mean _ s i e _ := p.wave _ i (R.row (show R.has .inner i.tick from e.symm ▸ s))
    (.inr (e.symm ▸ s))
  inner _ := p.inner
  matching n m δ s t l k := (p.seam n m δ s t k l).mono fun q => q.cross

end Scene

/-! ### Locality -/

theorem Coil.Agrees.refl (s : Strand) (i : Tone) : Coil.Agrees h c c s i :=
  Ev.all fun _ => rfl

theorem Coil.Agrees.symm {s : Strand} (p : Coil.Agrees h c d s i) : Coil.Agrees h d c s i :=
  p.mono fun q => q.symm

theorem Coil.Agrees.trans {s : Strand} {b : ℋ Coil}
    (p : Coil.Agrees h c d s i) (q : Coil.Agrees h d b s i) :
    Coil.Agrees h c b s i := by
  evt [p, q] with a b
  exact a.trans b

theorem RealTone.congr {u v : Sheet} (p : RealTone S u i)
    (e : Set.EqOn (coef i u) (coef i v) S)
    (o : Set.EqOn (coef i.opp u) (coef i.opp v) S) :
    RealTone S v i :=
  fun x hx => by rw [← o hx, ← e hx]; exact p x hx

theorem Vanishes.congr {u v : Sheet} (p : Vanishes S u i)
    (e : Set.EqOn (coef i u) (coef i v) S) : Vanishes S v i :=
  fun _ hx => (e hx).symm.trans (p _ hx)

theorem Coil.Background.congr (p : Coil.Background h K c i)
    (e : ∀ l, Coil.Agrees h c d (.bg l) i)
    (o : ∀ l, Coil.Agrees h c d (.bg l) i.opp) :
    Coil.Background h K d i where
  regular l := (p.regular l).congr h.open_dom (e l)
  slot l := by
    evt [p.slot l, e l, o l] with s a b
    exact ⟨s.1.congr a b, fun t => (s.2 t).congr a⟩
  base l z := by
    evt [p.base l z, e l] with s a
    exact fun _ hx => (a hx).symm.trans (s _ hx)

theorem Stamps.congr (p : Stamps h K f i c)
    (e : ∀ l, Coil.Agrees h c d (.front f l) i) : Stamps h K f i d :=
  fun l => (p l).congr (e l)

theorem Honest.congr (p : Honest h f i c)
    (e : ∀ l, Coil.Agrees h c d (.front f l) i)
    (o : ∀ l, Coil.Agrees h c d (.front f l) i.opp) :
    Honest h f i d := fun l => by
  evt [p l, e l, o l] with s a b
  exact s.congr a b

def ReadsSame (h : Hub) (f : Face) (i : Tone) (c d : ℋ Coil) (r : Read) :=
  Ev (Set.EqOn (coef i (c.read h f r)) (coef i (d.read h f r)) (f.zone h))

theorem Eik.congr (p : Eik h f i c) (hh : h.Good) (q : Cast h K f i.tick c)
    (e : ∀ B, ReadsSame h f i c d (.eik B)) : Eik h f i d := fun B => by
  evt [p B, (q.read hh (.eik B) i le_rfl).plain, e B] with s a b
  exact s.congr a b

theorem Wave.congr (p : Wave h f i c)
    (e : ∀ l, ReadsSame h f i c d (f.live l)) : Wave h f i d := fun l => by
  evt [p l, e l] with s a
  exact s.congr a

/-- Two coils agree on the span. -/
structure Coincide (h : Hub) (R : Span) (c d : ℋ Coil) : Prop where
  bg (i : Tone) : R.has .outer i.tick → ∀ l, Coil.Agrees h c d (.bg l) i
  fr (f : Face) (i : Tone) : R.has f i.tick → ∀ l, Coil.Agrees h c d (.front f l) i

namespace Coincide

variable (p : Coincide h R c d)
include p

theorem symm : Coincide h R d c :=
  ⟨fun _ s l => (p.bg _ s l).symm, fun _ _ s l => (p.fr _ _ s l).symm⟩

theorem trans {b : ℋ Coil} (q : Coincide h R d b) : Coincide h R c b :=
  ⟨fun _ s l => (p.bg _ s l).trans (q.bg _ s l),
    fun _ _ s l => (p.fr _ _ s l).trans (q.fr _ _ s l)⟩

theorem mono (le : ∀ f i, R'.has f i → R.has f i) : Coincide h R' c d :=
  ⟨fun _ s => p.bg _ (le _ _ s), fun _ _ s => p.fr _ _ (le _ _ s)⟩

theorem alike (hz : R.has f z) : Ev (Alike h f z c d) := by
  have a : Ev (∀ l, Same h.dom z (c (.bg l)) (d (.bg l))) :=
    Ev.forall_finite.mpr fun l => gather fun _ s => p.bg _ (R.down (R.row hz) s) l
  have b : Ev (∀ l, Same (f.zone h) z (c (.front f l)) (d (.front f l))) :=
    Ev.forall_finite.mpr fun l => gather fun _ s => p.fr _ _ (R.down hz s) l
  evt [a, b] with a b
  exact ⟨a, b⟩

theorem read (hi : R.has f i.tick) (r : Read) : ReadsSame h f i c d r :=
  (p.alike hi).mono fun q => q.read r i le_rfl

end Coincide

/-- Keep fronts, allow background to change. -/
theorem Layout.rebase (p : Layout h K R c)
    (fr : ∀ f (i : Tone), R.has f i.tick → ∀ l, Coil.Agrees h c d (.front f l) i)
    (bg : ∀ i : Tone, R.has .outer i.tick → Coil.Background h K d i) : Layout h K R d where
  bg := bg
  stamps f i s := (p.stamps f i s).congr (fr f i s)
  seam n m δ s t k l := by
    have same {f : Face} {y : Tick} (u : R.has f y) :
        Ev (Same (f.zone h) y (c (.front f l)) (d (.front f l))) :=
      gather fun _ e => fr _ _ (R.down u e) _
    evt [p.seam n m δ s t k l, same s, same t] with q a b
    exact q.congr (a.cellwise le_rfl) (b.cellwise le_rfl)

theorem Layout.congr (p : Layout h K R c) (e : Coincide h R c d) :
    Layout h K R d :=
  p.rebase e.fr fun i s => (p.bg i s).congr (e.bg i s) (e.bg _ (by simpa))

theorem Scene.congr (p : Scene h K R c) (hh : h.Good) (e : Coincide h R c d) :
    Scene h K R d where
  toLayout := p.toLayout.congr e
  honest f i s := (p.honest f i s).congr (e.fr f i s) (e.fr _ _ (by simpa))
  eik f i s := (p.eik f i s).congr hh (p.cast s) fun _ => e.read s _
  wave f i s t := (p.wave f i s t).congr fun _ => e.read s _

/-! ### One step -/

def pre : Face → Tick → Span
  | .outer => prior
  | .inner => middle

def post : Face → Tick → Span
  | .outer => middle
  | .inner => through

variable {g : Face}

theorem pre_here : (pre f z).has f y ↔ y < z := by cases f <;> rfl
theorem post_here : (post f z).has f y ↔ y ≤ z := by cases f <;> rfl
theorem post_outer : (post f z).has .outer y ↔ y ≤ z := by cases f <;> rfl

theorem at_post (hi : i.tick = z) : (post f z).has f i.tick := post_here.mpr hi.le

theorem pre_low (q : y < z) : (pre f z).has g y := by
  cases f <;> cases g <;> first | exact q | exact q.le

theorem pre_post (q : (pre f z).has g y) : (post f z).has g y := by
  cases f <;> cases g <;> first | exact q | exact le_of_lt q

theorem post_le (q : (post f z).has g y) : y ≤ z := post_outer.mp ((post f z).row q)

theorem post_cases (q : (post f z).has g y) :
    (pre f z).has g y ∨ (g = f ∧ y = z) := by
  rcases (post_le q).lt_or_eq with t|rfl
  · exact .inl (pre_low t)
  cases f <;> cases g
  · exact .inr ⟨rfl, rfl⟩
  · exact (lt_irrefl _ q).elim
  · exact .inl le_rfl
  · exact .inr ⟨rfl, rfl⟩

/-- Maintained while filling a row or column: solved through the preceding
span (even the mean equation); reality not yet required at this tick. -/
structure Await (h : Hub) (f : Face) (z : Tick) (c : ℋ Coil) : Prop where
  good : h.Good
  pos : 0 < z.n
  honest (g : Face) (i : Tone) : i.tick < z → Honest h g i c
  eik (g : Face) (i : Tone) : (pre f z).has g i.tick → Eik h g i c
  wave (g : Face) (i : Tone) : (pre f z).has g i.tick → Wave h g i c

/-- Starting state: layout through preceding span; background given
through this tick. -/
structure Input (h : Hub) (K : Scale) (f : Face) (z : Tick) (c : ℋ Coil) :
    Prop extends Layout h K (pre f z) c, Await h f z c where
  base : f = .outer → ∀ i : Tone, i.tick = z → Coil.Background h K c i

/-- Invariant during a step. A full layout up to the current face and tick;
equations solved up to but excluding that pair. Reality can wait. -/
structure Stage (h : Hub) (K : Scale) (f : Face) (z : Tick) (c : ℋ Coil) :
    Prop extends Layout h K (post f z) c, Await h f z c

theorem Scene.outerStage (p : Scene h K (middle z) c) (hh : h.Good) (hz : 0 < z.n) :
    Stage h K .outer z c where
  toLayout := p.toLayout
  good := hh
  pos := hz
  honest g i q := p.honest g i (pre_post (f := .outer) (g := g) (pre_low q))
  eik g i q := p.eik g i (pre_post q)
  wave g i q := p.wave g i (pre_post q) (.inr q)

namespace Stage
variable (p : Stage h K f z c)
include p

theorem here : Cast h K f z c := p.cast (post_here.mpr le_rfl)

theorem ne : z ≠ 0 := fun e => by simpa [e] using p.pos

theorem input : Input h K f z c :=
  ⟨p.toLayout.mono (fun _ _ => pre_post), p.toAwait, fun _ _ e => p.bg _ (post_outer.mpr e.le)⟩

end Stage

/-- A stage once the layout has been extended. -/
theorem Input.stage (p : Input h K f z c) (q : Layout h K (post f z) d)
    (e : Coincide h (pre f z) c d) : Stage h K f z d where
  toLayout := q
  good := p.good
  pos := p.pos
  honest g i s := (p.honest g i s).congr
    (e.fr _ _ (pre_low s)) (e.fr _ _ (pre_low (by simpa)))
  eik g i s := (p.eik g i s).congr p.good (p.cast s) fun _ => e.read s _
  wave g i s := (p.wave g i s).congr fun _ => e.read s _

/-- Last equation targets before projection. -/
def Needed (f : Face) (i : Tone) := i.k ≠ 0 ∨ f = .inner

def Eiks (h : Hub) (f : Face) (z : Tick) (c : ℋ Coil) :=
  ∀ i : Tone, i.tick = z → Eik h f i c

def Waves (h : Hub) (f : Face) (z : Tick) (c : ℋ Coil) :=
  ∀ i : Tone, i.tick = z → Needed f i → Wave h f i c

theorem Stage.endEik (p : Stage h K f z c) (e : Eiks h f z c)
    (q : (post f z).has g i.tick) : Eik h g i c := by
  rcases post_cases q with t|⟨rfl, r⟩
  · exact p.eik _ _ t
  · exact e _ r

theorem Stage.endWave (p : Stage h K f z c) (e : Waves h f z c)
    (q : (post f z).has g i.tick) (s : i.k ≠ 0 ∨ (post f z).has .inner i.tick) :
    Wave h g i c := by
  rcases post_cases q with t|⟨rfl, r⟩
  · exact p.wave _ _ t
  apply e _ r
  exact s.imp_right fun w => by
    cases g
    · exact ((show i.tick < z from w).ne r).elim
    · rfl

/-- From outer stage (with new equations all solved) to inner input. -/
theorem Stage.next (p : Stage h K .outer z c) (e : Eiks h .outer z c)
    (w : ∀ i : Tone, i.tick = z → Wave h .outer i c) : Input h K .inner z c where
  toLayout := p.toLayout
  good := p.good
  pos := p.pos
  honest := p.honest
  eik _ _ := p.endEik e
  wave g i s := by
    rcases post_cases (f := .outer) (g := g) s with t|⟨rfl, r⟩
    · exact p.wave _ _ t
    · exact w _ r
  base n := by cases n

theorem gather_lt {p : ℋ (Tone → Prop)} (hp : ∀ i : Tone, i.tick < z → Ev (p i)) :
    Ev (∀ i : Tone, i.tick < z → p i) := by
  have t : Ev (∀ i : Tone, i.tick ≤ z → i.tick < z → p i) :=
    gather fun i _ => evIf (hp i)
  exact t.mono fun q i s => q i s.le s

theorem move (hh : h.Good) (hz : z ≠ 0) (p : Cast h K f z c) (q : Cast h K f z d)
    (e : Coincide h (prior z) c d) :
    Ev (Move h f z c d) := by
  have a : Ev (∀ t ∈ Set.Iio z, Alike h f t c d) :=
    gather_set (Set.finite_Iio _) fun _ ht => e.alike ht
  evt [p.sharp, q.sharp, a] with s t u
  exact ⟨hh, hz, s, t, u⟩

theorem Coil.CanFinish.preserves (p : Coil.CanFinish h c z)
    (e : Coincide h (prior z) c d) : Coil.CanFinish h d z :=
  p.imp_right fun s i q r l => by
    evt [s i q r l, e.fr .inner i q (.amp l)] with a b
    exact a.congr b

/-! ### Editing -/

def twist (c : Coil) (z : Tick) (F : Face → Edit) : Coil :=
  (c.editFace z .outer (F .outer)).editFace z .inner (F .inner)

section
variable {c : Coil} {F : Edit}

theorem editFace_skips (e : i.tick = z) (l : Front) :
    skips S i (c (.front f l)) (c.editFace z f F (.front f l)) (F l i) := by
  unfold skips
  rw [editFace_hit e, add_sub_cancel_left]
  exact fun _ _ => rfl

theorem editFace_keep : Keep h z c (c.editFace z f F) := by
  intro l i _ x _
  rw [editFace_bg]

theorem twist_fr {G : Face → Edit} :
    coef i (twist c z G (.front f l)) =
    coef i (c (.front f l)) + (if i.tick = z then G f l i else 0) := by
  cases f <;> simp [twist, editFace_fr]

theorem editFace_twist :
    c.editFace z f F = twist c z fun g => if g = f then F else 0 := by
  cases f <;> simp [twist, editFace_zero]

end

theorem editFace_pre {F : ℋ Edit} : Coincide h (pre f z) c (c.editFace z f F) where
  bg i _ l := Ev.all (by intro _ x _; rw [editFace_bg])
  fr g i s l := Ev.all (by
    intro _ x _
    by_cases g = f
    · subst g; simp [editFace_fr, (pre_here.mp s).ne]
    · simp [editFace_fr, *])

theorem editFace_lower {F : ℋ Edit} : Coincide h (prior z) c (c.editFace z f F) :=
  editFace_pre.mono fun _ _ => pre_low

theorem twist_lower {F : ℋ (Face → Edit)} : Coincide h (prior z) c (twist c z F) :=
  editFace_lower.trans editFace_lower

/-- Admissible increment in the step, starting at power zero. -/
structure Bud (h : Hub) (K : Scale) (f : Face) (i : Tone) (l : Front)
    (u : ℋ W) : Prop where
  mark : Imprint h K f l 0 u
  mute : ¬(Strand.front f l).used i.k → Ev (Set.EqOn u 0 (f.zone h))

theorem Bud.stamp (p : Bud h K f i l u) (hh : h.Good) (pos : 0 < i.n) :
    Stamp h K f l i u :=
  .high pos (p.mark.later hh i.n.zero_le) p.mute

theorem Bud.zero : Bud h K f i l 0 := ⟨.zero, fun _ => Ev.all fun _ => rfl⟩

theorem Bud.used (use : (Strand.front f l).used i.k) (p : Imprint h K f l 0 u) :
    Bud h K f i l u := ⟨p, fun n => (n use).elim⟩

/-- For unilateral updates. -/
structure Twig (h : Hub) (K : Scale) (f : Face) (i : Tone) (l : Front)
    (u : ℋ W) : Prop extends Bud h K f i l u where
  none : f = .inner → Ev (term h f 0 u 0 = 0)

theorem Twig.zero : Twig h K f i l 0 :=
  ⟨.zero, fun _ => Ev.all (by intro; rw [term_zero]; rfl)⟩

/-- Offer a unilateral edit complying with slot conditions and not
changing any expansion terms in the matching range. -/
def Graft (h : Hub) (K : Scale) (f : Face) (z : Tick) (F : ℋ Edit) :=
  ∀ i : Tone, i.tick = z → ∀ l, Twig h K f i l (F l i)

/-- Offer a bilateral edit complying with slot conditions and, if
adjusting at an inner stage, matching its leading terms. -/
structure Sprout (h : Hub) (K : Scale) (f : Face) (z : Tick)
    (F : ℋ (Face → Edit)) : Prop where
  bud (g : Face) (i : Tone) : i.tick = z → ∀ l, Bud h K g i l (F g l i)
  leading : f = .inner → ∀ i : Tone, i.tick = z → ∀ l,
    Ev (∀ x ∈ h.cone, term h .outer 0 (F .outer l i) 0 (dilate (stepSize K.val ^ 4) x)
      = term h .inner 0 (F .inner l i) 0 x)

def insertEdit (z : Tick) (F : Edit) (l : Front) : Sheet :=
  ⟨fun i => if i.tick = z then F l i else 0⟩

theorem insert_coef {F : Edit} :
    cell i.n i.k i.δ (insertEdit z F l) = if i.tick = z then F l i else 0 := cell_self ..

theorem Plain.later (p : Plain h f 0 w) (hh : h.Good) (n : ℕ) : Plain h f n w :=
  (p.series.later hh n).std.plain

variable {δ : Bool}

private theorem insert_off {F : ℋ (Face → Edit)} (s : Sprout h K f z F)
    (k : ℤ) (lm : Tick.mk m δ ≤ z) (hh : h.Good)
    (ne : ¬(Tick.mk n δ = z ∧ Tick.mk m δ = z)) :
    Ev (Plain h g n (cell n k δ (insertEdit z (F g) l)) ∧
      term h g n (cell n k δ (insertEdit z (F g) l)) m = 0) := by
  have zero : Plain h g n 0 ∧ term h g n 0 m = 0 := ⟨.zero, by rw [term_zero]; rfl⟩
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|b
  · simp only [insert_coef]
    by_cases e : i.tick = z
    · subst z
      simp only [ite_true]
      have lt : m < i.n := lt_of_le_of_ne lm.1 (fun w => ne ⟨rfl, by rw [w]; rfl⟩)
      evt [(s.bud g i rfl l).mark.ph.plain] with p
      exact ⟨p.later hh _, by rw [p.term_later hh, delay, ite_eq_left lt]⟩
    · simp only [ite_eq_right e]; exact Ev.all zero
  · simp only [cell_nil b]; exact Ev.all zero

/-- Away from (`z`, `z`) at least one matching index is below the tick,
so both terms are zero: one by definition, the other by the start at
power zero (or again by definition). At (`z`, `z`) (only required at
an inner stage), use the leading-term condition. -/
theorem insert_joint (hh : h.Good) {F : ℋ (Face → Edit)}
    (s : Sprout h K f z F) (a : (post f z).has .outer ⟨n, δ⟩)
    (b : (post f z).has .inner ⟨m, δ⟩) (k : ℤ) (l : Front) :
    Ev (Joint h (stepSize K.val) n m
      (cell n k δ (insertEdit z (F .outer) l)) (cell m k δ (insertEdit z (F .inner) l))) := by
  by_cases e : Tick.mk n δ = z ∧ Tick.mk m δ = z
  · obtain ⟨rfl, t⟩ := e
    cases t
    have fe : f = .inner := by
      cases f
      · exact (lt_irrefl _ b).elim
      · rfl
    rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
    · simp only [insert_coef, ite_eq_left (show i.tick = ⟨i.n, i.δ⟩ from rfl)]
      evt [(s.bud .outer i rfl l).mark.ph.plain, (s.bud .inner i rfl l).mark.ph.plain,
        s.leading fe i rfl l] with p q e
      refine ⟨p.later hh _, q.later hh _, fun x => ?_⟩
      rw [p.term_later hh, q.term_later hh]
      by_cases hx : x ∈ h.cone
      · simp [delay, e x hx]
      · have nh := mt (Hub.dilate_cone (pow_pos (step_pos K) 4)).mp hx
        simp [delay, p.term_out nh, q.term_out hx]
    · simp only [cell_nil bad]
      exact Ev.all Joint.zero
  · evt [insert_off (g := .outer) (l := l) s k (post_le b) hh e,
      insert_off (g := .inner) (l := l) s k (post_le a) hh (mt And.symm e)] with p q
    exact .mk_zero p.1 q.1 p.2 q.2

theorem twist_front {c : Coil} {F : Face → Edit} :
    twist c z F (.front g l) = c (.front g l) + insertEdit z (F g) l :=
  Rows.ext fun _ => twist_fr

theorem tone_high (hz : 0 < z.n) (e : i.tick = z) : 0 < i.n := by subst z; exact hz

theorem tone_ne (hz : 0 < z.n) (e : i.tick = z) : i ≠ 0 := by
  have := tone_high hz e
  rintro rfl; simp at this

theorem Stage.layout_twist (p : Stage h K f z c) {F : ℋ (Face → Edit)}
    (s : Sprout h K f z F) : Layout h K (post f z) (twist c z F) where
  bg i a := by
    apply (p.bg i a).congr <;> exact fun _ => Ev.all (by intro _ x _; simp [twist, editFace_bg])
  stamps g i a l := by
    simp only [twist_fr]
    by_cases e : i.tick = z
    · simp only [ite_eq_left e]
      exact (p.stamps g i a l).add ((s.bud g i e l).stamp p.good (tone_high p.pos e))
        (tone_ne p.pos e)
    · simp only [ite_eq_right e, add_zero]
      exact p.stamps g i a l
  seam n m δ a b k l := by
    evt [p.seam n m δ a b k l, insert_joint p.good s a b k l] with x y
    rw [twist_front, twist_front, cell_add, cell_add]
    exact x.add y

theorem Stage.edit (p : Stage h K f z c) {F : ℋ Edit}
    (s : Graft h K f z F) : Stage h K f z (c.editFace z f F) := by
  apply p.input.stage _ editFace_pre
  simp only [editFace_twist]
  apply p.layout_twist
  constructor
  · intro g i e l
    by_cases w : g = f
    · subst g; simp only; exact (s i e l).toBud
    · simp only [ite_eq_right w]; exact .zero
  · rintro rfl i e l
    evt [(s i e l).none rfl] with q
    intro x _
    simp [term_zero, q]

theorem Stage.move_edit (p : Stage h K f z c) {F : ℋ Edit}
    (s : Graft h K f z F) : Ev (Move h f z c (c.editFace z f F)) :=
  move p.good p.ne p.here (p.edit s).here editFace_lower

/-! ### Shared lemmas for the recursion -/

theorem skips.congr {S : Set Pt} {u v : Sheet} {r r' : W}
    (p : skips S i u v r) (e : Set.EqOn r r' S) : skips S i u v r' :=
  fun _ hx => (p hx).trans (e hx)

theorem Allowed.swap {G : Gauge} (p : Allowed G h f n m u) :
    Allowed G h f.other m n u where
  logs := by
    rw [show f.other.power m n = f.power n m by
      cases f <;> simp [Face.other, Face.power, Face.slope] <;> ring]
    exact p.logs
  parity e := p.parity (Ne.symm e)

/-- If the opposite index (same or higher order) has no cell for this
harmonic, the term must vanish already by parity. -/
theorem term_bad {u : Sheet} {k : ℤ} {δ : Bool}
    (p : Plain h f n (cell n k δ u)) (le : n ≤ m) (bad : ¬Tone.Admits m k) :
    term h f n (cell n k δ u) m = 0 := by
  by_cases a : Tone.Admits n k
  · have ne : n % 4 ≠ m % 4 := by omega
    exact Ev.const_iff.mp ((p.allowed m).parity ne)
  · rw [cell_nil a, term_zero]; rfl

theorem Hub.Good.room (hh : h.Good) : h.b < 1/4 := by price only [hh.small, hh.b_small]

theorem rest_fast (k : i.k ≠ 0) (l : Strand) : coef i (Coil.rest h l) = 0 := by
  have ne : i ≠ 0 := by rintro rfl; exact k rfl
  unfold Coil.rest
  split
  · simp [Face.const, coef_C, ne]
  · simp [Face.const, coef_C, ne]
  · exact ite_eq_right (fun w => k w.2)
  · rfl

/-- Wave equation implies deleted wave vanishing at expansion level. -/
theorem Wave.blank (w : Wave h f i c) (hh : h.Good) (p : Cast h K f i.tick c)
    (e : ∀ j : Tone, j.tick < i.tick → Eik h f j c) (l : IdS) :
    Ev (Blank h f i.n (coef i (c.read h f (.wave l)))) := by
  have b : Ev (Blank h f i.n (coef i (c.read h f (f.live l)))) := by
    evt [w l, (p.read hh (f.live l) i le_rfl).plain] with v r
    exact (Win.vanish r (fun _ hx => v _ hx)).blank r
  cases f with
  | outer => exact b
  | inner =>
    have q : Ev (Almost h i.tick c) := gather_lt fun j s => Ev.forall_finite.mpr (e j s)
    evt [b, q, p.sharp, p.dim hh.room] with b q r m
    exact (q.reinst hh r m le_rfl le_rfl l).mp b

theorem Eik.blank (w : Eik h f i c) (hh : h.Good) (p : Cast h K f i.tick c) (B : Branch) :
    Ev (Blank h f i.n (coef i (c.read h f (.eik B)))) := by
  evt [w B, (p.read hh (.eik B) i le_rfl).plain] with v r
  exact v.blank r

/-- If expansion vanishes at an opposite tick, pull over a zero term. -/
theorem Layout.pulled {R : Span} (p : Layout h K R c) (hh : h.Good) (r : Read)
    (a : R.has f i.tick) (b : R.has f.other ⟨m, i.δ⟩)
    (zero : ∀ j : Tone, j.tick = ⟨m, i.δ⟩ →
      Ev (Blank h f.other j.n (coef j (c.read h f.other r)))) :
    Ev (term h f i.n (coef i (c.read h f r)) m = 0) := by
  have t : Ev (Blank h f.other m (cell m i.k i.δ (c.read h f.other r))) := by
    rcases scheduled m i.k i.δ with ⟨j, rfl, k, d⟩|bad
    · simp only [k, d, cell_self]
      exact zero j (by rw [d]; rfl)
    · simp only [cell_nil bad]
      exact Ev.all (term_zero _ _ _)
  cases f with
  | outer =>
    evt [t, p.matching hh a b r] with t q
    have v := q (n := i.n) (δ := i.δ) le_rfl le_rfl i.k
    rw [cell_self] at v
    exact (v.zero_iff (step_pos K)).mpr (congrFun t _)
  | inner =>
    evt [t, p.matching hh b a r] with t q
    have v := q (j := i.n) (δ := i.δ) le_rfl le_rfl i.k
    rw [cell_self] at v
    exact (v.zero_iff (step_pos K)).mp (congrFun t _)

theorem Stage.almost (p : Stage h K .inner z c) : Ev (Almost h z c) :=
  gather_lt fun i s => Ev.forall_finite.mpr (p.eik .inner i (pre_low s))

theorem Stage.solvedBefore (p : Stage h K .inner z c) : Ev (SolvedBefore h z c) :=
  gather_lt fun i s => (p.wave .inner i (pre_low s)).solved

/-! ### Solver contract

Consumed in `Bed`; implemented in `Engine`. Algorithms are internal
(given the standard geometry); hypotheses and conclusions may be
external.

* `seed`: from an input at this face-tick, lay out the new row or
  column, giving a stage.
* `wave`: edit any stage, reaching the preliminary wave target.
  Outer: `RegularMean` residual for mean, equation solved for amplitude.
  Inner: errors only rapid (ready for physical correction).
* `phase`: edit any stage, just its phase, to solve the eikonal
  (inner: again only in expansion).

Here the preliminary wave target concerns the **deleted** wave
equation. It is an actual fast harmonic solve only on outer. The
phase solver can be called later (in particular, outer: again after a regular
update, inner: after the physical correction).
-/

abbrev PhaseEdit := Branch → Tone → W

def rephaseEdit (a : PhaseEdit) : Edit
  | .chi B => a B
  | _ => 0

def adjust (c : Coil) (z : Tick) (f : Face) (a : PhaseEdit) :=
  c.editFace z f (rephaseEdit a)

/-- Three internal algorithms (after fixing geometry, scale parameter and tick).
Here and below a solver returns corrections rather than updated coil. -/
structure Drive where
  seed : Face → Coil → Edit
  wave : Face → Coil → Edit
  phase : Face → Coil → PhaseEdit

/-- At new tick, the deleted wave residuals meet their target
(to all orders at infinity in inner case). -/
def Score (h : Hub) (f : Face) (z : Tick) (c : ℋ Coil) :=
  ∀ i : Tone, i.tick = z → Needed f i → ∀ l,
    Ev (Win h f i.n (coef i (c.read h f (.wave l))))

structure Scored (h : Hub) (K : Scale) (f : Face) (z : Tick) (c : ℋ Coil) :
    Prop extends Stage h K f z c where
  score : Score h f z c
  regular : f = .outer → Coil.RegularMean h K c z

structure Turned (h : Hub) (K : Scale) (f : Face) (z : Tick) (c : ℋ Coil) :
    Prop extends Stage h K f z c where
  eiks : Eiks h f z c

/-- Solver contract. -/
structure Sound (h : Hub) (K : Scale) (z : Tick) (D : ℋ Drive) : Prop where
  seed {f : Face} {c : ℋ Coil} : Input h K f z c →
    Stage h K f z (c.editFace z f (D.seed f c))
  wave {f : Face} {c : ℋ Coil} : Stage h K f z c →
    Scored h K f z (c.editFace z f (D.wave f c))
  phase {f : Face} {c : ℋ Coil} : Stage h K f z c →
    Turned h K f z (adjust c z f (D.phase f c))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
