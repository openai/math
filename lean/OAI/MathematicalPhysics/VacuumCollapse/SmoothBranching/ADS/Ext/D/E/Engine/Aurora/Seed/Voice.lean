module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed.Spark
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericSelect

/-!
# The raw launch

We are still at the level of the (partial) Fourier array
`raw`, before synthesis. We check here:
* the joint liftability argument, allowing for many cells
  and a family of kick inputs;
* conjugate symmetry of the launch for a pair of kicks;
* signal price and regularity in array form, conditional on
  the moving-slot arc test (checked in other files);
* the symmetry rules: period, axial covariance, clock
  resonances (`raw_beat`), rotation (`raw_rest`);
* the slot shift mechanism, including for the probe scan.

As in `Spark`, we assume meter, geometry, and admission guarantees
as needed; also liftability etc. guarantees on the matrix
polarization. We will specialize
later to the office/auditorium constructed in Aurora.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Place T.Glide
open scoped Classical ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

/-! Instance shortcuts for performance. -/

namespace Quick
variable {m : Menu}
@[reducible] scoped instance : AddCommGroup (Ticket m) := inferInstance
@[reducible] scoped instance : Prices (Ticket m) := inferInstance
@[reducible] scoped instance : Arcs (Ticket m) := inferInstance
@[reducible] scoped instance : Reps (Ticket m) (Code m ℝ × G.Head.Score m ℝ) := inferInstance
@[reducible] scoped instance : Module K (Ticket m) := inferInstance
@[reducible] scoped instance : Cart (Ticket m) := inferInstance
end Quick
open scoped Quick

variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] in
lemma vec {a b c d : A → K} (ha : LiftsOn a U) (hb : LiftsOn b U)
    (hc : LiftsOn c U) (hd : LiftsOn d U) :
    LiftsOn (fun x => ![a x, b x, c x, d x]) U := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

section
variable {a : Atlas b} {c : A → a.Cell}

lemma lifts_tuple (h : a.Readable) (hc : LiftsOn c U) (r : Ray b.page)
    {q : A → KV 4} {t v : A → K} (hq : LiftsOn q U)
    (ht : LiftsOn t U) (hv : LiftsOn v U) :
    LiftsOn (fun x => tuple a (c x) r (q x) (t x) (v x)) U := by
  have vx := (hc.post h.vX).apply r
  have vz := (hc.post h.vZ).apply r
  have co := ((vz.pow 2).add (vx.pow 2)).div (.const 2) (by intros; norm_num)
  have tau : LiftsOn (fun _ => a.lamp.τ ^ 3) U := .const _
  have sl := vz.sub (tau.mul co)
  have bi := ((hc.post h.x).apply r.node).sub (vx.mul ((hc.post h.s).apply r.node))
  refine vec ?_ ?_ ht hv
  · exact ((hq.apply 2).sub (vx.mul (hq.apply 3))).sub bi
  · exact ((hq.apply 1).sub (tau.mul (hq.apply 0))).sub (sl.mul (hq.apply 3))

lemma lifts_mark (h : a.Readable) (v : a.View) (hc : LiftsOn c U) (r : Ray b.page)
    {ξ t : A → K} {p : A → KV 4} (hx : LiftsOn ξ U) (hp : LiftsOn p U) (ht : LiftsOn t U)
    (hw : ∀ x ∈ U, p x ∈ a.window (c x)) :
    LiftsOn (fun x => mark a (c x) r (ξ x) (p x) (t x)) U := by
  have z := hc.pair ((LiftsOn.const r.node.job).pair (hx.pair hp))
  exact lifts_tuple h hc r (v.unroll.comp z (fun _ m => hw _ m)) (z.post v.time) ht

lemma lifts_page (r : Ray b.page) {ξ : A → Chit b.page K} (hx : LiftsOn ξ U) :
    LiftsOn (fun x => r.put (ξ x)) U := by
  let L : Chit b.page K →ₗ[K] Slate b.page K := { r.put with map_smul' := r.put_smul }
  exact hx.linear L

lemma lifts_word (h : a.Readable) (hc : LiftsOn c U) (r : Ray b.page)
    {ξ : A → Chit b.page K} (hx : LiftsOn ξ U) :
    LiftsOn (fun x => Stem.word (a := a) (c x,r,ξ x)) U := by
  have pg := lifts_page r hx
  have rc := pg.linear rect
  exact (rc.pair (((hc.post h.lane).apply r.node.job).smul rc)).pair (pg.linear Slate.copy)

end

section
omit [Request] [Design] [Forecast]

lemma int_zero {x : K} (i : IntK x) (h : |x| < 1) : x = 0 := by
  rw [abs_lt] at h
  rcases lt_trichotomy x 0 with m|m|m
  · exact False.elim ((i.add_one_le .zero m).not_gt (neg_lt_iff_pos_add.mp h.1))
  · exact m
  · exact (h.2.not_ge (by simpa using IntK.zero.add_one_le i m)).elim

lemma dial_congr (x y : K) (h : IntK (x-y)) : dial x = dial y := by
  apply sub_eq_zero.mp
  unfold dial
  apply int_zero
  · rw [sub_sub_sub_comm]
    exact h.sub ((IntK.floor x).sub (IntK.floor y))
  · rw [abs_lt]
    constructor <;> kgrow []

lemma lifts_grid_eq {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]
    {f g : A → B} (hf : LiftsOn f U) (hg : LiftsOn g U)
    (if_ : ∀ x ∈ U, CartInt (f x)) (ig : ∀ x ∈ U, CartInt (g x)) :
    LiftsOn (fun x => f x = g x) U := by
  refine liftsOn_iff_detect_both.mpr
    ⟨(DetectOn.high (hf.sub hg) 0).congr ?_, .ne hf hg⟩
  intro x m
  rw [← sub_eq_zero]
  refine ⟨fun h => ?_, by intro e; rw [e]; exact .zero⟩
  apply Cart.coord.injective
  rw [LinearEquiv.map_zero]
  funext i
  exact int_zero ((if_ x m).sub (ig x m) i)
    (by simpa using (Cart.high_iff.mp h i).abs_lt_mon)

end

section
variable [Wire]

lemma put_int {m : Menu} (r : Ray m) {x : Chit m K} (hx : ∀ i, IntK (x i)) :
    CartInt (r.put x) := by
  rw [Wire.law.int_slate]
  intro s i
  rw [Ray.put_apply]
  split
  · change IntK (if r.Sees i then x i else 0)
    split
    · exact hx i
    · exact .zero
  · exact .zero

lemma word_int {a : Atlas b} (h : a.Venue) {k : Stem a} (hx : ∀ i, IntK (k.x i)) :
    CartInt k.word := by
  have pg := put_int k.r hx
  exact cartInt_prod.mpr
    ⟨Wire.law.int_wire (h.int k.c k.job) pg, Wire.law.int_copy pg⟩

lemma phrase_int {m : Menu} {e : Code m K} (ie : CartInt e) :
    ∀ i, IntK (e.phrase i) :=
  (Wire.law.int_chit _).mp (Wire.law.int_phrase ie)
end

lemma lifts_fly (b : Book) {v : A → KV 3} {p : A → KV 4}
    (hv : LiftsOn v U) (hp : LiftsOn p U) :
    LiftsOn (fun x => b.fly (v x) (p x)) U := by
  simp only [Book.fly, slide, div_eq_mul_inv]
  refine hp.add (vec ?_ ?_ (.const _) (.const _))
  · exact ((hv.apply 0).mul (.const _)).mul (.const _)
  · exact ((hv.apply 1).mul (.const _)).mul (.const _)

lemma fly_window {a : Atlas b} {c p} (hp : p ∈ a.window c) (v) :
    b.fly v p ∈ a.window c := by
  simpa [Atlas.window, Glass.window, Book.fly, slide] using! hp

lemma dial_in {a : Atlas b} (h : a.Venue) {c job} {x : K}
    (hx : High 0 (x - a.pulse c job)) :
    x ∈ Set.Icc 0.1 0.9 := by
  obtain ⟨l, u⟩ := h.pulse c job
  exact ⟨by kgrow [l,hx], by kgrow [u,hx]⟩

variable [FrameTheory] {s : Show j}

lemma Ready.solo_pulse {F : Kick j.a} (h : Ready s F) {f d l c}
    (ne : solo j f F d l c ≠ 0)
    {q} (hq : q ∈ Glass.patch) (screen : j.a.screen c q = d.2.2) :
    Price s.program.pulse (dialHere j d c q - j.a.pulse c l.1.point.node.job) := by
  obtain ⟨k,sp,rfl,rfl,-⟩ := h.solo_support ne
  have pt : j.Point k.c d q :=
    ⟨⟨hq,(h.showtime.aperture.lit
      (h.showtime.atlas.here (h.port hq))).mp ((congrArg b.Lit screen).mpr sp.active.lit)⟩,screen⟩
  change Price _ (_ - j.a.pulse _ k.code.point.node.job)
  rw [← h.dial_eq dial_congr pt, (h.admission.grammar.read sp).point]
  exact sp.active.slot.pulse

/-! ## Lifting to scalar voices

Sew in two stages. First sew a single cell over its screen:
card formula near the pulse (where the dial lifts), zero away.
Then mask descent for one cell's voice and tabular compactness
to recover the voice.
-/

variable {T S : Type} [Reps T S]

structure Family (s : Show j) (f : K → K) (F : T → Kick j.a) : Prop where
  taper : b.Taper f
  ready (t) : Ready s (F t)
  lifts : LiftsOn (fun p : T × Stem j.a × KV 4 => F p.1 p.2.1 p.2.2)
    {p | ∀ i, IntK (p.2.1.x i)}

namespace Family

variable {f : K → K} {F : T → Kick j.a}
variable (h : Family s f F)

include h

lemma lifts_card [Nonempty T] {t : A → T} {c : A → j.a.Cell} (r : Ray b.page)
    {k : A → Chit b.page K} {ξ v : A → K} {p : A → KV 4}
    (ht : LiftsOn t U) (hc : LiftsOn c U) (hk : LiftsOn k U) (hx : LiftsOn ξ U)
    (hp : LiftsOn p U) (hv : LiftsOn v U)
    (ik : ∀ x ∈ U, ∀ i, IntK (k x i)) (hw : ∀ x ∈ U, p x ∈ j.a.window (c x)) :
    LiftsOn (fun x => card j (F (t x)) (c x, r, k x) (ξ x) (p x) (v x)) U := by
  obtain ⟨_,_,_,R⟩ := (h.ready (Classical.ofNonempty)).record
  have note := R.view.note.comp
    (hc.pair ((LiftsOn.const r).pair (hk.pair (hx.pair hp)))) (fun _ m => hw _ m)
  have mark := lifts_mark R.read R.view hc r hx hp hv hw
  exact note.phase.smul (h.lifts.comp
    (ht.pair ((hc.pair ((LiftsOn.const r).pair hk)).pair mark)) (fun _ m => ik _ m))

variable [Wire]

section
variable [Nonempty T]
variable {t : A → T} {c : A → j.a.Cell} {d : A → SeatPoint}
variable {l : A → Ticket b.page} {q : A → KV 4}
variable (ht : LiftsOn t U) (hc : LiftsOn c U) (hd : LiftsOn d U)
variable (hl : LiftsOn l U) (hq : LiftsOn q U)
variable (il : ∀ x ∈ U, CartInt (l x)) (mq : ∀ x ∈ U, q x ∈ Glass.patch)
variable (screen : ∀ x ∈ U, j.a.screen (c x) (q x) = (d x).2.2)
include ht hc hd hl hq il mq screen

lemma lifts_if_dial (r) (hr : ∀ x ∈ U, r = (l x).1.point)
    (hx : LiftsOn (fun x => dialHere j (d x) (c x) (q x)) U) :
    LiftsOn (fun x => solo j f (F (t x)) (d x) (l x) (c x)) U := by
  obtain ⟨_,_,_,R⟩ := (h.ready Classical.ofNonempty).record
  have i1 := fun x m => (cartInt_prod.mp (il x m)).1
  have k := Wire.law.lifts_phrase.comp hl.fst (fun _ m => i1 _ m)
  have ik := fun x m => phrase_int (i1 x m)
  have port := R.view.port.comp (hc.pair hq) (fun _ m => ⟨trivial, mq _ m⟩)
  have cap := ((port.apply 2).post h.taper.lift).ofK
  have card := h.lifts_card r ht hc k hx (lifts_fly b hd.fst port) (hd.fst.apply 2)
    ik (fun x m => fly_window ((h.ready (t x)).port (mq x m)) _)
  have test := lifts_grid_eq (lifts_word R.read hc r k) hl
    (fun x m => word_int R.toVenue (ik x m)) il
  refine (test.if_then_else (cap.smul card) (.const 0)).congr fun x m => ?_
  refine Eq.trans ?_
    ((h.ready (t x)).solo_eq h.taper dial_congr (l x) (c x,r,(l x).1.phrase)
      (hr x m) rfl (mq x m) (screen x m)).symm
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma lifts_fixed (r) (hr : ∀ x ∈ U, r = (l x).1.point) :
    LiftsOn (fun x => solo j f (F (t x)) (d x) (l x) (c x)) U := by
  have rd := h.ready Classical.ofNonempty
  obtain ⟨_,_,_,R⟩ := rd.record
  have sng := rd.showtime.atlas
  have port := R.view.port.comp (hc.pair hq) (fun _ m => ⟨trivial, mq _ m⟩)
  let yaw := fun x => (d x).2.1 + j.a.lamp.χ (j.booth (c x) (d x) (q x))
  have hy : LiftsOn yaw U :=
    hd.snd.fst.add (.mul (.const _) ((lifts_fly b hd.fst port).post R.clear.lifts))
  have hp := hc.pair ((LiftsOn.const r.node.job).pair hy)
  refine LiftsOn.glue₂
    ((sng.in_dial 0 le_rfl).comp hp (fun _ _ => trivial))
    ((sng.out_dial _ rd.pulse_pos).comp hp (fun _ _ => trivial)) ?_ ?_ ?_
  · intro x _
    exact or_iff_not_imp_right.mpr (fun hn => Price.high (not_not.mp hn) rd.pulse_pos)
  · refine h.lifts_if_dial (ht.mono fun _ => And.left)
      (hc.mono fun _ => And.left) (hd.mono fun _ => And.left) (hl.mono fun _ => And.left)
      (hq.mono fun _ => And.left) (fun _ m => il _ m.1) (fun _ m => mq _ m.1)
      (fun _ m => screen _ m.1) r (fun _ m => hr _ m.1) ?_
    exact sng.lifts_dial.comp (hy.mono fun _ => And.left) (fun _ m => dial_in R.toVenue m.2)
  · refine (LiftsOn.const 0).congr fun x m => ?_
    symm
    by_contra ne
    have p := (h.ready (t x)).solo_pulse ne (mq _ m.1) (screen _ m.1)
    rw [← hr _ m.1] at p
    exact m.2 p

lemma lifts_screen :
    LiftsOn (fun x => solo j f (F (t x)) (d x) (l x) (c x)) U := by
  have hp := Wire.law.lifts_point.comp hl.fst (fun _ m => (cartInt_prod.mp (il _ m)).1)
  exact LiftsOn.glue (fun r x => r = (l x).1.point)
    (fun _ => ((LiftsOn.const _).eq hp).detect)
    (fun _ _ => ⟨_,rfl⟩)
    (fun r => h.lifts_fixed (ht.mono fun _ => And.left)
      (hc.mono fun _ => And.left) (hd.mono fun _ => And.left) (hl.mono fun _ => And.left)
      (hq.mono fun _ => And.left) (fun _ m => il _ m.1) (fun _ m => mq _ m.1)
      (fun _ m => screen _ m.1) r (fun _ m => m.2))

end

lemma lifts_solo {t : A → T} {c : A → j.a.Cell} {d : A → SeatPoint}
    {l : A → Ticket b.page} (ht : LiftsOn t U) (hc : LiftsOn c U) (hd : LiftsOn d U)
    (hl : LiftsOn l U) (il : ∀ x ∈ U, CartInt (l x)) :
    LiftsOn (fun x => solo j f (F (t x)) (d x) (l x) (c x)) U := by
  cases isEmpty_or_nonempty T
  · exact (LiftsOn.const 0).congr (fun x _ => isEmptyElim (t x))
  have g := (h.ready Classical.ofNonempty).showtime
  obtain ⟨_,_,m⟩ := g.mask
  let v := fun x X => solo j f (F (t x)) ((d x).1, (d x).2.1, X) (l x) (c x)
  suffices h : LiftsOn (Function.uncurry v) (U ×ˢ Set.univ) from
    h.comp (LiftsOn.id.pair hd.snd.snd) (fun _ m => ⟨m,trivial⟩)
  apply m.descent (useCell := fun x c' => c' = c x)
  · exact LiftsOn.id.snd.eq (hc.comp LiftsOn.id.fst (fun _ m => m.1))
  · intro x _ _ ne
    obtain ⟨q, s, e⟩ := (h.ready (t x)).solo_preimage ne
    refine ⟨c x,rfl,q,s.1.1,e,?_⟩
    rw [m.nest s.1.1 (by rw [m.one s]; exact one_ne_zero)]
    exact one_ne_zero
  · let D := {z : A × j.a.Cell × KV 4 | z.1 ∈ U ∧ z.2.1 = c z.1 ∧ z.2.2 ∈ Glass.patch}
    have x := (LiftsOn.id (U := D)).fst
    have maps : Set.MapsTo Prod.fst D U := fun _ m => m.1
    have ld := hd.comp x maps
    have X := g.atlas.lifts_screen.comp (LiftsOn.id (U := D)).snd
      (fun _ m => ⟨trivial, m.2.2⟩)
    exact h.lifts_screen (ht.comp x maps) (hc.comp x maps) (ld.fst.pair (ld.snd.fst.pair X))
      (hl.comp x maps) LiftsOn.id.snd.snd (fun _ m => il _ m.1) (fun _ m => m.2.2)
      (fun z m => congrArg (fun w => j.a.screen w z.2.2) m.2.1.symm)

/-- Voices are recovered one coordinate at a time, for example by compact
selection (select a greatest magnitude over cells). -/
theorem lifts_voice {t : A → T} {d : A → SeatPoint} {l : A → Ticket b.page}
    (ht : LiftsOn t U) (hd : LiftsOn d U) (hl : LiftsOn l U) (il : ∀ x ∈ U, CartInt (l x)) :
    LiftsOn (fun x => voice j f (F (t x)) (d x) (l x)) U := by
  cases isEmpty_or_nonempty j.a.Cell
  · refine (LiftsOn.const 0).congr fun x _ => ?_
    unfold voice
    split
    · rfl
    · next k _ => exact isEmptyElim k.c
  rw [LiftsOn.coord_iff]
  intro i
  let v := fun x c => Cart.coord (solo j f (F (t x)) (d x) (l x) c) i
  let D := U ×ˢ (Set.univ : Set j.a.Cell)
  have x := (LiftsOn.id (U := D)).fst
  have maps : Set.MapsTo Prod.fst D U := fun _ m => m.1
  have lv : LiftsOn (Function.uncurry v) D :=
    (h.lifts_solo (ht.comp x maps) LiftsOn.id.snd (hd.comp x maps) (hl.comp x maps)
      (fun _ m => il _ m.1)).coord.apply i
  refine LiftsOn.min_output (f := fun x c => -|v x c|)
    lv.abs.neg compactZ_tabular Set.univ_nonempty ?_
  refine (lv.mono (fun _ m => ⟨m.1,m.2.1⟩)).congr ?_
  rintro ⟨a,c⟩ ⟨_,_,hc⟩
  change Cart.coord (solo j f (F (t a)) (d a) (l a) c) i =
    Cart.coord (voice j f _ _ _) i
  cases e : audition j (d a) (l a) with
  | none => rw [solo, voice, e, ite_self]
  | some k =>
    by_cases ekh : k.c = c
    · simp [solo, e, ekh]
    have le : -|v a c| ≤ -|v a k.c| := hc (Set.mem_univ k.c)
    symm
    simpa only [v, solo, e, Option.map_some, Option.some.injEq, ekh, ite_false, ite_true,
      LinearEquiv.map_zero, Pi.zero_apply, neg_le_neg_iff, abs_zero, abs_nonpos_iff] using le

end Family

/-! ## Rendering in the pixel frame
-/

section
omit [Request] [Design] [Forecast] [FrameTheory]

def unitLane (n : Fin 2) : SW.Lane KC := Pi.single n 1

lemma emit_sum (p : Axis.Pixel KC) (t : SW.Lane KC) :
    p.emit t = ∑ n, t n • p.emit (unitLane n) := by
  rw [Fin.sum_univ_two, ← p.linear_emit.map_smul, ← p.linear_emit.map_smul,
    ← p.linear_emit.map_add]
  congr 1
  funext i
  fin_cases i <;> simp [unitLane]

end

def LiftsView (v : Vignette j) : Prop :=
  ∀ n, LiftsOn (fun z : KV 4 × Code b.page K => (v.view z.1 z.2).emit (unitLane n))
    {z | CartInt z.2}

theorem Family.lifts_raw [Wire] {v : Vignette j} (hv : LiftsView v)
    {f} {F : T → Kick j.a} (h : Family s f F) :
    LiftsOn (fun z : T × SeatPoint × Ticket b.page => raw v f (F z.1) z.2.1 z.2.2)
      {z | CartInt z.2.2} := by
  have I := LiftsOn.id (U := {z : T × SeatPoint × Ticket b.page | CartInt z.2.2})
  have J := h.lifts_voice I.fst I.snd.fst I.snd.snd (fun _ m => m)
  conv =>
    arg 1; ext z
    rw [raw, emit_sum]
  exact .sum (fun n _ => (J.apply n).smul
    ((hv n).comp (I.snd.fst.snd.snd.pair I.snd.snd.fst) (fun _ m => (cartInt_prod.mp m).1)))

/-! ## Commuting with a tablet of launches -/

omit [FrameTheory] in
theorem integral_raw (v : Vignette j) (f) (T : Tablet) (F : T → Kick j.a) (d l) :
    raw v f (fun k z => ∫ᶻ t, F t k z ∂tabZ T) d l =
      ∫ᶻ t, raw v f (F t) d l ∂tabZ T := by
  unfold raw
  refine Eq.trans ?_ (map_integralZ (tabZ T) (fun t => voice j f (F t) d l)
    ((v.view d.2.2 l.1).linear_emit.mk' _ |>.restrictScalars K))
  refine congrArg (v.view d.2.2 l.1).emit ?_
  cases e : audition j d l with
  | none => simp [voice, e]
  | some k =>
    simp only [voice, e, exercise, card]
    let L (z : KC) := LinearMap.lsmul KC (SW.Lane KC) z
    let a : KC := f (b.ann.level d.2.2)
    let p := KC.phase (j.a.note k.c k.r k.x (j.beat d) (j.here k.c d))
    exact map_integralZ (tabZ T) _ (((L a).comp (L p)).restrictScalars K)

/-! ## Conjugate pairing -/

variable {v : Vignette j} {f : K → K} {F G : Kick j.a}

section
omit [FrameTheory]

def twin {a : Atlas b} (k : Stem a) : Stem a := (k.c,k.r,-k.x)

lemma word_twin {a : Atlas b} (k : Stem a) : (twin k).word = -k.word := by
  have page : (twin k).page = -k.page := map_neg k.r.put k.x
  unfold Stem.word Stem.code
  rw [page, map_neg, map_neg]
  rfl

lemma speaks_twin {d k} (sp : s.Speaks d k) : s.Speaks d (twin k) := by
  refine ⟨sp.active, ?_, neg_ne_zero.mpr sp.ne, sp.budget.neg, sp.hit⟩
  intro i h
  exact neg_eq_zero.mpr (sp.visible i h)

lemma exercise_twin (pair : Kick.Pair F G) (d) (k : Stem j.a) (n) :
    conj (exercise j F d k n) = exercise j G d (twin k) n := by
  unfold exercise card
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, KC.conj_phase]
  have note (ξ p) : j.a.note k.c k.r (-k.x) ξ p = -j.a.note k.c k.r k.x ξ p := by
    unfold Atlas.note
    rw [neg_dotProduct]
  rw [← note]
  exact congrArg (_ * ·) (pair k.c k.r k.x _ n)

end

lemma Ready.voice_zero (h : Ready s F) {d l}
    (hs : ¬∃ k, s.Speaks d k ∧ k.word = l) :
    voice j f F d l = 0 := by
  by_contra ne
  obtain ⟨k, sp, e, -⟩ := h.support ne
  exact hs ⟨k,sp,e⟩

lemma Ready.raw_zero (h : Ready s F) {d l}
    (hs : ¬∃ k, s.Speaks d k ∧ k.word = l) :
    raw v f F d l = 0 :=
  Seed.raw_zero (h.voice_zero hs)

theorem Ready.raw_twin (h : Ready s F) (h' : Ready s G) (pair : Kick.Pair F G)
    (reflect : ∀ ⦃d k⦄, s.Speaks d k →
      ∀ (t t' : SW.Lane KC), (∀ n, conj (t n) = t' n) →
        ∀ i j, conj ((v.view d.2.2 k.code).emit t i j) =
          (v.view d.2.2 (-k.code)).emit t' i j)
    (d l i j) :
    conj (raw v f F d l i j) = raw v f G d (-l) i j := by
  by_cases hs : ∃ k, s.Speaks d k ∧ k.word = l
  · obtain ⟨k, sp, rfl⟩ := hs
    unfold raw
    refine reflect sp _ _ ?_ i j
    rw [h.voice_eq sp, ← word_twin, h'.voice_eq (speaks_twin sp)]
    intro n
    simp [exercise_twin pair]
  · rw [h.raw_zero hs, h'.raw_zero]
    · exact map_zero _
    rintro ⟨k,sp,e⟩
    exact hs ⟨twin k, speaks_twin sp, by rw [word_twin, e, neg_neg]⟩

/-! ## Price and regularity -/

namespace Ready

variable (h : Ready s F)

include h

lemma raw_support {d l} (ne : raw v f F d l ≠ 0) :
    ∃ k, s.Speaks d k ∧ k.word = l ∧ F k ≠ 0 :=
  h.support (fun e => ne (Seed.raw_zero e))

lemma lit {d l} (ne : raw v f F d l ≠ 0) :
    b.Lit d.2.2 ∧ s.Admits d l := by
  obtain ⟨k,sp,rfl,hn⟩ := h.raw_support ne
  exact ⟨sp.active.lit,h.admits sp hn⟩

lemma int_word [Wire] {d k} (sp : s.Speaks d k) : CartInt k.word := by
  obtain ⟨_,_,_,r⟩ := h.record
  exact word_int r.toVenue (fun i => (sp.budget i).int)

lemma raw_eq {d k} (sp : s.Speaks d k) (v f) :
    raw v f F d k.word =
      (f (b.ann.level d.2.2) : KC) • (v.view d.2.2 k.code).emit (exercise j F d k) := by
  rw [raw, h.voice_eq sp, (v.view ..).linear_emit.map_smul]
  rfl

lemma rest {d} : raw v f F d 0 = 0 :=
  h.raw_zero (by
    rintro ⟨k,sp,e⟩
    exact (h.admission.grammar.read sp).ne (congrArg Prod.fst e))

lemma no_both {d d'} (a : s.Also d d') (v f l)
    (hs : ¬∃ k, s.Speaks d k ∧ k.word = l) :
    raw v f F d l = 0 ∧ raw v f F d' l = 0 := by
  refine ⟨h.raw_zero hs,h.raw_zero ?_⟩
  rintro ⟨k,sp,e⟩
  exact hs ⟨k,a.speaks.mpr sp,e⟩

omit h [FrameTheory] in
lemma price_voice (lid : b.Taper f) {p} (hp : Price p F) (d l) :
    Price p (voice j f F d l) := by
  cases e : audition j d l with
  | none =>
    rw [voice,e]
    exact .zero
  | some k =>
    rw [voice,e]
    unfold exercise card
    rw [← zero_add p]
    exact (lid.price _).ofK.smul
      ((Price.phase _).smul ((hp.apply k).apply _) |>.mono (zero_add p).symm.le)

lemma price_raw (lid : b.Taper f) {w}
    (pv : ∀ X c, (X,c) ∈ Vignette.faces j → ∀ n, Price w ((v.view X c).emit (unitLane n)))
    {p} (hp : Price p F) (d l) :
    Price (p+w) (raw v f F d l) := by
  by_cases e : raw v f F d l = 0
  · rw [e]
    exact .zero
  have mem : (d.2.2,l.1) ∈ Vignette.faces j := by
    obtain ⟨k,sp,rfl,-⟩ := h.raw_support e
    exact ⟨s,h.sound,d,k,sp,rfl,rfl⟩
  rw [raw, emit_sum]
  exact .sum (fun n _ => ((price_voice lid hp d l).apply n).smul (pv _ _ mem n))

omit h [FrameTheory] [Request] [Design] [Forecast] in
lemma flight_zero (x : KV 4) : flight 0 x = x := by
  simp [flight, AxK.shiftT, AxK.rot]

lemma periodic (v f l a x) : PeriodicZ (fun θ => raw v f F (a,θ,x) l) := by
  intro θ z iz
  have eq : j.beat (a,θ+z,x) = j.beat (a,θ,x) := by
    apply dial_congr
    simpa only [add_sub_add_right_eq_sub, add_sub_cancel_left] using cartInt_k.mp iz
  have also := h.admission.sturdy.flight (v := 0) (flight_zero x) eq
  dsimp only
  by_cases hs : ∃ k, s.Speaks (a,θ+z,x) k ∧ k.word = l
  · obtain ⟨k,sp,rfl⟩ := hs
    rw [h.raw_eq sp, h.raw_eq (also.speaks.mp sp)]
    unfold exercise
    rw [eq]
    rfl
  · obtain ⟨e,g⟩ := h.no_both also v f l hs
    rw [e,g]

lemma lifts_raw [Wire] (lid : b.Taper f) (hv : LiftsView v) :
    LiftsOn (Function.uncurry (raw v f F)) {z | CartInt z.2} := by
  have fam : Family s f (fun _ : K => F) :=
    ⟨lid, fun _ => h, h.call.setUp.lift.comp LiftsOn.id.snd (fun _ m => m)⟩
  exact (fam.lifts_raw hv).comp ((LiftsOn.const 0).pair LiftsOn.id) (fun _ m => m)

theorem regular [Wire] (lid : b.Taper f) (hv : LiftsView v)
    (pose : ∀ d, s.ZoomPose s.day d → ∀ l, CartInt l →
      Arc (fun t => s.dye (d t) l • raw v f F (d t) l)) :
    Tray.Regular j.wide (raw v f F) := by
  have lift := h.lifts_raw lid hv
  refine ⟨lift, ?_, fun _ => h.periodic v f _, fun _ ne =>
    h.admission.affordable.price (h.lit ne).2⟩
  intro l il
  have li : Lifts (fun d => raw v f F d l) :=
    lift.comp (LiftsOn.id.pair (.const l)) (fun _ _ => il)
  refine ⟨li, fun x g ag mg => arc_matrix_iff.mpr (fun i k => ?_)⟩
  exact (h.admission.payable.wide l (li.entry i k)
    (fun _ ne => h.lit (fun eq => ne (by rw [eq]; rfl)))
    (fun d p => (pose d p l il).entry i k)).hol x ag mg

end Ready

/-! ## Period and covariance checks -/

omit [FrameTheory] in
lemma page_owned {a : Atlas b} (k : Stem a) : k.page.Owned k.job := by
  intro r ne
  by_cases e : r = k.r
  · cases e; rfl
  · exact (ne (by simp [Stem.page, Ray.put_apply, e])).elim

omit [FrameTheory] in
lemma page_toll {a : Atlas b} {k : Stem a} (vis : k.r.Visible k.x) :
    a.toll k.c k.page = a.coin k.c k.r k.x := by
  rw [Atlas.toll, Finset.sum_eq_single k.r]
  · simp [Stem.page, Ray.put_apply, vis.eq]
  · intro r _ ne
    simp [Stem.page, Ray.put_apply, ne, Atlas.coin]
  · simp

def pitchT (b : Book) (u : KV 3) := u 0 / b.ann.red / b.ann.pocketUnit

def pitchZ (b : Book) (u : KV 3) := u 1 * 3 / b.ann.pocketUnit

omit [FrameTheory] in
lemma fly_add (b : Book) (a u p) :
    b.fly (a + u) p = slide (pitchT b u) (pitchZ b u) (b.fly a p) := by
  simp only [Book.fly, pitchT, pitchZ, Pi.add_apply, add_mul, add_div]
  simp only [slide, add_assoc, Matrix.cons_add_cons, add_zero]
  rw [Subsingleton.elim (![] + ![] : Fin 0 → K) ![]]

namespace Ready

variable (h : Ready s F)

include h

lemma deckT_mul (u) :
    pitchT b u * b.ann.pocketUnit * b.ann.red = u 0 := by
  obtain ⟨_,_,_,r⟩ := h.record
  rw [pitchT, div_mul_cancel₀ _ r.tariff.unit_low.ne_zero,
    div_mul_cancel₀ _ r.tariff.red.2.ne_zero]

omit h [FrameTheory] [Request] [Design] [Forecast] in
lemma phase_turn {x} (hx : Turn x) : KC.phase x = 1 := by
  have n : 2*K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  simpa only [KC.wave, mul_div_cancel₀ _ n] using IntK.wave_eq_one hx

omit h [FrameTheory] [Request] [Design] [Forecast] in
lemma phase_quantized {x y u} (hu : u ≠ 0)
    (hx : Turn (u*x)) (hy : IntK (y/u)) :
    KC.phase (x*y) = 1 := by
  apply phase_turn
  unfold Turn
  convert IntK.mul hx hy using 1
  field_simp

def round (b : Book) (u : KV 3) := Round b.yr.time.inherited b.yr.time.slow (u 2) (u 0)

lemma tick {u} (hu : round b u) : Turn (b.timeUnit * pitchT b u) := by
  unfold Turn
  unfold Book.timeUnit
  convert hu.fast using 1
  rw [← h.deckT_mul u]
  ring

lemma beat_round {u} (hu : round b u) (a θ X) :
    j.beat (a + u,θ,X) = j.beat (a,θ,X) := by
  obtain ⟨_,_,_,r⟩ := h.record
  apply dial_congr
  dsimp only
  rw [add_sub_add_left_eq_sub]
  unfold Jar.yaw
  split
  · rw [fly_add]
    unfold Lamp.χ
    rw [r.clear.slide_eq, mul_add, add_sub_cancel_left]
    convert IntK.mul r.toVenue.toFieldOK.time (h.tick hu) using 1
    have tu := r.tariff.time_pos.ne'
    generalize b.timeUnit = D at tu ⊢
    have := K.pi_pos.ne'
    field_simp
  · simp

lemma shift_card [Wire] {d k} (sp : s.Speaks d k)
    {u} (hu : round b u) :
    let d' := (d.1 + u,d.2)
    exercise j F d' k =
      KC.phase (u 1 * j.a.coin k.c k.r k.x) • exercise j F d k := by
  obtain ⟨a,θ,X⟩ := d
  dsimp only
  obtain ⟨_,_,_,r⟩ := h.record
  have hw := sp.active.slot.window
  unfold exercise card
  have eq : j.here k.c (a + u, θ, X) =
      slide (pitchT b u) (pitchZ b u) (j.here k.c (a,θ,X)) :=
    fly_add ..
  rw [h.beat_round hu, eq]
  simp only [Pi.add_apply]
  have dt : b.DeckT (u 2) (pitchT b u) := by
    rw [Book.DeckT, h.deckT_mul]
    exact hu
  rw [mark_slide r.meter _ _ hw]
  have period : Spark.Periodic b (F k) :=
    (h.call.setUp.shape k.c k.r k.x).period
  rw [period _ _ _ dt, note sp.visible, note sp.visible]
  have ticket := (r.receipt sp.active.slot.works).ticket (page_owned k)
  have ip : CartInt k.page := put_int k.r (fun i => (sp.budget i).int)
  have tax := phase_quantized r.tariff.time_pos.ne' (h.tick hu)
    (ticket.time ((Wire.law.int_slate _).mp ip))
  have z : pitchZ b u * Atlas.unit b = u 1 := by
    unfold pitchZ Atlas.unit
    have := r.tariff.unit_low.ne_zero
    field_simp
  rw [ticket.slide _ hw, z, page_toll sp.visible, KC.phase_add, KC.phase_add, tax, mul_one,
    mul_comm, mul_smul]

lemma raw_add [Wire] (hv : v.Coinage) (f) {u} (hu : round b u) (a θ X l) :
    raw v f F (a + u, θ, X) l =
      KC.phase (u 1 * v.coin X l.1) • raw v f F (a, θ, X) l := by
  have also := h.admission.sturdy.flight (flight_zero X) (h.beat_round hu a θ X).symm
  by_cases hs : ∃ k, s.Speaks (a,θ,X) k ∧ k.word = l
  · obtain ⟨k,sp,rfl⟩ := hs
    have c : v.coin X k.word.1 = j.a.coin k.c k.r k.x := (hv.speaks h.sound sp).1
    have eq : exercise j F (a + u, θ, X) k =
        KC.phase (u 1 * j.a.coin k.c k.r k.x) • exercise j F (a,θ,X) k := h.shift_card sp hu
    rw [h.raw_eq (also.speaks.mp sp), c, h.raw_eq sp, eq,
      (v.view ..).linear_emit.map_smul, smul_comm]
  · obtain ⟨e,g⟩ := h.no_both also v f l hs
    rw [e,g,smul_zero]

theorem raw_shift [Wire] (hv : v.Coinage) (f d l ζ) :
    raw v f F (PixelSite.shift d ζ) l =
      KC.phase (ζ * v.coin d.2.2 l.1) • raw v f F d l := by
  have r : round b (Pi.single 1 ζ) := by constructor <;> simp
  simpa only [Pi.single_eq_same] using! h.raw_add hv f r d.1 d.2.1 d.2.2 l

theorem raw_beat [Wire] (hv : v.Coinage) (f) {a a'} (hr : round b (a - a'))
    (spin : Turn (b.mz * (a - a') 1)) (θ X l) :
    raw v f F (a,θ,X) l = raw v f F (a',θ,X) l := by
  have eq := h.raw_add hv f hr a' θ X l
  rw [add_sub_cancel] at eq
  rw [eq]
  by_cases e : raw v f F (a',θ,X) l = 0
  · rw [e, smul_zero]
  obtain ⟨_,_,_,r⟩ := h.record
  obtain ⟨k,sp,rfl,-⟩ := h.raw_support e
  have ci : IntK (v.coin X k.word.1 / b.mz) := (hv.speaks h.sound sp).2.1
  rw [phase_quantized r.tariff.mz.ne_zero spin ci, one_smul]

lemma carry_pt {a a' θ X X'} (eq : flight a X = flight a' X')
    {k} (sp : s.Speaks (a,θ,X) k) :
    ∃ q q', j.Point k.c (a,θ,X) q ∧ j.Point k.c (a',θ,X') q' ∧
      j.booth k.c (a,θ,X) q = j.booth k.c (a',θ,X') q' := by
  have seat := h.showtime.seating
  obtain ⟨q,p,e⟩ := seat.center sp.active.lit sp.active.slot.window
  obtain ⟨q',p',e'⟩ := seat.point (d := (a',θ,X')) sp.active.slot.shutter
    sp.active.slot.window ((seat.seated p).here.trans eq)
  exact ⟨q,q',p,p',e.trans e'.symm⟩

lemma carry_beat {a a' θ X X'} (eq : flight a X = flight a' X')
    {k} (sp : s.Speaks (a,θ,X) k) :
    j.beat (a,θ,X) = j.beat (a',θ,X') := by
  obtain ⟨q,q',p,p',e⟩ := h.carry_pt eq sp
  rw [h.dial_eq dial_congr p, h.dial_eq dial_congr p']
  unfold dialHere
  rw [e]

lemma booth_level {c d q} (p : j.Point c d q) :
    b.ann.level d.2.2 = j.booth c d q 2 := by
  have seat := h.showtime.seating.seated p
  obtain ⟨z,-,e⟩ := seat.deck
  rw [seat.level,e]
  simp [slide]

lemma carry_voice (f) {a a' θ X X' u} (eq : flight a X = flight a' X')
    (ex : flight u X = X') (hv : a 2 = a' 2)
    {k} (sp : s.Speaks (a,θ,X) k) :
    voice j f F (a,θ,X) k.word = voice j f F (a',θ,X') k.word := by
  obtain ⟨q,q',p,p',e⟩ := h.carry_pt eq sp
  have beat := h.carry_beat eq sp
  have also := h.admission.sturdy.flight ex beat
  rw [h.voice_eq sp, h.voice_eq (also.speaks.mp sp),
    h.booth_level p, h.booth_level p', ← h.booth p, ← h.booth p', beat, e]
  dsimp only
  rw [hv]

theorem raw_rest (v : Vignette j) (f) {a a' X X' u} (eq : flight a X = flight a' X')
    (ex : flight u X = X') (hv : a 2 = a' 2)
    (step : KM → KM) (zero : step 0 = 0) (θ l)
    (pix : ∀ k, s.Speaks (a,θ,X) k → k.word = l →
      ∀ t, step ((v.view X l.1).emit t) = (v.view X' l.1).emit t) :
    step (raw v f F (a,θ,X) l) = raw v f F (a',θ,X') l := by
  by_cases hs : ∃ k, s.Speaks (a,θ,X) k ∧ k.word = l
  · obtain ⟨k,sp,rfl⟩ := hs
    unfold raw
    rw [h.carry_voice f eq ex hv sp]
    exact pix k sp rfl _
  · rw [h.raw_zero hs, zero, h.raw_zero]
    rintro ⟨k,sp,e⟩
    have also := h.admission.sturdy.flight ex (h.carry_beat eq.symm sp).symm
    exact hs ⟨k,also.speaks.mpr sp,e⟩

end Ready

/-! ## Shifting a slot

For canvas scan tests: through a speaker, change one label coordinate.
The formula with the initial ray remains correct; if the new stem
isn't speaking, the launch at that key is zero. Thus in regularity
calculations we can work with fee and polarization representatives
needed only at speakings.
-/

omit [Request] [Design] [Forecast] [FrameTheory] in
theorem emit_wash {w : Wash} {t : K → SW.Lane KC} {p : K → Axis.Pixel KC}
    (ht : ∀ i, w.ok fun a => t a i)
    (hp : ∀ n i j, w.ok fun a => (p a).emit (unitLane n) i j) (i j) :
    w.ok fun a => (p a).emit (t a) i j := by
  have e (a) := emit_sum (p a) (t a)
  simp only [e, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact .sum fun n _ => (ht n).mul (hp n i j)

def fee (s : Show j) (d : SeatPoint) (k : Stem j.a) :=
  s.dye d k.word * KC.phase (j.a.note k.c k.r k.x (j.beat d) (j.here k.c d))

def stroke (j : Jar b) (d : SeatPoint) (k : Stem j.a) :=
  mark j.a k.c k.r (j.beat d) (j.here k.c d) (d.1 2)

namespace Ready
variable (h : Ready s F) {d : SeatPoint} {k : Stem j.a}
include h

theorem dye (sp : s.Speaks d k) (v f) :
    s.dye d k.word • raw v f F d k.word =
      (f (b.ann.level d.2.2) : KC) •
        (v.view d.2.2 k.code).emit (fee s d k • F k (stroke j d k)) := by
  rw [h.raw_eq sp, smul_comm (s.dye ..), ← (v.view ..).linear_emit.map_smul,
    fee, mul_smul]; rfl

theorem on_shift {date src} (law : Wiring.Shift (m := b.page) date src)
    (sp : s.Speaks d k) (a)
    {k' : Stem j.a} (key : k' = (k.c, k.r, k.r.shift date src (a k.job) k.x))
    {l} (word : k'.word = l) (code : l.1 = Code.shift date src a k.code)
    {α u : KC} (hu : s.Speaks d k' → α * fee s d k' = u)
    {p} (hp : s.Speaks d k' → v.view d.2.2 k'.code = p) (f) :
    (α * s.dye d l) • raw v f F d l =
      (f (b.ann.level d.2.2) : KC) • p.emit (u • F k' (stroke j d k)) := by
  by_cases next : s.Speaks d k'
  · rw [← word, mul_smul, h.dye next, hp next, smul_comm α, ← p.linear_emit.map_smul,
      ← mul_smul, hu next]
    subst k'; rfl
  have z : F k' = 0 := by
    subst k'
    by_contra nz
    have fit := h.call.setUp.fit nz
    exact next ⟨sp.active, fit.visible, fit.ne, fit.budget, sp.hit⟩
  rw [z, Pi.zero_apply, smul_zero, p.linear_emit.map_zero, smul_zero]
  rw [h.raw_zero, smul_zero]
  rintro ⟨k'', sp'', e⟩
  have g : k''.code = _ := (congrArg Prod.fst e).trans code
  have c := (h.showtime.seating.unique h.sound h.sound sp''.active sp.active).1
  have rd := h.admission.grammar.read sp
  have rd' := h.admission.grammar.read sp''
  have eq : k'' = k' := by
    rw [key]
    refine Prod.ext c (Prod.ext ?_ ?_)
    · refine rd'.point.symm.trans ?_
      rw [g, law.point, rd.point]
    · refine rd'.phrase.symm.trans ?_
      rw [g, law.phrase, rd.point, rd.phrase]
  exact next (eq ▸ sp'')

end Ready

/-! ## Probe

Shearing a label from a point where the slot speaks. There are
two slowness costs here, with one paid on the launch itself
(`Sample`) and one by the gauge (`ruler`, from the purse).
-/

omit [Request] [Design] [Forecast] [FrameTheory] in
private theorem translate {ℓ} {f : K → KC} (h : Slow ℓ f)
    {t} (ht : t ∈ Slow.domain ℓ) : Slow ℓ (fun a => f (a-t)) := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨_, hg.comp (Hol.id.sub (.const t)) ?_, fun a ha =>
    e ⟨ha.1.sub ht.1, ha.2.sub ht.2⟩⟩
  intro a ha
  rw [mem_disc, sub_zero] at ha ⊢
  exact ha.sub ht.2

abbrev cost (j : Jar b) (q : Shear b.page) := j.toll q.hue q.tag

variable (q : Shear b.page)

omit [FrameTheory] in
private theorem centered [Wire] (j : Jar b) (f : Ticket b.page → KC)
    (h : ∀ l, f l ≠ 0 → Slow (cost j q)
      (fun t => KC.wave (t * q.cost j.g l) * f (q.slide t l))) (l) :
    Slow (cost j q) (fun t => KC.wave (t * q.cost j.g l) * f (q.slide t l)) := by
  by_cases all : ∀ t ∈ Slow.domain (cost j q), f (q.slide t l) = 0
  · exact (Slow.const 0).congr fun t ht => by simp [all t ht]
  obtain ⟨t, ht, ne⟩ := not_forall₂.mp all
  refine ((Slow.const (KC.wave (t * q.cost j.g l))).mul
    (translate (h _ ne) ht)).congr fun a _ => ?_
  dsimp only
  rw [← Shear.slide_add, sub_add_cancel, ← mul_assoc, ← KC.wave_add,
    Shear.cost_slide, ← add_mul, add_sub_cancel]

omit [FrameTheory] in
private theorem young_ray (h : s.Admission) {d k} (sp : s.Speaks d k) (op : s.Open d.2.2) :
    Shear.YoungRay k.r := by
  intro t e
  by_contra hne
  have pos := lt_of_le_of_ne (Fin.zero_le k.r.node.date) (Ne.symm hne)
  apply sp.ne
  simpa [Stem.page, Ray.put_apply, sp.visible.eq] using
    h.grammar.young sp.entry op k.r t e pos

theorem Ready.probe [Wire] (h : Ready s F) (sample : Sample j F)
    (d : SeatPoint) (op : s.Open d.2.2) (v : Vignette j) (f)
    (ruler : ∀ k, s.Speaks d k →
      ∃ g, Slow (cost j q) g ∧
        ∀ t ∈ Slow.domain (cost j q), s.Speaks d (k.shift q t) →
          g t = KC.wave (t * q.a k.word * j.g.pool q.pool) * fee s d (k.shift q t))
    (emit : ∀ k, s.Speaks d k → ∃ p : K → Axis.Pixel KC,
      (∀ n i j', Slow (cost j q) (fun t => (p t).emit (unitLane n) i j')) ∧
        ∀ t ∈ Slow.domain (cost j q), s.Speaks d (k.shift q t) →
          v.view d.2.2 (k.shift q t).code = p t)
    (slide : ∀ k, s.Speaks d k → ∀ t, (k.shift q t).word = q.slide t k.word) (i j') :
    (s.probe q d).Tunes (fun _ d' l => raw v f F d' l i j') := by
  intro l _
  simp only [Show.probe, mul_assoc]
  refine centered q j (fun e => s.dye d e * raw v f F d e i j') ?_ l
  intro e ne
  have nz : raw v f F d e ≠ 0 := fun z => ne (by simp [z])
  obtain ⟨k, sp, rfl, -⟩ := h.raw_support nz
  obtain ⟨g, sg, eg⟩ := ruler k sp
  obtain ⟨p, hp, ep⟩ := emit k sp
  let a (t : K) := KC.wave (t * (q.b k.word / j.g.mesh q.hue))
  let lane (t : K) := (g t * a t) • F (k.shift q t) (stroke j d k)
  have sl n : Slow (cost j q) (fun t => lane t n) := by
    have z := sample k (stroke j d k) q n (young_ray h.admission sp op)
      (fun i => (sp.budget i).int) sp.visible
    simpa only [lane, Pi.smul_apply, smul_eq_mul, mul_assoc] using sg.mul z
  have z := emit_wash (w := .rate (cost j q)) sl hp i j'
  refine ((Slow.const (f (b.ann.level d.2.2) : KC)).mul z).congr fun t ht => ?_
  have hu (n : s.Speaks d (k.shift q t)) :
      KC.wave (t * q.cost j.g k.word) * fee s d (k.shift q t) = g t * a t := by
    rw [eg t ht n, Shear.cost_apply, mul_add, ← mul_assoc t, KC.wave_add]
    exact mul_right_comm ..
  have E := h.on_shift Shear.knotShift sp (q.bump t) rfl
    (slide k sp t) rfl hu (ep t ht) f
  dsimp only
  rw [← mul_assoc (KC.wave ..)]
  exact congrArg (fun M => M i j') E.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed
