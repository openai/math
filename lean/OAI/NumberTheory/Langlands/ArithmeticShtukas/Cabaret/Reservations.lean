module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Venue

/-!
Reserving seats for the overlap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {E : U.Epoch} {f g : Face}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}

open FieldSetup.Scope

structure Reservation (p : Program S W J b) where
  ink : Cradle.auxShape S
  sits : I → Stool p.l

namespace Reservation
variable (r : Reservation p)

abbrev seat (i : I) : (p.run i).Seat g :=
  fun j k => (r.sits i).sit _ p.ready r.ink (((p.run i).terrain j).venue.tag k)

abbrev spot (j : p.run.Log) (z : ℕ) :=
  some ((r.sits j.1).cut _ p.ready r.ink ((p.town j).tag z))

abbrev c : p.banner.Centers p.town := fun j => r.spot j b.x.1

structure Holds (U : UFrame I) (r : Reservation p)
    (φ : ∀ i, Broadcast S B (W i) g τ)
    (d : S.Dot) (δ : I → Offset S.n F) : Prop where
  near : p.banner.Nears (p.during U) r.c
  label : ∀ᶠ i in U.f, (r.sits i).label = (Offset.adel (δ i))⁻¹ • d
  screen : ∃ L, ∀ᶠ i in U.f, (φ i).Screen (p.run i) (r.seat i) L

variable {r} {d : S.Dot} {δ : I → Offset S.n F}

lemma Holds.repeats (E : U.Epoch) (h : Holds U r φ d δ) :
    ∀ᶠ i in U.f, Holds (E.inn i) r φ d δ := by
  obtain ⟨L,hL⟩ := h.screen
  obtain ⟨a,ha,t⟩ := h.near
  filter_upwards [E.eventually_iff.mp t,
      E.eventually_iff.mp h.label, E.eventually_iff.mp hL] with i hi hl hs
  exact ⟨⟨a,ha,hi⟩,hl,L,hs⟩


omit [VelocityKit] in
lemma reaches (r : Reservation p) {H : ℝ} {z}
    (a : ∀ᶠ i in U.f, ∀ y, TagSynch 1 z y → (r.sits i).Low _ p.ready r.ink y H)
    (e : ∀ᶠ j in (p.during U).f, TagSynch 1 ((p.town j).tag b.x.1) z) :
    p.n.Reaches p.banner (p.during U) r.ink H r.c := by
  have a' : ∀ᶠ j in (p.during U).f, ∀ y, TagSynch 1 z y → (r.sits j.1).Low _ p.ready r.ink y H :=
    a.mono fun _ t => Eventually.of_forall fun _ => t
  filter_upwards [a',e] with j w h
  exact ⟨_,rfl,w _ h.symm⟩

end Reservation

omit [VelocityKit] in
lemma Program.Aims.central (a : p.Aims U) (h : p.n.Supports p.banner) :
    p.banner.Nears (p.during U) (p.n.center p.banner p.town 1) := by
  obtain ⟨z,-,t⟩ := a.bright
  obtain ⟨x,hx,e⟩ := TagSynch.residual z
  refine ⟨x,hx,(t x).mono fun j v => ⟨_,rfl,?_⟩⟩
  rw [h.root]
  exact p.n.synch ((v.trans e).symm) 1

lemma Concert.seats (law : Playhouse S B good) (c : Concert good p q E f g)
    (h : q.n.Supports q.banner) {A}
    (near : p.banner.Nears (p.during U) (p.n.center p.banner p.town A))
    {H} (pos : 0 < H) (d : S.Dot) :
    ∃ (r : Reservation p) (r' : Reservation q) (d' : S.Dot)
        (δ : I → Offset S.n F) (τ : Tuner) (φ : ∀ i, Broadcast S B (W i) g τ),
      p.n.Reaches p.banner (p.during U) A H r.c ∧
      r.Holds U φ d (fun _ => 1) ∧ r'.Holds U φ d' δ ∧ Tendsto δ U.f (𝓝 1) := by
  obtain ⟨z,-,v⟩ := c.left.bright
  obtain ⟨z',-,v'⟩ := c.right.bright
  obtain ⟨_,_,_,_,_,_,w⟩ := c.sings
  obtain ⟨d',δ,s,s',φ,t,h₁,h₂,h₃⟩ := law.twins w.left.welcome w.right.welcome
    w.left.hears w.right.hears w.rl d z z' 1 H A 1 one_pos
  have u := Reservation.reaches (p := p) (H := H) ⟨A,s⟩
    (h₃.mono fun _ a => a.2.2.1) (v 1)
  have u' := Reservation.reaches (p := q) (H := H) ⟨1,s'⟩
    (h₃.mono fun _ a => a.2.2.2) (v' 1)
  exact ⟨_,_,_,_,_,φ,u,⟨u.nears pos near,by simp; exact h₃.mono fun _ a => a.1,h₁⟩,
    ⟨u'.nears pos (c.right.central h),h₃.mono fun _ a => a.2.1,h₂⟩,t⟩


abbrev Pins.col (b : Pins) (wing : Bool) := if wing then b.y else b.x

def mask (wing : Bool) (v : Portico S) : Anchor.Plaque S :=
  if wing then v.V else v.U

namespace Reservation

variable (r : Reservation p) (wing : Bool) (v : Portico S)

abbrev source : Fleck p.town (b.col wing).1 :=
  (fun
   | false => p.banner.left v r.c
   | true => p.banner.right v r.c :
   (w : Bool) → Fleck p.town (b.col w).1) wing

omit [VelocityKit] in
lemma source_blot : (r.source wing v).blot = ⟨p.speed, mask wing v, v.d⟩ := by cases wing <;> rfl


omit [VelocityKit] in
lemma spot_move (j : p.run.Log) (x y : S.Timbre p.o.p) (e : x = y) :
    Banner.move e (some ((r.sits j.1).cut _ p.ready r.ink x)) =
      some ((r.sits j.1).cut _ p.ready r.ink y) := by cases e; rfl

omit [VelocityKit] in
lemma source_center {j} (e : p.banner.Same (p.town j)) :
    (r.source wing v).center j = r.spot j (b.col wing).1 := by
  cases wing
  · rfl
  · exact (p.banner.centerZ_eq _ e _).trans (r.spot_move ..)

omit [VelocityKit] in
lemma firstLight
    (near : p.banner.Nears (p.during U) r.c)
    (same : ∀ᶠ j in (p.during U).f, p.banner.Same (p.town j))
    (reads : p.banner.Reads v) :
    (r.source wing v).FirstLight (p.during U) p.root := by
  cases wing
  · exact reads.left near
  · exact reads.right same near
end Reservation

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
