module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Medal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Clapper

/-!
A mixing console, given an S admission (and a T stop).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Bill
set_option backward.isDefEq.lazyProjDelta false

variable {K : DGCat.{0}} {M : Type}
open UpperHalfPlane

variable {V W : Venue Bill.Index} {N : Medal Bill.Index}

/-- Cast ingredients. The gamma passports land in the flat venue. -/
structure Panel (V : Venue Bill.Index) (N : Medal Bill.Index)
    [Stable V.O] [Stable V.C] [Stable N.O] [Stable N.C] where
  book : Book V
  g : ℚ → Passport V N.venue
  pin : ℍ → Price V.O.triCat
  color : ℍ → Price V.C.triCat
  silver : Price N.O.triCat
  gold : Price N.C.triCat
  stage : ℍ → Price book.cat.triCat
  shift : Bill.Index → V.C.Obj ⥤ V.C.Obj

variable [Stable V.O] [Stable V.C] [Stable W.O] [Stable W.C] [Stable N.O] [Stable N.C]
    {X : Panel V N} {Y : Panel W N}

abbrev Panel.cast (X : Panel V N) : Cast where
  base := ⟨⟨V.O,X.pin⟩,N.O.triCat,X.silver,fun t => (X.g t).o.h⟩
  C := ⟨V.C.triCat,X.color,N.C.triCat,X.gold,fun t => (X.g t).c.h⟩
  act := X.book.cat.triCat
  price := X.stage
  left := X.book.p.h
  right i := (X.book.q i).h
  fiber i := (N.u i).h
  plain := Echo.Plain X.book
  shift := X.shift

variable {c : Clapper M K}

/-- All knobs staged for S. -/
structure Record (X : Panel V N) (Y : Panel W N) (c : Clapper M K) (t : ℚ)
    (L : Passport N.venue W) (a : Act K V.A W.A) (b : Act K V.O W.O) where
  trip : Enh N.book.cat Y.book.cat
  left : Brand (Enh N.book.cat W.C)
  right : Bill.Index → Brand (Enh N.book.cat W.O)
  plain : Brand (Enh N.A Y.book.cat)
  g_stanza : (X.g t).Stanza X.book N.book (Medal.read (X.g t) X.book) 1
    ((X.g t).path X.book) (Medal.solo (X.g t) X.book)
  stanza : L.Stanza N.book Y.book trip left right plain
  fit : L.Fits
  stop : Stop K X.book Y.book
  stops : stop.Fits a b
  color : Stamp a c.src (L.comp (X.g t)).a
  pin : Stamp b c.src (L.comp (X.g t)).o
  root : Stamp stop.act c.src (trip.comp (Medal.read (X.g t) X.book))
  invoice : Stop.Invoice (L := L.comp (X.g t)) (d := stop) color pin root
    (fun i => pre (Medal.read (X.g t) X.book) (right i) * post L.o ((X.g t).path X.book i))
    (pre (X.g t).a plain * post trip (Medal.solo (X.g t) X.book))

namespace Record
variable {t : ℚ} {L : Passport N.venue W}
    {a : Act K V.A W.A} {b : Act K V.O W.O} (D : Record X Y c t L a b)

theorem make (hx : X.book.Fits) (hy : Y.book.Fits) (hn : N.venue.Fits)
    (hg : (X.g t).Fits) (hl : L.Fits)
    {u v} (m : Admission K X.book Y.book a b c.src (L.comp (X.g t)) u v) :
    ∃ D : Record X Y c t L a b, D.color.word⁻¹ = u ∧ D.pin.word⁻¹ = v := by
  obtain ⟨trip,left,right,plain,st⟩ := hl.stanza (N.book_fits hn) hy
  have g := Medal.stanza hg hx hn
  obtain ⟨stop,color,pin,root,p,q,stops,inv⟩ := m.issue (st.comp g hl)
  exact ⟨⟨trip,left,right,plain,g,st,hl,stop,stops,color,pin,root,inv⟩,p,q⟩

@[instance_reducible]
def duo (d : Stop K X.book X.book) (h : Act K V.O V.O) : Duplex M X.cast Y.cast t where
  pin := {
    S := (b.h.obj c.dst).h
    L := L.o.h
    β := Echo.pair (G := L.o) (F := (X.g t).o) (D.pin.pay c.cue)
    tap := c.endTap b
    bow := c.bow h
  }
  stage := {
    S := (D.stop.act.h.obj c.dst).h
    L := D.trip.h
    β := Echo.triple (F := X.book.p) (G := (X.g t).c) (H := D.trip) (D.root.pay c.cue)
    tap := c.endTap D.stop.act
    bow := c.bow d.act
  }


variable {d : Stop K X.book X.book} {k : Act K V.A V.A} {h : Act K V.O V.O}

theorem matched [GeneralizedBooleanAlgebra M] [Stable K] {Ω : M}
    (hs : Switch (D := K.triCat) Ω c.tap) (ok : d.Fits k h)
    (pure : ∀ v, X.gold.Icc 0 0 v → Echo.Plain N.book v) :
    (D.duo d h).Matched Ω where
  stageL := D.trip.exact
  stageS := (D.stop.act.h.obj c.dst).exact
  pinS := (b.h.obj c.dst).exact
  switch v := c.switch hs D.stop.act v
  plainL v u := Echo.plainLeg D.stanza (pure v u.1)
  plainS _ u := Echo.plainStop D.stops c.dst u
  plainT _ u := Echo.plainStop ok c.dst u
  sync i := Echo.sync ok c i
  square i := by
    have sq := D.invoice.pin_pay D.stops (D.stanza.comp D.g_stanza D.fit) i c.cue
    refine ⟨fun v => (Echo.matchIso (D.g_stanza.right i)).app v,
      Echo.matchIso (D.stanza.right i),
      fun v => (Echo.matchIso (Echo.matchStop D.stops i c.dst)).app v, ?_,?_⟩
    · exact Echo.twoSquare (R := b.h.obj c.dst) (D.g_stanza.right i) (D.stanza.right i) sq
    · exact fun m _ => Echo.tapSquare D.stops c m i

end Record
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
