module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Record.Playback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Feedback

/-!
Pass from cash on a wire into calibrated color audition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Bill
set_option backward.isDefEq.lazyProjDelta false

variable {K : DGCat.{0}} {M : Type}
variable {V W : Venue Bill.Index} {N : Medal Bill.Index}
    [Stable V.O] [Stable V.C] [Stable W.O] [Stable W.C] [Stable N.O] [Stable N.C]
    {X : Panel V N} {Y : Panel W N} {c : Clapper M K}
variable {t : ℚ} {L : Passport N.venue W} {Q : Passport W W}
    {a : Act K V.A W.A} {word : Brand (Enh V.A W.A)}

/-- `Sound` expresses: a receipt on color, for given lead `P`.
`u` is the wear, `v` its corresponding color. `cue` is the path from the
lead on the wear to the source of the cash arrow.
 -/
def Sound
    {d : Duplex M X.cast Y.cast t}
    {P : Passport N.venue W}
    (i : d.stage.L ⋙ Y.cast.left ≅ P.c.h)
    (z : V.A.Obj) (u : N.A.Obj) (v : N.C.Obj)
    (add : Brand N.C.Obj) (cue : Brand W.A.Obj)
    {x y : W.A.Obj} (cash : M → (x ⟶ y)) : Prop :=
  let Z := X.book.m.ob z
  let z₁ := (X.cast.H.Γ t).obj Z
  let link := push P.c add * (vertex u P.blue)⁻¹ * push W.j cue
  ∃ head : Brand N.C.Obj, head.Fits z₁ v ∧
    ∃ tail : Brand W.C.Obj, ∀ m,
      Across (sig (i.app z₁) * push P.c head * link) tail
        (Y.cast.left.map (d.stage.β.app Z) ≫ Y.cast.left.map ((d.stage.tap m).app Z))
        (W.j.h.map (cash m))

/-- `Heard` expresses: can get an audition path from the duplex to
the dressed lead, such that for any plain-wire cash heard as the calibrated
command, color audition counts this cash. -/
def Heard
    (d : Duplex M X.cast Y.cast t) (c : Clapper M K)
    (L : Passport N.venue W) (Q : Passport W W)
    (a : Act K V.A W.A) (word : Brand (Enh V.A W.A)) : Prop :=
  ∃ i : d.stage.L ⋙ Y.cast.left ≅ (Q.comp L).c.h,
    ∀ z u v (root : Brand N.A.Obj) (add : Brand N.C.Obj) (cue : Brand W.A.Obj),
      root.Fits ((X.g t).a.ob z) u → add.Fits v (N.j.ob u) →
      ∀ {x y : W.A.Obj} (cash : M → (x ⟶ y)) (δ : Brand W.A.Obj),
        (∀ m, Across (vertex z word * (push L.a root * cue)) δ
          (atV (a.h.map (c.cue ≫ c.tap m)) z) (cash m)) →
        Sound (d := d) (P := Q.comp L) i z u v add (push Q.a cue)
          (fun m => Q.a.h.map (cash m))

namespace Record

variable {b : Act K V.O W.O}
    (D : Record X Y c t (Q.comp L) (send Q.a a) b)

theorem heard (hy : Y.book.Fits)
    (d : Stop K X.book X.book) (h : Act K V.O V.O)
    (cal : D.color.word⁻¹ = post Q.a word) :
    Heard (X := X) (Y := Y) (D.duo d h) c L Q a word := by
  refine ⟨D.leftIso, ?_⟩
  intro z u v root add cue ru av x y cash δ note
  refine ⟨_,D.inColor_fits z ru av,vertex z D.afterplay * push W.j (push Q.a δ),fun m => ?_⟩
  refine D.hears d h hy z ru add (cue := push Q.a cue) ?_
  have p := (D.color.sent cal (c.cue ≫ c.tap m)).vertex z
  rw [atV_postMap, vertex_post,map_one] at p
  have r := p.symm.trans ((note m).push Q.a)
  rw [inv_one,one_mul,map_mul,inv_mul_cancel_left,map_mul,← push_comp] at r
  exact r

end Record

/-- Auction concluding clause from a stop at T and an S admission. -/
theorem plays [GeneralizedBooleanAlgebra M] [Stable K] {Ω : M}
    {ta : Act K V.A V.A} {tb : Act K V.O V.O}
    {b : Act K V.O W.O} {pin} {P : Passport V V}
    (hx : X.book.Fits) (hy : Y.book.Fits) (hn : N.venue.Fits)
    (pure : ∀ v, X.gold.Icc 0 0 v → Echo.Plain N.book v)
    (hg : (X.g t).Fits) (hl : L.Fits)
    (hp : P.Fits) (hq : Q.Fits)
    (sw : Switch (D := K.triCat) Ω c.tap)
    (visit : ∃ d : Stop K X.book X.book, d.Fits ta tb)
    (comply : Admission K X.book Y.book a b c.src (L.comp (X.g t)) word pin) :
    ∃ d : Duplex M X.cast Y.cast t, d.Matched Ω ∧
      Feedback c tb b L.o.h P.o.h Q.o.h d ∧
      Heard (X := X) (Y := Y) d c L Q a word := by
  obtain ⟨_,f⟩ := visit
  obtain ⟨_,_,_,_,e⟩ := hp.stanza hx hx
  have T := f.dress e
  have S := comply.dress hq hy hy
  rw [← Passport.comp_assoc] at S
  obtain ⟨D,cal,_⟩ := Record.make hx hy hn hg (hq.comp hl) S
  exact ⟨_,D.matched sw T pure,D.feedback L Q b tb P.o _,D.heard hy _ _ cal⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
open _root_.CategoryTheory DG DG.Brand Hall Carousel

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {V W Z : Venue I}
    [Stable W.C] [Stable W.P]

/-- Have the book and schedule data necessary for applying the passage theorem. -/
structure Qualified {r : Type} (L : r → Passport V W) : Prop where
  fits : ∀ q, (L q).Fits
  book : ∃ y : Book W, y.Fits
  ready : ∃ (s : Schedule V), ∃ ac ae, s.Runs ∧ s.Accepts ac ae L

namespace Qualified

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
variable [SeatLaw] [Nonempty I] {x : Book V} {z : Book Z} {K : DGCat.{0}}
    [Stable W.O] [Stable K] [Stable Z.A] [Stable Z.O]
    {S : Diag seq (cpx r) → Prop} {j : Enh (cpx r) K}
    {b : Wing r K V.toPier W.toPier Z.toPier}
    {pa : Price Z.A.triCat} {po : Price Z.O.triCat} {p : Price z.cat.triCat}
    {L : r → Passport V W} {E : Passport W Z}
    {lo : r → Leg V.toPier W.toPier}

theorem admission (h : Qualified L)
    (legs : ∀ q, (L q).toLeg = lo q)
    (fly : b.Flies lo E.toLeg S j pa po)
    (route : Route S j) (toll : Stop.Fare z pa po p)
    (hx : x.Fits) (hz : z.Fits) (ev : E.Fits)
    (q : r) {src : K.Obj} (issued : src = j.ob (cpx.single r q))
    {P : Passport V Z} (root : E.comp (L q) = P) :
    Admission K x z b.bodyA b.bodyO src P (b.paysA E.toLeg q) (b.paysO E.toLeg q) := by
  subst P src
  rw [← funext legs] at fly
  refine ⟨fly.paysA q,fly.paysO q,?_⟩
  obtain ⟨_,hy⟩ := h.book
  obtain ⟨_,_,_,run,ok⟩ := h.ready
  obtain ⟨d,f,plays⟩ := fly.passage route toll hx hy hz h.fits ev run ok
  exact ⟨d,f,plays q⟩

theorem visit (h : Qualified L)
    (legs : ∀ q, (L q).toLeg = lo q)
    (fly : b.Flies lo E.toLeg S j pa po)
    (route : Route S j) (toll : Stop.Fare z pa po p)
    (hx : x.Fits) (hz : z.Fits) (ev : E.Fits) (q : r) :
    ∃ d : Stop K x z, d.Fits b.bodyA b.bodyO := by
  obtain ⟨d,f,_⟩ := (h.admission legs fly route toll hx hz ev q rfl rfl).offer
  exact ⟨d,f⟩

end Qualified
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
