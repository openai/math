module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Deck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Zip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Duet

/-!
# Paired stages

The condition `Accord` to go with a pair of sounding stages.
It relates annual readings across selected labels high on both sides.

To compare across a joint cell arrow in the first room, we must
select a joint cell arrow in the other. The equation in
`Carry.zip` treats the two (reservoir-word) identifications with
sensor values **as a square over the room change**. This is enough
to verify Duet after transfer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

open Hall Duet DG.Brand Probe Cache

abbrev journey (e : Podium.Link a o) (F G : Face) :=
  e.pass (F ∪ G) (joint r)

structure Spine (D : Deck F G) (e : Podium.Link a o) where
  part : Sect (D.Options a)
  right : D.Index a → D.Tag o
  start : D.Index a → Brand (depot o F G).D.Obj

variable {D : Deck F G} (p : Spine D e)

abbrev Spine.left (q : D.Index a) := take p.part q

structure Spine.Valid {M : Type} [GeneralizedBooleanAlgebra M] (Ω : M)
    (b : Base D a M) (b' : Base D o M) : Prop where
  one : b.Valid Ω
  two : b'.Valid Ω
  key : p.left b.key.1 = b.key
  key' : p.right b.key.1 = b'.key
  x : (center a F).MapBounded (center o F) (ports e F).η.h
  j : (jp a F G).MapBounded (jp o F G) (journey e F G).h
  start (q) : Fits (p.start q) ((journey e F G).ob (D.part (p.left q))) (D.part (p.right q))
  pay : PaySrc (b.log.map (journey e F G).h) b'.log (p.start b.key.1)

variable [Db.Law]

namespace Stage

variable {N : DGCat.{0}} (s : Stage D a N H)

abbrev read (k : s.stops.Pos) (t : s.buoy.T) : N.Obj ⥤ a.br.C.Obj :=
  s.stops.rail.see k ⋙ (s.buoy.tuner.read t).h

abbrev hear (k : s.stops.Pos) (t : s.buoy.T) :=
  (s.buoy.tuner.read t).comp (s.stops.test k)

lemma hear_h (k : s.stops.Pos) (t : s.buoy.T) : (s.hear k t).h = s.read k t := by
  rw [hear,DGCat.Obj.comp_h,s.stops.test_h]

abbrev word (i : D.Input a) (k : s.stops.Pos) (t : s.buoy.T) (q : D.Tag a) :=
  (s.harp.tank q i k).word t

end Stage

variable {N : Pier} (s : Stage D a N.A H) (s' : Stage D o N.O H)
    (L : D.Index a → Leg (ports e F) N)

abbrev harpMetal (g : Enh a.br.C o.br.C) : Pier := ⟨_,_,g⟩

abbrev listen (k : s.stops.Pos) (t : s.buoy.T) (k' : s'.stops.Pos) (t' : s'.buoy.T)
    (g : Enh a.br.C o.br.C) (tag : Brand (Enh N.A o.br.C)) :
    Leg N (harpMetal g) :=
  ⟨s.hear k t,s'.hear k' t',tag⟩

variable (D) in
abbrev Deck.Send (q l : D.Tag a) :=
  a.bow.Arrow (F ∪ G) (joint r) (decode q.1) (decode l.1)

variable (D) in
abbrev Deck.ship {q l : D.Tag a} (f : D.Send q l) :=
  (depot a F G).send f

structure Carry (i : D.Input a) (i' : D.Input o) (ξ : Brand (home o F).Obj)
    (k : s.stops.Pos) (t : s.buoy.T) (k' : s'.stops.Pos) (t' : s'.buoy.T)
    (g : Enh a.br.C o.br.C) (tag)
    (ζ : D.Index a → Brand o.br.C.Obj) : Prop where
  listenFit : (listen s s' k t k' t' g tag).Fits
  zip (q) : Zip (harpMetal g) (tip ((listen s s' k t k' t' g tag).comp (L q))
      (D.actor i) ξ) (ζ q)
    (s.word i k t (p.left q)) (s'.word i' k' t' (p.right q))
  across {q l} (f : D.Send (p.left q) (p.left l)) :
    ∃ f' : D.Send (p.right q) (p.right l),
      Across (p.start q) (p.start l) ((journey e F G).h.map (D.ship f)) (D.ship f') ∧
      Across (ζ q) (ζ l) (g.h.map ((s.harp.scan i k t).h.map (D.ship f)))
        ((s'.harp.scan i' k' t').h.map (D.ship f'))
  fits (q) : Fits (ζ q) (g.ob ((s.harp.scan i k t).ob (D.part (p.left q))))
    ((s'.harp.scan i' k' t').ob (D.part (p.right q)))

structure Accord : Prop where
  left (q) : (L q).a = s.design (p.left q)
  right (q) : (L q).o = s'.design (p.right q)
  fits (q) : (L q).Fits
  comparison (i : D.Input a) :
    ∃ i' : D.Input o, ∃ ξ, Fits ξ ((ports e F).η.ob (D.actor i)) (D.actor i') ∧
      ∀ k' t', ∃ k t g tag ζ, Carry p s s' L i i' ξ k t k' t' g tag ζ

abbrev Spine.first := s.harp.dial.select p.left

abbrev Spine.second := s'.harp.dial.redirect (journey e F G) p.right p.start

variable {s s' p L}

omit [Serre.Available] [Db.Law] in
private lemma taped {X Y : Pier} {f : Leg X Y} (h : f.Fits) :
    Tracks (f.a.h ⋙ Y.η.h) (X.η.h ⋙ f.o.h) (fun x => vertex x f.tag) := by
  rw [← DGCat.Obj.comp_h, ← DGCat.Obj.comp_h]
  exact vertex_natural h

variable [Stable N.A] [Stable N.O]
    {b : Base D a M} {b' : Base D o M} (P : Audit N.A (home a H)) (P' : Audit N.O (home o H))

private lemma Carry.normal {i i' ξ k t k' t' g tag ζ}
    (h : Carry p s s' L i i' ξ k t k' t' g tag ζ) (q) :
    bridge (s.oct b P) (s'.oct b' P') (p.first s) (p.second s')
      (fun q => (L q).a) (fun q => (L q).o) (fun q => (L q).tag)
      i i' ξ k k' t t' g.h (fun x => vertex x tag) q =
        ζ q * push (s'.harp.scan i' k' t') (p.start q)⁻¹ := by
  rw [← (h.zip q).solve,tip_comp]
  let start := push (s'.harp.scan i' k' t') (p.start q)⁻¹
  let m := vertex ((L q).a.ob (D.actor i)) tag
  change (push g (s.word i k t (p.left q)))⁻¹ *
    (m * (Brand.map (s'.read k' t') (tip (L q) (D.actor i) ξ) *
      (s'.word i' k' t' (p.right q) * start))) =
        ((push g _)⁻¹ * ((m * push (s'.hear k' t') (tip (L q) (D.actor i) ξ)) * _)) * start
  rw [← s'.hear_h]
  simp only [mul_assoc]
  rfl

lemma Accord.sounds [GeneralizedBooleanAlgebra M] {Ω : M}
    (v : p.Valid Ω b b') (h : Accord p s s' L) :
    Resonant (s.oct b P) (s'.oct b' P') (ports e F).η N.η b.cj.seed
      (p.first s) (p.second s') (fun q => (L q).a) (fun q => (L q).o) (fun q => (L q).tag) where
  bound := v.x
  fits := h.fits
  compare i := by
    obtain ⟨i',ξ,fξ,j⟩ := h.comparison i
    refine ⟨i',ξ,fξ, fun k' t' => ?_⟩
    obtain ⟨k,t,g,tag,ζ,c⟩ := j k' t'
    refine ⟨k,t,g.h,fun x => vertex x tag, ?_, ?_⟩
    · change Tracks (s.read k t ⋙ _) (_ ⋙ s'.read k' t') _
      rw [← s.hear_h, ← s'.hear_h]
      exact taped c.listenFit
    intro q l u
    rw [c.normal,c.normal]
    let m := s.harp.scan i k t
    let m' := s'.harp.scan i' k' t'
    change Across _ _ (g.h.map (m.h.map (b.cj.seed.map u)))
      ((m'.comp (journey e F G)).h.map (b.cj.seed.map u))
    rw [DGCat.Obj.comp_h_map]
    rcases v.one.qc.split u with eq | ⟨f,eq⟩
    · rw [eq]
      simp only [Functor.map_zero]
      exact ⟨(c.fits q).trans ((v.start q).symm.push _), (c.fits l).trans ((v.start l).symm.push _), by simp⟩
    rw [eq]
    obtain ⟨_,d,z⟩ := c.across (q := q) (l := l) f
    exact z.trans (d.symm.push _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
