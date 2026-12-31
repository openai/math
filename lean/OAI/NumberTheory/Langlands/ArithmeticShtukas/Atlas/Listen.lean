module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Excursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take.Theater
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fiat

/-!
# Listening

Recording an appointment in color: by the Heard identity, a suitable
take yields film on the *last edge* in Replay, bridging receipts in
exact coordination with taps paid on plain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply Galley Laureate

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {z : Galley.Bow x} {w : Galley.Bow y}
    {F : Face} {L : Layout S}
    {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    {p : SSP.Prize Λ g base core}
    [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Resolve

abbrev medal (p : SSP.Prize Λ g base core) : Medal DyeIndex :=
  ⟨(guild p).toPier,(guild p).C,(guild p).j,(guild p).u,(guild p).bond⟩

lemma gold_pure (v) (h : (gold p).Icc 0 0 v) :
    Echo.Plain (medal p).book v := by
  let : p.Z.Sound := p.sound
  obtain ⟨X,w,e⟩ := wire_hit p.Z h
  exact ⟨_, ⟨(e.trans ((Vat.addMark p).fits X)).iso.symm⟩⟩

open Bill ArithmeticGeometry.Langlands.Slot Replay

section

variable {M : Type} {X Y : Cast} {G : Sweep.Grid} (b : Duplex M X Y (G.label 0))

abbrev edge : Edge G X.H Y.C 0 :=
  ⟨b.stage.S ⋙ Y.left, b.stage.L ⋙ Y.left, Functor.whiskerRight b.stage.β Y.left⟩

abbrev tap (m : M) : (edge b).S ⟶ (edge b).S :=
  Functor.whiskerRight (b.stage.tap m) Y.left

end

variable {G : Sweep.Grid} {M : Type} {c : Crown p r d}

abbrev styled
    (L : Passport (guild p) c.cup.venue)
    (Q : Passport c.cup.venue c.cup.venue)
    (cue : x.Spool → Brand r.a.D.Obj)
    (meter : r.a.D.Obj) :
    Take c r.a :=
  ⟨meter,Q.comp L,Q.a,fun X => push Q.a (cue X)⟩

abbrev stand (Y : Panel c.cup.venue (medal p)) : Stand c.cup.C.triCat :=
  ⟨Y.cast.C.P,Y.cast.C.Coef,Y.cast.C.Q,Y.cast.C.Γ⟩

variable {T : Venue DyeIndex} [Stable T.O] [Stable T.C]
    {X : Panel T (medal p)} {Y : Panel c.cup.venue (medal p)}
    {ap : Aperture z F d} (s : Snapshot G r.a ap)

variable {b : Duplex M X.cast Y.cast (G.label 0)}
    {L : Passport (guild p) c.cup.venue} {Q : Passport c.cup.venue c.cup.venue}
    {cue : x.Spool → Brand r.a.D.Obj} {meter : r.a.D.Obj}

attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.Obj.comp DGCat.instCategoryObj Passport.comp

lemma Sound.agrees [Nonempty M]
    (i : (edge b).L ≅ 𝟭 _ ⋙ (Q.comp L).c.h)
    (Z : T.A.Obj) (J : x.Spool)
    (dst : r.a.D.Obj) (cash : M → (s.source J ⟶ dst))
    (h : Sound (d := b) (P := Q.comp L) i Z (Brine.wearing J) ((rainbow p).wearing J)
      (Vat.added p (x.t J)) (push Q.a (cue J)) (fun m => Q.a.h.map (cash m))) :
    (styled L Q cue meter).Agrees s (B := stand Y) (E := edge b) (left := 𝟭 _)
      i (X.book.m.ob Z) (tap b) J dst cash := by
  obtain ⟨root,fits,δ,u⟩ := h
  inhabit M
  exact ⟨root,δ,fits,(u default).right,u⟩

variable {D : DGCat.{0}} {u : Clapper M D}
    {a : Act D T.A r.a.D} {word : Brand (Enh T.A r.a.D)}

def Redeems (X : Panel T (medal p))
    (u : Clapper M D)
    (L : Passport (guild p) c.cup.venue)
    (cue : x.Spool → Brand r.a.D.Obj)
    (a : Act D T.A r.a.D) (word : Brand (Enh T.A r.a.D))
    (Z : T.A.Obj) (J : x.Spool) (dst : r.a.D.Obj)
    (cash : M → (s.source J ⟶ dst)) : Prop :=
  ∃ root : Brand (guild p).A.Obj, root.Fits ((X.g (G.label 0)).a.ob Z) (Brine.wearing J) ∧
    ∃ δ : Brand r.a.D.Obj, ∀ m, Across
      (vertex Z word * (push L.a root * cue J)) δ
      (atV (a.h.map (u.cue ≫ u.tap m)) Z) (cash m)

variable {mv : S.Move} {k : Stroke S} {f : ℝ} (ready : c.lyre.Ready (stand Y) k)

lemma Heard.film [Nonempty M]
    (h : Heard (X := X) (Y := Y) b u L Q a word)
    (warm : X.gold = gold p)
    (plays : (styled L Q cue meter).Plays s mv k)
    (fee : (Y.color UpperHalfPlane.I).Ioc f (f+1) (c.cup.j.ob meter)) :
    ∃ film : Film (edge b)
        (c.lyre.play (stand Y) k f ready)
        (c.lyre.colors (stand Y) k),
      film.Local ∧
      ∀ (Z : T.A.Obj) (J : x.Spool) (dst : r.a.D.Obj) (cash : M → (s.source J ⟶ dst)),
        Redeems s X u L cue a word Z J dst cash →
        (s.receipt J dst cash).Bridges
          (c.receiver (stand Y) mv s.pixel) (tap b) film (X.book.m.ob Z) := by
  obtain ⟨i,listens⟩ := h
  obtain ⟨film,loc,roll⟩ := plays.develops (E := edge b) (left := 𝟭 _) (fun W => by
    change (gold p).Icc 0 0 W.val
    rw [← warm]
    exact W.property) i fee ready
  refine ⟨film,loc,?_⟩
  rintro Z J dst cash ⟨root,fits,δ,cashfit⟩
  refine roll _ _ _ _ _ (Sound.agrees s _ _ _ _ _ ?_)
  exact listens _ _ _ _ _ _ fits ((Vat.addMark p).fits (x.t J)) cash δ cashfit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
