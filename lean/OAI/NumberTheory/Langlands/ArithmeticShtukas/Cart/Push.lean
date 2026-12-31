module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop

/-!
# Scene arrows determined on a subgraph

Throughout: direct mode, same lab, identity route, scale one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications Lab CategoryTheory DG

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : Lab ι}
variable {G H : Graph}

abbrev center (A : Scene L) := A.sec .direct
abbrev gens (A : Scene L) := A.gen .direct

abbrev Away (A B : Scene L) := (center A).C ⟶ (center B).C

structure Trim (A : Scene L) : Prop where
  ready : A.Ready
  bounded : ∃ n, (center A).P.Bench n

abbrev Fare (A B : Venue L) (f : A.C ⟶ B.C) := A.Passport B (.id _) 1 f

namespace Fare

variable {A B C : Venue L}

lemma trans {f g} (p : Fare A B f) (q : Fare B C g) : Fare A C (f ≫ g) := by
  simpa only [one_mul] using! p.comp q

lemma runs {A : Scene L} {f} (p : Fare (center A) B f)
    (a : Trim A) {n} (b : B.P.Bench n) :
    A.Runs .direct B.P.price 1 f := by
  obtain ⟨_,ha⟩ := a.bounded
  intro z hz
  exact p.shows ha b hz (.self hz)

lemma equal [SealLaw] {A : Scene L} {f g}
    (p : Fare (center A) B f) (q : Fare (center A) B g)
    (a : Trim A) {n} (b : B.P.Bench n) (s : B.Seated .direct)
    {c : G.Map A.seed} (d : A.Dense .direct c)
    (h : Nonempty (((gens A).pre c).post f.h ≅ ((gens A).pre c).post g.h)) : f = g :=
  d.unique a.ready s ⟨p.runs a b,h⟩ ⟨q.runs a b,⟨Iso.refl _⟩⟩

end Fare

/-- Hit the indicated target on generators. -/
structure Push (A B : Scene L) (c : G.Map A.seed) (w : Walk G B.seed)
    (f : Away A B) : Prop where
  fare : Fare (center A) (center B) f
  follows : w.Follows (((gens A).pre c).post f.h) (gens B)

abbrev Direct (A B : Scene L) (u : A.seed.Map B.seed) (f : Away A B) :=
  A.Points .direct (center B) (.id _) ((gens B).pre u) 1 f

abbrev Full (A B : Scene L) (w : Walk A.seed B.seed) (f : Away A B) :=
  Push A B (.id _) w f

variable {A B C : Scene L}

lemma strict_iff {u f} : Full A B (.strict u) f ↔ Direct A B u f :=
  ⟨fun p => ⟨p.fare,Walk.strict_follows.mp p.follows⟩,
   fun p => ⟨p.toPassport,Walk.strict_follows.mpr p.gen⟩⟩

namespace Push

variable {c : G.Map A.seed} {w : Walk G B.seed} {f : Away A B}
    (p : Push A B c w f)
include p

lemma unique [SealLaw] {f'} (p' : Push A B c w f')
    (a : Trim A) (b : Trim B) (d : A.Dense .direct c) :
    f = f' := by
  obtain ⟨_,hb⟩ := b.bounded
  exact p.fare.equal p'.fare a hb (b.ready.seated _) d (p.follows.compare p'.follows)

lemma restrict (e : H.Map G) : Push A B (e.comp c) (w.pre e) f :=
  ⟨p.fare,p.follows.pull e⟩

lemma post {u g} (q : Direct B C u g) :
    Push A C c (w.post u) (f ≫ g) :=
  ⟨p.fare.trans q.toPassport,
   (((p.follows.post g.h).left (((gens A).pre c).postIso (f.hComp g))).right q.gen.some).push⟩

lemma pre {u g} (q : Direct C A u g)
    {b : G.Map C.seed} (e : b.comp u = c) :
    Push C B b w (g ≫ f) := by
  subst c
  exact ⟨Fare.trans q.toPassport p.fare,
    p.follows.left ((((gens C).pre b).postIso (g.hComp f)) ≪≫
      Graph.Rep.isoPost (Graph.Rep.isoPre q.gen.some b) f.h)⟩

end Push

namespace Direct

lemma refl (A : Scene L) : Direct A A (.id _) (𝟙 _) := Scene.Points.refl _ _

lemma trans {u v f g} (p : Direct A B u f) (q : Direct B C v g) :
    Direct A C (u.comp v) (f ≫ g) :=
  ⟨Fare.trans p.toPassport q.toPassport, ⟨(gens A).postIso (f.hComp g) ≪≫
    Graph.Rep.isoPost p.gen.some g.h ≪≫ Graph.Rep.isoPre q.gen.some u⟩⟩

end Direct

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
