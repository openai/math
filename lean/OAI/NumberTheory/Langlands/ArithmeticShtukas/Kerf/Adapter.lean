module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-!
## Associativity adapter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open Stand

omit [Serre.Available] in
/-- Reassociating test observations. Keep the render/edge together. -/
private lemma test_core {C : Type} [Category C] {ι : Type} {T : Test ι}
    {D : DGCat.{0}} {G : Graph} {x : G.Rep C} {F : C ⥤ (T.Rep D).Obj}
    {r : Roll G T.Packet D.Obj} {v p} (l : r.live v p)
    (Rel : (Γ : C ⥤ D.Obj) → (Γ.obj (x.obj v) ⟶ r.obj v p) → Prop) :
    (∀ y : r.Frame (x.post (F ⋙ T.observe D)),
      Rel ((F ⋙ T.observe D) ⋙ (evaluation ..).obj p) ((y.vertex v).iso p l).hom) →
    (∀ y : r.Frame ((x.post F).post (T.observe D)),
      Rel (F ⋙ (T.atPacket D p).h) ((y.vertex v).iso p l).hom) := by
  exact fun h => h

variable {Y : Gleaner x U m}

lemma adapt_draw {v p} (l : (bill x U F m).roll.live v p)
    (Rel : (Γ : (Stand.venue x U F m).C.Obj ⥤ Y.metal.C.Obj) →
      (Γ.obj ((gen x U F m).obj v) ⟶ Y.up.obj ((bill x U F m).roll.obj v p)) → Prop) :
    (∀ y : (bill x U F m).studio.Sightline F.cone .direct Y,
      Rel ((bill x U F m).studio.seen F.cone .direct Y p) (y.iso v p l).hom) →
    (∀ y : Draw x U F m Y, Rel (see x U F m Y p) (take y v p l).hom) :=
  test_core (r := (bill x U F m).roll.post Y.up)
    (T := test x U F m) (F := (look x U F m Y).h)
    (x := gen x U F m) l Rel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
