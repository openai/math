module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bill

/-!
# From a carrier into the raw seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open _root_.CategoryTheory DG LatticeModifications Supply PIT Cuisine Emission Cache Shuttle Galley Podium
open Pelican Bill


set_option backward.isDefEq.lazyProjDelta false
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a : Room K r} {F G : Face}
variable {M : Type} [GeneralizedBooleanAlgebra M]

abbrev step (G : Face) {v w : Cell a F} (e : a.bow.Arrow F (big r) v w) :
    (a.perch F G).Edge (seed G v) (seed G w) :=
  (Bill.down r).drift e

/-- The raw input associated to this positive cell. -/
abbrev flint (G : Face) (v : Cell a F) : (a.perch F G).R.Obj :=
  (a.perch F G).run.obj (seed G v)

structure Inkwell (a : Room K r) (F G : Face) where
  pen (v : Cell a F) :
    (shrink a F).ob (carrier v) ≅ (a.perch F G).j.ob (flint G v)
  draw {v w} (e : a.bow.Arrow F (big r) v w) :
    (shrink a F).h.map ((a.dock F (big r)).send e) ≫ (pen w).hom =
    (pen v).hom ≫ (a.perch F G).j.h.map ((a.perch F G).runEdge (step G e))

omit [Serre.Available] in
lemma paste {C : Type*} [Category* C] {A B C₀ A' B' C' : C}
    {l : A ⟶ B} {m : B ⟶ C₀} {l' : A' ⟶ B'} {m' : B' ⟶ C'}
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C₀ ⟶ C'}
    (e : x ≫ l' = l ≫ y) (f : y ≫ m' = m ≫ z) :
    x ≫ (l' ≫ m') = (l ≫ m) ≫ z := by
  rw [← Category.assoc, e, Category.assoc, f, Category.assoc]

lemma inkwell (G : Face) {s}
    (g : (a.years (cache r)).Gift a.U F a.recd s)
    (b : (Winch.boost (Bill.down r)).Tight (a.dock F (big r)) (a.dock F (cache r))) :
    Nonempty (Inkwell a F G) := by
  obtain ⟨i⟩ := g.read
  let n (v : Cell a F) := (a.bow.name F (cache r) v).1
  refine ⟨⟨fun v => b.grip v.y v.X ≪≫ Graph.Rep.isoAt i.symm (n v), ?_⟩⟩
  intro v w e
  exact paste (b.turns e)
    (@Graph.Rep.Hom.naturality _ _ _ _ _ i.symm.hom (n v) (n w) (step G e))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
