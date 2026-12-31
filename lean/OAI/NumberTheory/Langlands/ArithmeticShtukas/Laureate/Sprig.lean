module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pace
public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec

/-!
# Basis interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

/-- Available completeness. -/
def Rich (m : Seal.Mode) (p : J → Price A.triCat) : Prop :=
  ∀ i, m.Complete (p i)

lemma Rich.mono (c : Rich m p) {n : Seal.Mode} (le : n ≤ m) : Rich n p := fun i =>
  ⟨fun h => (c i).direct (le.1 h), fun h => (c i).inverse (le.2 h)⟩

lemma Rich.ofFull (c : Rich .full p) : Rich m p := c.mono ⟨fun _ => trivial, fun _ => trivial⟩

/-- Pairs can be placed in arbitrarily short common windows. -/
def Bright {I : Type} (p : J → Price A.triCat) (z : I → A.Obj) : Prop :=
  ∀ (x y : I), ∀ ε : ℝ, 0 < ε → ∃ (i : J) (t : ℝ),
      (p i).Ioc t (t+ε) (z x) ∧ (p i).Ioc t (t+ε) (z y)


/-- Priced-UP characterization of generators. Only strict maps; no displacement needed
in this module.

* Transformations determined exactly on generator vertices, with naturality needed
  only along graph edges.
* Maps lift through displays given lifts just on generator vertices-and-arrows.
  Compatibility on display follows from the first part.
-/
structure Basis (m : Seal.Mode) (p : J → Price A.triCat) (v : G.Rep A.Obj) : Prop where
  rich : Rich m p
  bright : Bright p v.obj
  ext {B : DGCat.{0}} [Stable B] {q : J → Price B.triCat} (c : Rich m q)
    {k l : ℝ} {F H : Enh A B} (f : Speed p q k F) (h : Speed p q l H)
    {x y : F ⟶ H} :
    (∀ i, atV x (v.obj i) = atV y (v.obj i)) → x = y
  full {B : DGCat.{0}} [Stable B] {q : J → Price B.triCat} (c : Rich m q)
    {k l : ℝ} {F H : Enh A B} (f : Speed p q k F) (h : Speed p q l H)
    (u : ∀ i, F.ob (v.obj i) ⟶ H.ob (v.obj i)) :
    (∀ ⦃i j⦄ (e : G.edge i j), F.h.map (v.map e) ≫ u j = u i ≫ H.h.map (v.map e)) →
    ∃ x : F ⟶ H, ∀ i, atV x (v.obj i) = u i

  lift {B C : DGCat.{0}} [Stable B] [Stable C]
    {q : J → Price B.triCat} {r : J → Price C.triCat} (b : Rich m q) (c : Rich m r)
    {D : Enh B C} (d : Speed q r 1 D)
    {k : ℝ} {H : Enh A C} (h : Speed p r k H) {y : G.Rep B.Obj} :
    Nonempty (y.post D.h ≅ v.post H.h) →
    ∃ F : Enh A B, Speed p q k F ∧ Nonempty (v.post F.h ≅ y)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
