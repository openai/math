module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take

/-!
# Agreement of a replay edge with a receipt
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Camera Replay DG.Brand ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {L' : Layout S} {b : Dock z F L'} {ap : Aperture z F d}
variable {p}

namespace Take

variable {c : Crown p r d} (t : Take c b) (s : Snapshot G b ap)
variable {B : Stand c.cup.C.triCat} {A : RatSlot}
  {E : Edge G A B.slot 0} {left : A.Coef ⥤ (Db p.Z.C).Obj}


variable (i : E.L ≅ left ⋙ t.lead.c.h)

/-- Path from edge-left to the coated receipt source; `root` calibrates the image
of `W` through `left` as the palette wire. -/
def path (W : A.Coef) (X : x.Spool) (root : Brand (Db p.Z.C).Obj) : Brand c.cup.C.Obj :=
  sig (i.app W) * push t.lead.c root * t.ripple X

/-- The agreement must be simultaneous for all taps. -/
def Agrees (T : A.Act) {M : Type} (tap : M → (E.S ⟶ E.S))
    (X : x.Spool) (dst : b.D.Obj) (cash : M → (s.source X ⟶ dst)) : Prop :=
  let W := (lens G A 0).obj T
  ∃ root δ, Fits root (left.obj W) ((rainbow p).wearing X) ∧
    Fits δ (E.S.obj T) (c.cup.j.h.obj (t.coat.h.obj dst)) ∧
    ∀ k, Across (t.path i W X root) δ (E.β.app T ≫ (tap k).app T)
      (c.cup.j.h.map (t.coat.h.map (cash k)))

end Take

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
