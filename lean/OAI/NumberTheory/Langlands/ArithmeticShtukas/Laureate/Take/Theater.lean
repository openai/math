module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take.Casting

/-!
# Successful takes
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


variable (m : S.Move) (k : Stroke S)

/-- A film develops when it bridges every receipt in agreement. -/
def Develops (i : E.L ≅ left ⋙ t.lead.c.h)
    {f} {h : c.lyre.Ready B k}
    (film : Film E (c.lyre.play B k f h) (c.lyre.colors B k)) : Prop :=
  ∀ (T : A.Act) {M : Type} (tap : M → (E.S ⟶ E.S))
    (X : x.Spool) (dst : b.D.Obj) (cash : M → (s.source X ⟶ dst)),
    t.Agrees s i T tap X dst cash →
    (s.receipt X dst cash).Bridges (c.receiver B m s.pixel) tap film T

/-- Admits a local film, independently of tapset or notes. -/
structure Plays : Prop where
  fits : t.lead.Fits
  cued : t.Cued s
  develops
    {B : Stand c.cup.C.triCat} {A : RatSlot} {E : Edge G A B.slot 0}
    {left : A.Coef ⥤ (Db p.Z.C).Obj}
    (pure : ∀ W : Coals₀ A, (gold p).Icc 0 0 (left.obj W.val))
    (i : E.L ≅ left ⋙ t.lead.c.h) {f : ℝ}
    (fee : (B.P UpperHalfPlane.I).Ioc f (f+1) (c.cup.j.ob t.anchor))
    (h : c.lyre.Ready B k) :
    ∃ film : Film E (c.lyre.play B k f h) (c.lyre.colors B k),
      film.Local ∧ t.Develops s m k i film

end Take

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
