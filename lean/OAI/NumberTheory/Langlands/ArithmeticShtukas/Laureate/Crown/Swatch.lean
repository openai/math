module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cord

/-!
# Take with dressed unit luff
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

namespace Crown


/-- Take for a dress. `dress` is the plain side of the dress leg,
`lead` lies over the composite (unit luff, then dress).
Cue uses the *unit cord*, not the raw luff line. -/
abbrev swatch (c : Crown p r d) (v : z.Y F L) (μ : S.Move)
    (dress : Enh r.a.D r.a.D) (lead : Passport (guild p) c.cup.venue)
    (iso : ∀ X, IsIso (Luff.cord r.a v μ X)) : Take c r.a where
  anchor := r.a.cell v (tUnit _)
  lead := lead
  coat := dress
  cue X :=
    have := iso X
    push dress (sig (asIso (Luff.cord r.a v μ X)))

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
