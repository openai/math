module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lyre
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Partner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stroke

/-!
# The rat-slot at destination of a last edge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open UpperHalfPlane ArithmeticGeometry.Langlands.Slot

/-- Give the remaining data of a width slot with prescribed active category. -/
structure Stand (C : TriCat.{0}) where
  P : ℍ → Price C
  Coef : TriCat.{0}
  Q : Price Coef
  Γ : ℚ → C ⥤ Coef

abbrev Stand.slot {C} (b : Stand C) : RatSlot := ⟨C, b.P, b.Coef, b.Q, b.Γ⟩


open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

namespace Lyre

variable {p} {c : Cup r} (l : Lyre p c) (b : Stand c.C.triCat)
  (s : Stroke S)

abbrev colors : Replay.Colors b.slot := ⟨DyeIndex, l.tint s.l⟩

abbrev Ready : Prop :=
  (l.reels (s.tandem U p.κ)).Preserves (b.P UpperHalfPlane.I)

/-- Reel partner. -/
abbrev play (f : ℝ) (h : l.Ready b s) : Replay.Partner b.slot f :=
  partner b.slot f (len _) l.reels (s.tandem U p.κ) h

end Lyre

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
