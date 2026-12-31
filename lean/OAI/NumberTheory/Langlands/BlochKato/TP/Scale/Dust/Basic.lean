module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Collective
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ruler

/-!
# Dust

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC

variable {R T : Type} [Ring R] [PartialOrder T]

/-- Scale balls as ambient subcomplexes restricting through a fabric. -/
structure Dust (F : Fabric R T) extends F.Collective HZ where
  b : HR → F.A.Sub

namespace Dust

variable {F : Fabric R T} (a : Dust F)

abbrev hz : HZ →+* Module.End R F.A := (End.fRing _).comp a.act

structure OK : Prop extends toCollectiveOK : a.toCollective.OK where
  ruler : Ruler a.hz a.parent.space (fun r => (a.b r).space)
  cloud (r) : a.elig (a.b r)

structure Good [AddCommGroup T] [IsOrderedAddMonoid T] (K : Set T) : Prop extends a.OK where
  reg {p q} : a.elig p → a.elig q → p ≤ q → (F.bite p q).Reg K

/-- Image of the level modulus. -/
abbrev zone (p : ℕ) := a.parent.map (a.act (Level p))

/-- The intersection of zone with upper post is independent of base (≥2). -/
abbrev axle := a.b topCut ⊓ a.zone 2

/-- Upper post. -/
abbrev post := F.piece (a.b topCut)

/-- Comparison bridge, top modulo axle. -/
abbrev bridge := F.bite a.axle (a.b topCut)

/-- Archimedean window. -/
abbrev X := F.bite (a.b 1) (a.b topCut)

/-- Bridge kernel, Archimedean side. -/
abbrev rx := F.bite a.axle (a.b 1)

/-- Residues modulo zone. -/
abbrev residue (p : ℕ) := F.bite (a.zone p) a.parent

/-- Bridge cokernel, finite side. -/
abbrev noise (p : ℕ) := F.bite (a.b topCut ⊔ a.zone p) a.parent

/-- Quotient by scale ball. -/
abbrev fog (r : HR) := F.bite (a.b r) a.parent

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
