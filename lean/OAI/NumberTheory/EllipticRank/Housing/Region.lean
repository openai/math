module

public import OAI.NumberTheory.EllipticRank.Housing.Basic
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Sector

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind

def zoneOf {ι : Type} [Fintype ι] (P : Mom ι → Prop) : Sector ι :=
  if h : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p then h.choose
  else Classical.ofNonempty

def cellSector (e : Env) (x : Cell e.d) (t : ℝ := 0) : Sector (Axis e.d) :=
  zoneOf (fun p => CellCone e x p t)

def brickSector (e : Env) (b : Brick e.d) : Sector (Axis e.d) :=
  zoneOf (BrickCone e b)

end OAI.NumberTheory.EllipticRank.Housing
