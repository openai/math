module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Bundle-valued on the domain. -/
abbrev Bun : Prop := F.All W.Bundle

/-- Generic fiber. -/
abbrev gen : Pen T W.G := F.push W.η

/-- A cut family on the generic fiber which is pointwise regular. -/
def RegCut (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ ⦃u⦄, u ∈ F.dom → W.Reg (F.obj u) (X u)

/-- Pointwise saturate a generic cut. -/
def sat (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : W.C.Cut :=
  W.sat (F.obj u) (X u)

/-- Pointwise saturated submodule. -/
abbrev pre (X : HMat ℕ → W.G.Cut) : Pen T W.C :=
  F.sub (F.sat X)

/-- Quotient by the saturation. -/
abbrev post (X : HMat ℕ → W.G.Cut) : Pen T W.C :=
  F.quot (F.sat X)

/-- Cell between saturated cuts. -/
abbrev satCell (X Y : HMat ℕ → W.G.Cut) : Pen T W.C :=
  F.cell (F.sat X) (F.sat Y)

end OAI.NumberTheory.BSD.RADCOM.Pen
