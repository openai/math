module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment

/-!
# Cell caps through focusing and emission

The Pre, nominal and full segments use the same (very forgiving) q cap.
Compared with the emission slab's tile, these tiles test smaller q increments
and thus allow higher derivatives to grow faster. At the Pre/emission seam
we need, in addition to this cap, more precise estimates that *are*
compatible with the emission tile.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField ThroughLayer

variable [Scale]

instance (w : Span) : FrameCap w.slab where
  et_cap h := FrameCap.et_cap (b := slab) h
  ez_cap h := FrameCap.ez_cap (b := slab) h

/-- Choice of the q cap for a tile spanning the focusing window. -/
abbrev preCap {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] (a : Tile X) :
    CellCap a where
  radius := ‖ns (-0.002)‖
  radius_pos := norm_pos_iff.mpr (cpowN_pos _).ne'
  radius_le := by
    change ‖ns (-0.002)‖ ≤ Real.exp (-1e26)
    rw [norm_cpowN, Real.exp_le_exp]
    norm_num [Ex.N]

@[reducible] instance : CellCap FocusingFixedPoint.win.slab := preCap _
@[reducible] instance : CellCap Nom.win.slab := preCap _
@[reducible] instance (s : Segment) : CellCap s.slab := preCap _

@[reducible]
instance (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)] :
    CellCap τ.physS where
  radius := CellCap.radius (τ.prod zTile)
  radius_pos := CellCap.radius_pos
  radius_le := CellCap.radius_le

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
