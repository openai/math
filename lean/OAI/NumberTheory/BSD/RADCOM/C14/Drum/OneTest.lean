module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Defs

/-!
# One early test

Given a coherent cut and a score s, produces one tape cut. Used in
comparison at a second prime; no dependence on that prime or on widths of
future boxes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Service producing a neutral tape cut at any width. -/
class OneTest : Prop where
  tape {W : Coh} [W.Here] {D : Drum W} (hD : D.Good)
      {U : Drum.Thread W} {a : ℝ} (hU : D.Coherent U a)
      {s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) :
    ∃ X, W.Free (D.T w) X ∧
      (∀ B : Box, B.mass ≤ w →
        len ((D.ev B w).comap X) ≤ W.r (D.S B w) * (s * a / w)) ∧
      (∀ (B : Box) (h : ℝ), 0 ≤ h → h ≤ B.lowDepth D.p s →
        (D.v.bredArr h (D.bev B w)).map (D.bar D.p h B w (U B w)) ≤ D.v.bar h (D.T w) X)

end OAI.NumberTheory.BSD.RADCOM.C14
