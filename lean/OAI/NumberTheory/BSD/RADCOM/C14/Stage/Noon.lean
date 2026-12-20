module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Exit
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Scales

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage
open Sheet OAI.NumberTheory.ShaFiniteness Terrain OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

abbrev Labels (E : Curve) (p : Param) := p.Labels (E.grid p.D)

variable {W : Coh} [W.Coords] {p : Param} {E : Curve}

/-- The tensor of unary jet packets at the specified grid tuple. -/
def panel (W : Coh) [W.Coords] (w : ℝ) (t : Fin p.d → ℝ) (r : Labels E p)
    (s : Fin p.d → ℝ) : W.G.Back.Cut :=
  univ.ten fun i => (W.η.ob (W.unary (t i) w)).perp (W.jet E (t i) w (r i) (s i))

/-- Noonday: lodge and panel estimates at literal tagged products. -/
structure Noon (E : Curve) (p : Param) (L : Lodge W (Labels E p)) : Prop where
  orbit : L.rel = orbitRel p (E.grid p.D)
  good (v : W.Place) : L.Z.Even → L.Z.Here v → L.Good v
  lit (t : Fin p.d → ℝ) {w : ℝ} (hw : w ∈ Set.Icc (A p) (2 * A p)) :
    let bundle := L.pkt * L.sep * (univ.ten fun i => W.unary (t i) w)
    ∃ Y : W.G.Back.Cut, len Y ≤ W.r bundle * (L.theta + 1 / p.L ^ 5) ∧
      ∀ r s, (∀ i, 0 < s i) → ∑ i, s i ≤ gate p →
        W.Affordable bundle 3 (L.K r * panel W w t r s) ∧ L.K r * panel W w t r s ≤ Y

end OAI.NumberTheory.BSD.RADCOM.C14.Stage
