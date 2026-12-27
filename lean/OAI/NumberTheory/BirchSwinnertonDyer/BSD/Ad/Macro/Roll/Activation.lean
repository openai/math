module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Passes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dawn.Dawn

/-!
# Heating the seed

Connector: a node roll passing the phase tests in compact frames
satisfies the strong heat estimate around its conjugate elliptic pair.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll

open _root_.Filter Filter _root_.Matrix Matrix World.Pad

variable {ι : Type} {e : Macro ι}

theorem activation (dy : e.Dy) {M A : e.Roll .unit (Fin 2)}
    (marker : M.Node) (bar : M.bar = M) (node : A.Node)
    (near : ∃ B, ∀ᶠ i in e.filter, dist (M.p i) (A.p i) ≤ B * √(e.s i).r)
    (passes : ∀ K : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact K →
      (∀ g ∈ K, |g.det| = 1) → ∃ B, ∀ᶠ i in e.filter,
        (A.p i).Passes (ell UpperHalfPlane.I).toLinearEquiv.toLinearMap K (e.s i).r B) :
    ∃ C > 0, ∀ ε > 0, ∀ᶠ i in e.filter, StrongSeed (A.p i) ε C := by
  exact Dawn.activation dy marker bar node near passes

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll
