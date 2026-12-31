module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Cooling
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.ThermalLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear

/-!
# Banded half-transport

Chamber version of the triangular estimate on reduced-equation
transport (Ha2). Uses the projectors of `EAlg.Reduced`, ordered
0 (gauge), 1 (screen), 2 (constraint).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Gear

open Filter Set SmoothBranching.Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open SmoothBranching.Micro hiding ray

local notation "Field" => Ground (Ten ℝ)
local notation "Coeffs" => ℝ → WC 3 (Fin 10)
local notation "Op" => Matrix (Fin 10) (Fin 10) ℂ

namespace Banded

def band (u : Ten ℝ) (ζ : V 4) : Fin 3 → Op :=
  ![(proj0 u ζ).map Complex.ofReal, (proj1 u ζ).map Complex.ofReal,
    (proj2 u ζ).map Complex.ofReal]

/-- Bands along the field. -/
def there (u : Field) (s : ℝ) (z : Phase) :=
  band (u s z.1) (cov (decode ∘ u.uncurry) s z)

/-- Sharp growth on the physical mode (also a reverse estimate)
with decay on the other diagonal blocks. -/
structure Sharp (v C δ : ℝ) (A B : Fin 3 → Op) (M : Op) : Prop where
  triangle (i j : Fin 3) : i < j → B j * M * A i = 0
  screen : ‖B 1 * M * A 1‖ ≤ C * Real.exp (v * δ)
  decay (i : Fin 3) : i ≠ 1 → 0 ≤ δ → ‖B i * M * A i‖ ≤ C * Real.exp (-30 * δ)
  total : 0 ≤ δ → ‖M‖ ≤ C * Real.exp (v * δ)

end Banded

open Banded

def Banded (K : Set (V 3)) (u : Field) (w : Coeffs) (v C : ℝ) : Prop :=
  ∀ (s : ℝ) (z : Phase) (t : ℝ),
    Through (decode ∘ u.uncurry) (sp ⁻¹' interior K) s z t →
      Sharp v C (t - s)
        (there u s z)
        (there u t (Micro.ray (He.ham w) s z t))
        (rayAmp (He.ham w) (He.rate w (1/2)) s z t)

class BandedLaw : Prop where
  sharp {P ν v : ℝ} {K : Set (V 3)} {u : Field}
      {p : Ground Param} (h : Primed P K u p v)
      (hg : Zephyr P ν (decode ∘ u.uncurry) K)
      (hn : ν ≤ 1) (hv : -1 ≤ v) (hv' : v ≤ 1)
      {w : Coeffs} (hw : Realizes P K
        (Ground.curry fun x => form.lin (p.uncurry x, j2 u.uncurry x)) w) :
    ∃ C : ℝ, 1 ≤ C ∧ Banded K u w v C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear
