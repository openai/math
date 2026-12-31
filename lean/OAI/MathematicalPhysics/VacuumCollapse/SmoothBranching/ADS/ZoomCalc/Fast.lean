module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Optional instance shortcuts for K and KC

Cache some paths at high priority to try cutting typeclass inference
costs (e.g. in files with a lot of order estimates and price
arithmetic). Like other changes to instance search, this is no
panacea and may also slow down or break some files. All paths here are
for concrete heads (based on K and KC at any one Zoom); use only with canonical
instances throughout. See also `SmoothBranching.FastAdd`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Zoom]

open Lean in
local macro "shortcut" prop:("!")? " [" ts:term,+ "]" : command => do
  let cmds ← ts.getElems.mapM fun t => do
    if prop.isSome then
      `(scoped instance (priority := 1200) : $t := by infer_instance)
    else
      `(@[reducible] scoped instance (priority := 1200) : $t := by infer_instance)
  return ⟨mkNullNode (cmds.map (·.raw))⟩

local macro "scalar_shortcuts " t:term : command =>
  `(shortcut [Ring $t, Semiring $t, CommRing $t, DivisionRing $t, AddCommGroup $t,
       AddCommMonoid $t, AddGroup $t, Zero $t, One $t, Add $t, Sub $t, Neg $t,
       Mul $t, HasDistribNeg $t, Module $t $t, SMul $t $t]
    shortcut ! [CharZero $t, NoZeroDivisors $t, Nontrivial $t, IsDomain $t,
       IsScalarTower $t $t $t, SMulCommClass $t $t $t])

scalar_shortcuts K
scalar_shortcuts KC

shortcut [PartialOrder K, Preorder K, LE K, LT K, Lattice K]
shortcut ! [IsOrderedAddMonoid K, IsOrderedRing K,
  AddLeftMono K, AddRightMono K, AddLeftStrictMono K, AddRightStrictMono K,
  PosMulMono K, MulPosMono K, PosMulStrictMono K, MulPosStrictMono K,
  PosMulReflectLT K, MulPosReflectLT K, PosMulReflectLE K, MulPosReflectLE K,
  ZeroLEOneClass K, ExistsAddOfLE K]

shortcut [Module K KC, SMul K KC]
shortcut ! [IsScalarTower K KC KC, SMulCommClass K KC KC]

namespace Table

local macro "array_shortcuts " t:term:max r:term:max : command =>
  `(shortcut [AddCommGroup $t, AddCommMonoid $t, AddGroup $t,
      Zero $t, Add $t, Sub $t, Neg $t, Module K $t, SMul K $t,
      Arcs $t, Prices $t, Cart $t, Reps $t $r, RepsCart $t $r]
    shortcut ! [PriceFinite $t, PriceGroup $t, PriceSMul K $t])

variable (m n : ℕ)

array_shortcuts (Fin m → K) (Fin m → ℝ)
array_shortcuts (Fin m → KC) (Fin m → ℂ)
shortcut [Module KC (Fin m → KC), SMul KC (Fin m → KC)]

array_shortcuts (Matrix (Fin m) (Fin n) K) (Matrix (Fin m) (Fin n) ℝ)
array_shortcuts (Matrix (Fin m) (Fin n) KC) (Matrix (Fin m) (Fin n) ℂ)
shortcut [Module KC (Matrix (Fin m) (Fin n) KC), SMul KC (Matrix (Fin m) (Fin n) KC),
  Ring (Matrix (Fin m) (Fin m) K), Ring (Matrix (Fin m) (Fin m) KC)]

end Table

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
