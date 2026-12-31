module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenTaut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Wages for metric fields in compact steps

This is a common specification of low geometry budgets for nomination
and other fields throughout a step. The geometry carries only cheap
widths and a few low-order drift controls; detailed vacuum, junction,
wave, etc. properties are separate. Fields on the actual test region
are treated via global extensions; in particular we use a fixed exterior
and carry along any private axial lattice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Silo.Warden
open ZoomCalc

open scoped Matrix
variable [Zoom]

/-- Width, symmetries and matching to reference at large radius. -/
structure Gross (w : ℝ) (h : Hall K) (b : Spacing K) (venue : Cloth K) (r : K)
    (g : K → Cloth K) : Prop where
  width : UniformZ w (Function.uncurry g)
  symm (v x) : (g v x).IsSymm
  fake (v x) (hr : r ≤ Hall.radius x) : g v x = venue x
  time {s t} (hs : Round b.inherited b.slow s t) (v x) : g (v + s) (AxK.shiftT t x) = g v x
  axial {z : K} (hz : IntK (h.mz * z / (2 * K.pi))) (v x) :
    g v (AxK.rot z x) = AxK.rotM z * g v x * (AxK.rotM z)ᵀ

/-- Agreement with quiet annulus near dividing level. -/
def Near (h : Hall K) (X : K) (g : K → Cloth K) : Prop :=
  ∀ v x, |h.level x| ≤ 10000 * (X ^ 10)⁻¹ → g v x = h.ann.gCart x

variable [Request] [Design] [Block]

/-- Wages including drift and compact metric coercivity. -/
structure Paid (w : ℝ) (h : Hall K) (b : Spacing K) (venue : Cloth K) (r : K)
    (g : K → Cloth K) : Prop extends Gross w h b venue r g where
  taut : Taut w h venue g
  healthy (v x) : Healthy (g v x)
  wholesome (v x) : Wholesome 1e-7 (g v x)

end Silo.Warden
end

open ZoomCalc

namespace Silo.Warden

/-- Consequences of drift and reference bounds. -/
class DriftTheory [Request] [Design] [Block] : Prop where
  wholesome : ∀ [Zoom] {w : ℝ} {h : Hall K} {V g}, Taut w h V g → h.err ≤ 1e-100 →
    ∀ (v x), Wholesome 1e-6 (V x) → Wholesome 1e-7 (g v x)
  slice : ∀ [Zoom] {w w' : ℝ} {h : Hall K} {V g}, Taut w h V g → UniformZ w' V →
    ∀ v, Taut w h V (fun _ => g v)
  jet : ∀ [Zoom] {w w' : ℝ} {h : Hall K} {V g}, Taut w h V g → Price 0 h.err →
    0 ≤ w' → UniformZ w' V → (∀ x, Price 0 (V x)) →
    ∀ {n : ℕ}, n ≤ 6 → ∀ v x hs, (∀ j, Price 0 (hs j)) →
      Price (-(n : ℝ) * w') (iterZ n (g v) x hs)

end Silo.Warden

open Silo.Warden

alias Taut.wholesome := DriftTheory.wholesome
alias Taut.slice := DriftTheory.slice
alias Taut.jet := DriftTheory.jet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
