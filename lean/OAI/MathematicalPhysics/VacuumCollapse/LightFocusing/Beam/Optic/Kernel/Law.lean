module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Step

/-!
# Short-line inputs for the optical proof (local)

Besides jet bounds we need:

* vanishing of the short-line means of first derivatives of the
  metric increment;
* translation stability of short-line means of products of two
  such derivatives at nearby spatial offsets.

These are qualitative in the nonstandard sense that "near", "vanishing"
and "stable" use any power gains.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option autoImplicit false

open SmoothBranching

open SmoothBranching.Ultra SmoothBranching.Stat
open scoped Matrix.Norms.Elementwise

variable [Freq]
local notation "N" => Freq.N

/-- Component of scaled metric increment jet. -/
def jet [UIdx] (g a : G) (d : List (Fin 4)) (i j : Fin 4) (x : X) : ℝ :=
  (N * N⁻¹ ^ d.length) * pds d (a - g) x i j

structure Line (U : Set (V 3)) (x v : Hy X) : Prop where
  start : Halo U x
  stop : Halo U (x + v)
  short : Short ‖v‖

structure Offset (w : Hy X) : Prop where
  spatial : Ev (w 0 = 0)
  size : ‖w‖ ≲ₛ N ^ (-0.4 : ℝ)

structure Law (U : Set (V 3)) (g : G) (a : Hy G) : Prop where
  bound (d : List (Fin 4)) (hd : d.length ≤ 3) (i j : Fin 4)
    {x : Hy X} (hx : Halo U x) : jet g a d i j x ≲ₛ 1
  osc (p i j : Fin 4) {x v : Hy X} (L : Line U x v) :
    avg (fun t => jet g a [p] i j (x + t • v)) ≺ₛ 1
  pair (p q i j k l : Fin 4)
    {x v y u w s : Hy X} (L : Line U x v) (M : Line U y u) (hxy : ‖x - y‖ ≺ₛ 1)
    (hw : Offset w) (hs : Offset s) (hws : ‖w - s‖ ≺ₛ (N⁻¹ + ‖w‖)) :
    avg (fun t => jet g a [p] i j (x + t • v) * jet g a [q] k l (x + w + t • v)) -
      avg (fun t => jet g a [p] i j (y + t • u) * jet g a [q] k l (y + s + t • u)) ≺ₛ 1

/-- Main optical kernel theorem (provided unconditionally at assembly). -/
class CorrectorAPI : Prop where
  corrector [Freq] {U : Set (V 3)} {g : G} {a : Hy G} :
    Scene U g a → Law U g a → ∃ S : Hy (State → Screen), Corrector U g a S

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel
