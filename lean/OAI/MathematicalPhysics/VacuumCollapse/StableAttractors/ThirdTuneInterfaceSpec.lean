module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneGatePatchSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood

/-!
# Phase comparison at the gates

See `Interface` for the result (`gateInterfaces`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section

section
namespace Sill
open Ep

@[expose] public section

/-- Local gradient of the plane. -/
def planeCov (s : Sill) (L : Label) (x : X 4) : X 4 :=
  (jac s.coords x).tp.mv L.cov

/-- Track crossing the gate. The argument T is label transfer
in width units: the gate slot reads `T (H • labels)`. -/
structure Interface [Epoch] (s : ℋ Sill) (L : ℋ Label) (c : ℋ Chirp)
    (d : ℋ Duct) (T : ℋ (X 3 → X 3)) : Prop where
  labels {x : ℋ (X 4)} :
    H.Bd (-0.996) (x - s.x) →
    K.g.Sym ⊤ (fun x => T (H.val • d.labels x) - H.val • s.plane L x)
      x (fun _ => H.val) (K.val ^ (-0.99 : ℝ))
  phase :
    ∃ n : ℋ ℤ, ∀ {x : ℋ (X 4)}, H.Bd (-0.996) (x - s.x) →
      K.g.Sym ⊤
        (fun x =>
          K.val * (d.phase x - s.plane L x 2) -
          c.eval (H.val • s.plane L x) - n * (2 * Real.pi))
        x (fun _ => H.val) (K.val ^ (-0.99 : ℝ))
  cov {x : ℋ (X 4)} :
    H.Bd (-0.996) (x - s.x) →
    K.g.Sym ⊤ (d.cov - s.planeCov L)
      x (fun _ => H.val) (K.val ^ (-1 + eps0 / 2))
  inside {x : ℋ (X 4)} :
    H.Bd (-0.996) (x - s.x) →
    Duct.Inside d x

end
end Sill
end

namespace Ep

public class GateInterfaces [Epoch] : Prop where
  launch {p : ℋ Port} (i : ℋ ℤ) :
    Ev (board.HasOut p) →
    Sill.Interface (sillAt p.gate i) (optic.label p) (optic.chirp p)
      (duct p i) id
  receive {p : ℋ Port} (i : ℋ ℤ) :
    Ev (board.IsWire p) →
    Sill.Interface (sillAt (board.dst p).gate (i + board.shift p))
      (optic.label (board.dst p)) (optic.chirp (board.dst p))
      (duct p i) (optic.tx p).go

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
