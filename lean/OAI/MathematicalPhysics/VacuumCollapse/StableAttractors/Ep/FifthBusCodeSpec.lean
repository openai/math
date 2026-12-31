module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusTight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitProvenance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps

-- internal

/-!
# Properties of the feedback encoding

Memory scalar pack and read estimates. Drive templates have the same
strength as memory templates although they need no decoder.
Specification.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

class BusCode [Epoch] : Prop where
  mem_tip (i : ℋ FIndex) : Bus.Tip (memSock i) (busTpl (.inl i))
  drive_tip (j : ℋ Spout) (_ : Ev (j ∈ drives)) :
    Bus.Tip (driveSock j) (busTpl (.inr j))
  drive_provenance (j : ℋ Spout) (_ : Ev (j ∈ drives)) (n : ℋ ℤ) :
    Provenance (driveSock j) 0 n 0 (busTpl (.inr j))
  tpl (o : ℋ Bus.Out) : K.Rapid 0 (-1) (busTpl o)
  pack (o : ℋ Bus.Out) {c : ℝ} {z : ℋ ℂ} (_ : K.Bd (-c) z) :
    Score a (c-1) (busPack o z)
  read (i : ℋ FIndex) {c : ℝ} {u : ℋ HTrace}
      (_ : TraceOK 0.051 c u) :
    K.Bd (1000 - c) (busRead i u)
  read_add (i : ℋ FIndex) {c d : ℝ} {u v : ℋ HTrace}
      (_ : TraceOK 0.051 c u) (_ : TraceOK 0.051 d v) :
    K.Negl (busRead i (u+v) - (busRead i u + busRead i v))
  read_smul (i : ℋ FIndex) {c : ℝ} {u : ℋ HTrace}
      (_ : TraceOK 0.051 c u) {r : ℋ ℝ} (_ : K.Modt r) :
    K.Negl (busRead i (r • u) - r • busRead i u)
  read_pack (i : ℋ FIndex) {z : ℋ ℂ} (_ : K.Modt z) :
    K.Negl (busRead i (busPack (.inl i) z) - z)

section
variable [Epoch] [Cur]

theorem busPack_eq (o : Bus.Out) (z : ℂ) :
    busPack o z = fundamental (z • busTpl o) := rfl

theorem busPack_one (o : Bus.Out) (z : ℂ) :
    busPack o z 1 = z • busTpl o := /-impl-/
  fundamental_one _

theorem busPack_add (o : Bus.Out) (z w : ℂ) :
    busPack o (z+w) = busPack o z + busPack o w := /-impl-/ by
  simp only [busPack_eq, add_smul, fundamental_add]

theorem busPack_smul (o : Bus.Out) (r : ℝ) (z : ℂ) :
    busPack o (r • z) = r • busPack o z := /-impl-/ by
  simp only [busPack_eq, smul_assoc, fundamental_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
