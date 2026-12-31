module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScreenPoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Palette

-- internal

/-!
# Programs and calibrated output waves

This is the interface to the specific programs and waves of `Palette`:
`Aim.album`, `Aim.disp`, `Aim.branch`. For their specifications see
`Screen.Kit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

public section
noncomputable section

open Packet ER

@[expose] def Tint.scope [Epoch] (c : Tint) : Scope := ⟨Ep.K, c.r⟩

namespace Aim

/-- The direction and atom fields of `spot`. -/
def code [Epoch] [Cur] (a : Aim) (s : Song) (j : Fin 3) :
    (Bool → X 3) × (Bool → Multiset FlashAtom) := /-impl-/
  let q := (⟨a⟩ : Screen.Canvas a.tint).seat j
  (q.dir, q.atoms s)

/-- Real launched displacement. Eulerian. The spot price is not
included: prices restored externally when summing, as with sprays. -/
def disp [Epoch] [Cur] (a : Aim) (s : Song) (v : Low) (i : ℤ) : TenF := /-impl-/
  (⟨a⟩ : Screen.Canvas a.tint).disp s v i

/-- Calibrated symbol mapping note amplitudes to positive-branch
coordinates at the slice. In centered coordinates. -/
def branch [Epoch] [Cur] (a : Aim) (v : Low) (i : ℤ) :
    PS.Z3 → Matrix BIndex (Fin 2) ℂ := /-impl-/
  (⟨a⟩ : Screen.Canvas a.tint).branch v i

@[expose] section
variable [Epoch] [Cur]

def spot (a : Aim) (s : Song) (j : Fin 3) : Spot where
  loom := a.loom j
  probe := a.tint == .Q
  u := a.u j
  center := a.center j
  fastDir := (a.code s j).1
  atoms := (a.code s j).2

def album (a : Aim) (s : Song) : Album :=
  a.slots.val.map (a.spot s)

/-- Physical polarization rows. -/
def phys (a : Aim) (v : Low) (i : ℤ) (z : PS.Z3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (a.branch v i z).submatrix BIndex.y id

/-- Constraint rows. -/
def con (a : Aim) (v : Low) (i : ℤ) (z : PS.Z3) :
    Matrix (Fin 4) (Fin 2) ℂ :=
  (a.branch v i z).submatrix BIndex.c id

end
end Aim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
