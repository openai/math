module
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.HelmVoyage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge


open OAI.Analysis.AsymptoticField OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open StableCascade.Asymptotic StableCascade.CascadeTransport StableCascade.Helm
  StableCascade.PacketTravel StableCascade.MemoryGeometry StableCascade.CapsuleExposure Set
open StableCascade.PhysicalCascade (high m)
open StableCascade.ResponseSwitch (Phase)
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [SeparatedParameters.Params] [Width] {i : ℕ}

/-- Pointwise secant bill at a higher grade than the water norm
on both changes. -/
structure Sec.Spray (P : Sec) (k : ℕ) (M : ℝ) (x : Fork → Sm m) : Prop where
  diff (p) : ‖(chg p x).atOrder k‖ ≤ P.cost p * M
  defect : ‖bend P.t x‖ ≤ P.d * M

namespace Fares

variable [Roster] [PacketTravel.Direct] [Reservation] [FrameRegistration.Score] [Gimbal] [Wet]

abbrev cargoMax := high 929.95
abbrev breeze (i) := (high 953 i)⁻¹
abbrev gain (i) := (high 935 i)⁻¹

variable {l : Leg}

/-- Secant ingress, before water prices.
The useful pairs of grades are `kb,kd = m+2,m+1` and (restart
through arrival) `m,m`. Even on the latter pair we can demand
the better grades for gusts. -/
structure Dry (P : Sec) (kb kd : ℕ) (A : ℝ) (v : Fork → Voyage l i) : Prop where
  kb_lo : kd ≤ kb
  kb_hi : kb ≤ m+2
  kd_lo : m ≤ kd
  kd_hi : kd ≤ m+1
  used (b) : (v b).Used
  cargo : P.Cargo (route l) (embarks l) kb kd A 1 (fun b => (v b).cargo)
  room : A + 1 ≤ cargoMax i
  gust (t) (ht : t ∈ Leg.spin l) :
    P.Jets (m+2) (m+1) m (breeze i) 1 (fun b => (v b).gust t) univ
  gust_support (b t) (ht : t ∈ Leg.spin l) :
    ∀ x ∈ Function.support ((v b).gust t), ‖x‖ ≤ high 900 i
  prep : P.Bill 1 (fun b => (v b).prep)

structure Start (P : Sec) (kb kd : ℕ) (A : ℝ) (v : Fork → Voyage l i) : Prop
    extends Dry P kb kd A v where
  small (p) : P.cost p ≤ (high 950 i)⁻¹

def WaterBid (P : Sec) (kd : ℕ) (v : Fork → Voyage l i) : Prop :=
  (∀ j t, P.Spray kd 1 (fun b => (v b).water.1 j t)) ∧
  P.Bill 1 (fun b => (v b).water.2)

structure Costs (P : Sec) (kb kd : ℕ) (A : ℝ) (v : Fork → Voyage l i) : Prop where
  lands : P.Cargo (route l) (lands l) kb kd (high 904 i * A)
    (high 930 i) (fun b => (v b).lands)
  near (j t) : P.Spray kd (Fares.gain i) (fun b => (v b).near j t)
  fax : P.Bill (Fares.gain i) (fun b => (v b).fax)
  wall : P.Bill (Fares.gain i) (fun b => (v b).wall)
  q (hb : kb = m+2) (hd : kd = m+1) (t) (ht : t ∈ Leg.span l) :
    P.Jets (m+2) (m+1) m 1 (Fares.gain i) (fun b => (v b).q t) univ

/-- Every leg: given near feedback and a water cost bid. -/
def Resources (i : ℕ) : Prop :=
  ∀ [Calendar] {l Q P kb kd A} {v : Fork → Voyage l i} {fax : Fork → Mesh.RawFax i},
    Start Q kb kd A v → Q.Relax 1 P 1 →
    (∀ b, (v b).Recycled (fax b)) → WaterBid P kd v →
    Costs P kb kd A v

class Versatile : Prop where
  fares : Ev i, Resources i

end Fares
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
