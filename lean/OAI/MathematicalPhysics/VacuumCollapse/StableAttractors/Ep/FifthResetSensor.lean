module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft.ResetSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetResponse

-- internal

/-!
# The detector functional

Absolute coordinates throughout; epoch argument
is detector epoch. The reading is at external bus scale, i.e. already
boosted by `K^(qbar*s)`. Real-linear (in powers) and sensitive to
metric perturbations around one event.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open ER Fifth
variable [Epoch]

@[expose] section

/-- Detector event. -/
def detCenter [Cur] (i : ℤ) (P : Probe) : X 4 :=
  (sillAt (detAddr P) i).x

/-- Detector neighborhood where readings depend on the metric. -/
def detView (i : ℋ ℤ) (P : ℋ Probe) : View K (X 4) :=
  ⟨fun x => K.Bd (-0.85*qbar) (x - detCenter i P), fun _ => 1⟩

/-- Wave covector of the probe approaching the detector. -/
def detWave [Cur] (P : Probe) : X 4 :=
  printEu false (Ray.event probeEnd (probeRay P probeEnd)) (probeRay P probeEnd).2

/-- The scalar measuring the probe covector relative to the pole. -/
def detFreq [Cur] (P : Probe) : ℝ :=
  (sillAt (detAddr P) 0).coframe.inv.tp.mv (detWave P) 3

/-- Matched oscillatory metric perturbation. -/
def detTest [Cur] (i : ℤ) (P : Probe) (H : X 4 → Ten ℂ) : TenF :=
  fun x j =>
    (Complex.exp (Complex.I * dotProduct (detWave P) (x - detCenter i P)) * H x j).re

end

/-- Four collision legs in detector Minkowski coordinates. -/
def detRays : ℋ (Probe → Bool → Fin 4 → X 4) := /-impl-/
  fun P b => Soft.rays ((detReset P b).beat 0).collision

/-- Detector functional. `sensor i P b` refers to the reading of detector
row b in the pair for probe P, detector epoch i. Defined in terms of the
LF-linearized computation on the reset path (see `Fifth.Reset.Response`). -/
def sensor : ℋ (ℤ → Probe → Bool → TenF → ℂ) := /-impl-/
  fun i P b => (detReset P b).observe i (detCenter i P) (detFreq P)

/-- External response specification. The reading
* acts on locally in-band metrics, linearly in powers,
* can be applied to plots,
* is stationary (same on translated fields),
* annihilates lower caps, hence the low-frequency gain,
* and on a matched wave gives, to leading order, the soft polarization
  response after scaling.
The last fields ensure the test really has full rank. -/
structure SensorLaw (i : ℋ ℤ) (P : ℋ Probe) (b : ℋ Bool) : Prop where
  bd {f : ℋ TenF} {d : ℝ} :
    (detView i P).Cap 0.051 f → (detView i P).Bd d f →
    K.Bd (d + qbar*s + 20000) (sensor i P b f)
  add {f g : ℋ TenF} :
    (detView i P).Cap 0.051 f → (detView i P).Cap 0.051 g →
    K.Negl (sensor i P b (f + g) - (sensor i P b f + sensor i P b g))
  smul {a : ℋ ℝ} {f : ℋ TenF} :
    K.Modt a → (detView i P).Cap 0.051 f →
    K.Negl (sensor i P b (a • f) - a • sensor i P b f)
  plot {k : PlotKind} {d : ℝ} {f : ℋ (ℝ → TenF)} :
    (∀ t : ℋ ℝ, K.PlotDom k t → (detView i P).Band 0 0.051 d (f t)) →
    (detView i P).Plot k f → K.Plot k (fun t => sensor i P b (f t))
  sync (j : ℋ ℤ) {f g : ℋ TenF} :
    (detView i P).Cap 0.051 f → (detView (i+j) P).Cap 0.051 g →
    (∀ x : ℋ (X 4), (detView i P).has x →
      K.Negl (f x - g (x + X.cons (mark j) 0))) →
    K.Negl (sensor i P b f - sensor (i+j) P b g)
  deaf {y : ℝ} {f : ℋ TenF} :
    y < qbar → (detView i P).Cap y f → K.Negl (sensor i P b f)
  low {n : ℕ} {d : ℝ} {f : ℋ TenF} :
    (detView i P).Cap 0.051 f → (detView i P).Low n d f →
    K.Bd (d - qbar*n + qbar*s + 20000) (sensor i P b f)
  lead {d : ℝ} {H : ℋ (X 4 → Ten ℂ)} :
    (detView i P).Band 0 (0.88*qbar) d H →
    K.Bd (d - 0.09*qbar)
      (K.val ^ (-(qbar*s)) • sensor i P b (detTest i P H) -
        Soft.row Soft.pole (detRays P b)
          (pullSymℂ (sillAt (detAddr P) i).coframe.inv (H (detCenter i P))))
  rays : K.Bd 0 (detRays P b)
  balance : Ev (detRays P b 0 + detRays P b 1 = detRays P b 2 + detRays P b 3)
  gaps (j : ℋ (Fin 4)) : K.Lo 0 (dotProduct Soft.pole (detRays P b j))
  rank : K.Lo 0 (Soft.det Soft.pole (detRays P))

class Sensor : Prop where
  law (i : ℋ ℤ) (P : ℋ Probe) (b : ℋ Bool) : SensorLaw i P b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
