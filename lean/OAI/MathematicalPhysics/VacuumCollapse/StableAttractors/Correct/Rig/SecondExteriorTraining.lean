module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly

/-!
# Train hypotheses for exterior stability (V N4)

For upgrading stability to retarded bounds; see `retarded_upgrade`
in `Upgrade`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig

set_option autoImplicit false

open Cyl ER Wave Set Robust.Train

variable (b : Rig)

/-- Certificate of a packet decomposition on one slab. Repeated cap
sensors avoid the packets. -/
def Packets (k H T : ℝ) (a : TenF) : Prop :=
  ∃ ps : Finset Packet,
    (∀ p ∈ ps, p.Models k H b.g a (b.law.freeze a) (cylinder b.R T) ∧ p.Enters H b.R) ∧
    PairwiseDisjoint (ps : Set Packet) (fun p => p.image) ∧
    (∀ x ∈ cylinder b.R T, (∀ p ∈ ps, x ∉ p.image) → Jets 2 (a - b.g) x (size k)) ∧
    ∀ c ∈ b.par.cap, ∀ x ∈ tsupport c.sensor, ∀ n : ℤ, ∀ p ∈ ps,
      x + X.cons (n * b.L) 0 ∉ p.image

/-- Quantitative conditions on the trial: power C¹ convergence, polynomial
higher jets, packets on arbitrarily long slabs. The train bounds
use `H = K^δ` with δ a sufficiently small absolute constant. -/
structure Training (K : Scale) (δ : ℝ) (a : ℋ TenF) : Prop where
  smooth : Ev (COn 220 a (Cyl.tube b.buffer))
  periodic : Ev (Cyl.Periodic a b.L)
  close (x : ℋ (X 4)) : Ev (x ∈ Cyl.tube b.buffer) →
    K.Bd (-0.08) (a x - b.g x, grad4 (a - b.g) x)
  poly (x : ℋ (X 4)) : Ev (x ∈ Cyl.tube b.buffer) → ∀ w : List (Fin 4), w.length ≤ 220 →
    K.Modt (pds w a x)
  packets : Ev (∀ T > 0, b.Packets K.val (K.val ^ δ) T a)

/-- Fixed reference assumptions: `Sound` (includes high frequency
decay) plus stability at energy level. -/
def Trained : Prop :=
  b.Sound ∧ (b.par.eBlock b.g).Stable 1 .supp (ball b.R) 0 (0 + b.L)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig
