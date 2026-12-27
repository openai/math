module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Marked
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Circle.RoseCalibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Stamps


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology
open Behavior

open Lambda

variable (B : Basin) {S : Finset Nat.Primes}

theorem via_euler_circle (hs : Guarded S) : AbsoluteCircle B hs := by
  have h := gaussian_ae B hs
  rw [raw_eq B hs (Rose.entry (Rose.two_mem hs)),P6.sectionPotential_eq_def] at h
  exact absolute_circle_mk B hs ((Circle.calibrate_rose B hs h) ▸ Rose.displacement_sum B S)

variable (A : AV ℚ) [A.BlochSetup]

/-- Out by the marked path for G, return via Lie descent on the
abelian quotient and the circle marked path on each torus direction:
this is arithmetic. -/
theorem key_loop (hs : Guarded S) (hz : B.pool.stamp A.toGS = 0)
    {x} (he : Key.entry x = B.pool.stamp A.G) :
    Key.entry (P := B.R.sat) (x - A.rank • Rose.displacement B S) = 0 := by
  rw [map_sub, map_nsmul, (Rose.calibrated B hs).key, he, B.pool.stamp_bloch, hz,
    zero_add, sub_self]


theorem via_loop (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (hz : B.pool.stamp A.toGS = 0) : AbsoluteMarked B A S := by
  refine absolute_mk B A hs ha fun x he => ?_
  have h := sum_key_zero B (key_loop B A hs hz he)
  have k : HasSum (A.rank • Rose.displacement B S) 0 := by
    simpa only [smul_zero] using! (via_euler_circle B hs).sum.const_smul A.rank
  simpa using h.add k

/-- Divide out zeta and the Euler factors, obtaining
absolute regular value once marked volume is computed. -/
theorem germ_of_marked (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (h : AbsoluteMarked B A S) :
    CentralGerm (R B A S) A.rank (log A.B) := by
  have := sha_finite A
  have hc : central B A 1 S = log A.B := by
    rw [central_one,h.value,quota_eq]
    ring
  have hg := germ_projected B A .one hs ha
  rwa [restored_one, A.projRank_one_finrank,A.finrank_tensor_pts,hc] at hg

omit [A.BlochSetup] in
theorem germ_direct (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (hz : B.pool.stamp A.toGS = 0) :
    CentralGerm (R B A S) A.rank (log A.B) :=
  germ_of_marked B A hs ha (via_loop B A hs ha hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
