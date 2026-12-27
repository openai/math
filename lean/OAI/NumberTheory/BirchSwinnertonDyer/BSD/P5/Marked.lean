module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace Metric
open Common P3.Potential P4 Relative Lambda
open scoped Topology

/-- Harmonic representative near zero; v is the central value.
Includes the mean on any sufficiently small disk. -/
structure DiskValue (P : ℂ → ℝ) (v : ℝ) : Prop where
  model : ∃ g, HarmonicAt g 0 ∧ g 0 = v ∧ P =ᵐ[volume] g
  approximate : Tendsto P (ap 0) (𝓝 v)

variable {P P' : ℂ → ℝ} {v : ℝ}


lemma DiskValue.congr (h : DiskValue P v) (he : P =ᵐ[volume] P') : DiskValue P' v :=
  let ⟨g,hg,hv,hp⟩ := h.model
  ⟨⟨g,hg,hv,he.symm.trans hp⟩,h.approximate.congr' (he.filter_mono (ap_le_ae _))⟩

lemma DiskValue.of_atomic (ha : Atomic P) (ht : Tendsto P (ap 0) (𝓝 v)) :
    DiskValue P v := by
  have h := ha.at_point 0
  obtain ⟨ho,hv⟩ := h.eq_of_tendsto
    (le_inf (ap_le_nhds _) (ap_le_ae _)) (a := 0) (b := v) (by simpa)
  exact ⟨⟨_,h.harmonic_regular_iff.mpr ho,hv,ha.ae_regular_univ⟩,ht⟩

theorem DiskValue.mean (h : DiskValue P v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioc 0 ε, (∫ z in closedBall 0 r, P z) = π * r^2 * v := by
  obtain ⟨g,hg,rfl,he⟩ := h.model
  obtain ⟨ε,hε,hb⟩ := nhds_basis_closedBall.mem_iff.mp hg.eventually
  exact ⟨ε,hε,fun r hr => (integral_congr_ae (ae_restrict_of_ae he)).trans
    (integral_harmonic_closedBall hr.1
      (fun _ hz => hb (closedBall_subset_closedBall hr.2 hz)))⟩

variable (B : Basin) (A : AV ℚ) [A.BlochSetup] {S : Finset Nat.Primes}

/-- Absolute marked volume, Bloch side. The shift is
`both ρ t`, i.e., t at ∞, ρ at finite primes. `quota` is log volume. -/
structure AbsoluteMarked (S : Finset Nat.Primes) : Prop where
  shifts : ∃ ρ t, Shifts (B.lambda A.G) A S (torsion B A 1 S) ρ t ∧
    Key.entry (both ρ t) = B.pool.stamp A.G ∧ HasSum (both ρ t) 0
  value : torsion B A 1 S = 2 * quota A S
  markedVal : DiskValue (marked B A 1 S) (2 * quota A S)
  primaryVal : DiskValue
    (fun z => primary B A.toGS 1 S z + A.rank * primary B (GS.Gm ℚ) 1 S z)
    (2 * quota A S)

/-- Absolute marked volume, circle side. -/
structure AbsoluteCircle (hs : Guarded S) : Prop where
  key : Key.entry (Rose.displacement B S) = B.pool.stamp (GS.Gm ℚ)
  sum : HasSum (Rose.displacement B S) 0
  value : Rose.τ B hs = 2 * log (Rose.V S)
  potential : DiskValue (Rose.Φ B hs) (2 * log (Rose.V S))

theorem absolute_mk (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (hz : ∀ x, Key.entry x = B.pool.stamp A.G → HasSum x 0) :
    AbsoluteMarked B A S := by
  have := sha_finite A
  have g := (Entry.av_iff _ _).mp ha
  obtain ⟨hg,hac,ρ,t,h,hk⟩ := center_key B A hs g
  rw [← torsion_one B A hs hg hac] at h
  have ht := hz (both ρ t) hk
  have h0 := cl_zero_iff.mpr ht
  rw [h.product, h.volume g] at h0
  have hv := congrArg Lambda.real h0
  rw [real_inc, map_zero] at hv
  have mv : torsion B A 1 S = 2 * quota A S := by linarith
  have ha' : Atomic (marked B A 1 S) := by
    rw [marked_one]
    exact (P6.primary_sparse B S hs hg .one).1
  have hval := DiskValue.of_atomic ha' (marked_center B A hs hg hac .one)
  rw [mv] at hval
  exact ⟨⟨ρ,t,h,hk,ht⟩,mv,hval,hval.congr (decomposition_at B A hs hg ha).ae⟩

lemma sum_key_zero {x} (h : Key.entry (P := B.R.sat) x = 0) : HasSum x 0 :=
  cl_zero_iff.mp (by rw [← reduce_entry (P := B.R.sat), h, map_zero])

theorem absolute_marked_of_stamp (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (hz : B.pool.stamp A.G = 0) : AbsoluteMarked B A S :=
  absolute_mk B A hs ha fun _ he => sum_key_zero B (he.trans hz)

theorem absolute_circle_mk (hs : Guarded S) (hz : HasSum (Rose.displacement B S) 0) :
    AbsoluteCircle B hs := by
  have hc := Rose.calibrated B hs
  have hd := (Rose.displacement_sum B S).unique hz
  have hv := hc.torsion
  have ht := hc.limit
  rw [hd, add_zero] at hv ht
  have ha := (P6.sectionPotential_sparse B S hs Rose.Y
    (Rose.entry (Rose.two_mem hs))).1
  rw [P6.sectionPotential_eq_def] at ha
  exact ⟨hc.key,hz,hv,DiskValue.of_atomic ha ht⟩

theorem absolute_circle_of_stamp (hs : Guarded S) (hz : B.pool.stamp (GS.Gm ℚ) = 0) :
    AbsoluteCircle B hs :=
  absolute_circle_mk B hs (sum_key_zero B ((Rose.calibrated B hs).key.trans hz))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
