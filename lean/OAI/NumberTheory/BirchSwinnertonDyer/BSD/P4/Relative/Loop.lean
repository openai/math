module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Stamps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open Common Lambda Filter Real P3.Potential MeasureTheory
open scoped Topology

variable (B : Basin)
variable {S : Finset Nat.Primes}

section
variable (A : AV ℚ) [A.BlochSetup]

/-- Local shifts (uniquely determined in `Shifts`). -/
def rho (S : Finset Nat.Primes) : Place ℚ → ℝ :=
  both
    (fun p => -(A.selIndex S p : ℝ) * log p)
    (torsion B A 1 S / 2 - log |A.perG.det|)

theorem rho_entry (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Key.entry (rho B A S) = B.pool.stamp A.G := by
  obtain ⟨hg,hac,ρ,t,h,e⟩ := center_key B A hs ((Entry.av_iff _ _).mp ha)
  rw [← torsion_one B A hs hg hac] at h
  rw [rho, ← funext h.finite, h.arch]
  simpa using e


theorem rho_sum (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    HasSum (rho B A S) (torsion B A 1 S / 2 - quota A S) := by
  rw [← cl_inc_iff, ← lambda_torsion B A hs ha, B.lambda_eq,
    B.pool.charge_eq_reduce, ← rho_entry B A hs ha, reduce_entry]

end

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (hs : Guarded S)
variable (X : ι → AV ℚ) [∀ i, (X i).BlochSetup]
  (Y : κ → AV ℚ) [∀ j, (Y j).BlochSetup]
variable (hx : ∀ i, Entry S (X i).toGS.primary)
  (hy : ∀ j, Entry S (Y j).toGS.primary)

include hs hx

theorem entry_sum_rho :
    Key.entry (∑ i, rho B (X i) S) =
      B.pool.stamp (AV.pi X).toGS + (∑ i, (X i).rank) • B.pool.stamp (GS.Gm ℚ) := by
  have hp : B.pool.stamp (AV.pi X).toGS = _ :=
    B.pool.stamp_pi (fun i => (X i).toGS)
  rw [hp, Finset.sum_smul, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [rho_entry B _ hs (hx i), Pool.stamp_bloch]

private lemma rho_family :
    HasSum (∑ i, rho B (X i) S)
      ((∑ i, torsion B (X i) 1 S) / 2 - ∑ i, quota (X i) S) := by
  rw [← cl_inc_iff, Finset.sum_div, ← Finset.sum_sub_distrib, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => cl_inc_iff.mpr (rho_sum B _ hs (hx i))

private lemma tau_family :
    Tendsto (fun z => ∑ i, marked B (X i) 1 S z)
      (ap 0) (𝓝 (∑ i, torsion B (X i) 1 S)) :=
  tendsto_finsetSum _ fun i _ =>
    (marked_central_entry_raw B _ hs (hx i)).choose_spec.2.2 1 .one

private lemma decomposition_family :
    ∀ᵐ z ∂volume, (∑ i, marked B (X i) 1 S z) =
      (∑ i, primary B (X i).toGS 1 S z) +
        (↑(∑ i, (X i).rank) : ℝ) * primary B (GS.Gm ℚ) 1 S z := by
  filter_upwards [eventually_all.mpr fun i =>
    (decomposition_at B _ hs (marked_central_entry_raw B _ hs (hx i)).choose (hx i)).ae]
    with z hz
  simp_rw [hz, Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul]

variable (hr : (∑ i, (X i).rank) = ∑ j, (Y j).rank)
  (hg : (AV.pi X).toGS.GeomIsogenous (AV.pi Y).toGS)
include hy hr

lemma entry_ratio :
    Key.entry ((∑ i, rho B (X i) S) - ∑ j, rho B (Y j) S) =
      B.pool.stamp (AV.pi X).toGS - B.pool.stamp (AV.pi Y).toGS := by
  rw [map_sub, entry_sum_rho B hs X hx, entry_sum_rho B hs Y hy,
    hr, add_sub_add_right_eq_sub]

include hg

/-- Repeat to get a rational determinant and hence an arithmetic loop. -/
theorem loop_repetition :
    ∃ m : ℕ, 0 < m ∧
      Key.entry (P := B.R.sat) (m • ((∑ i, rho B (X i) S) - ∑ j, rho B (Y j) S)) = 0 := by
  simp only [map_nsmul, entry_ratio B hs X Y hx hy hr]
  exact B.pool.stamp_repetition hg

/-- Stronger in our setting: an arithmetic loop even singly. -/
theorem loop :
    Key.entry (P := B.R.sat) ((∑ i, rho B (X i) S) - (∑ j, rho B (Y j) S)) = 0 := by
  rw [entry_ratio B hs X Y hx hy hr, B.pool.stamp_geom hg, sub_self]

theorem loop_product :
    HasSum ((∑ i, rho B (X i) S) - ∑ j, rho B (Y j) S) 0 := by
  obtain ⟨m,hm,h⟩ := loop_repetition B hs X Y hx hy hr hg
  have := congrArg reduce h
  rw [reduce_entry, map_nsmul, map_zero] at this
  exact cl_zero_iff.mp (Pool.class_cancel hm this)

theorem relative_marked :
    Tendsto (fun z => ((∑ i, marked B (X i) 1 S z) - ∑ j, marked B (Y j) 1 S z) / 2)
      (ap 0) (𝓝 ((∑ i, quota (X i) S) - ∑ j, quota (Y j) S)) := by
  have e := (loop_product B hs X Y hx hy hr hg).unique
    ((rho_family B hs X hx).sub (rho_family B hs Y hy))
  have e' : ((∑ i, torsion B (X i) 1 S) - ∑ j, torsion B (Y j) 1 S) / 2 =
      (∑ i, quota (X i) S) - ∑ j, quota (Y j) S := by
    rw [sub_div, ← sub_eq_zero, sub_sub_sub_comm]
    exact e.symm
  exact e' ▸ ((tau_family B hs X hx).sub (tau_family B hs Y hy)).div_const _

theorem relative_primary :
    Tendsto (fun z =>
        ((∑ i, primary B (X i).toGS 1 S z) - ∑ j, primary B (Y j).toGS 1 S z) / 2)
      (ap 0) (𝓝 ((∑ i, quota (X i) S) - ∑ j, quota (Y j) S)) := by
  apply (relative_marked B hs X Y hx hy hr hg).congr'
  apply Eventually.filter_mono (ap_le_ae _)
  filter_upwards [decomposition_family B hs X hx, decomposition_family B hs Y hy]
    with z hz hz'
  rw [hz, hz', hr, add_sub_add_right_eq_sub]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
