module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Typical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.P6Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exception

/-!
# Reading the budgets

Common API for P6 harmonicity and
the [P4 disk vanishing theorem](../../P4/Spec/WaterProof/Vanishing.lean).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

namespace Tank

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open P3 Paired Germ Depth SharedCat P4 OpenPort Invariant Potential
open scoped Topology ENNReal ComplexConjugate

open BSDSpec.Ports.Disk (Budget)

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (X : Entries S)

/-- Disk cohomology, computed on the paired complex. -/
abbrev meter (i : Precision.Index) (D : Disk) (n : ℤ) :=
  ((Pair.map (growth (O i D)) ((analyticY d S hs).obj X)).complex.homology n)

/-- Total length in the disk. -/
def volumeCost (i : Precision.Index) (D : Disk) :=
  ∑' n, elen (meter d S hs X i D n)

/-- Vanishing on typical disks; length bound by a single measure of quadratic
growth. Uniform in invariant coefficient subquotient and precision.
Includes a finite degree bound. -/
def Effect (k : ℤ) (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S) : Prop :=
  (∀ᶠ D in typical, ∀ (d : Datum B) i n, IsZero (meter d S hs X i D n)) ∧
  ∃ β, Budget β 2 ∧
    ∀ (d : Datum B) i D,
      (∀ n, n ≤ 0 ∨ k ≤ n → IsZero (meter d S hs X i D n)) ∧
      volumeCost d S hs X i D ≤ β D.set

/-- Consequence of a length formula for curvature and disk vanishing:
sparse log-type singularities, each billed to length at a point disk. -/
theorem resonance (i : Precision.Index)
    {E} (hE : Sparse E) {φ : ℂ → ℝ} {μ : Mass} (hc : HasCurvature φ μ)
    (quiet : ∀ z ∉ E, ∃ U ∈ 𝓝 z, ∀ D : Disk, 0 < D.r → D.set ⊆ U →
      ∀ n, IsZero (meter d S hs X i D n))
    (euler : ∀ D : Disk, ∃ f : ℤ → ℝ≥0∞,
      μ.eval D.set = ∑' n, (-1)^n * (f n).toReal ∧
      ∀ n, f n ≤ elen (meter d S hs X i D n)) :
    (Atomic φ ∧ Function.support (residue φ) ⊆ E) ∧
    ∀ z, ENNReal.ofReal |residue φ z| ≤ volumeCost d S hs X i (.point z) := by
  have bound (D : Disk) :
      ENNReal.ofReal |μ.eval D.set| ≤ volumeCost d S hs X i D := by
    obtain ⟨f, eq, h⟩ := euler D
    rw [eq, ← Real.enorm_eq_ofReal_abs]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n => ?_)
    apply le_trans _ (h n)
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_zpow]
    simpa only [abs_neg, abs_one, one_zpow, one_mul, ENNReal.abs_toReal]
      using ENNReal.ofReal_toReal_le (a := f n)
  have sparse : Atomic φ ∧ Function.support (residue φ) ⊆ E := by
    apply atomic_sparse (pts := Disk.set) (admitDisk := fun D => 0 < D.r)
      (fun z r h ↦ ⟨⟨z, r, h.le⟩, h, rfl⟩) hc hE
    intro z hz
    obtain ⟨U, hu, h⟩ := quiet z hz
    refine ⟨U, hu, fun D hp hD => ?_⟩
    have l n : elen (meter d S hs X i D n) = 0 :=
      (LengthInf.std _).zero' (h D hp hD n)
    simpa [volumeCost, l] using bound D
  refine ⟨sparse, fun z => ?_⟩
  rw [hc.residue_eq (Set.mem_univ z) (sparse.1 z (Set.mem_univ z))]
  simpa only [Disk.set, Disk.point_c, Disk.point_r, Metric.closedBall_zero] using bound (.point z)

open Set

/-- Sparse E. One measure with cubic budget counts the set, also its
conjugate and zero; disks with mass less than one pass. -/
def Horizon (E : Set ℂ) (P : Disk → Prop) : Prop :=
  Sparse E ∧
    ∃ ν, Budget ν 3 ∧
      (∀ z ∈ insert 0 (E ∪ conj '' E), 1 ≤ ν {z}) ∧
      ∀ D : Disk, 0 < D.r → ν D.set < 1 → P D

/-- Count the nonregular points. -/
lemma horizon {P : Disk → Prop} (h : ∀ᶠ D in typical, P D)
    {E} (irregular : ∀ z ∈ E, ¬ ∃ U ∈ 𝓝 z,
      ∀ D : Disk, 0 < D.r → D.set ⊆ U → P D) :
    Horizon E P := by
  obtain ⟨μ, hb, pass⟩ := eventually_typical.mp h
  have heavy (z) (hz : z ∈ E) : 1 ≤ μ {z} := by
    by_contra! hlt
    obtain ⟨U, hu, hm⟩ := hb.small_nhds hlt
    exact irregular z hz ⟨U, hu, fun D hp hD => pass D hp ((measure_mono hD).trans_lt hm)⟩
  refine ⟨hb.sparse heavy, _, ((hb.add hb.conj).add Blue.zero_dirac).budget, ?_, ?_⟩
  · rintro z (rfl | hz | ⟨z, hz, rfl⟩) <;> rw [Measure.add_apply, Measure.add_apply]
    · apply le_add_left
      simp
    · exact le_add_right (le_add_right (heavy z hz))
    · apply le_add_right
      apply le_add_left
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      exact (heavy z hz).trans (measure_mono (singleton_subset_iff.mpr rfl))
  · intro D hp hm
    rw [Measure.add_apply, Measure.add_apply] at hm
    exact pass D hp (lt_of_le_of_lt (le_add_right le_self_add) hm)

end Tank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
