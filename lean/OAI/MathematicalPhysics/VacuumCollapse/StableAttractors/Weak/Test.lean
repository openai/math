module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Geometry.Manifold.PartitionOfUnity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Test functions for weak distributions

The test domain need not be open; we always require closed support
contained in it. We give finite partitions of unity in the form
convenient for local manipulations of weak representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology

section
variable {X : Type*} [TopologicalSpace X] [Nonempty X] [T2Space X] {u : 𝒲 X} {x : X}

theorem converges_of_tendsto (h : Tendsto (seq u) atTop (𝓝 x)) : Converges u := by
  unfold Converges wlim
  rwa [h.limUnder_eq]

theorem wlim_eq (h : Tendsto (seq u) atTop (𝓝 x)) : wlim u = x :=
  h.limUnder_eq

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {D S : Set E} {φ ψ : E → V}

namespace Test

theorem mono (h : Test D φ) (hDS : D ⊆ S) : Test S φ :=
  { h with supp := h.supp.trans hDS }

theorem mem (h : Test D φ) {x} (hx : φ x ≠ 0) : x ∈ D :=
  h.supp (subset_closure hx)

theorem of_supp (h : ContDiff ℝ ∞ φ) (hc : IsCompact S) (hs : S ⊆ D)
    (hm : ∀ x, φ x ≠ 0 → x ∈ S) : Test D φ := by
  have he : tsupport φ ⊆ S := closure_minimal (fun _ => hm _) hc.isClosed
  exact ⟨h, hc.of_isClosed_subset (isClosed_tsupport _) he, he.trans hs⟩

theorem zero : Test D (0 : E → V) :=
  of_supp contDiff_const isCompact_empty (Set.empty_subset _) (fun _ h => (h rfl).elim)

theorem add (h : Test D φ) (g : Test D ψ) : Test D (φ + ψ) := by
  refine ⟨h.smooth.add g.smooth, h.compact.add g.compact, ?_⟩
  exact (tsupport_add _ _).trans (Set.union_subset h.supp g.supp)

theorem neg (h : Test D φ) : Test D (-φ) :=
  ⟨h.smooth.neg, h.compact.neg, (tsupport_neg _).subset.trans h.supp⟩

theorem sub (h : Test D φ) (g : Test D ψ) : Test D (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {f : ι → E → V} {s : Finset ι}
    (h : ∀ i ∈ s, Test D (f i)) : Test D (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Test D) (fun _ _ => Test.add) zero h

theorem of_vanish (h : Test D φ) {f : E → W}
    (hf : COn ⊤ f D) (hv : ∀ x, φ x = 0 → f x = 0) : Test D f := by
  refine of_supp ?_ h.compact h.supp (fun x hx => subset_closure (mt (hv x) hx))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact hf x (h.supp hx)
  · have he : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    exact contDiffAt_const.congr_of_eventuallyEq (he.mono fun y hy => hv y hy)

theorem smul (h : Test D φ) {f : E → ℝ} (hf : COn ⊤ f D) : Test D (fun x => f x • φ x) :=
  h.of_vanish (fun x hx => (hf x hx).smul h.smooth.contDiffAt)
    (fun x e => by rw [e, smul_zero])

theorem const_smul (h : Test D φ) (r : ℝ) : Test D (r • φ) :=
  h.smul fun _ _ => contDiffAt_const

theorem smul_right {f : E → ℝ} (h : Test D f) (g : COn ⊤ φ D) :
    Test D (fun x => f x • φ x) :=
  h.of_vanish (fun x hx => h.smooth.contDiffAt.smul (g x hx))
    (fun x e => by rw [e, zero_smul])

theorem apply (h : Test D φ) {f : E → V →L[ℝ] W} (hf : COn ⊤ f D) :
    Test D (fun x => f x (φ x)) :=
  h.of_vanish (fun x hx => (hf x hx).clm_apply h.smooth.contDiffAt)
    (fun x e => by rw [e, map_zero])

theorem clm (h : Test D φ) (c : V →L[ℝ] W) : Test D (fun x => c (φ x)) :=
  h.apply fun _ _ => contDiffAt_const

theorem apply_right {f : E → V →L[ℝ] W} (h : Test D f) (g : COn ⊤ φ D) :
    Test D (fun x => f x (φ x)) :=
  h.of_vanish (fun x hx => h.smooth.contDiffAt.clm_apply (g x hx))
    (fun x e => by rw [e]; rfl)

theorem mul {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜} (h : Test D f) (hg : COn ⊤ g D) :
    Test D (fun x => f x * g x) :=
  h.of_vanish (fun x hx => h.smooth.contDiffAt.mul (hg x hx))
    (fun x e => by rw [e, zero_mul])

theorem mul_left {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜} (h : Test D f) (hg : COn ⊤ g D) :
    Test D (fun x => g x * f x) :=
  h.of_vanish (fun x hx => (hg x hx).mul h.smooth.contDiffAt)
    (fun x e => by rw [e, mul_zero])

variable {ι : Type} [Axes E ι]

theorem pd (h : Test D φ) (i : ι) : Test D (pd i φ) := by
  refine ⟨?_, h.compact.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans h.supp⟩
  exact contDiff_iff_contDiffAt.mpr fun x => CAt.pd (k := ⊤) h.smooth.contDiffAt _ le_top

theorem pds (h : Test D φ) (w : List ι) : Test D (pds w φ) := by
  induction w with
  | nil => exact h
  | cons i w ih => rw [pds_cons]; exact ih.pd _

theorem cBd [FiniteDimensional ℝ E] [Fintype ι]
    (h : Test D φ) (m : ℕ) : ∃ r, CBd m φ r :=
  CBd.exists_of_compact h.compact (h.smooth.of_le (WithTop.coe_le_coe.mpr le_top))

theorem integrable [FiniteDimensional ℝ E] [Fintype ι]
    [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
    (h : Test D φ) : Integrable φ := by
  have := IsAxesVolume.haar E
  exact h.smooth.continuous.integrable_of_hasCompactSupport h.compact

end Test

namespace TestLinear
variable {L : (E → V) → W}

theorem zero (h : TestLinear D L) : L 0 = 0 := by
  simpa only [zero_smul] using h.smul Test.zero 0

theorem neg (h : TestLinear D L) (hφ : Test D φ) : L (-φ) = -L φ := by
  simpa only [neg_one_smul] using h.smul hφ (-1)

theorem sub (h : TestLinear D L) (hφ : Test D φ) (hψ : Test D ψ) :
    L (φ - ψ) = L φ - L ψ := by
  rw [sub_eq_add_neg, h.add hφ hψ.neg, h.neg hψ, sub_eq_add_neg]

theorem sum (h : TestLinear D L) {ι : Type*} {f : ι → E → V} {s : Finset ι}
    (hf : ∀ i ∈ s, Test D (f i)) : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := /-impl-/
  map_sum_on (Test D) L Test.add Test.zero h.add hf

theorem mono (h : TestLinear D L) (hs : S ⊆ D) : TestLinear S L :=
  ⟨fun ha hb => h.add (ha.mono hs) (hb.mono hs), fun ha => h.smul (ha.mono hs)⟩

end TestLinear

variable [FiniteDimensional ℝ E]

namespace Internal

/-- Finite partition by tests, nonnegative with sum ≤ 1 globally. Use Mathlib's
locally finite partition theorem with an enlarged compactum and bounded sets. -/
theorem partition_pos {ι : Type*} {U : ι → Set E}
    (hc : IsCompact S) (hs : ∀ x ∈ S, ∃ i, U i ∈ 𝓝 x) :
    ∃ (s : Finset ι) (f : ι → E → ℝ), (∀ i, Test (U i) (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
      (∀ x, ∑ i ∈ s, f i x ≤ 1) ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∑ i ∈ s, f i y = 1 := /-impl-/ by
  obtain ⟨L, cL, hL⟩ := exists_compact_superset hc
  let G i := interior (U i) ∩ interior L
  have o i : IsOpen (G i) := isOpen_interior.inter isOpen_interior
  have h : S ⊆ ⋃ i, G i := by
    intro x hx
    obtain ⟨i, hi⟩ := hs x hx
    exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr hi, hL hx⟩
  obtain ⟨K, cK, e, hk⟩ := exists_compact_between hc (isOpen_iUnion o) h
  obtain ⟨f, sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ E) cK.isClosed G o hk
  have b i : tsupport (f i) ⊆ L := fun _ hx => interior_subset (sub i hx).2
  have fin := f.locallyFinite.finite_nonempty_inter_compact cL
  have eq x : ∑ i ∈ fin.toFinset, f i x = ∑ᶠ i, f i x :=
    (finsum_eq_sum_of_support_subset _ fun i hi =>
      fin.mem_toFinset.mpr ⟨x, hi, b i (subset_closure hi)⟩).symm
  refine ⟨_, fun i => f i, ?_, f.nonneg, fun x => (eq x).le.trans (f.sum_le_one _), ?_⟩
  · exact fun i => ⟨contMDiff_iff_contDiff.mp (f i).contMDiff,
      cL.of_isClosed_subset (isClosed_tsupport _) (b i),
      fun _ hx => interior_subset (sub i hx).1⟩
  · exact fun x hx => eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (e hx)) |>.mono
      fun y hy => (eq y).trans (f.sum_eq_one hy)

theorem bump_one (hc : IsCompact S) (hs : S ⊆ interior D) :
    ∃ f : E → ℝ, Test D f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = 1 := /-impl-/ by
  obtain ⟨f, a, b, c, e, g⟩ := cutoff_compact hc isOpen_interior hs
  exact ⟨f, ⟨a, b, c.trans interior_subset⟩, g, e⟩

end Internal

theorem exists_test_one (hc : IsCompact S) (hs : S ⊆ interior D) :
    ∃ f : E → ℝ, Test D f ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨f, hf, _, he⟩ := Internal.bump_one hc hs
  exact ⟨f, hf, he⟩

/-- Finite partition by test functions. -/
theorem exists_test_partition {ι : Type*} {U : ι → Set E}
    (hc : IsCompact S) (hs : ∀ x ∈ S, ∃ i, U i ∈ 𝓝 x) :
    ∃ (s : Finset ι) (f : ι → E → ℝ), (∀ i, Test (U i) (f i)) ∧
      ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∑ i ∈ s, f i y = 1 := by
  obtain ⟨s, f, hf, _, _, he⟩ := Internal.partition_pos hc hs
  exact ⟨s, f, hf, he⟩

theorem Test.partition {ι : Type*} {U : ι → Set E}
    (h : Test D φ) (hs : ∀ x ∈ D, ∃ i, U i ∈ 𝓝 x) :
    ∃ (s : Finset ι) (f : ι → E → V), (∀ i, Test (D ∩ U i) (f i)) ∧
      φ = ∑ i ∈ s, f i := by
  obtain ⟨s, f, hf, he⟩ := exists_test_partition h.compact (fun x hx => hs x (h.supp hx))
  refine ⟨s, fun i x => f i x • φ x, ?_, ?_⟩
  · intro i
    have h₁ := h.smul (f := f i) fun _ _ => (hf i).smooth.contDiffAt
    have h₂ := (hf i).smul_right (φ := φ) fun _ _ => h.smooth.contDiffAt
    exact ⟨h₁.smooth, h₁.compact, Set.subset_inter h₁.supp h₂.supp⟩
  · funext x
    rw [Finset.sum_apply, ← Finset.sum_smul]
    by_cases hx : φ x = 0
    · rw [hx, smul_zero]
    · rw [(he x (subset_closure hx)).self_of_nhds, one_smul]

namespace TestFamily
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Axes P κ] [Fintype κ]
variable {s : Set P} {f : P × E → V}

-- Keep uniform finite-dimensional assumptions of the stable family API.

set_option linter.unusedSectionVars false

theorem test (h : TestFamily s D f) {p} (hp : p ∈ s) :
    Test D (fun x => f (p, x)) := by
  obtain ⟨S, hc, hs, he⟩ := h.supp
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x => ?_) hc hs (he _ hp)
  exact (h.smooth _ ⟨hp, Set.mem_univ x⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem pd (h : TestFamily s D f) (hs : IsOpen s) (i : κ) :
    TestFamily s D (fun z => pd i (fun p => f (p, z.2)) z.1) := by
  obtain ⟨S, hc, hD, he⟩ := h.supp
  refine ⟨fun z hz => (h.smooth z hz).pd_fst i le_top, S, hc, hD, ?_⟩
  intro p hp x hx
  by_contra hn
  have e : (fun p => f (p, x)) =ᶠ[𝓝 p] 0 :=
    mem_of_superset (hs.mem_nhds hp) fun q hq => not_not.mp (mt (he q hq x) hn)
  apply hx
  unfold StableAttractors.pd
  rw [e.fderiv_eq, fderiv_zero]
  rfl

theorem cut (h : TestFamily s D f) (hs : IsOpen s) (w : List κ) :
    TestFamily s D (fun z => cut f w z.1 z.2) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    simpa only [Weak.cut, pds_cons] using ih.pd hs i

end TestFamily

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
