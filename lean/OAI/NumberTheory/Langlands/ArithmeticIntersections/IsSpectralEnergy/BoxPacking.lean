module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BoxPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossPacking

/-!
# Scalar packing and modulation on separated boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}


open Boxes

variable (he : IsSpectralEnergy E S h) (r : ℝ) {u : ℝ}

namespace IsSpectralEnergy

open Analysis.Langlands

include he

variable {ι : Type*} [Fintype ι] {x c : ι → ℝ}

lemma tilePacking (f : ι → C(G, ℂ))
    (hf : ∀ i g, 0 ≤ (f i g).re) {B : ℝ≥0}
    (hb : ∀ i, E (rectangle r u (f i)) ≤ B)
    (hx : ∀ i j, i ≠ j → u < |x i - x j|) (hc : ∀ i, 0 ≤ c i) :
    CrossPacked c B (fun i j => rawCross S h (tile r u (x i) (f i)) (tile r u (x j) (f j))) := by
  refine he.crossPacked (fun _ => tile_signal ..) ?_ ?_ ?_ hc
  · intro i
    rw [tile_eq]
    exact fun z => rectangle_nonneg r u (hf i) (z * _)
  · intro i j ne z
    rw [tile_eq, tile_eq]
    by_contra hi
    have p := support_rectangle (left_ne_zero_of_mul hi)
    have q := support_rectangle (right_ne_zero_of_mul hi)
    change z.1.toAdd + x i ∈ Set.Icc 0 u at p
    change z.1.toAdd + x j ∈ Set.Icc 0 u at q
    exact (hx i j ne).not_ge (abs_le.mpr (by constructor <;> linarith [p.1,p.2,q.1,q.2]))
  · intro i
    rw [tile_eq, he.mul_right (isSignal_rectangle ..) (rectangle_nonneg _ _ (hf i))]
    exact hb i

/-- scalar:rectangle plus disjoint packing, in trivial labels. -/
theorem scalarPacked (hu : 0 < u) : ScalarPacked S r u := by
  let W := Submodule.span ℂ ({1} : Set C(G, ℂ))
  have hw (f : W) (z : G) : ∃ g : W, ∀ y, g.val y = f.val (y*z) := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp f.property
    exact ⟨f, fun y => by rw [← ha]; simp⟩
  obtain ⟨B,hb⟩ := he.bound_rectangle_space he.cap r hu W (by unfold W; infer_instance) hw
    (isCompact_singleton (x := 1)) (fun _ hf => Submodule.subset_span hf) (by simp)
  refine ⟨2 * B - (pulseK S 1 1 r u 0).re, ?_⟩
  intro n x c hc hx
  have t := he.tilePacking r (fun _ => 1) (by simp) (fun _ => hb _ rfl) hx hc
  have := he.prob
  simp only [tile_scalar] at t
  exact t.bound (by simp)

lemma tilePacking_avg (f : ι → C(G, ℂ)) {B : ℝ≥0}
    (hb : ∀ i z, ‖z‖ ≤ (1:ℝ) →
      (∀ g, 0 ≤ ((1 + (z:ℂ) • f i) g).re) ∧ E (rectangle r u (1 + z • f i)) ≤ B)
    (hx : ∀ i j, i ≠ j → u < |x i - x j|) (hc : ∀ i, 0 ≤ c i) :
    CrossPacked c B (fun i j =>
      (pulseK S 1 1 r u (x i-x j)).re +
      (rawKernel S h (mulCorr (kappa G) (box r u (x i) (f i)) (box r u (x j) (f j)))).re / 2) := by
  have := he.prob
  have pack (z : ℂ) (hz : ‖z‖ ≤ 1) :=
    he.tilePacking r (fun i => 1 + z • f i) (fun i => (hb i z hz).1)
      (fun i => (hb i z hz).2) hx hc
  have both (z : ℂ) (hz : ‖z‖ ≤ 1) : CrossPacked c B (fun i j =>
      (pulseK S 1 1 r u (x i-x j)).re +
        rawCross S h (tile r u (x i) (z • f i)) (tile r u (x j) (z • f j))) := by
    apply (pack z hz).mid (pack (-z) (by simpa))
    intro i j
    rw [← tile_scalar r u _ _ S h]
    simp only [neg_smul, tile_add]
    simp only [rawCross_add_left S h (tile_signal ..) (tile_signal ..)
      ((tile_signal ..).add (tile_signal ..)), rawCross_add_right S h
      (tile_signal ..) (tile_signal ..) (tile_signal ..)]
    have neg (g : C(G, ℂ)) (x) : tile r u x (-g) = (-1:ℝ) • tile r u x g := by
      rw [tile_neg, neg_one_smul]
    simp only [neg, rawCross_smul_left, rawCross_smul_right]
    ring
  apply (both 1 (by simp)).mid (both (-Complex.I) (by simp))
  intro i j
  rw [← tile_corr, one_smul, one_smul]
  ring

end IsSpectralEnergy
end OAI.NumberTheory.Langlands.ArithmeticIntersections
