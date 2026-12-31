module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import Mathlib.Data.EReal.Operations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import Mathlib.MeasureTheory.Group.Integral

/-!
# The standalone scalar theorem from the signed-measure theory

P1 scalar:spectrum; the disjoint energy hypothesis is only needed for signals with
disjoint **closed** supports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open MeasureTheory Set
open scoped ENNReal

/-- Scalar energy cross term, with no factor 2 missing (this is `2P`). -/
def scalarCross (S : Set Nat.Primes) (U V : ℝ → ℝ) : ℝ :=
  (timeKernel S 1 1 (fun x => ((∫ y, U y * V (y + x) : ℝ) : ℂ))).re

/-- Properties needed for the scalar spectrum theorem, apart from finiteness on
certain rectangles. -/
structure ScalarEnergy (S : Set Nat.Primes) (E : (ℝ → ℝ) → ℝ≥0∞) : Prop where
  zero : E 0 = 0
  scale {U} : IsSignal U → 0 ≤ U → ∀ c : ℝ, 0 ≤ c →
    E (c • U) = ENNReal.ofReal (c^2) * E U
  transl {U} : IsSignal U → 0 ≤ U → ∀ x, E (fun y => U (y + x)) = E U
  disjoint {U V} : IsSignal U → 0 ≤ U → IsSignal V → 0 ≤ V →
    Disjoint (tsupport U) (tsupport V) →
    (E (U+V) : EReal) ≤ E U + (E V : EReal) + scalarCross S U V

lemma pulse_isSignal (r u : ℝ) : IsSignal (pulse r u) :=
  ⟨pulse_measurable .., pulse_hasCompactSupport .., _, pulse_bound r u⟩

namespace ScalarEnergy

private def slot (r u c x : ℝ) : ℝ → ℝ :=
  c • fun y => pulse r u (y + x)

variable {S : Set Nat.Primes} {E : (ℝ → ℝ) → ℝ≥0∞} (hE : ScalarEnergy S E)
  (r u : ℝ)

private lemma slot_signal (c x : ℝ) : IsSignal (slot r u c x) :=
  ((pulse_isSignal r u).comp_homeomorph (Homeomorph.addRight x)).const_smul c

private lemma slot_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ slot r u c x :=
  fun _ => mul_nonneg hc (pulse_nonneg ..)

private lemma slot_supp {c x y : ℝ} (hy : y ∈ tsupport (slot r u c x)) :
    y + x ∈ Icc 0 u := by
  let K := (fun y => y + x) ⁻¹' Icc 0 u
  have h : Function.support (slot r u c x) ⊆ K :=
    fun y hy => pulse_support r u (right_ne_zero_of_mul hy)
  exact closure_minimal h (isClosed_Icc.preimage (by fun_prop)) hy

include hE in
private lemma slot_cost {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    E (slot r u c x) = ENNReal.ofReal (c ^ 2) * E (pulse r u) := by
  have hs : IsSignal (fun y => pulse r u (y + x)) :=
    (pulse_isSignal r u).comp_homeomorph (Homeomorph.addRight x)
  rw [slot, hE.scale hs (fun _ => pulse_nonneg ..) c hc, hE.transl (pulse_isSignal ..)
    (fun _ => pulse_nonneg ..)]

private lemma slot_corr (c d x z s : ℝ) :
    (∫ y, slot r u c x y * slot r u d z (y + s)) =
      c * d * pulseCorr r u (x - z - s) := by
  rw [← pulseCorr_neg, pulseCorr]
  conv_rhs => rw [← integral_add_right_eq_self _ x, ← integral_const_mul]
  have he (y : ℝ) : y + x + -(x - z - s) = y + s + z := by ring
  simp only [slot, Pi.smul_apply, smul_eq_mul, he]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_mul_mul_comm ..)

variable {ι : Type*} (c x : ι → ℝ)

private lemma slot_disjoint (h : ∀ i j, i ≠ j → u < |x i - x j|) (s : Finset ι)
    (i : ι) (hi : i ∉ s) :
    Disjoint (tsupport (slot r u (c i) (x i)))
      (tsupport (∑ j ∈ s, slot r u (c j) (x j))) := by
  let f (j : ι) := slot r u (c j) (x j)
  have hs : tsupport (∑ j ∈ s, f j) ⊆ ⋃ j ∈ s, tsupport (f j) := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun _ _ => isClosed_tsupport _)
    intro y hy
    rw [mem_iUnion₂]
    by_contra! hh
    apply hy
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => image_eq_zero_of_notMem_tsupport (hh j hj)
  refine disjoint_left.mpr fun y hy₁ hy₂ => ?_
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hs hy₂)
  obtain ⟨ha,hb⟩ := slot_supp r u hy₁
  obtain ⟨hc,hd⟩ := slot_supp r u hj'
  exact (h i j (ne_of_mem_of_not_mem hj hi).symm).not_ge
    (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma slot_cross (S : Set Nat.Primes) (s : Finset ι) (i : ι) :
    scalarCross S (slot r u (c i) (x i)) (∑ j ∈ s, slot r u (c j) (x j)) =
      ∑ j ∈ s, c i * c j * (pulseK S 1 1 r u (x i - x j)).re := by
  let f (j : ι) := slot r u (c j) (x j)
  have hf (j) : IsSignal (f j) := slot_signal ..
  let g (j : ι) (z : ℝ) := ((c i * c j : ℝ) : ℂ) * pulseCorr r u (x i - x j - z)
  have eq : (fun z => ((∫ y, f i y * (∑ j ∈ s, f j) (y + z) : ℝ) : ℂ)) =
      (fun z => ∑ j ∈ s, g j z) := by
    funext z
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [integral_finsetSum]
    · simp only [f, slot_corr, Complex.ofReal_sum, Complex.ofReal_mul, g]
    · exact fun j _ => ((hf i).mul ((hf j).comp_homeomorph (Homeomorph.addRight z))).integrable
  have hc (j) : HasCompactSupport (g j) :=
    ((pulseCorr_hasCompactSupportC ..).comp_homeomorph
      (Homeomorph.subLeft (x i - x j))).mul_left
  change scalarCross S (f i) _ = _
  rw [scalarCross, eq, timeKernel_sum S 1 1 s (f := g) (fun _ _ => by unfold g; fun_prop)
    (fun j _ => hc j), Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [timeKernel_const_mul, Complex.re_ofReal_mul, pulseK]

include hE

lemma scalarPacked (he : E (pulse r u) ≠ ∞) : ScalarPacked S r u := by
  let k (x : ℝ) := (pulseK S 1 1 r u x).re
  let C := 2 * (E (pulse r u)).toReal - k 0
  refine ⟨C, fun n x c hc hx => ?_⟩
  let f (i) := slot r u (c i) (x i)
  have hf (i) : IsSignal (f i) := slot_signal ..
  have hp (i) : 0 ≤ f i := slot_nonneg r u (hc i) _
  let e (s : Finset (Fin n)) := E (∑ i ∈ s, f i)
  let cost (i) := c i ^ 2 * (E (pulse r u)).toReal
  let cross (i j) := c i * c j * k (x i - x j)
  have diag (i) : 2 * cost i - cross i i = C * c i ^ 2 := by
    simp only [cost, cross, sub_self, C]; ring
  rw [neg_mul, Finset.mul_sum]
  simp only [← diag]
  refine energy_pack e cost (cross := cross) ?_ ?_ ?_ ?_ Finset.univ
  · intro i j
    unfold cross k
    rw [← neg_sub, pulseK_neg, Complex.conj_re, mul_comm (c i)]
  · simp only [e, Finset.sum_empty, hE.zero]
  · intro i
    unfold e f cost
    rw [Finset.sum_singleton, hE.slot_cost r u (hc i), EReal.coe_ennreal_mul,
      EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _), EReal.coe_mul,
      EReal.coe_ennreal_toReal he]
  · intro s i hi
    have eq : scalarCross S (f i) (∑ j ∈ s, f j) = ∑ j ∈ s, cross i j :=
      slot_cross r u c x S s i
    unfold e
    rw [Finset.sum_insert hi, Finset.sum_singleton, ← eq]
    exact hE.disjoint (hf i) (hp i) (IsSignal.sum fun j _ => hf j)
      (Finset.sum_nonneg fun j _ => hp j) (slot_disjoint r u c x hx s i hi)

/-- Scalar spectrum theorem (conditional interface; for unconditional version see
the closure module). -/
theorem spectrum_of_signed [SignedTheory] (hs : IsSparse S)
    (he : ∀ u, 0 < u → E (pulse (1 / 2) u) ≠ ∞) :
    ∃ M : Measure ℝ, ScalarSpectrum S M :=
  SignedTheory.scalar hs (.inl fun u hu => hE.scalarPacked _ _ (he u hu))

end ScalarEnergy

end OAI.NumberTheory.Langlands.ArithmeticIntersections
