module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyPack

/-!
# Mixed inequality on disjoint families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}


variable {f g f' g' : TimeGroup G → ℝ}

section
variable (S h)

lemma rawCross_comm (f g) : rawCross S h f g = rawCross S h g f := add_comm ..

lemma rawCross_zero_right (f) : rawCross S h f 0 = 0 := by
  rw [rawCross, rawForward_zero_right, rawForward_zero_left, add_zero]

lemma rawCross_smul_right (f g) (c : ℝ) : rawCross S h f (c • g) = c * rawCross S h f g := by
  rw [rawCross, rawCross, rawForward_smul_right, rawForward_smul_left, mul_add]

lemma rawCross_smul_left (f g) (c : ℝ) : rawCross S h (c • f) g = c * rawCross S h f g := by
  rw [rawCross_comm, rawCross_smul_right, rawCross_comm]

variable [SecondCountableTopology G] [∀ p, IsFiniteMeasure (h p)]

lemma rawCross_add_right (hf : IsSignal f) (hg : IsSignal g) (hg' : IsSignal g') :
    rawCross S h f (g + g') = rawCross S h f g + rawCross S h f g' := by
  unfold rawCross
  rw [rawForward_add_right S h hf hg hg', rawForward_add_left S h hg hg' hf, add_add_add_comm]

lemma rawCross_add_left (hf : IsSignal f) (hf' : IsSignal f') (hg : IsSignal g) :
    rawCross S h (f + f') g = rawCross S h f g + rawCross S h f' g := by
  rw [rawCross_comm, rawCross_add_right S h hg hf hf', rawCross_comm S h g f,
    rawCross_comm S h g f']

lemma rawCross_sum_right (hf : IsSignal f) {ι : Type*} (s : Finset ι)
    {g : ι → TimeGroup G → ℝ} (hg : ∀ i, IsSignal (g i)) :
    rawCross S h f (∑ i ∈ s, g i) = ∑ i ∈ s, rawCross S h f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [rawCross_zero_right]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      rawCross_add_right S h hf (hg i) (.sum fun j _ => hg j), ih]

end

namespace IsSpectralEnergy
variable (he : IsSpectralEnergy E S h)
include he

lemma add_le (hf : IsSignal f) (hg : IsSignal g) (pf : 0 ≤ f) (pg : 0 ≤ g)
    (hd : ∀ z, f z * g z = 0) :
    (E (f + g) : EReal) ≤ (E f : EReal) + E g + rawCross S h f g := by
  simpa [he.zero] using he.mixed .zero hf hg le_rfl pf pg (Eventually.of_forall hd)

variable [SecondCountableTopology G]

lemma sum_le {ι : Type*} {f : ι → TimeGroup G → ℝ}
    (hf : ∀ i, IsSignal (f i)) (pf : ∀ i, 0 ≤ f i)
    (hd : ∀ i j, i ≠ j → ∀ z, f i z * f j z = 0)
    (c : ι → ℝ) (hc : ∀ i, (E (f i) : EReal) ≤ c i) (s : Finset ι) :
    (E (∑ i ∈ s, f i) : EReal) ≤
      (((∑ i ∈ s, ∑ j ∈ s, rawCross S h (f i) (f j)) +
        ∑ i ∈ s, (2 * c i - rawCross S h (f i) (f i))) / 2 : ℝ) := by
  classical
  have := he.prob
  refine energy_finset_bound (fun s => E (∑ i ∈ s, f i)) c (fun i j => rawCross_comm S h ..)
    (by simpa using he.zero) (by simpa using hc) ?_ s
  intro s i hi
  rw [Finset.sum_insert hi, Finset.sum_singleton, ← rawCross_sum_right S h (hf i) s hf]
  apply he.add_le (hf i) (.sum fun j _ => hf j) (pf i) (Finset.sum_nonneg fun j _ => pf j)
  intro z
  rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj => hd i j (ne_of_mem_of_not_mem hj hi).symm z

end IsSpectralEnergy

/-- Homogeneous packing inequality with the diagonal crossings removed at cost 2B. -/
def CrossPacked {ι : Type*} [Fintype ι] (c : ι → ℝ) (B : ℝ) (K : ι → ι → ℝ) : Prop :=
  0 ≤ (∑ i, ∑ j, c i * c j * K i j) + ∑ i, (c i)^2 * (2 * B - K i i)

variable {ι : Type*} [Fintype ι] {c : ι → ℝ}

lemma CrossPacked.mid {B : ℝ} {K L M : ι → ι → ℝ}
    (h : CrossPacked c B K) (k : CrossPacked c B L)
    (e : ∀ i j, M i j + M i j = K i j + L i j) :
    CrossPacked c B M := by
  unfold CrossPacked at *
  apply (show ∀ x : ℝ, 0 ≤ x+x → 0 ≤ x by intros; linarith)
  rw [add_add_add_comm]
  refine (add_nonneg h k).trans_eq ?_
  rw [add_add_add_comm]
  simp only [← Finset.sum_add_distrib, ← mul_add, sub_add_sub_comm, e]

lemma CrossPacked.bound {B D : ℝ} {K : ι → ι → ℝ} (h : CrossPacked c B K)
    (d : ∀ i, K i i = D) :
    -(2*B - D) * ∑ i, (c i)^2 ≤ ∑ i, ∑ j, c i * c j * K i j := by
  rw [mul_comm, mul_neg, neg_le_iff_add_nonneg]
  simpa only [CrossPacked, d, ← Finset.sum_mul] using h

lemma IsSpectralEnergy.crossPacked [SecondCountableTopology G]
    (he : IsSpectralEnergy E S h) {f : ι → TimeGroup G → ℝ}
    (hf : ∀ i, IsSignal (f i)) (pf : ∀ i, 0 ≤ f i)
    (hd : ∀ i j, i ≠ j → ∀ z, f i z * f j z = 0)
    {B : ℝ≥0} (hb : ∀ i, E (f i) ≤ B) (hc : ∀ i, 0 ≤ c i) :
    CrossPacked c B (fun i j => rawCross S h (f i) (f j)) := by
  have bound i : (E (c i • f i) : EReal) ≤ ((c i)^2 * B : ℝ) := by
    let x : ℝ≥0 := ⟨c i, hc i⟩
    change (E (x • f i) : EReal) ≤ _
    conv_rhs => change (((x:ℝ)^2 * B : ℝ) : EReal)
    rw [he.smul (hf i) (pf i), ← NNReal.coe_pow, ← NNReal.coe_mul,
      ← EReal.coe_nnreal_eq_coe_real, ENNReal.coe_mul, ENNReal.coe_pow]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (by gcongr; exact hb i)
  have dis i j (ne : i ≠ j) (z) : (c i • f i) z * (c j • f j) z = 0 := by
    change (c i * f i z) * (c j * f j z) = 0
    rw [mul_mul_mul_comm, hd i j ne z, mul_zero]
  have h := he.sum_le (fun i => (hf i).const_smul (c i))
    (fun i z => mul_nonneg (hc i) (pf i z)) dis _ bound Finset.univ
  simp only [rawCross_smul_left, rawCross_smul_right] at h
  have k := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans h)
  rw [le_div_iff₀ zero_lt_two, zero_mul] at k
  unfold CrossPacked
  apply k.trans_eq
  congr 1
  · simp only [mul_assoc, mul_left_comm]
  · exact Finset.sum_congr rfl fun i _ => by ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections
