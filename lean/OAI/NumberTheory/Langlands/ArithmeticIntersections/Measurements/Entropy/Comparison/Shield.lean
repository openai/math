module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Shield: transfer at coarse resolution

At a *single* scale, we can envelope a pack by one which compares
to a measured pack up to cost. Used with amplifier. This will
entirely avoid special comparisons (sensor/packet pricing); the
comparing packs use simpler record guards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)


variable {N X Y : Type} [Finite X] [Finite Y] {B : Samples N}

def Shield (M : PF.Market B) (E : Finset Nat.Primes)
    (x y : B.Pack X) (cost : ℝ) : Prop :=
  ∃ z : B.Pack X, x ≤ z ∧ M.Compare E (fun _ => z) (B.shift y cost) 0

namespace Shield

variable [VerticalSystem] [Nontrivial N] {M : PF.Market B} [M.Law]
  {E : Finset Nat.Primes} {x y : B.Pack X} {c : ℝ}

omit [VerticalSystem] [Nontrivial N] [M.Law] in
lemma of_compatible {g : Show} {P Q : ℝ → B.Pack X}
    (h : M.Compatible g.R P Q) : Shield M g.E (P 1) (Q 1) 0 := by
  refine ⟨_, le_rfl, ?_⟩
  rw [EReal.coe_zero, B.shift_zero]
  have k := h.compare g.E (fun _ => 1) g.nonempty (fun _ _ => zero_le_one) (by simp [Show.R])
  rw [← Show.R, div_self g.R_pos.ne'] at k
  exact k

lemma pull (h : Shield M E x y c) (f : Y → X) :
    Shield M E (B.pull f x) (B.pull f y) c := by
  obtain ⟨z,le,k⟩ := h
  exact ⟨_, B.pull_mono f le, by rw [← B.pull_shift]; exact k.pull f⟩

lemma mono (h : Shield M E x y c) {x' y' : B.Pack X} {d : ℝ}
    (hx : x' ≤ x) (hy : y ≤ B.shift y' d) :
    Shield M E x' y' (d + c : ℝ) := by
  obtain ⟨z,le,k⟩ := h
  refine ⟨_, hx.trans le, k.mono .rfl ?_ le_rfl⟩
  rw [EReal.coe_add, ← B.shift_shift]
  exact fun p _ => B.shift_mono hy le_rfl p

lemma mul (h : Shield M E x y c) {x' y' c'} (h' : Shield M E x' y' c') :
    Shield M E (x*x') (y*y') (c+c') := by
  obtain ⟨z,le,k⟩ := h
  obtain ⟨w,le',k'⟩ := h'
  refine ⟨z*w, fun p i => mul_le_mul' (le p i) (le' p i), ?_⟩
  simpa [B.mul_shift,B.shift_mul,B.shift_shift] using k.mul k'

lemma finprod {ι : Type} [Finite ι] {x y : ι → B.Pack X} {c : ι → ℝ}
    (h : ∀ i, Shield M E (x i) (y i) (c i)) :
    Shield M E (∏ᶠ i, x i) (∏ᶠ i, y i) (∑ᶠ i, c i) := by
  classical
  let := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty]
    exact ⟨1, le_rfl, by rw [EReal.coe_zero,B.shift_zero]; exact M.compare_one E⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma bound (h : Shield M E x y c) (he : E.Nonempty)
    {f : ∀ p, B.sample p → ℝ} (hf : ∀ p ∈ E, HasBound (f p))
    (hy : ∀ p ∈ E, ∀ i, (y p i).price ≤ f p i) :
    E.card * B.price x ≤ (((∑ p ∈ E, B.mean p (f p)) + E.card * c : ℝ) : EReal) := by
  obtain ⟨z,le,k⟩ := h
  apply (mul_le_mul_of_nonneg_left (B.price_mono le) (by positivity)).trans
  apply (k.bound_const he).trans
  rw [EReal.coe_zero, add_zero, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  let i : ℝ →+ EReal := { toFun := (↑)
                          map_zero' := EReal.coe_zero
                          map_add' := EReal.coe_add }
  change _ ≤ i _
  rw [map_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [B.av_shift, map_add]
  exact add_le_add ((B.mean p).upper_le (hf p hp) (hy p hp)) le_rfl

end Shield

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
