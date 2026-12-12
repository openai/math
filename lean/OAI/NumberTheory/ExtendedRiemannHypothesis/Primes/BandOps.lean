module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

/-!
# Operations on bands

Single-interval bands and positive rescaling by division. These are used in
choosing the frequency bands for low signals.
-/

@[expose] public section
noncomputable section

open Set Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

section Single
variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

/-- Band consisting of a single interval `[a, b]`. -/
def single (ha : 0 < a) (hab : a < b) : Band where
  intervals := {(a, b)}
  pos := by simpa using ha
  lt := by simpa using hab
  separated := by simp

@[simp] lemma card_single : (single ha hab).card = 1 := by simp [card, single]

@[simp] lemma carrier_single : (single ha hab).carrier = Icc a b := by simp [carrier, single]

@[simp] lemma logLength_single : (single ha hab).logLength = log b - log a := by
  simp [logLength, single]

lemma fundamental_single {r : ℝ} (hr : 1 < r) (hb : b = r * a) :
    (single ha hab).Fundamental r := by
  subst b
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨?_, by simp [log_mul hr0.ne' ha.ne']⟩
  intro x hx
  obtain ⟨n, ⟨hl, hu⟩, _⟩ := existsUnique_add_zsmul_mem_Ico (log_pos hr) (log x) (log a)
  refine ⟨n, ?_⟩
  rw [carrier_single, mul_comm r]
  have hp : 0 < x * r ^ n := by positivity
  rw [mem_Icc, ← log_le_log_iff ha hp, ← log_le_log_iff hp (mul_pos ha hr0),
    log_mul hx.ne' (by positivity), log_zpow, log_mul ha.ne' hr0.ne']
  simpa using And.intro hl hu.le

end Single

section Div

variable (B : Band) {k : ℝ} (hk : 0 < k)

/-- Band rescaled by division by `k`; set `{x | k * x ∈ B.carrier}`. -/
def div (hk : 0 < k) : Band where
  intervals := B.intervals.image fun i => (i.1 / k, i.2 / k)
  pos i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact div_pos (B.pos i hi) hk
  lt i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact (div_lt_div_iff_of_pos_right hk).mpr (B.lt i hi)
  separated i hi' j hj' h := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    simpa [div_le_div_iff_of_pos_right hk] using B.separated i hi j hj (by rintro rfl; exact h rfl)

include hk in
private lemma div_inj :
    Function.Injective (fun i : ℝ × ℝ => (i.1 / k, i.2 / k)) := by
  simp [Function.Injective, div_left_inj' hk.ne']

@[simp] lemma card_div : (B.div hk).card = B.card :=
  Finset.card_image_of_injective _ (div_inj hk)

@[simp] lemma logLength_div : (B.div hk).logLength = B.logLength := by
  simp only [logLength, div, Finset.sum_image (div_inj hk).injOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [log_div ((B.pos i hi).trans (B.lt i hi)).ne' hk.ne', log_div (B.pos i hi).ne' hk.ne']
  exact sub_sub_sub_cancel_right _ _ _

lemma mem_carrier_div {x} : x ∈ (B.div hk).carrier ↔ k * x ∈ B.carrier := by
  simp [mem_carrier, div, mem_Icc, div_le_iff₀' hk, le_div_iff₀' hk]

lemma mem_interior_div {x} : x ∈ interior (B.div hk).carrier ↔ k * x ∈ interior B.carrier := by
  let f := Homeomorph.mulLeft₀ k hk.ne'
  rw [show (B.div hk).carrier = f ⁻¹' B.carrier from ext (fun _ => B.mem_carrier_div hk),
    ← Homeomorph.preimage_interior]
  rfl

lemma Fundamental.div {B : Band} {r k : ℝ} (h : B.Fundamental r) (hk : 0 < k) :
    (B.div hk).Fundamental r := by
  refine ⟨?_, by rw [logLength_div, h.length]⟩
  intro x hx
  obtain ⟨n, hn⟩ := h.covers (k*x) (mul_pos hk hx)
  exact ⟨n, by rwa [mem_carrier_div, ← mul_assoc]⟩

end Div

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
