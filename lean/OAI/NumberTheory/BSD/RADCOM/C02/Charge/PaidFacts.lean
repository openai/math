module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Paid
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Peel
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Consequences of being a paid spin

Fixed integral denominator in both directions, and peel normalization.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT.Spin
open Charge Filter Real
open scoped Topology

variable {K : Type} [Field K] {A : frame} {x : Spin A K}
variable {M : Tape.WeightPlan} {f : ℝ}

@[expose] public def Cleared (x : Spin A K) (d : ℕ+) : Prop :=
  ∀ y i j, IsIntegral ℤ (d.val * x.mat y i j) ∧ IsIntegral ℤ (d.val * x.inv y i j)

open NumberField
open scoped nonZeroDivisors

public lemma Light.clear [NumberField K] (h : x.Light) : ∃ d, x.Cleared d := by
  obtain ⟨s, hs⟩ := h.entries
  obtain ⟨⟨_, k, hk, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) s
  have nk : k ≠ 0 := nonZeroDivisors.ne_zero hk
  have t a (ha : a ∈ s) : IsIntegral ℤ (k.natAbs * a) := by
    obtain ⟨z, hz⟩ := hb a ha
    have hz' : algebraMap (𝓞 K) K z = ↑k * a := by simpa [Algebra.smul_def] using hz
    have i := RingOfIntegers.isIntegral_coe z
    rw [hz'] at i
    rcases Int.natAbs_eq k with c|c
    · rwa [c, Int.cast_natCast] at i
    · rw [c, Int.cast_neg, Int.cast_natCast, neg_mul] at i
      simpa using i.neg
  exact ⟨⟨k.natAbs, Int.natAbs_pos.mpr nk⟩, fun y i j => ⟨t _ (hs y i j).1, t _ (hs y i j).2⟩⟩

private lemma Shear.cleared {m b : ℝ} (h : x.Shear M m b) : x.Cleared 1 := by
  classical
  intro y i j
  let C := x.mat y - 1
  have mask k l (nk : C k l ≠ 0) : h.high y k = false ∧ h.high y l = true := by
    by_cases e : k = l
    · simp [C, e, h.diag] at nk
    apply h.mask _ _ _ e
    simpa [C, Matrix.one_apply, e] using nk
  have sq : C * C = 0 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_contra nz
    have a := (mask k r (left_ne_zero_of_mul nz)).2
    have b := (mask r l (right_ne_zero_of_mul nz)).1
    simp [a] at b
  have eqn : x.mat y * (1 - C) = 1 := by
    rw [show x.mat y = 1 + C by unfold C; abel, mul_sub, mul_one, add_mul, one_mul, sq]
    abel
  have hz : IsIntegral ℤ ((1 : Matrix (A y) (A y) K) i j) := by
    rw [Matrix.one_apply]; split
    · exact isIntegral_one
    · exact isIntegral_zero
  rw [left_inv_eq_right_inv (h.valid.im y) eqn, PNat.one_coe, Nat.cast_one, one_mul, one_mul]
  exact ⟨h.integral y i j, hz.sub ((h.integral y i j).sub hz)⟩

public lemma Paid.clear [NumberField K] (h : x.Paid M f) : ∃ d, x.Cleared d := by
  induction h with
  | light h => exact h.clear
  | shear h => exact ⟨1, h.cleared⟩
  | dilate _ _ ih => exact ih
  | tensor _ _ ia ib =>
    obtain ⟨a, ha⟩ := ia
    obtain ⟨b, hb⟩ := ib
    refine ⟨a * b, fun y i j => ?_⟩
    obtain ⟨hu, hv⟩ := ha y i.1 j.1
    obtain ⟨hw, hz⟩ := hb y i.2 j.2
    simp only [PNat.mul_coe, Nat.cast_mul, Spin.tensor, Matrix.kroneckerMap_apply]
    constructor
    · rw [mul_mul_mul_comm]
      exact hu.mul hw
    · rw [mul_mul_mul_comm]
      exact hv.mul hz

public lemma Light.exp_bound (h : x.Light) (σ : K →+* ℂ) :
    ∃ e : ℝ, 0 ≤ e ∧ ∀ y i j, ‖σ (x.mat y i j)‖ ≤ exp e ∧ ‖σ (x.inv y i j)‖ ≤ exp e := by
  obtain ⟨s, hs⟩ := h.entries
  obtain ⟨e, he⟩ := ((Finset.finite_toSet s).image (fun a => ‖σ a‖)).bddAbove
  have ht a (ha : a ∈ s) : ‖σ a‖ ≤ exp (max 0 e) :=
    (he ⟨a, ha, rfl⟩).trans ((le_max_right _ _).trans (add_one_le_exp _ |>.trans' (by linarith)))
  exact ⟨max 0 e, le_max_left _ _, fun y i j => ⟨ht _ (hs y i j).1, ht _ (hs y i j).2⟩⟩

/-- Peel along a tape level. Comparison unit u. -/
@[expose] public def Peels (x : Spin A K) (n : ℕ) (u f b : ℝ) : Prop :=
  ∀ σ : K →+* ℂ, ∃ e : ℕ+ → ℝ, (∀ t, 0 ≤ e t) ∧
    Tendsto (fun t => e t / t) atTop (𝓝 0) ∧
    ∀ t [DecidableEq (A ⟨n, t⟩)],
      Nonempty (Peel ((x.mat ⟨n, t⟩).map σ) (x.score ⟨n, t⟩) (t * u) f b (e t))

variable {n : ℕ} {u b : ℝ}

public lemma Light.peels (h : x.Light) (n : ℕ) (u : ℝ) : x.Peels n u 0 0 := by
  intro σ
  obtain ⟨e, he, hb⟩ := h.exp_bound σ
  refine ⟨fun _ => e, fun _ => he, tendsto_const_nhds.div_atTop tendsto_t,
    fun t _ => Peel.light he (fun _ _ => (hb ..).1) (fun i j => (hb ⟨n, t⟩ i j).2) ?_⟩
  exact (h.toValid.map σ).im _

private lemma Peels.dilate (h : x.Peels n u f b) {c : ℝ} (hc : 0 ≤ c) :
    (x.dilate c).Peels n u (c * f) b := by
  intro σ
  obtain ⟨e, he, ht, hp⟩ := h σ
  exact ⟨e, he, ht, fun t _ => (hp t).some.dilate hc⟩

open scoped Kronecker

private lemma Peels.tensor {B : frame} {y : Spin B K} {g c : ℝ}
    (h : x.Peels n u f b) (k : y.Peels n u g c) :
    (x.tensor y).Peels n u (f + g) (b + c) := by
  intro σ
  obtain ⟨d, hd, dt, P⟩ := h σ
  obtain ⟨e, he, et, Q⟩ := k σ
  refine ⟨fun t => d t + e t, fun t => add_nonneg (hd t) (he t), ?_, ?_⟩
  · simpa only [add_div, add_zero] using dt.add et
  classical
  intro t
  let dec : DecidableEq (A ⟨n, t⟩ × B ⟨n, t⟩) := inferInstance
  intro inst
  obtain rfl : inst = dec := Subsingleton.elim _ _
  have eq : ((x.tensor y).mat ⟨n, t⟩).map σ =
      (x.mat ⟨n, t⟩).map σ ⊗ₖ (y.mat ⟨n, t⟩).map σ :=
    Matrix.ext fun _ _ => map_mul σ _ _
  rw [eq]
  exact (P t).some.tensor (Q t).some

private lemma Shear.peels {m : ℝ} (h : x.Shear M m b) (n : ℕ) :
    x.Peels n (U M n) (m * b) b := by
  intro σ
  obtain ⟨C, hC⟩ := h.bound
  let c := |C|
  have hc : 0 ≤ c := abs_nonneg _
  refine ⟨fun t => (c + log 3) + 2 * log (Fintype.card (A ⟨n, t⟩)), ?_, ?_, ?_⟩
  · exact fun _ => add_nonneg (add_nonneg hc (log_nonneg (by norm_num)))
      (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast Fintype.card_pos)))
  · have ht : Tendsto (fun t : ℕ+ => (c + log 3) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_t
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      ht.add ((A.small.tiny n).const_mul 2)
  intro t _
  refine Peel.shear h.nonneg (mul_nonneg (by positivity) (U_pos ..).le) (h.score _) (h.mass _)
    ?_ ?_ hc ?_
  · simp [h.diag]
  · intro i j hij nz
    exact h.mask _ i j hij (by simpa using nz)
  exact fun i j => (hC _ i j σ).trans (exp_le_exp.mpr (by gcongr; exact le_abs_self _))

public lemma Paid.peels (h : x.Paid M f) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n, x.Peels n (U M n) f b := by
  induction h with
  | light h => exact ⟨0, le_rfl, fun n => h.peels n _⟩
  | shear h => exact ⟨_, h.nonneg, h.peels⟩
  | dilate _ hc ih =>
    obtain ⟨b, hb, t⟩ := ih
    exact ⟨b, hb, fun n => (t n).dilate hc⟩
  | tensor _ _ ia ib =>
    obtain ⟨a, ha, t⟩ := ia
    obtain ⟨b, hb, s⟩ := ib
    exact ⟨a + b, add_nonneg ha hb, fun n => (t n).tensor (s n)⟩

end OAI.NumberTheory.BSD.RADCOM.CT.Spin
