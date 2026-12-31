module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Primitives
import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Bands

/-!
# Growth threshold via the two-scale test
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter Topology Real
open scoped Classical

namespace TraceData

variable {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {I : Type} [Fintype I]
  (T : TraceData ι I) (u : I → QpBar p)
  {S : Finset (FinPlace ℚ)} {δ γ a : ℝ} {g : FinPlace ℚ → QpBar p}

local notation "e" => algebraMap (QpBar p) (Cp p)

/-! ### Lower bound -/

theorem lower (hδ : 0 < δ) (hγ : 0 < γ) (hu : ∀ i, u i ≠ 0)
    (eq : ∀ v, g v = ∑ i, u i * T.f i v) (h : Admissible S δ γ g a) (k : I) :
    T.weight k ≤ a := by
  obtain ⟨n, ⟨A⟩⟩ := h
  obtain ⟨i₀, _, hm⟩ := Finset.univ.exists_max_image T.weight ⟨k, Finset.mem_univ k⟩
  let b := T.weight i₀
  have max (i) : T.weight i ≤ b := hm i (Finset.mem_univ i)
  refine (max k).trans (le_of_not_gt fun lt => ?_)
  let top : I ⊕ A.P → Prop := Sum.elim (fun i => T.weight i = b) (fun _ => False)
  let w : I ⊕ A.P → ℕ → Cp p :=
    Sum.elim (fun i _ => e (u i)) (fun i j => -A.θ j i)
  refine obstruction ι mass mass_nn top w (i₀ := Sum.inl i₀) rfl
    (show e (u i₀) ≠ 0 by simpa using hu i₀) rfl A.low_cost ?_
  rintro D far cheap (r|r) hr
  swap
  · exact False.elim hr
  change T.weight r = b at hr
  let R : Bands A T.windows := ⟨D, far, cheap⟩
  let row : I ⊕ A.P → ℕ → FinPlace ℚ → QpBar p :=
    Sum.elim (fun i _ => twist n (T.f i)) R.coeff
  refine ⟨⟨R.retained, row, (fun v => ι (twist (-n) (T.dual r) v)),
    R.mass_bound, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    change R.Sample x at hx
    rintro (i|i)
    · exact hx.twist_light (T.arithmetic i) n
    · exact hx.coeff_light i
  · intro x hx
    change R.Sample x at hx
    apply (hx.error hδ).congr
    apply Eventually.of_forall
    intro j
    simp only [Fintype.sum_sum_type, row, w, Sum.elim_inl, Sum.elim_inr, mul_neg,
      Finset.sum_neg_distrib, sub_eq_add_neg, twist, eq, Finset.mul_sum, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · rintro (i|i) hi
    · simp only [row, Sum.elim_inl, twist_product, Sum.inl.injEq]
      have wt : T.weight i = T.weight r := Eq.trans hi hr.symm
      apply R.moment hγ _ (T.gram i r wt)
      simpa only [wt, add_neg_cancel] using (T.bound i).mul (T.dual_bound r)
    · exact False.elim hi
  · intro x hx
    change R.Sample x at hx
    rintro (i|i) hi
    · simp only [row, Sum.elim_inl, twist_product]
      apply hx.tiny_bound ((T.bound i).mul (T.dual_bound r))
      have := (max i).lt_of_ne hi
      rw [hr]; linarith
    · apply hx.tiny_coeff ι i ((T.dual_bound r).twist (-n))
      rw [hr, Int.cast_neg]; linarith

/-! ### Upper bound -/

theorem exact_approx {ρ H : ℝ} (hH : 0 ≤ H)
    (b : I → QpBar p) (m : FinPlace ℚ → I → ℤ)
    (h : ∀ᶠ v in cofinite, g v = ∑ i, m v i * b i ∧ ∀ i, ‖m v i‖ ≤ exp (H + ρ * ell v)) :
    Nonempty (Approximation S δ γ ρ g) := by
  obtain ⟨c, hc⟩ := exists_ell_threshold h
  let d (j : ℕ) : ℝ := j + (|c| + 1)
  have large : Tendsto d atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨{
    P := Option I
    nz := ⟨none⟩
    C := 0
    C_nn := le_rfl
    lo := fun _ => c
    hi := d
    precision := d
    precision_pos := fun _ => by unfold d; positivity
    H := fun _ => H
    H_nn := fun _ => hH
    eta := fun _ => 0
    eta_lim := tendsto_const_nhds
    large := by simpa using large
    small := fun ε he => by
      simpa using (large.const_mul_atTop he).eventually (eventually_ge_atTop (max 1 (max c H)))
    θ := fun _ i => i.elim 0 (fun j => e (b j))
    M := 0
    exclude := fun _ _ => ∅
    negligible := by simp
    den := fun _ _ => 1
    den_pos := fun _ _ => Nat.one_pos
    den_bound := fun _ _ => by simpa using hH
    num := fun _ _ v i => i.elim 0 (m v)
    estimates := ?_
  }⟩
  intro j s v _ _ hv _
  obtain ⟨eq, size⟩ := hc v hv.1
  constructor
  · simpa [eq, Fintype.sum_option] using (exp_pos (-(δ * d j))).le
  · rintro (_|i)
    · simpa using (exp_pos (H + ρ * ell v)).le
    · simpa [Int.norm_eq_abs] using size i

theorem upper
    (eq : ∀ v, g v = ∑ i, u i * T.f i v) (h : ∀ i, T.weight i ≤ a) :
    Admissible S δ γ g a := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, Nonempty (Coordinates (twist n (T.f i)) (n + T.weight i)) :=
    (eventually_all.mpr T.arithmetic).exists
  let C i := (hn i).some
  obtain ⟨c, hc⟩ := (Set.finite_range (fun i => (C i).c)).bddAbove
  refine ⟨n, exact_approx (I := Σ i, (C i).I) (H := max c 0) (le_max_right ..)
    (fun j => u j.1 * (C j.1).b j.2)
    (fun v j => (C j.1).m v j.2) ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (C i).estimates)] with v hv
  constructor
  · rw [twist, eq, Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm]
    change u i * twist (n : ℤ) (T.f i) v = _
    rw [(hv i).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · rintro ⟨i, j⟩
    refine ((hv i).2 j).trans (exp_le_exp.mpr ?_)
    push_cast
    have hci : (C i).c ≤ c := hc ⟨i, rfl⟩
    exact add_le_add (hci.trans (le_max_left ..))
      (mul_le_mul_of_nonneg_right (by gcongr; exact h i) (ell_pos _).le)

/-- The sharp admissible range for a linear combination in a trace family. -/
public theorem admissible_iff (hδ : 0 < δ) (hγ : 0 < γ)
    (hu : ∀ i, u i ≠ 0) (eq : ∀ v, g v = ∑ i, u i * T.f i v) :
    Admissible S δ γ g a ↔ ∀ i, T.weight i ≤ a :=
  ⟨T.lower u hδ hγ hu eq, T.upper u eq⟩

end TraceData
end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
