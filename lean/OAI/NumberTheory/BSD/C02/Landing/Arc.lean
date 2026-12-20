module

public import OAI.NumberTheory.BSD.C02.Landing.Wing
import OAI.NumberTheory.BSD.C02.Landing.Pivot

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open Filter HeckeWeil.AR HeckeWeil.T Matrix Pivot
open scoped Classical Topology BigOperators

variable {K : Type} [Field K]

section Finite
variable {n : Type} [Fintype n] (t : Tariff K) (M : Matrix n n K)

/-- Maximal-rank minor with scaled log value bounded below by -C × dimension. -/
@[expose] public def Minor (C : ℝ) : Prop :=
  ∃ k : ℕ, k = M.rank ∧
    ∃ r c : Fin k → n, (M.submatrix r c).det ≠ 0 ∧
      -(C * Fintype.card n) ≤ t.lam * Real.log (t.abv (M.submatrix r c).det)

variable {t M} {C : ℝ} [DecidableEq n]

private theorem scalar_nonpos {x : K} (h : t.abv x ≤ 1) : t.scalar x ≤ 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [t.scalar_of_ne hx]
  exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos t.pos.le
    (Real.log_nonpos (t.abv.nonneg _) h))

private theorem avg_gain [Nonempty n] (hna : ¬t.arch)
    (s : Split t.abv M) (h : Minor t M C) {u : ℝ} (hu : 0 ≤ u) :
    u * ((M.rank : ℝ) / Fintype.card n) - C ≤ 𝔼 j, gain t (s.d j) u ∧
    (𝔼 j, gain t (s.d j) u) ≤ u * ((M.rank : ℝ) / Fintype.card n) := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← mul_div_assoc,
    div_sub' (by positivity), div_le_div_iff_of_pos_right (by positivity),
    div_le_div_iff_of_pos_right (by positivity),
    ← Fintype.sum_subtype_add_sum_subtype (fun j => s.d j ≠ 0),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {j // ¬s.d j ≠ 0})), add_zero,
    mul_comm u, ← s.rank, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  · constructor
    · obtain ⟨k,hk,r,c,hne,hl⟩ := h
      have hh := Real.log_le_log (t.abv.pos hne)
        (s.bound (t.ultra hna) ((Fintype.card_fin k).trans hk) r c)
      rw [Real.log_prod (fun i _ => (t.abv.pos i.2).ne')] at hh
      have hz := hl.trans (mul_le_mul_of_nonneg_left hh t.pos.le)
      rw [mul_comm _ C, sub_eq_add_neg]
      refine (add_le_add le_rfl hz).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [gain, ite_eq_right i.2]
      exact le_max_left ..
    · exact Finset.sum_le_sum fun i _ =>
        (gain_le (scalar_nonpos (s.small i)) _).trans_eq (max_eq_left hu)
  · intro i _
    rw [gain, ite_eq_left (not_not.mp i.2)]

end Finite

universe u
variable {I : Type u} {a : Atmos I K} {A : Row I}

private theorem weigh_small {m : (i : I) → Matrix (A i) (A i) K}
    (h : ∀ i, Small (a.tariff i).abv (m i)) :
    a.WeighM m 0 :=
  fun _ hd => Eventually.of_forall fun i j k =>
    (scalar_nonpos (h i j k)).trans (WithBot.coe_le_coe.mpr hd.le)

private theorem bundle {p : (i : I) → (Matrix (A i) (A i) K)ˣ}
    (h : ∀ i, Good (a.tariff i).abv (p i)) :
    ∃ g : Change a A A, g.Integral ∧ ∀ i, g.hom i = (p i).val := by
  have hp := weigh_small (fun i => (h i).1)
  have hq := weigh_small (fun i => (h i).2)
  exact ⟨
    { hom := ⟨_, 0, hp⟩
      inv := ⟨_, 0, hq⟩
      hom_inv := Mat.ext fun i => (p i).val_inv
      inv_hom := Mat.ext fun i => (p i).inv_val },
    ⟨hp, hq⟩,
    fun _ => rfl ⟩

variable [CharZero K] [a.Air] {S : Type} {D : Catalog S}

/-- The length of the join tracks rank with a one-sided uniform error. -/
public theorem wing_arc (W : WOps a D) [WCore W] (R : Rack D)
    (M : Mat a A A) (h : ∀ i j k, (a.tariff i).abv (M i j k) ≤ 1)
    {r C : ℝ}
    (hr : Tendsto (fun i => ((M i).rank : ℝ) / Fintype.card (A i)) a.U (𝓝 r))
    (hC : ∀ᶠ i in a.U, Minor (a.tariff i) (M i) C)
    {u : ℝ} (hu : 0 ≤ u) :
    2 * len (W.wing R M u ⊔ W.wing R (0 : Mat a A A) u) - u ∈
      Set.Icc (u * r - C) (u * r) := by
  let s (i : I) : Split (a.tariff i).abv (M i) :=
    Classical.choice (exists_split ((a.tariff i).ultra (a.na i)) (h i))
  obtain ⟨p,ip,hp⟩ := bundle (fun i => (s i).left)
  obtain ⟨q,iq,hq⟩ := bundle (fun i => (s i).right)
  let N := p.hom * M * q.hom
  have he : p.hom * M = N * q.symm.hom := by simp [N, Mat.mul_assoc]
  have hn i : N i = diagonal (s i).d := by
    unfold N
    rw [Mat.mul_apply, Mat.mul_apply, hp, hq]
    exact (s i).eqn
  let b : Pitch A :=
    ⟨fun i j => gain (a.tariff i) ((s i).d j) u, max u 0,
      fun i j => (abs_of_nonneg (gain_nonneg ..)).trans_le
        (gain_le (scalar_nonpos ((s i).small j)) _)⟩
  rw [W.wing_sup_len R M N u iq.symm ip he hn (p := b) (fun _ _ => rfl),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), add_sub_cancel_left]
  have hb := W.steps_len R b
  exact ⟨le_of_tendsto_of_tendsto ((hr.const_mul u).sub_const C) hb
      (hC.mono fun i hi => (avg_gain (a.na i) (s i) hi hu).1),
    le_of_tendsto_of_tendsto hb (hr.const_mul u)
      (hC.mono fun i hi => (avg_gain (a.na i) (s i) hi hu).2)⟩

end OAI.NumberTheory.BSD.C02.Landing
