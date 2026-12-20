module

public import OAI.NumberTheory.BSD.C02.Compare.Slim
import OAI.NumberTheory.BSD.C02.Compare.CombCard

/-! # Closure for the free matrix tests -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Reed.Neat

open Filter

variable {A B : Row Time} {m : Reed A} {p : Reed B}

theorem col_slim (h : m.Neat) : Slim m.col :=
  h.slim.mono (.of_forall fun _ => (m _).card_col.le)

theorem diag (ha : Slim A) {f : (t : Time) → A t → ℝ} {b : ℝ}
    (hf : ∀ t i, |f t i| ≤ b) : (Reed.diag A f).Neat where
  slim := ha
  scores := ⟨b, hf⟩
  entries := by
    classical
    refine .of_forall fun n ε hε => .of_forall fun t i j => ?_
    change A _ at j
    dsimp only [Reed.diag]
    rw [Comb.mat_diag, Comb.inv_diag]
    by_cases hij : i = j
    · subst j; simp; positivity
    · simp [hij, Ne.symm hij]
      positivity

theorem const {D : Slot} (b : Comb ℤ D) : (Reed.const b).Neat where
  slim := .constant D
  scores := by
    obtain ⟨c, hc⟩ := Finite.exists_le fun i => |b.score i|
    exact ⟨c, fun _ => hc⟩
  entries := by
    refine .of_forall fun _ ε hε => ?_
    dsimp only [Reed.const]
    have h := Real.tendsto_exp_atTop.comp (tendsto_real.const_mul_atTop hε)
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h.eventually_ge_atTop _).and (h.eventually_ge_atTop _)

theorem shift (h : m.Neat) (r : ℝ) : (m.shift r).Neat where
  slim := h.slim
  scores :=
    let ⟨b, hb⟩ := h.scores
    ⟨b + |r|, fun t i =>
      (abs_add_le ((m t).score i) r).trans (add_le_add (hb ..) le_rfl)⟩
  entries := h.entries

theorem dilate (h : m.Neat) (r : ℝ) : (m.dilate r).Neat where
  slim := h.slim
  scores :=
    let ⟨b, hb⟩ := h.scores
    ⟨|r| * b, fun t i =>
      (abs_mul r ((m t).score i)).trans_le
        (mul_le_mul_of_nonneg_left (hb ..) (abs_nonneg _))⟩
  entries := h.entries

theorem reix (h : m.Neat) (e : Row.Iso A B) : (m.reix e).Neat where
  slim := h.slim.of_iso e
  scores := h.scores
  entries := by
    filter_upwards [h.entries] with n hn ε hε
    filter_upwards [hn ε hε] with t ht i j
    exact ht ((e _).symm i) j

private lemma prod_aux {x y : ℤ} {ε t : ℝ}
    (hx : |(x : ℝ)| ≤ Real.exp (ε / 2 * t))
    (hy : |(y : ℝ)| ≤ Real.exp (ε / 2 * t)) :
    |((x * y : ℤ) : ℝ)| ≤ Real.exp (ε * t) := by
  rw [Int.cast_mul, abs_mul, show ε * t = ε / 2 * t + ε / 2 * t by ring, Real.exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (Real.exp_nonneg _)

theorem prod (hm : m.Neat) (hp : p.Neat) : (m.prod p).Neat where
  slim := hm.slim.prod hp.slim
  scores :=
    let ⟨a, ha⟩ := hm.scores
    let ⟨b, hb⟩ := hp.scores
    ⟨a + b, fun t i =>
      (abs_add_le ((m t).score i.1) ((p t).score i.2)).trans
        (add_le_add (ha ..) (hb ..))⟩
  entries := by
    filter_upwards [hm.entries, hp.entries] with n ha hb ε hε
    filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with t ha' hb' i j
    obtain ⟨hi, hi'⟩ := ha' i.1 j.1
    obtain ⟨hj, hj'⟩ := hb' i.2 j.2
    exact ⟨prod_aux hi hj, prod_aux hi' hj'⟩

theorem sum (hm : m.Neat) (hp : p.Neat) : (m.sum p).Neat where
  slim := hm.slim.sum hp.slim
  scores := by
    obtain ⟨a, ha⟩ := hm.scores
    obtain ⟨b, hb⟩ := hp.scores
    refine ⟨max a b, ?_⟩
    rintro t (i | i)
    · exact le_max_of_le_left (ha t i)
    · exact le_max_of_le_right (hb t i)
  entries := by
    filter_upwards [hm.entries, hp.entries] with n ha hb ε hε
    filter_upwards [ha ε hε, hb ε hε] with t ha' hb'
    have h : |((0 : ℤ) : ℝ)| ≤ Real.exp (ε * t) := by simp [Real.exp_nonneg]
    rintro (i|i) (j|j)
    exacts [ha' i j, ⟨h,h⟩, ⟨h,h⟩, hb' i j]

end OAI.NumberTheory.BSD.C02.Reed.Neat
