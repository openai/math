module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.CBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Limit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Trial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Pick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! Optimize the objective -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

namespace Query

open Filter Topology

variable [LimitsAPI] [DiagonalAPI] [DescentAPI] [ChargeTensorAPI]
    {R : Arith} [Ambient R] (s : R.DescentScope)
    {q : Query R} {l m : ℝ}

include s

omit [DescentAPI] in
private theorem trial_post {U : R.Bundle} {T}
    (h : q.Fit l m U T) (hu : 0 < U.rank) (hl : 0 ≤ l) (miss : ¬ ∃ Y, q.Hit l m Y) :
    q.Post l m 0 := by
  obtain ⟨_, ec⟩ := s.1
  obtain ⟨v, _⟩ := s.2.1
  obtain ⟨ε, εpos, εlim⟩ : ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) :=
    ⟨_, fun i => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  choose u ru cool fit using fun i => h.trial hl hu (v 0) miss (εpos i)
  choose w n r using fun i => s.2.2 _ (inv_pos.mpr (ru i))
  apply post_limit ec hl tendsto_const_nhds tendsto_const_nhds
    (u := fun i => (u i).tensor (w i))
  · refine squeeze_zero (fun i => dAbs_nonneg ..) ?_ εlim
    intro i
    rw [dAbs_r _ (n i), r]
    exact (inv_mul_le_iff₀ (ru i)).mpr (by rw [mul_comm]; exact cool i)
  · intro i
    rw [rank_product, r, mul_inv_cancel₀ (ru i).ne']
  · intro i
    obtain ⟨_, f⟩ := fit i
    exact ⟨_, f.append (n i), rk_nonneg _⟩

theorem Fit.optimize {U : R.Bundle} {T}
    (h : q.Fit l m U T) (hu : 0 < U.rank) (hl : 0 ≤ l) :
    ∃ Y, q.Hit l m Y := by
  by_contra miss
  obtain ⟨_, ec⟩ := s.1
  let M := {a | q.Post l a 0}
  have start : m ∈ M := trial_post s h hu hl miss
  have bd : BddAbove M := ⟨0, fun _ ha => Post.nonpos ha hl⟩
  obtain ⟨_, _, lim, u⟩ := exists_seq_tendsto_sSup ⟨m, start⟩ bd
  have hM := post_closed ec hl lim tendsto_const_nhds u
  let Z := {b | q.Post l (sSup M) b}
  have zb : BddAbove Z := by
    use q.P.rank
    rintro _ ⟨V, X, _, hr, _, hX⟩
    have hx := hX.trans (rk_mono (show X ≤ ⊤ from le_top))
    rw [Sb.rk_top] at hx
    change _ ≤ (q.P.tensor V).rank at hx
    rwa [rank_product, hr, mul_one] at hx
  obtain ⟨_, _, lim, u⟩ := exists_seq_tendsto_sSup ⟨0, hM⟩ zb
  have hZ := post_closed ec hl tendsto_const_nhds lim u
  have best (a b) : q.Post l a b → a ≤ sSup M := by
    rintro ⟨V, X, n, r, f, _⟩
    exact le_csSup bd ⟨_, _, n, r, f, rk_nonneg X⟩
  obtain ⟨Y, y⟩ := hZ.pick hl best (fun _ => le_csSup zb) (DescentAPI.cuts s)
  exact miss ⟨Y, y.mono (le_csSup bd start)⟩

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
