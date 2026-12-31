module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.BenchPhysical
public import OAI.NumberTheory.Langlands.FundamentalCurve.PairingUniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Packing.RankLimit

/-!
# Physical bench of a game

Completeness for height caps satisfying the growth condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
open Shadow Forms TimeGroup Filter Topology

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {g : Game G k} {s : Scores A g.R} (h : g.OperatorRules s) [s.Play g.model]
  {c : Context G.Z}

include h in
theorem lab (c : Context G.Z) : (g.stage c).Lab id (fun _ => s) where
  play _ := inferInstance
  faithful _ ha := Stage.Chart.ext fun x => (ha x).trans (map_zero _).symm
  rat x a := (h.strict a x).rat

/-- Growth bound for caps. -/
def Cap (c : Context G.Z) (b : c.Pose → ℝ) : Prop :=
  (∀ x, 0 ≤ b x) ∧
  ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, c.Relative x y → b x ≤ C * ∑ i, scale (x i)

theorem Cap.add {a b} (ha : Cap c a) (hb : Cap c b) :
    Cap c (fun x => a x + b x) := by
  refine ⟨fun x => add_nonneg (ha.1 _) (hb.1 _), fun y => ?_⟩
  obtain ⟨C,hC,hC'⟩ := ha.2 y
  obtain ⟨D,hD,hD'⟩ := hb.2 y
  exact ⟨_,add_nonneg hC hD, fun x hx => by rw [add_mul]; exact add_le_add (hC' x hx) (hD' x hx)⟩

theorem cap_height (a : g.Chart c) : Cap c (fun x => (h.lab c).bench.height x a) := by
  obtain ⟨I,ha⟩ := a.cover
  exact ⟨fun x => (h.lab c).bench.nonneg x a, h.growth (Stage.Obs.bg ha)⟩

theorem cap_uniform {a : ℕ → g.Chart c} {w : ℕ → ℝ}
    (hw : ∀ n, 1 ≤ w n) (hu : g.Uniform s c a w) :
    ∃ b, Cap c b ∧ ∀ n x, (h.lab c).bench.height x (a n) ≤ b x * w n := by
  let f x n := (h.lab c).bench.height x (a n) / w n
  have wp n : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
  have cap y : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, c.Relative x y →
      ∀ n, f x n ≤ C * ∑ i, scale (x i) := by
    obtain ⟨C,hC,hC'⟩ := hu y
    refine ⟨C,hC,fun x hx n => (div_le_iff₀ (wp n)).2 ?_⟩
    rw [mul_right_comm]
    exact hC' x hx n
  have hb x : BddAbove (Set.range (f x)) := by
    obtain ⟨C,_,hC⟩ := cap x
    exact ⟨_,Set.forall_mem_range.2 (hC x (fun _ _ _ => rfl))⟩
  refine ⟨fun x => ⨆ n, f x n, ⟨?_,fun y => ?_⟩, fun n x =>
    (div_le_iff₀ (wp n)).1 (le_ciSup (hb x) n)⟩
  · intro x
    exact le_trans (div_nonneg ((h.lab c).bench.nonneg ..) (wp _).le) (le_ciSup (hb x) 0)
  · obtain ⟨C,hC,hC'⟩ := cap y
    exact ⟨C,hC,fun x hx => ciSup_le (hC' x hx)⟩

theorem affordable (hc : g.model.CompleteWord s) {b} (hb : Cap c b) :
    (h.lab c).bench.Affordable b := by
  refine ⟨hb.1, ?_⟩
  intro I a r hr ha hht hca
  have cai : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x,
      s.rank (g.read x (a m) - g.read x (a n)) ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hca ε hε
    exact ⟨N, fun m hm n hn x => by rw [← map_sub]; exact hN m hm n hn x⟩
  have obs n := ((g.stage c).mem_word I (a n)).1 (ha n)
  choose f hmem hst hh hl using fun x => hc I (b x * r) (fun n => g.read x (a n))
    (fun n => ⟨(obs n).supp x, h.strict (a n) x, hht n x⟩)
    (fun ε hε => (cai ε hε).imp fun _ hN m hm n hn => hN m hm n hn x)
  have unif : s.UnifRank (fun n x => g.read x (a n)) f := by
    intro ε hε
    obtain ⟨N,hN⟩ := cai _ (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with m hm x
    refine lt_of_le_of_lt (Scores.Packing.ball s (hl x) _ (ε/2) ?_) (half_lt_self hε)
    exact (eventually_ge_atTop N).mono (fun n hn => hN m hm n hn x)
  have gr : s.Growth c f := by
    intro y
    obtain ⟨C,hC,hC'⟩ := hb.2 y
    refine ⟨C*r,mul_nonneg hC hr,fun x hx => ?_⟩
    rw [mul_right_comm]
    exact (hh x).trans (mul_le_mul_of_nonneg_right (hC' x hx) hr)
  have hf : (g.stage c).Obs I f :=
    ⟨h.lim (fun n => (obs n).bg) unif hmem hst gr,
      fun x t y hy => Scores.Packing.commute s (hl x) y
        (fun n => (obs n).accept x t y hy)⟩
  refine ⟨hf.chart, hf.chart_mem, fun x => ?_⟩
  change Tendsto (fun n => s.rank (g.read x (a n - hf.chart))) _ _
  simp only [map_sub]
  exact hl x

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
