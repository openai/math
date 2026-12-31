module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Graph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Criteria

/-! Operator-level rules of the game. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {G : Ground} {k : Type} [Field k] {A : Arena G}

/-- Laws comparing scores with chart data; used together with `Scores.Play`. -/
structure OperatorRules (g : Game G k) (s : Scores A g.R) : Prop where
  depth (χ f) : g.depth χ f = s.nu χ f
  covariant {c I} {f : c.Pose → g.R} :
    f ∈ (g.stage c).bg I → s.Covariant f
  growth {c I} {f : c.Pose → g.R} :
    f ∈ (g.stage c).bg I → s.Growth c f
  unary {c I} (l : c.Label) {x : g.R} :
    x ∈ g.model.onWord I → s.Strict x →
    (fun p => s.tr (l.eval p) x) ∈ (g.stage c).bg I
  inverse {c I} {f h : c.Pose → g.R} :
    f ∈ (g.stage c).bg I → f * h = 1 → h * f = 1 → (∀ p, s.Strict (h p)) →
      h ∈ (g.stage c).bg I
  lim {c I} {f : ℕ → c.Pose → g.R} {h : c.Pose → g.R} :
    (∀ n, f n ∈ (g.stage c).bg I) → s.UnifRank f h →
    (∀ p, h p ∈ g.model.onWord I) → (∀ p, s.Strict (h p)) → s.Growth c h →
      h ∈ (g.stage c).bg I
  pole {U d} : g.Denom U d → ∀ x y, U (x / y) = 0 →
    ∃ z : g.R, d x y * z = 1 ∧ z * d x y = 1 ∧ s.Pole U x y z

namespace OperatorRules

variable {g : Game G k} {s : Scores A g.R} (h : g.OperatorRules s)

include h

theorem read {c} (a : g.Chart c) :
    s.Covariant (fun p => g.read p a) := by
  obtain ⟨I,hI⟩ := a.cover
  exact h.covariant ((g.stage c).mem_word I a |>.mp hI).bg

theorem strict {c} (a : g.Chart c) (p) : s.Strict (g.read p a) :=
  (h.read a).strict p

theorem unit {c} (a : g.Chart c)
    (ha : ∀ p, ∃ z, g.read p a * z = 1 ∧ z * g.read p a = 1 ∧ s.Strict z) :
    IsUnit a := by
  choose f hl hr hs using ha
  obtain ⟨I,hI⟩ := a.cover
  have ha' := ((g.stage c).mem_word I a).mp hI
  have hf : (g.stage c).Obs I f := by
    refine ⟨h.inverse ha'.bg (funext hl) (funext hr) hs, ?_⟩
    intro p J y hy
    change f p * y = y * f p
    have he : g.read p a * y = y * g.read p a := ha'.accept p J y hy
    calc
      _ = f p * y * (g.read p a * f p) := by rw [hl,mul_one]
      _ = (f p * (y * g.read p a)) * f p := by simp only [mul_assoc]
      _ = _ := by rw [← he,← mul_assoc,hr,one_mul]
  refine isUnit_iff_exists_inv.mpr ⟨hf.chart,?_⟩
  apply Shadow.Stage.Chart.ext
  intro p
  rw [map_mul, map_one]
  exact hl p

end OperatorRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
