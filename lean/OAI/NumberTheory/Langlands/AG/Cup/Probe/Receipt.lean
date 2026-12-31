module

public import OAI.NumberTheory.Langlands.AG.VReal
public import OAI.NumberTheory.Langlands.AG.Cup.Probe

/-! Real reading of probe hits on perfect-QP stages. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Cup.Probe
open Space GD
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChartChow k] [ChartedAPI k] [ChartChowAPI k] [ChernAPI k]
  {X : Space k} {G : GD X}

lemma hits_read (hx : PerfectQP X) {φ : Probe X} (μ : CH X →ₗ[ℚ] ℚ)
    (h : ∀ n (z : ECy X n), φ n z = μ (ECy.eval (𝟙 _) z))
    (ls : List G.lineR) (n : ℤ) (z : ECy X n) :
    hits φ ls n z = RA.read μ (ECy.eval (𝟙 _) z) (ls.map G.stain).prod := by
  have := hx.good
  induction ls generalizing n with
  | nil => simp [hits,h, RA.read_one]
  | cons L ls ih =>
    rw [hits,List.map_cons,List.prod_cons]
    induction L using RealCoeff.inductionOn with
    | of' L =>
      induction L with | cls L =>
      rw [hit_cl, stain_cls, RA.read_mul]
      have g := c1_graph L.val z (m := n-1) (by omega)
      rw [Op.eval, ← g hx.chart (IsPullback.id_horiz _)]
      exact ih _ _
    | add _ _ i j =>
      rw [map_add, map_add, add_mul,map_add, ← i, ← j]; rfl
    | smul _ _ i =>
      rw [map_smul,map_smul,smul_mul_assoc,map_smul,← i]; rfl

end OAI.NumberTheory.Langlands.AG.Cup.Probe
