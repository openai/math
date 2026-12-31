module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Tooth
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
import OAI.NumberTheory.Langlands.Wires.Running.RunMap

/-! # Keeping the tooth supported -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

variable (D : Cloud) {X Y A : D.N} {R : D.S.Region} {e : ℝ}

theorem tooth_inside (bank : D.S.Bank R) (he : 0 ≤ e)
    {n : D.W.Mat A A} (hn : D.W.Period n e) (t : ℝ)
    {g : D.W.Mat X Y} {f : D.W.Mat A Y}
    (ng : D.R.stored.Supports R g) (nf : D.R.stored.Supports R f)
    (nn : D.R.stored.Supports R n) :
    ∃ (f' : D.W.Mat A X) (a : D.W.Mat A A),
      D.R.stored.Supports R f' ∧ D.R.stored.Supports R a ∧
      D.W.coeff (n ≫ₐ f' ≫ₐ g) t = D.W.coeff (a ≫ₐ n ≫ₐ f) t ∧
      shortfall D.W t a ≤ shortfall D.W t g := by
  obtain ⟨x, xt, xl, sx⟩ := ng.shrink
  obtain ⟨y, yt, yl, sy⟩ := nf.shrink
  obtain ⟨z, zt, zl, sz⟩ := nn.shrink
  obtain ⟨m, fix, bound, _⟩ := bank.fresh ((xt.sup yt).sup zt)
  have i := bound.trans (sup_le (sup_le (sup_le xl yl) zl) le_rfl)
  obtain ⟨f', a, eq, le⟩ := tooth he hn t g f
  refine ⟨_, _, (D.R.stored.supports_move m f').mono i,
    (D.R.stored.supports_move m a).mono i, ?_, ?_⟩
  · rw [← (sx.mono (le_sup_left.trans le_sup_left)).fix fix,
      ← (sy.mono (le_sup_right.trans le_sup_left)).fix fix, ← (sz.mono le_sup_right).fix fix]
    simp only [← Stored.move_seq, D.R.coeff_move, eq]
  · rw [shortfall, Wires.crk, D.R.coeff_move, D.R.rk_move]
    exact le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
