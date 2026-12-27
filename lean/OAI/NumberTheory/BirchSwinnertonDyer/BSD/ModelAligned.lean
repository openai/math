module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap.Aligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixMaps

/-! # Aligned twist maps for reindexing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type} {u : α → ℝ} {v : β → ℝ}

namespace P2

theorem Ctrl.exists_le_reindex (r : β → α) (h : Lin v (u ∘ r)) (k : Lin (u ∘ r) v)
    (x : Ctrl v ℝ) :
    ∃ y : Ctrl u ℝ, x ≤ Ctrl.reindex r h y := by
  obtain ⟨C,-,e⟩ := x.expLin.mono k
  refine ⟨⟨_, (((Lin.const u 1).add (Lin.refl u).abs).const_mul C).exp⟩, fun i => ?_⟩
  refine (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
  rw [← exp_ell]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (e i))

lemma Twist.reindexMap_aligned {I : Type} (r : β → α) (h : Lin v (u ∘ r)) (k : Lin (u ∘ r) v) :
    (reindexMap r h).Aligned ((atlas (Ctrl u Pole)).rays I (Ctrl u Seam))
      ((atlas (Ctrl v Pole)).rays I (Ctrl v Seam)) :=
  ⟨Ctrl.reindexOrderHom r h, Ctrl.exists_le_reindex r h k,
    fun i b x => reindex_unary r h i ((atlas (Ctrl u Pole)).ray b x)⟩

end P2

namespace P4

variable {I T : Type} [AddCommGroup T] [PartialOrder T]
variable {R : Realization} {a : Log.Budget α} {A : α → AxBlock ℝ I}

lemma Sonde.aligned_tw (s : Sonde R a A) (D : Dial a I T) :
    (s.tw D).Aligned D.rays s.sense.rays := by
  refine ⟨Ctrl.evalOrderHom _ s.i, fun x => ⟨Ctrl.const _ x, le_rfl⟩, fun i b x => ?_⟩
  change STw.ofTT s.p (D.eval s.i _) = _
  rw [D.eval_ray]
  exact STw.ofTT_ray ..

end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
