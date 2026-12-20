module

public import OAI.NumberTheory.BSD.C11.D.Display.Blocks
public import OAI.NumberTheory.BSD.C05.Flags.Basic
public import OAI.NumberTheory.BSD.C05.Energy.Hypograph
public import OAI.NumberTheory.BSD.C05.Wdot
import OAI.NumberTheory.ShaFiniteness.Direct.Cost
import OAI.NumberTheory.BSD.C05.Flags.Width

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

public section
noncomputable section

variable {L : Type*} [RankLat L] {ι : Type} [Fintype ι]

namespace OAI.NumberTheory.ShaFiniteness.Blocks

open BSD

variable (b : Blocks L ι) {w : ι → ℝ} (hw : ∀ i, len (b.block i) = w i)
include hw

theorem len_cut_flag (v : ι → ℝ) (t : ℝ) :
    len (cut (b.flag v) t) = ∑ i, if t ≤ v i then w i else 0 := by
  classical
  simp only [cut_flag, len_mask, Set.mem_ofPred_eq, hw]

theorem size_flag_eq (v : ι → ℝ) : size (b.flag v) = wnorm w v := by
  rw [wnorm, wdot_self, ← Real.sqrt_sq (size_nonneg _), size_flag_sq]
  simp only [hw]

theorem dist_flag_eq (v u : ι → ℝ) :
    dist (b.flag v) (b.flag u) = wnorm w (v - u) :=
  (b.dist_flag v u).trans (b.size_flag_eq hw _)

end OAI.NumberTheory.ShaFiniteness.Blocks

namespace OAI.NumberTheory.BSD.Degree

private theorem basis (D : Degree L) : IsBasisLattice D.reg where
  bot_mem := D.reg_bot
  top_mem := D.reg_top
  supClosed := fun _ hx _ hy => D.reg_sup hx hy
  infClosed := fun _ hx _ hy => D.reg_inf hx hy

theorem SplitsBlocks.spread_flag {D : Degree L} {b : Blocks L ι} (h : D.SplitsBlocks b)
    (v : ι → ℝ) :
    ShaFiniteness.spread D.d (b.flag v) = ∑ i, v i * D.d (b.block i) := by
  have sep : b.Separates D.reg (fun U => -D.d U) :=
    { base := basis D
      block_mem := h.reg
      bot := by simp
      submod := fun _ hx _ hy => by
        simpa only [← neg_add, neg_le_neg_iff] using D.supermod hx hy
      sum_le_top := by rw [Finset.sum_neg_distrib, ← h.top] }
  have hs := sep.spread_add ((basis D).simpleOn_zero (X := F L)) b.fits_zero v
  rw [b.zero_add_eq_flag, spread_zero sep.bot, zero_add] at hs
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_inj] using (spread_neg D.d (b.flag v)).symm.trans hs

end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

variable {P : Paint} (D : MatrixDegree P L) (b : Blocks L ι) (v : ι → ℝ)

private theorem basis : IsBasisLattice D.reg where
  toIsSublattice := D.isSublattice
  bot_mem := D.reg_bot
  top_mem := D.reg_top

theorem simple_flag (reg : ∀ i, D.reg (b.block i)) : D.Simple (b.flag v) :=
  D.simple_iff.mpr (b.simpleOn_flag D.basis reg v)

theorem reg_coarsen {κ : Type} [Fintype κ] (f : ι → κ)
    (reg : ∀ i, D.reg (b.block i)) (j : κ) :
    D.reg ((b.coarsen f).block j) :=
  b.mask_mem D.basis reg _

theorem Simple.grF [LinearOrder ι] {D : MatrixDegree P L} {x}
    (hx : D.Simple x) (b : Blocks L ι) (reg : ∀ i, D.reg (b.block i)) :
    D.Simple (b.grF x) :=
  D.simple_iff.mpr (b.simpleOn_grF D.basis reg hx.on)

/-- Evaluate flag degrees on a Euclidean flat installed by blocks. -/
theorem spread_flag (reg : ∀ i, D.reg (b.block i))
    (top : D.d ⊤ = ∑ i, D.d (b.block i)) :
    D.spread (b.flag v) = ∑ i, v i • D.d (b.block i) := by
  apply P.eq_of_probe
  intro i x
  have hX := P.probe_nonneg i x
  have hs : (D.view (P.probe i x)).SplitsBlocks b :=
    ⟨reg, by simp only [D.d_view hX, top, Paint.dot_sum_right]⟩
  rw [D.dot_spread_simple (b.simple_flag v), Paint.dot_sum_right]
  simp only [Paint.dot_smul_right]
  simpa only [funext (D.d_view hX)] using! hs.spread_flag v

end OAI.NumberTheory.BSD.Paints.MatrixDegree
