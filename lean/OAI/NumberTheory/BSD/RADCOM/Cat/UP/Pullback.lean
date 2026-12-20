module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Algebra

/-! Pullbacks in the rank ultraproduct. -/

public section
open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {f g h k : ∀ i, (C i).Arr}

theorem arr_isPullback (hf : FitsArr U f) (hg : FitsArr U g)
    (hh : FitsArr U h) (hk : FitsArr U k)
    (p : ∀ᶠ i in (U : Filter ι), IsPullback (f i) (g i) (h i) (k i)) :
    IsPullback (arr U f) (arr U g) (arr U h) (arr U k) where
  left := by
    rw [src_arr, src_arr]
    exact ob_congr (p.mono fun _ => IsPullback.left)
  right := by
    rw [tgt_arr, tgt_arr]
    exact ob_congr (p.mono fun _ => IsPullback.right)
  top := by
    rw [tgt_arr, src_arr]
    exact ob_congr (p.mono fun _ => IsPullback.top)
  bot := by
    rw [tgt_arr, src_arr]
    exact ob_congr (p.mono fun _ => IsPullback.bot)
  mono := by
    rw [← arr_pair hf hg]
    exact arr_mono (hf.pair hg) (p.mono fun _ => IsPullback.mono)
  exact := by
    rw [← arr_pair hf hg, ← arr_neg hh, ← arr_copair hh.neg hk]
    exact arr_exact (hf.pair hg) (hh.neg.copair hk) (p.mono fun _ => IsPullback.exact)

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
