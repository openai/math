module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.Prism
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Prefix laws
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit
open ArithmeticIntersections Arith

public theorem NeedleAPI.proved : NeedleAPI where
  bot {R} v A _ _ h := by rw [needle, v.slide_zero le_rfl h le_rfl,Mor.range_zero]
  top {R} v A _ _ _ := by rw [needle,v.slide_self,Mor.range_aid]
  mono {R} v A _ _ _ _ h k s := by
    rw [needle, ← v.slide_seq_slide le_rfl k le_rfl s]
    exact Mor.range_seq_le ..
  vol {R} v s _ A _ _ _ h k x := by
    rw [needle,inf_comm,← s.slide_prefix_push_sp h k]
    rw [rk_sb,R.deg_push_of_monic (v.slide_prefix_monic h k _), ← rk_sb,s.rk_sp,
      width,max_eq_left (sub_nonneg.mpr h)]
  transfer {R} v s _ A {l D x y} h k r U V H := by
    rw [needle,needle,inf_comm, ← s.slide_prefix_push_sp (h.trans k) r,
      ExactA.iff_range.mp (v.slide_exact h (k.trans r) _),
      sup_comm, ← Mor.pull_push,← Mor.push_le_iff, s.slide_suffix_push_sp h (k.trans r),
      ← Mor.seq_push,v.slide_seq_slide le_rfl r h le_rfl,
      ← v.slide_seq_slide h le_rfl le_rfl r,Mor.seq_push,s.slide_suffix_push_sp h k]
    exact (Mor.push_mono _ H).trans ((s.slide_prefix_push_sp k r _ _).le.trans inf_le_left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit
