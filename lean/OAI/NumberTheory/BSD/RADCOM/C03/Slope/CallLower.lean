module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Bins
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Unconditional convolution call lower bound

Assumes Leibniz formula on regular rectangles. In particular holds for bundle slopes,
without any tensor compatibility assumption.

Bin one side from highest to lowest. In each row test second side at shifted strike
according to row center. Adjoin prefix rectangle, intersection with previously assembled
staircase computable since second-side prefixes are shrinking. Row contribution at least
the desired convolution up to an error bounded by row deviation times mass.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset

namespace Deg

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]

structure ProdLaw (D E F : Deg C.Cut ℝ) (A B : C.Ob) : Prop where
  left : D.FullOn A.full
  right : E.FullOn B.full
  good : F.Good
  reg {x y} : D.Reg x → E.Reg y → F.Reg (x * y)
  deg {x y} : D.Reg x → E.Reg y →
    F.deg (x * y) = len x * E.deg y + D.deg x * len y

namespace ProdLaw
variable {A B : C.Ob} {D E F : Deg C.Cut ℝ}
variable (h : D.ProdLaw E F A B)
include h

variable [C.ProductLength]

variable {x x' y : C.Cut}

lemma score_rect (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    F.score t (x * y) = len x * E.score (t - s) y + D.score s x * len y := by
  unfold score
  rw [h.deg hx hy, Cut.len_mul (h.left.le hx) (h.right.le hy)]
  ring

private lemma row {s t} (r : D.Segment x x') (o : E.Opt (t-s) y) :
    (D.seg x x' * E.slope).call t ≤
      F.score t (x'*y) - F.score t (x*y) + (D.seg x x').dev s * E.slope.mass := by
  have p := SLaw.call_mul_le (D.seg x x') E.slope s (t-s)
  rw [add_sub_cancel, h.right.call, ← o.2, r.mass] at p
  apply p.trans
  rw [h.score_rect r.left o.1 s, h.score_rect r.right o.1 s,
    ← SLaw.call_add_put]
  have e : (D.seg x x').call s - (D.seg x x').put s = D.score s x' - D.score s x := by
    rw [r.call, r.put]
    ring
  have le : len y ≤ E.slope.mass := by rw [h.right.mass]; exact len_mono (h.right.le o.1)
  have a := mul_nonneg (SLaw.call_nonneg (D.seg x x') s) (LenZero.nonneg y)
  have b := mul_nonneg (SLaw.put_nonneg (D.seg x x') s) (sub_nonneg.mpr le)
  linear_combination a + b + len y * e

variable [C.PureRects] [C.Complete]

private lemma stair {x : ℕ → C.Cut} (m : Monotone x) (z : x 0 = ⊥) (g : ∀ i, D.Reg (x i))
    {s : ℕ → ℝ} (sm : Antitone s) (t : ℝ) (n : ℕ) :
    ∃ w, F.Reg w ∧ w ≤ x n * B.full ∧ x n * E.hi (t-s n) ≤ w ∧
      ∑ i ∈ range n, (D.seg (x i) (x (i+1)) * E.slope).call t ≤ F.score t w +
        (∑ i ∈ range n, (D.seg (x i) (x (i+1))).dev (s i)) * E.slope.mass := by
  induction n with
  | zero =>
    refine ⟨⊥, h.good.bot, bot_le, ?_, ?_⟩
    · simp [z]
    · simp [score, h.good.deg_bot, LenZero.len_bot]
  | succ n ih =>
    obtain ⟨w, hw, wo, wi, ih⟩ := ih
    let y := E.hi (t-s n)
    have o : E.Opt (t-s n) y := h.right.hi_opt _
    have yr := h.right.le o.1
    have l : E.hi (t-s (n+1)) ≤ y :=
      h.right.antitone_hi (sub_le_sub le_rfl (sm (Nat.le_succ _)))
    have le := m (Nat.le_succ n)
    have reg := h.reg (g (n+1)) o.1
    refine ⟨_, h.good.sup hw reg, sup_le (wo.trans (mul_le_mul' le le_rfl))
      (mul_le_mul' le_rfl yr), (mul_le_mul' le_rfl l).trans le_sup_right, ?_⟩
    have inf : w ⊓ (x (n+1) * y) = x n * y := by
      refine le_antisymm ((inf_le_inf_right _ wo).trans ?_)
        (le_inf wi (mul_le_mul' le le_rfl))
      rw [Cut.mul_inf_mul_cut (h.left.le (g _)) (h.left.le (g _)) le_rfl yr,
        inf_of_le_left le, inf_of_le_right yr]
    have p := h.good.score_supermod hw reg t
    rw [inf] at p
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih + p + h.row (h.left.segment (g _) (g _) le) o

theorem call_lower (t) : (D.slope * E.slope).call t ≤ F.H t := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,hd,small⟩ := exists_pos_mul_lt he E.slope.mass
  obtain ⟨n,x,s,m,z,l,g,sm,dev⟩ := h.left.exists_bins hd
  obtain ⟨w,r,_,_,p⟩ := h.stair m z (fun i => h.left.break_reg (g i)) sm t n
  rw [← h.left.sum_seg m z l g, sum_mul, SLaw.call_sum]
  rw [mul_comm] at small
  exact p.trans (add_le_add (h.good.score_le_H t r)
    ((mul_le_mul_of_nonneg_right dev.le E.slope.mass_nonneg).trans small.le))

end ProdLaw
end Deg

namespace Coh
variable {W : Coh} [W.Strict] [W.Metric] {A B : W.C.Ob}

theorem Bundle.prodLaw (a : W.Bundle A) (b : W.Bundle B) :
    (W.D A).ProdLaw (W.D B) (W.D (A*B)) (W.η.ob A) (W.η.ob B) where
  left := a.fullOn
  right := b.fullOn
  good := (a.mul b).good
  reg := Reg.mul
  deg := Reg.deg_mul

theorem call_lower (a : W.Bundle A) (b : W.Bundle B) :
    (W.slope A * W.slope B).CallLE (W.slope (A*B)) := by
  intro t
  unfold slope
  rw [(a.mul b).fullOn.call]
  exact (a.prodLaw b).call_lower t

end Coh
end OAI.NumberTheory.BSD.RADCOM
