module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.CableCalculus

/-! Density and left-continuity of substring tails. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


variable [Coherent B.R] {t} {H J : t.Screen} {s a u v e w : ℝ}

def rate (H : t.Screen) (s : ℝ) := rk (tailcode H s 1)

lemma falling (H : t.Screen) : Falling (rate H) :=
  fun _ hs _ _ h => rk_mono (tail_anti H zero_le_one hs h)

lemma rate_zero (H : t.Screen) : rate H 0 = t.c := by
  rw [rate,tail_zero,t.full zero_le_one,mul_one]

namespace Law
variable (f : Law H)
include f

lemma size (hs : 0 ≤ s) (hv : 0 ≤ v) : rk (tailcode H s v) = v * rate H s := by
  apply propn (f:=fun u => rk (tailcode H s u)) (fun _ _ => rk_nonneg _) _ hv
  intro x y hx hy
  have := f.add_tail hs (add_nonneg hx hy) le_rfl rfl
  rw [←add_assoc, f.add_tail hs hy (le_add_of_nonneg_right hx) rfl,
      f.add_tail hs hx le_rfl rfl] at this
  linarith

lemma vol (hs : 0 ≤ s) (h : s ≤ w) :
    rk (test H s w) = rk (H s) + (w-s) * rate H s := by
  have p := sub_nonneg.mpr h
  rw [f.add_tail hs p le_rfl (add_sub_cancel ..), f.short hs le_rfl, f.size hs p]

lemma area : Area (rate H) (fun x => rk (H x)) := by
  intro a b ha hab
  dsimp only
  have p := sub_nonneg.mpr hab
  rw [←f.tip_size ha p (add_sub_cancel ..), ←f.size ha p, ←f.size (ha.trans hab) p]
  exact ⟨rk_mono (f.tip_lower p (by linarith) le_rfl),rk_mono (f.tip_upper ha p (by linarith))⟩

lemma integral (hs : 0 ≤ s) :
    ∫ x in 0..s, rate H x = rk (H s) := by
  simpa only [zero_rank,sub_zero] using f.area.total (falling H) hs

lemma limit_prefix (hs : 0 ≤ s) {x}
    (h : ∀ u, 0 ≤ u → u < s → (t.head u s).push x ≤ H u) : x ≤ H s := by
  rcases hs.eq_or_lt with e|p
  · subst s
    rw [eq_of_le_of_rk_ge (x:=H 0) le_top (by rw [zero_rank,zero_rank])]
    exact le_top
  rw [← sup_eq_right]
  symm
  apply eq_of_le_of_rk_ge le_sup_right
  apply dilute (K:=t.c) hs
  intro n d hn hd sp e
  have hu : 0 ≤ s-d := sub_nonneg.mpr (by rw [←e]; exact le_mul_of_one_le_left hd (by exact_mod_cast hn))
  have l : s-d < s := by linarith [sp p]
  have i := h _ hu l
  have j := weight (t.head (s-d) s) (x ⊔ H s)
  rw [Mor.push_sup,f.pre hu l.le,sup_eq_right.mpr i,
      ←t.ranL hd hu (add_sub_cancel ..)] at j
  rw [←j]
  apply add_le_add
  · have z := weight (t.head (s-d) s) (H s)
    rw [f.pre hu l.le] at z
    rw [←z]; exact le_add_of_nonneg_right (rk_nonneg _)
  · apply (rk_mono inf_le_right).trans
    rw [←Mor.push_top,kept (t.lm hd (by linarith)),t.full hd,mul_comm]

lemma limit_test {x} (h : ∀ a, 0 ≤ a → a < s → x ≤ test H a w) :
    x ≤ test H s w := by
  apply le_test.mpr
  intro u e hu r b j
  apply f.limit_prefix hu
  intro v hv vu
  apply (Mor.push_mono _ (Mor.push_mono _ (h v hv (vu.trans_le j)))).trans
  rw [cut,Mor.seq_push]
  apply (Mor.push_mono _ ((Mor.push_mono _ (head_test H b)).trans (tail_test H r))).trans
  exact (head_test H vu.le).trans (f.short hv le_rfl).le

lemma limit_tail (hv : 0 ≤ v) (hs : 0 ≤ s) {x}
    (h : ∀ a, 0 ≤ a → a < s → x ≤ tailcode H a v) :
    x ≤ tailcode H s v := by
  rw [tail_eq H hs hv le_rfl,Mor.push_le_iff.symm]
  apply f.limit_test
  intro a ha l
  rw [Mor.push_le_iff, ←tail_eq H ha hv (show a+v ≤ s+v by linarith)]
  exact h a ha l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Law
