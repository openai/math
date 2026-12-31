module

public import Mathlib.Analysis.Convex.Function
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam

/-! Colength of specialized sum. Concavity mechanism. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open Set

section

variable {α : Type*} [Lattice α] [OrderTop α] [Ranked α]

def col (x : α) : ℝ := rk (⊤ : α) - rk x

lemma col_nn (x : α) : 0 ≤ col x := sub_nonneg.mpr (rk_mono le_top)

lemma col_anti : Antitone (col (α := α)) :=
  fun _ _ h => sub_le_sub_left (rk_mono h) _

lemma col_sub (x y : α) : col x - col (x ⊔ y) = gap y x := by
  rw [col, col, gap_eq, sup_comm]; ring

lemma col_ext {x y : α} (h : x ≤ y) (e : col x = col y) : x = y :=
  eq_of_le_of_rk_ge h (by unfold col at e; linarith)

lemma col_inf {x y : α} (h : x ⊔ y = ⊤) :
    col (x ⊓ y) = col x + col y := by
  unfold col
  rw [← h]
  linarith [rk_sup_add_rk_inf x y]

lemma col_gap (x : α) : col x = gap ⊤ x := by
  rw [col, gap, top_inf_eq]

end

private lemma half_concave (f : ℝ → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → f x + f y ≤ 2 * f ((x+y)/2)) :
    ConcaveOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy
  let D (a b : ℝ) := a * f x + b * f y - f (a*x + b*y)
  let s : Set ℝ := {w | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ D a b = w}
  let M := sSup s
  have bdd : BddAbove s := by
    refine ⟨f x + f y, ?_⟩
    rintro _ ⟨a, b, ha, hb, he, rfl⟩
    refine (sub_le_self _ (hn (a*x+b*y))).trans (add_le_add ?_ ?_)
    · exact mul_le_of_le_one_left (hn _) (by linarith)
    · exact mul_le_of_le_one_left (hn _) (by linarith)
  have ub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) : D a b ≤ M :=
    le_csSup bdd ⟨_, _, ha, hb, he, rfl⟩
  have hh : M ≤ M/2 := by
    apply csSup_le
    · exact ⟨_, 1, 0, zero_le_one, le_rfl, add_zero _, rfl⟩
    rintro _ ⟨a, b, ha, hb, he, rfl⟩
    rcases le_total a b with h|h
    · have ha' : 0 ≤ 2*a := by linarith
      have hb' : 0 ≤ 2*b-1 := by linarith
      have h1 := ub ha' hb' (by linarith)
      have h2 := hm _ y (add_nonneg (mul_nonneg ha' hx) (mul_nonneg hb' hy)) hy
      rw [show (2*a*x+(2*b-1)*y+y)/2 = a*x+b*y by ring] at h2
      unfold D at h1 ⊢
      linarith only [h1, h2]
    · have ha' : 0 ≤ 2*a-1 := by linarith
      have hb' : 0 ≤ 2*b := by linarith
      have h1 := ub ha' hb' (by linarith)
      have h2 := hm _ x (add_nonneg (mul_nonneg ha' hx) (mul_nonneg hb' hy)) hx
      rw [show ((2*a-1)*x+2*b*y+x)/2 = a*x+b*y by ring] at h2
      unfold D at h1 ⊢
      linarith only [h1, h2]
  intro a b ha hb he
  exact sub_nonpos.mp ((ub ha hb he).trans (by linarith only [hh]))

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}

def pairCost (p : ℝ → WinRead S) (x y : S.pred X) (d) :=
  col ((p d).sp x ⊔ (p d).sp y)

structure Heads (p : ℝ → WinRead S) : Prop extends WinRead.Lines p where
  head {X : C} (x y : S.pred X) {a b} : 0 ≤ a → a ≤ b →
    pairCost p x y a = col ((p b).sp x ⊔ (p b).sp y ⊔ (p b).mark a X)

namespace Heads

variable {p : ℝ → WinRead S} (h : Heads p) (x y : S.pred X)
include h

lemma mono : MonotoneOn (pairCost p x y) (Ici 0) := by
  intro a ha b _ hab
  rw [h.head x y ha hab]
  exact col_anti le_sup_left

private lemma diff {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairCost p x y b - pairCost p x y a =
      gap ((p b).mark a X) ((p b).sp x ⊔ (p b).sp y) := by
  rw [h.head x y ha hab, pairCost, col_sub]

private lemma half {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : m = (a+b)/2) :
    pairCost p x y a + pairCost p x y b ≤ 2 * pairCost p x y m := by
  suffices hh : pairCost p x y b - pairCost p x y m ≤
      pairCost p x y m - pairCost p x y a by linarith only [hh]
  rw [h.diff x y (by linarith) (by linarith), h.diff x y ha (by linarith)]
  have hex := h.seam (show 0 ≤ b-m by linarith) (show b-m ≤ b by linarith)
  rw [sub_sub_cancel] at hex
  obtain ⟨s⟩ := hex
  have hgap (u v : (p m).pred X) : gap u v = gap (s.up u) (s.up v) := by
    rw [gap, gap, ← s.inf, s.rank, s.rank]
  rw [hgap, s.mark, show b-m+a = m by linarith,
      inf_eq_left.mpr ((h.good b).anti (show b-m ≤ m by linarith) X),
      s.sup, s.sp, s.sp]
  exact gap_anti_right (sup_le_sup inf_le_left inf_le_left) _

lemma concave : ConcaveOn ℝ (Ici 0) (pairCost p x y) := by
  apply half_concave _ (fun _ => col_nn _)
  intro a b ha hb
  rcases le_total a b with hab|hba
  · exact h.half x y ha hab rfl
  · rw [add_comm]
    exact h.half x y hb hba (by rw [add_comm])

end Heads
end OAI.NumberTheory.Langlands.FundamentalCurve.Band
