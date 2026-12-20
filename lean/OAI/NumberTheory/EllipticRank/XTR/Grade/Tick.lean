module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Bins

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Bins
variable (g : Bins G)

/- Geometry of cells. -/

@[legal]
theorem legal_line2 : Legal (fun (p : g.Shift) (i : g.Row) => g.line p (hval i)) := by legal

def mark (p j : ℕˢ) : ℝˢ :=
  if j < g.n then g.a + j*g.h + p*g.error else g.b

@[legal] theorem legal_mark : Legal g.mark := by unfold mark; legal

private theorem mark_cast (p : g.Shift) (j : ℕˢ) :
    g.mark (hval p) j = if j < g.n then g.line p j else g.b := rfl

private theorem mark_step (p j : ℕˢ) (h : j < g.n) :
    g.mark (p+1) j = g.mark p j + g.error := by
  simp only [mark,h,↓reduceIte]
  push_cast; ring

private theorem mark_next (j : ℕˢ) : g.mark g.k j = g.mark 0 (j+1) := by
  have e : (g.k : ℝˢ)*g.error = g.h := mul_div_cancel₀ _ (by trop [g.k_ge])
  unfold mark
  by_cases h : j < g.n
  · rw [ite_eq_left h,e]
    split
    · push_cast; ring
    · rename_i d
      have l : j+1=g.n := by standardize with h d; omega
      unfold b; rw [←l]; push_cast; ring
  · rw [ite_eq_right h,ite_eq_right (by standardize with h; omega)]

private theorem telescope (F : ℝˢ → G.R) (l : Legal F) :
    Scale.sum (fun p : g.Shift => Scale.sum (fun i : g.Row =>
      F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i)))) =
      F g.b - F g.a := by
  have a : g.mark 0 0 = g.a := by
    unfold mark
    split
    · simp
    · rename_i h; have : g.n = 0 := by standardize with h; omega
      simp [b,this]
  have b : g.mark 0 (g.n+1) = g.b := by rw [mark,ite_eq_right (by standardize; omega)]
  rw [← a, ← b]
  have d : Legal (fun j => F (g.mark 0 j)) := by legal
  rw [← d.sum_step]
  focus_sum +swap [Scale.sum (I:=g.Row) (G:=G)]
  intro i
  rw [← g.mark_next]
  exact (show Legal (fun p => F (g.mark p (hval i))) by legal).sum_step g.k

theorem fee (f : g.Shift → G.R) (l : Legal f := by legal) :
    g.ht * ravg f = Scale.sum (fun p => g.err * f p) := by
  have c : hcard g.Shift = g.k := by standardize; simp
  have d : g.ht / G.res (hcard g.Shift) = g.err := by
    rw [c]
    unfold ht err error
    exact (Scale.res_div g.mh g.mk' (by trop [g.k_ge])).symm
  rw [ravg, rexpect_unif l, ← mul_div_assoc,mul_div_right_comm,d]
  focus_sum; intro; rfl

/-- Discrete quadrature with a BV error bound. -/
theorem quadrature (F P : ℝˢ → G.R) (r : g.Shift → g.Row → G.R)
    (h : ∀ p i, hval i < g.n →
      ∀ t, t = g.line p (hval i) → g.a ≤ t → t + g.error ≤ g.b →
        |g.err * r p i - (F (t+g.error)-F t)| ≤ P t - P (t+g.error))
    (stop : ∀ p i, ¬ hval i < g.n → r p i = 0)
    (l : Legal F := by legal) (m : Legal P := by legal) (n : Legal r := by legal) :
    |g.ht * ravg (fun p => Scale.sum (r p)) - (F g.b - F g.a)| ≤ P g.a - P g.b := by
  rw [g.fee (fun p => Scale.sum (r p)), ← g.telescope F l,
    ← neg_sub (P g.b), ← g.telescope P m]
  suffices s : ∀ p i, |g.err * r p i - (F (g.mark (hval p+1) (hval i)) -
      F (g.mark (hval p) (hval i)))| ≤ -(P (g.mark (hval p+1) (hval i)) -
      P (g.mark (hval p) (hval i))) by
    rw [abs_le]
    constructor <;> focus_sum <;> intro p <;> focus_sum <;> intro i
    · exact (abs_le.mp (s p i)).1
    · exact (abs_le.mp (s p i)).2
  intro p i
  by_cases ok : hval i < g.n
  · rw [g.mark_step _ _ ok,neg_sub,g.mark_cast,ite_eq_left ok]
    refine h p i ok _ rfl ?_ ?_
    · unfold line; trop [g.nn,g.error_range p]
    · have u : (hval p : ℝˢ)+1 ≤ g.k := by standardize; exact_mod_cast p.isLt
      have v : (hval i : ℝˢ)+1 ≤ g.n := by standardize with ok; exact_mod_cast ok
      have k : (g.k : ℝˢ)*g.error = g.h := mul_div_cancel₀ _ (by trop [g.k_ge])
      have e : 0 ≤ g.error := by unfold error; trop [g.k_ge,g.nn]
      unfold line b
      linarith only [k,mul_le_mul_of_nonneg_right u e,mul_le_mul_of_nonneg_right v g.nn]
  · simp [mark,ok,stop p i ok]

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
