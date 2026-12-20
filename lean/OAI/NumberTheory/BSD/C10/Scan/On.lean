module
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Pressure on a cut

Thin wrapper around `Degree.pressureBetween ⊥`. It also satisfies pressure
axioms on the whole lattice (in particular the moving target estimate).
Useful for raw representatives.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree
open Penalty

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Pressure on a cut. Like `Degree.callOn`, with penalty and width convention. -/
def pressureOn (b : L) (t : ℝ) (p : Penalty L) : ℝ :=
  (D.penalize p).callOn b (-t)

theorem pressureBetween_on (b : L) :
    D.pressureBetween ⊥ b = D.pressureOn b := rfl

@[simp] theorem pressureOn_top :
    D.pressureOn ⊤ = D.pressure := rfl

variable {x b : L} {s t : ℝ} {p : Penalty L}

theorem le_pressureOn (hx : D.reg x) (hxb : x ≤ b) (t p) :
    D.d x + t * len x - p.cost x ≤ D.pressureOn b t p := by
  simpa [pressureBetween_on] using D.le_pressureBetween D.reg_bot hx bot_le hxb t p

theorem pressureOn_le (h : ∀ x, D.reg x → x ≤ b →
    D.d x + t * len x - p.cost x ≤ s) : D.pressureOn b t p ≤ s :=
  D.pressureBetween_le D.reg_bot bot_le fun x hx _ hxb => by simpa using h x hx hxb

theorem pressureOn_nonneg (b t p) : 0 ≤ D.pressureOn b t p :=
  D.pressureBetween_nonneg D.reg_bot bot_le t p

theorem pressureOn_zero (b t) : D.pressureOn b t 0 = D.callOn b (-t) :=
  D.pressureBetween_zero ⊥ b t

theorem pressureOn_add (b t p q) :
    D.pressureOn b t (p + q) = (D.penalize p).pressureOn b t q :=
  D.pressureBetween_add ⊥ b t p q

theorem pressureOn_shift (b s t p) :
    (D.shift s).pressureOn b t p = D.pressureOn b (s + t) p :=
  D.pressureBetween_shift D.reg_bot bot_le s t p

theorem pressureOn_scale (b) {c : ℝ} (hc : 0 ≤ c) (t p) :
    (D.scale c).pressureOn b (c * t) (p.scale c) = c * D.pressureOn b t p :=
  D.pressureBetween_scale D.reg_bot bot_le hc t p

-- As in the proof of `Degree.pressureAx`.
theorem pressureAxOn (B : L) : PressureAx len (D.pressureOn B) where
  r_bot := len_bot
  r_inf_bot _ := by simp
  r_inf_top _ := by simp
  r_inf_comm x y := by rw [inf_comm]
  r_val x y := by cash only [len_val x y]
  nonneg := D.pressureOn_nonneg B
  swap t p q s := by rw [pressureOn_add, pressureOn_add, penalize_comm]
  merge t a b ha hb x p := by
    rw [← add_assoc, pressureOn_add, pressureOn_add, D.penalize_merge ha hb]
  top t a _ p := by rw [pressureOn_add, penalize_top]
  bot t a ha p := by
    rw [pressureOn_add, D.penalize_bot ha, pressureOn_shift, add_comm, sub_eq_add_neg]
  move t a ha x y p := by
    rw [sub_le_iff_le_add, ← gap_eq]
    apply D.pressureOn_le
    intro z hz hzb
    have h := D.le_pressureOn hz hzb t (one a y + p)
    rw [add_cost, one_cost, max_eq_left ha] at h ⊢
    cash only [h, mul_le_mul_of_nonneg_left (gap_triangle z x y) ha]
  sort_pair t p q := by
    rw [← le_sub_iff_add_le]
    apply D.pressureOn_le
    intro x hx hxb
    rw [le_sub_comm]
    apply D.pressureOn_le
    intro y hy hyb
    have h := D.le_pressureOn (D.reg_inf hx hy) (inf_le_of_left_le hxb) t
      (p.push (fun z => z.1 ⊓ z.2) + q)
    have k := D.le_pressureOn (D.reg_sup hx hy) (sup_le hxb hyb) t
      (p.push (fun z => z.1 ⊔ z.2) + q)
    simp only [add_cost] at h k ⊢
    cash only [h, k, D.supermod hx hy, q.cost_submod x y,
      p.cost_sort Prod.fst Prod.snd x y, congrArg (t * ·) (len_val x y)]

/-- Pressure on b uses only costs on b. -/
theorem pressureOn_congr (t) {q : Penalty L}
    (h : ∀ x, D.reg x → x ≤ b → p.cost x = q.cost x) :
    D.pressureOn b t p = D.pressureOn b t q := by
  apply le_antisymm
  · exact D.pressureOn_le fun x hx hxb => by
      rw [h x hx hxb]
      exact D.le_pressureOn hx hxb t q
  · exact D.pressureOn_le fun x hx hxb => by
      rw [← h x hx hxb]
      exact D.le_pressureOn hx hxb t p

theorem pressureOn_clamp (b t p) :
    D.pressureOn b t (p.push (b ⊓ ·)) = D.pressureOn b t p := by
  refine D.pressureOn_congr _ fun x _ hxb => ?_
  rw [push_cost, Penalty.cost]
  exact p.sum_congr fun _ _ => by simp [gap_eq, ← inf_assoc, inf_eq_left.mpr hxb]

end OAI.NumberTheory.BSD.Degree
