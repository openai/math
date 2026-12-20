module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Step
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

namespace Market

def bound (a C : ℝ) := 2*a*C
def slope (a C : ℝ) := C * (8*bound a C + 3)
def side (a C : ℝ) := 1 + 16 * (1 + bound a C)

local notation "A" => (none,true)
local notation "B" => (none,false)

structure State (m : Menu) (P : Lot → Time → Prop) (K a C : ℝ)
    (l : Lot) (t : Time) : Prop extends Ur m P K l t where
  cap : t A ≤ a
  safe : t B ≤ t A
  fourth (r) : l.fourth (test r) ≤ bound (t A) (slope a C)

private structure Main (m : Menu) (P : Lot → Time → Prop) (K a C : ℝ)
    (l : Lot) (t : Time) : Prop extends State m P K a C l t where
  second (i r) : l.gram i i (test r) (test r) ≤ bound (t A) C

variable {m : Menu} {P : Lot → Time → Prop} {K a C : ℝ} {l : Lot} {t : Time}

theorem bound_mono {x y} (h : x ≤ y) (hn : 0 ≤ C) : bound x C ≤ bound y C :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hn

theorem bound_nonneg (ha : 0 < a) (hn : 0 ≤ C) : 0 ≤ bound a C := by
  unfold bound
  positivity

theorem slope_nonneg (ha : 0 < a) (hn : 0 ≤ C) : 0 ≤ slope a C := by
  have := bound_nonneg ha hn
  unfold slope
  positivity

private def cost (f : Axis → ℝ) :=
  4 + f (test 0) * f (test 0) + f (test 1) * f (test 1) + f (test 2) * f (test 2)

private theorem cost_pos (f : Axis → ℝ) : 0 ≤ cost f :=
  add_nonneg (add_nonneg (add_nonneg (by norm_num)
    (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem cost_bound (f : Axis → ℝ) (r) : |coord f r| ≤ cost f := by
  have h' (k : Dir) : |2 * f (test k)| ≤ f (test k) * f (test k) + 1 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (f (test k)+1)],
                 by linarith [sq_nonneg (f (test k)-1)]⟩
  have h0 := abs_le.mp (h' 0)
  have h1 := abs_le.mp (h' 1)
  have h2 := abs_le.mp (h' 2)
  refine abs_le.mpr ?_
  unfold cost
  fin_cases r <;> simp [coord0, coord1, coord2] <;> constructor <;> linarith

private def prob (b : l.ι → Bool) (i : Bool) :=
  l.avg (fun o => if (none,b o) = ((none : Mode),i) then 1 else 0)

private theorem active (v : l.Valid) {D d : ℝ} (dn : 0 ≤ D)
    (gm : ∀ r, l.gram true true (test r) (test r) ≤ D)
    (large : 1 + 16 * (1 + D) ≤ K) (hd : d ≤ 1) :
    ∃ b, (∀ o, b o = true → ∀ r, |l.c r o| ≤ K-d) ∧
      1/2 ≤ prob b true ∧ prob b true ≤ 1 ∧ prob b false ≤ prob b true := by
  let f (o : l.ι) (x : Axis) := l.g true x o
  let z := 16 * (1 + D)
  have zp : 0 < z := by unfold z; positivity
  let b (o) := decide (cost (f o) ≤ z)
  refine ⟨b, fun o ho r => ?_, ?_⟩
  · simp only [b, decide_eq_true_eq] at ho
    exact (cost_bound (f o) r).trans (ho.trans (by unfold z; linarith))
  have sum : prob b true + prob b false = 1 := by
    unfold prob
    rw [← Lot.avg_add]
    exact (Lot.avg_congr fun o => show _ = 1 by cases b o <;> simp).trans (v.const 1)
  have hi : prob b true ≤ 1 := by
    unfold prob
    refine le_trans ?_ (v.const 1).le
    exact v.mono fun _ => by split <;> simp
  have lo : prob b false ≤ 1/2 := by
    refine le_of_mul_le_mul_left ?_ zp
    unfold prob
    rw [← Lot.avg_mul]
    calc
      _ ≤ l.avg (fun o => cost (f o)) := v.mono fun o => by
        by_cases h : cost (f o) ≤ z
        · simpa [b, h] using cost_pos (f o)
        · simpa [b, h] using le_of_not_ge h
      _ ≤ 4+D+D+D := by
        unfold cost
        rw [Lot.avg_add, Lot.avg_add, Lot.avg_add, v.const]
        exact add_le_add (add_le_add (add_le_add le_rfl (gm 0)) (gm 1)) (gm 2)
      _ ≤ _ := by unfold z; linarith
  exact ⟨by linarith, hi, by linarith⟩

private theorem bound_grow {x y p} (hn : 0 ≤ C) (hy : x + p/2 ≤ y) :
    bound x C + p*C ≤ bound y C := by
  calc
    _ = bound (x+p/2) C := by unfold bound; ring
    _ ≤ _ := bound_mono hy hn

private theorem Main.grow (u : Main m P K a C l t)
    (hop : m.Open P) (hm : m.Valid) {δ} (hb : m.Bounds C δ)
    (ha : 0 < a) (hn : 0 ≤ C) (large : side a C ≤ K)
    {d q} (size : Size m d q) (hd : d ≤ 1) (room : t A + d ≤ a) :
    ∃ l' t', Main m P K a C l' t' ∧ t A + (q:ℝ)^4/2 ≤ t' A := by
  have gm (i r) := (u.second i r).trans (bound_mono u.cap hn)
  obtain ⟨b, inside, lo, hi, bias⟩ :=
    active u.valid (bound_nonneg ha hn) (gm true) large hd
  obtain ⟨l',u',adds⟩ := u.step hm hop size none b (fun o h r _ => inside o h r)
  let t' := l.pay t (fun o => (none,b o)) q
  have pos : 0 ≤ (q:ℝ)^4 := by positivity
  have gain : t A + (q:ℝ)^4/2 ≤ t' A := by
    rw [div_eq_mul_one_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left lo pos)
  refine ⟨l', t', ⟨⟨u', ?_, ?_, ?_⟩, ?_⟩, gain⟩
  · exact (add_le_add le_rfl ((mul_le_of_le_one_right pos hi).trans size.small)).trans room
  · exact add_le_add u.safe (mul_le_mul_of_nonneg_left bias pos)
  · intro r
    refine (adds.fourth u.valid hm _ (fun _ => hb.upper _ _ _) (fun _ => size.vertical _ _)).trans ?_
    refine le_trans (add_le_add (u.fourth r) ?_) (bound_grow (slope_nonneg ha hn) gain)
    rw [slope, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (gm false _) (by norm_num)) le_rfl) (mul_nonneg pos hn)
  · intro i r
    rw [adds.gram hm]
    refine le_trans (add_le_add (u.second i r) ?_) (bound_grow hn gain)
    exact mul_le_mul_of_nonneg_left
      ((u.valid.mono fun _ => hb.upper _ _ _).trans (u.valid.const C).le) pos

theorem reach
    (hop : m.Open P) (hm : m.Valid) {δ} (hb : m.Bounds C δ)
    (ha : 0 < a) (hn : 0 ≤ C) (large : side a C ≤ K) (hK : 0 ≤ K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l t, State m P K a C l t ∧ a - ε ≤ t A := by
  have ne : ∃ l t, Main m P K a C l t := by
    obtain ⟨l,u,w⟩ := start hop hK
    refine ⟨l, 0, ⟨u, ha.le, le_rfl, fun r => by simp [w, bound]⟩, ?_⟩
    intros; simp [u.gram, bill, bound]
  obtain ⟨q, size⟩ := small m (lt_min he zero_lt_one)
  have pos : 0 < (q:ℝ)^4/2 := by have := size.pos; positivity
  obtain ⟨l,t,s,top⟩ := best _ ne (fun _ t => t A) (fun _ _ h => h.cap) pos
  refine ⟨l,t,s.toState, ?_⟩
  by_contra! h
  obtain ⟨l',t',s',gain⟩ := s.grow hop hm hb ha hn large size (min_le_right ..)
    (by linarith [min_le_left ε 1])
  exact (top l' t' s').not_ge gain

end Market
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
