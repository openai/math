module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Fare.Convex
import OAI.NumberTheory.Langlands.Tensor.Calc

/-!
# Single-hot prices
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

variable {K X Y α β : Type} [Field K]

/-- Point with score. -/
abbrev Point := ℂ × ℝ

namespace Tape

variable [Fintype α]

/-- Single-hot format: bit leg per point indicates if selected. -/
def hotFmt (q : α → X) : Format X α where
  eqAt x i j := ∀ k, x = q k → (i=k ↔ j=k)
  equiv _ := ⟨fun _ _ _ => .rfl, fun h k e => (h k e).symm,
    fun h h' k e => (h k e).trans (h' k e)⟩
  sep {i j} h := (h _ j rfl).mpr rfl
  finite := (Set.finite_range q).subset (by
    rintro x ⟨i,j,h⟩
    obtain ⟨k,e,_⟩ := not_forall.mp h |>.imp (fun k => Classical.not_imp.mp)
    exact ⟨k,e.symm⟩)

lemma hot_valid (q : α → X) (σ : α → ℝ) :
    (hotFmt q).LocalSum σ := by
  refine (sum_valid (A := hotFmt q) (f := fun i k => if k=i then σ i else 0)
    (fun i => .site (q i) (fun k j h => if_congr (h i rfl) rfl rfl))
    Finset.univ).congr ?_
  simp

def hot (q : α → X × ℝ) : Tape X α where
  fmt := hotFmt (fun i => (q i).1)
  score i := (q i).2
  valid := hot_valid ..

@[simp]
lemma hot_score (q : α → X × ℝ) (i) :
    (hot q).score i = (q i).2 := rfl

@[simp]
lemma hot_eqAt (q : α → X × ℝ) (x i j) :
    (hot q).fmt.eqAt x i j ↔ ∀ k, x = (q k).1 → (i=k ↔ j=k) := Iff.rfl

lemma hot_eqAt' (q : α → X × ℝ) (x i j) :
    (hot q).fmt.eqAt x i j ↔ (x = (q i).1 ∨ x = (q j).1 → i=j) := by
  constructor
  · rintro h (h'|h')
    · exact ((h i h').mp rfl).symm
    · exact (h j h').mpr rfl
  · intro h k e
    constructor
    · rintro rfl; exact (h (.inl e)).symm
    · rintro rfl; exact h (.inr e)

@[simp]
lemma map_hot (q : α → X × ℝ) (f : X → Y) :
    (hot q).map f = hot (fun i => (f (q i).1, (q i).2)) := by
  refine ext (fun y i j => ?_) (fun _ => rfl)
  exact ⟨fun h k e => h _ e.symm k rfl, fun h x e k e' =>
    h k (by rw [← e, e'])⟩

lemma hot_bool (q : Bool → X × ℝ) :
    hot q = line (q false).1 (q true).1 (fun i => (q i).2) := by
  refine ext (fun x i j => ?_) (fun _ => rfl)
  rw [hot_eqAt', line_eqAt]
  cases i <;> cases j <;> simp [or_comm]

end Tape

namespace Fare

variable (p : Fare K) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

def W (q : α → Point) : ℝ := p.cost (.hot q)

lemma W_translate (q : α → Point) (v : Point) :
    p.W (fun i => v + q i) = p.W q + v.2 := by
  unfold W
  rw [← p.cost_translate (.hot q) v.1, ← p.cost_bump, Tape.map_hot]
  congr 1
  exact Tape.ext (fun _ _ _ => Iff.rfl) (fun _ => add_comm ..)

lemma W_convex (q r s : α → Point) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (hs : ∀ i, s i = a • q i + b • r i) :
    p.W s ≤ a * p.W q + b * p.W r := by
  let T (q : α → Point) := Tape.hot (fun i => (i,(q i).2))
  have hh := p.toll_joint (T q) (T r) (T s) (fun _ => 1)
    (fun i => (q i).1) (fun i => (r i).1) (fun i => (s i).1)
    ha hb h rfl rfl (fun i => congrArg Prod.fst (hs i))
      (fun i => congrArg Prod.snd (hs i))
  simp only [T, Tape.map_hot, Prod.mk.eta] at hh
  exact hh

/-- We may select points with repetitions. For each point add a tag
placeable there, then retain blank tag when cold, any valid copy
index when hot. -/
lemma W_comp (q : β → Point) (f : α → β) :
    p.W (q ∘ f) ≤ p.W q := by
  let x i := (q i).1
  let T i := Tape.thread (x i) (x i) (Option α)
  let U := (Tape.hot q).prod (.pi T)
  have c : p.cost U = p.W q := by simp [U, T, p.cost_prod, p.cost_pi, p.cost_thread, W]

  let g (a : α) := (f a, fun i => if f a=i then some a else none)
  let z (i : β) (j : β × (β → Option α)) : ℝ :=
    if (if j.1=i then ∃ a, j.2 i = some a ∧ f a=i else j.2 i = none) then 0 else 1
  have hz i j : 0 ≤ z i j := by unfold z; split_ifs <;> norm_num
  have tag (i j k) (h : U.fmt.eqAt (x i) j k) : j.2 i = k.2 i :=
    (Tape.line_eqAt ..).mp (h.2 i) (.inl rfl)
  rw [← c]
  refine p.cost_face _ _ g (fun j => ∑ i, z i j)
    (Tape.sum_valid (f := z) ?_ _) (fun j => Finset.sum_nonneg (fun _ _ => hz _ j))
    ?_ ?_ ?_
  · intro i
    refine .site (x i) (fun j k h => ?_)
    simp only [z, tag i j k h, h.1 i rfl]
  · rintro ⟨j,t⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hz _ _)]
    simp only [Finset.mem_univ, true_implies, z, ite_eq_left_iff, one_ne_zero,
      imp_false, not_not]
    constructor
    · intro h
      obtain ⟨a,e,rfl⟩ := (ite_eq_left rfl).mp (h j)
      refine ⟨a, Prod.ext rfl (funext fun i => ?_)⟩
      by_cases hi : f a = i
      · subst i; simp [g,e]
      · simpa [g,hi] using ((ite_eq_right hi).mp (h i)).symm
    · rintro ⟨a,ha⟩ i
      cases ha
      by_cases hi : f a = i <;> simp [hi]
  · intro u a b h k e
    have h' := tag (f k) _ _ (e ▸ h)
    have iff (a) : (g a).2 (f k) = some k ↔ a=k := by by_cases e' : a=k <;> simp [g,e']
    rw [← iff, ← iff, h']
  · intro a
    simp [U, T, Tape.thread, g]

lemma W_select (q : α → Point) (r : β → Point) (f : α → β)
    (h : ∀ i, q i = r (f i)) : p.W q ≤ p.W r := by
  have : q = r ∘ f := funext h
  rw [this]
  exact p.W_comp ..

end Fare

def edge (H : Point) : Bool → Point
  | false => 0
  | true => H

def square (H V : Point) : Bool × Bool → Point :=
  fun i => edge H i.1 + edge V i.2

namespace Fare

variable (p : Fare K)

def L (H : Point) : ℝ := p.W (edge H)

lemma L_soft (H : Point) :
    (p.L H : WithBot ℝ) =
      soft ‖H.1‖ (fun i => ↑(edge H i).2) := by
  rw [L, W, Tape.hot_bool, p.cost_line]
  simp [edge]

lemma L_smul (H : Point) {c : ℝ} (hc : 0 < c) :
    p.L (c • H) = c * p.L H := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_mul, L_soft, L_soft, ← soft_scale hc]
  congr 1
  · rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg hc.le]
  · funext i
    cases i <;> simp [edge]

lemma L_log (H : Point) (h : 0 < ‖H.1‖) :
    p.L H = ‖H.1‖ * Real.log (1 + Real.exp (H.2/‖H.1‖)) := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_mul, L_soft, soft_pos h,
    finsum_eq_sum_of_fintype, Fintype.sum_bool]
  rw [add_comm]
  simp [mass, edge, ← WithBot.coe_mul, div_eq_inv_mul]
  rw [wlog_pos_arg (by positivity), WithBot.coe_mul]

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
