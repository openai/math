module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Rational comparison box. -/
structure QBox (A E : Type) where
  C : Type
  [fin : Fintype C]
  s : C → ℝ
  col : C → A → E → ℚ

attribute [instance] QBox.fin

namespace QBox
open scoped Classical

variable {A B E F : Type}

/-- Present one column at score r. -/
def Has (x : QBox A E) (v : A → E → ℚ) (r : ℝ) : Prop :=
  ∃ b : x.C → ℚ, (∀ c, b c ≠ 0 → r ≤ x.s c) ∧
    ∀ a i, v a i = ∑ c, b c * x.col c a i

/-- All columns at a given score. -/
def Spreads (x : QBox A E) (r : ℝ) : Prop := ∀ v, x.Has v r

/-- All columns at some score. -/
def Good (x : QBox A E) : Prop := ∃ r, x.Spreads r

instance : Preorder (QBox A E) where
  le x y := ∀ ⦃v r⦄, x.Has v r → y.Has v r
  le_refl _ _ _ h := h
  le_trans _ _ _ h g _ _ k := g (h k)

@[instance_reducible] def shift (x : QBox A E) (r : ℝ) : QBox A E :=
  { x with s := fun c => x.s c + r }

@[instance_reducible] def perm (x : QBox A E) (e : A ≃ B) : QBox B E :=
  { x with col := fun c b => x.col c (e.symm b) }

@[instance_reducible] def mix (x : QBox A E) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) : QBox B E :=
  { x with col := fun c b i => g (fun a => x.col c a i) b }

@[instance_reducible] def relabel (x : QBox A E) (e : E ≃ F) : QBox A F :=
  { x with col := fun c a j => x.col c a (e.symm j) }

@[instance_reducible] def prod (x : QBox A E) (y : QBox B F) : QBox (A × B) (E × F) where
  C := x.C × y.C
  s p := x.s p.1 + y.s p.2
  col p ab ij := x.col p.1 ab.1 ij.1 * y.col p.2 ab.2 ij.2

def delta (a : A) (i : E) : A → E → ℚ :=
  fun a' i' => if a' = a ∧ i' = i then 1 else 0

@[instance_reducible] def units (A E : Type) [Fintype A] [Fintype E] : QBox A E where
  C := A × E
  s _ := 0
  col p := delta p.1 p.2

@[instance_reducible] def stack (I : Type) [Fintype I] (x : I → QBox A E) : QBox (I × A) E where
  C := Σ i, (x i).C
  s p := (x p.1).s p.2
  col p ia j := if ia.1 = p.1 then (x p.1).col p.2 ia.2 j else 0

@[instance_reducible] def concat (x y : QBox A E) : QBox A E where
  C := x.C ⊕ y.C
  s := Sum.elim x.s y.s
  col := Sum.elim x.col y.col

variable {x y : QBox A E} {v : A → E → ℚ} {r s : ℝ}

theorem Has.down (h : x.Has v r) (hs : s ≤ r) : x.Has v s := by
  obtain ⟨b, hb, hv⟩ := h
  exact ⟨b, fun c hc => hs.trans (hb c hc), hv⟩

theorem column (x : QBox A E) (c : x.C) : x.Has (x.col c) (x.s c) :=
  ⟨fun d => if d = c then 1 else 0, by simp, by simp⟩

theorem Has.mono (h : x.Has v r) (e : x ≤ y) : y.Has v r := e h

theorem column_le (h : x ≤ y) (c : x.C) : y.Has (x.col c) (x.s c) :=
  (x.column c).mono h

theorem has_linear {I : Type} [Fintype I] (v : I → A → E → ℚ) (w : I → ℚ)
    (s : I → ℝ) (h : ∀ i, x.Has (v i) (s i))
    (hw : ∀ i, w i ≠ 0 → r ≤ s i) :
    x.Has (fun a j => ∑ i, w i * v i a j) r := by
  choose b hb hv using h
  refine ⟨fun c => ∑ i, w i * b i c, fun c hc => ?_, fun a j => ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact (hw i (left_ne_zero_of_mul hi)).trans (hb i c (right_ne_zero_of_mul hi))
  · simp_rw [hv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

theorem le_of_columns (h : ∀ c, y.Has (x.col c) (x.s c)) : x ≤ y := by
  rintro v r ⟨b, hb, hv⟩
  rw [funext (fun a => funext (hv a))]
  exact has_linear _ _ _ h hb

theorem Spreads.down (h : x.Spreads r) (hs : s ≤ r) : x.Spreads s :=
  fun v => (h v).down hs

theorem Spreads.mono (h : x.Spreads r) (e : x ≤ y) : y.Spreads r :=
  fun v => (h v).mono e

theorem Good.mono (h : x.Good) (e : x ≤ y) : y.Good :=
  h.imp fun _ g => g.mono e

theorem Has.shift (h : x.Has v r) (t : ℝ) :
    (x.shift t).Has v (r + t) := by
  obtain ⟨b, hb, hv⟩ := h
  exact ⟨b, fun c hc => add_le_add_left (hb c hc) t, hv⟩

theorem Spreads.shift (h : x.Spreads r) (t : ℝ) :
    (x.shift t).Spreads (r + t) := fun v => (h v).shift t

theorem Good.shift (h : x.Good) (t : ℝ) : (x.shift t).Good := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.shift t⟩

theorem spreads_units (A E : Type) [Fintype A] [Fintype E] :
    (units A E).Spreads 0 := by
  intro v
  refine ⟨fun p => v p.1 p.2, fun _ _ => le_rfl, fun a i => ?_⟩
  simp [units, delta, Fintype.sum_prod_type, ite_and]

theorem good_units (A E : Type) [Fintype A] [Fintype E] :
    (units A E).Good := ⟨_, spreads_units A E⟩

theorem spreads_shift_units (A E : Type) [Fintype A] [Fintype E] (r : ℝ) :
    ((units A E).shift r).Spreads r := by simpa using (spreads_units A E).shift r

theorem spreads_iff_units [Fintype A] [Fintype E] :
    x.Spreads r ↔ (units A E).shift r ≤ x :=
  ⟨fun h => le_of_columns fun _ => (h _).down (zero_add r).le,
    (spreads_shift_units A E r).mono⟩

theorem spreads_of_delta [Finite A] [Finite E] (h : ∀ a i, x.Has (delta a i) r) :
    x.Spreads r := by
  let := Fintype.ofFinite A; let := Fintype.ofFinite E
  exact spreads_iff_units.mpr (le_of_columns fun c => (h ..).down (zero_add r).le)

theorem units_bound (x : QBox A E) [Fintype A] [Fintype E] (h : x.Good) :
    ∃ r s, (units A E).shift r ≤ x ∧ x ≤ (units A E).shift s := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := (Set.finite_range x.s).bddAbove
  exact ⟨r, s, spreads_iff_units.mp hr, le_of_columns fun c =>
    (spreads_shift_units ..).down (hs (Set.mem_range_self c))⟩

theorem Has.prod {y : QBox B F} {w : B → F → ℚ} (hx : x.Has v r) (hy : y.Has w s) :
    (x.prod y).Has (fun ab ij => v ab.1 ij.1 * w ab.2 ij.2) (r+s) := by
  obtain ⟨b, hb, hv⟩ := hx
  obtain ⟨c, hc, hw⟩ := hy
  refine ⟨fun p => b p.1 * c p.2, fun p h => ?_, fun ab ij => ?_⟩
  · exact add_le_add (hb _ (left_ne_zero_of_mul h)) (hc _ (right_ne_zero_of_mul h))
  · beta_reduce; rw [hv, hw, Finset.sum_mul_sum]
    dsimp only [QBox.prod]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem Spreads.prod [Finite A] [Finite B] [Finite E] [Finite F]
    {y : QBox B F} (hx : x.Spreads r) (hy : y.Spreads s) :
    (x.prod y).Spreads (r+s) := by
  refine spreads_of_delta ?_
  rintro ⟨a,b⟩ ⟨i,j⟩
  convert (hx (delta a i)).prod (hy (delta b j)) using 1
  funext ⟨a',b'⟩ ⟨i',j'⟩
  simp [delta]; grind

theorem Good.prod [Finite A] [Finite B] [Finite E] [Finite F]
    {y : QBox B F} (hx : x.Good) (hy : y.Good) : (x.prod y).Good := by
  obtain ⟨r, hx⟩ := hx
  obtain ⟨s, hy⟩ := hy
  exact ⟨_, hx.prod hy⟩

theorem Has.perm (h : x.Has v r) (e : A ≃ B) :
    (x.perm e).Has (fun b => v (e.symm b)) r := by
  obtain ⟨c, hc, hv⟩ := h
  exact ⟨c, hc, fun b i => hv _ i⟩

theorem Spreads.perm (h : x.Spreads r) (e : A ≃ B) : (x.perm e).Spreads r := by
  intro v
  simpa using (h (fun a => v (e a))).perm e

theorem Good.perm (h : x.Good) (e : A ≃ B) : (x.perm e).Good :=
  h.imp fun _ g => g.perm e

theorem Has.relabel (h : x.Has v r) (e : E ≃ F) :
    (x.relabel e).Has (fun a j => v a (e.symm j)) r := by
  obtain ⟨c, hc, hv⟩ := h
  exact ⟨c, hc, fun a _ => hv a _⟩

theorem Spreads.relabel (h : x.Spreads r) (e : E ≃ F) : (x.relabel e).Spreads r := by
  intro v
  simpa using (h (fun a i => v a (e i))).relabel e

theorem Good.relabel (h : x.Good) (e : E ≃ F) : (x.relabel e).Good :=
  h.imp fun _ g => g.relabel e

theorem Has.mix (h : x.Has v r) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) :
    (x.mix g).Has (fun b i => g (fun a => v a i) b) r := by
  obtain ⟨c, hc, hv⟩ := h
  refine ⟨c, hc, fun b i => ?_⟩
  have H : (fun a => v a i) = ∑ d, c d • (fun a => x.col d a i) := by
    funext a; simp [hv]
  simp [QBox.mix, H]

theorem Spreads.mix (h : x.Spreads r) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) :
    (x.mix g).Spreads r := by
  intro v
  simpa using (h (fun a i => g.symm (fun b => v b i) a)).mix g

theorem Good.mix (h : x.Good) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) : (x.mix g).Good :=
  h.imp fun _ k => k.mix g

theorem le_concat_left (x y : QBox A E) : x ≤ x.concat y :=
  le_of_columns fun c => (x.concat y).column (Sum.inl c)

theorem le_concat_right (x y : QBox A E) : y ≤ x.concat y :=
  le_of_columns fun c => (x.concat y).column (Sum.inr c)

theorem concat_le {z : QBox A E} (hx : x ≤ z) (hy : y ≤ z) : x.concat y ≤ z :=
  le_of_columns <| by
    rintro (c|c)
    · exact column_le hx c
    · exact column_le hy c

theorem Good.concat (h : x.Good) (y : QBox A E) : (x.concat y).Good :=
  h.mono (le_concat_left _ _)

theorem has_stack {I : Type} [Fintype I] {x : I → QBox A E}
    {v : I × A → E → ℚ} (h : ∀ i, (x i).Has (fun a => v (i,a)) r) :
    (stack I x).Has v r := by
  choose c hc hv using h
  refine ⟨fun p => c p.1 p.2, fun p => hc _ _, ?_⟩
  rintro ⟨i,a⟩ j
  simp [stack, Fintype.sum_sigma, hv]

theorem spreads_stack {I : Type} [Fintype I] {x : I → QBox A E}
    (h : ∀ i, (x i).Spreads r) : (stack I x).Spreads r :=
  fun _ => has_stack fun i => h i _

theorem good_stack {I : Type} [Fintype I] {x : I → QBox A E}
    (h : ∀ i, (x i).Good) : (stack I x).Good := by
  choose r hr using h
  obtain ⟨s, hs⟩ := (Set.finite_range r).bddBelow
  exact ⟨s, spreads_stack fun i => (hr i).down (hs (Set.mem_range_self i))⟩

end QBox
end OAI.NumberTheory.BSD.RADCOM
