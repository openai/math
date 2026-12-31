module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatEdge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure
import Mathlib.Tactic.LinearCombination

/-!
# Valuations of lattices from normalized states
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {X Y : R.C} {A B : R.Bundle} {f : R.C → ℝ}

namespace IsState

variable (hf : v.IsState f)
include hf

theorem bip (hx : v.IsLocal X) (hy : v.IsLocal Y) :
    f (bip X Y) = f X + f Y :=
  hf.exact (hx.bip hy) (bip.short_inl X Y)

theorem iso (i : IsoA X Y) : f X = f Y := by
  by_cases hx : v.IsLocal X
  · have aux (Z : R.C) (e : IsoA Z X) : f X = f Z + f (⊤ : Sb X).quot :=
      hf.exact hx ⟨e.hom_monic, ExactA.iff_range.mpr (by rw [e.hom_epic.range, Sb.ker_proj]),
        (⊤ : Sb X).proj_epic⟩
    exact add_right_cancel ((aux X (.refl _)).symm.trans (aux Y i.symm))
  rw [hf.off hx, hf.off (fun h => hx (h.of_iso i))]

theorem edge_eq {x y : v.Lat A} (h : x.Edge y X) (k : x.Edge y Y) : f X = f Y :=
  hf.iso (h.unique k).some

theorem reduce (a b : ℝ) (A : R.Bundle) :
    f (v.reduce a b A.obj) = A.rank * width a b := by
  rw [reduce_obj, hf.tensor A (v.isLocal_window ..), hf.window]

theorem chain {x y z : v.Lat A} (h : x.Edge y X) (k : y.Edge z Y)
    {Z} (l : x.Edge z Z) : f Z = f X + f Y := by
  obtain ⟨U, h', k'⟩ := l.split h.le k.le
  rw [hf.edge_eq h h', hf.edge_eq k k']
  exact hf.exact l.isLocal U.short

end IsState

/-- Valuation of lattices from a length function on local objects. -/
def stateValue (f : R.C → ℝ) (x : v.Lat A) : ℝ :=
  f ((0 : v.Lat A).difference (0 ⊔ x)) - f (x.difference (0 ⊔ x))

@[simp] theorem stateValue_zero (f : R.C → ℝ) :
    stateValue f (0 : v.Lat A) = 0 := sub_self _

theorem continuous_stateValue (x : v.Lat A) :
    Continuous fun f => stateValue f x :=
  (continuous_apply _).sub (continuous_apply _)

namespace IsState

variable (hf : v.IsState f) {x y z : v.Lat A}

include hf

theorem value_eq_sub (h : 0 ≤ y) (k : x ≤ y) :
    stateValue f x = f ((0 : v.Lat A).difference y) - f (x.difference y) := by
  have e := Lat.edge_difference (sup_le h k)
  rw [hf.chain (Lat.edge_difference le_sup_left) e (Lat.edge_difference h),
    hf.chain (Lat.edge_difference le_sup_right) e (Lat.edge_difference k),
    add_sub_add_right_eq_sub]
  rfl

theorem value_sub (e : x.Edge y X) : stateValue f y - stateValue f x = f X := by
  have h : 0 ≤ 0 ⊔ y := le_sup_left
  have k : y ≤ 0 ⊔ y := le_sup_right
  rw [hf.value_eq_sub h k, hf.value_eq_sub h (e.le.trans k),
    hf.chain e (Lat.edge_difference k) (Lat.edge_difference (e.le.trans k))]
  ring

theorem value_mono : Monotone (stateValue f : v.Lat A → _) := by
  intro x y h
  rw [← sub_nonneg, hf.value_sub (Lat.edge_difference h)]
  exact hf.nonneg _

theorem value_modular (x y : v.Lat A) :
    stateValue f (x ⊔ y) + stateValue f (x ⊓ y) = stateValue f x + stateValue f y := by
  have e := Lat.edge_difference (le_sup_left (a := x) (b := y))
  linear_combination hf.value_sub e - hf.value_sub e.perspective

theorem value_shift (x : v.Lat A) (a : ℝ) :
    stateValue f (BT.shift x a) = stateValue f x + A.rank * a := by
  have t {b c : ℝ} (h : b ≤ c) :
      stateValue f (BT.shift x c) - stateValue f (BT.shift x b) = A.rank * (c - b) := by
    have e := Lat.Edge.move x b c
    rw [min_eq_left h] at e
    simpa only [hf.reduce, width, max_eq_left (sub_nonneg.mpr h)] using! hf.value_sub e
  rcases le_total a 0 with h | h
  · have u := t h
    rw [BT.shift_zero] at u
    linear_combination -u
  · have u := t h
    rw [BT.shift_zero] at u
    linear_combination u

theorem value_scalar (A : R.Bundle) (a : ℝ) :
    stateValue f (v.scalarLat A a) = A.rank * a := by
  rw [Lat.scalarLat_eq, hf.value_shift, stateValue_zero, zero_add]

theorem value_grow (a b : ℝ) (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) :
    stateValue f (v.grow a b A U) = A.rank * min a b + f U.obj := by
  rw [← hf.value_scalar]
  linear_combination hf.value_sub (Lat.Edge.grow v a b A U)

omit hf in
private theorem connected {L : Type} [SemilatticeSup L] [Zero L] (u w : L → ℝ)
    (h0 : u 0 = w 0) (he : ∀ x y, x ≤ y → u y - u x = w y - w x) (x : L) : u x = w x := by
  linear_combination h0 + he 0 (0 ⊔ x) le_sup_left - he x (0 ⊔ x) le_sup_right

theorem value_changeBase (i : IsoA A.gen B.gen) (h : v.Near B.form (A.form.reframe i))
    (x : v.Lat A) :
    stateValue f (Lat.changeBase i h x) = stateValue f (Lat.changeBase i h 0) + stateValue f x := by
  refine connected (fun x => stateValue f (Lat.changeBase i h x))
    (fun x => stateValue f (Lat.changeBase i h 0) + stateValue f x) (by simp) ?_ x
  intro x y k
  have e := Lat.edge_difference k
  rw [add_sub_add_left_eq_sub, hf.value_sub (e.changeBase i h), hf.value_sub e]

theorem value_act {A B : R.B} (i : IsoA A B) (x : v.Lat (R.asBundle A)) :
    stateValue f (Lat.act i x) = stateValue f x :=
  calc
    _ = stateValue f (Lat.act i 0) + stateValue f x := hf.value_changeBase ..
    _ = _ := by simp

theorem value_bip (x : v.Lat A) (y : v.Lat B) :
    stateValue f (x.bip y) = stateValue f x + stateValue f y := by
  refine connected (L := v.Lat A × v.Lat B) (fun p => stateValue f (p.1.bip p.2))
    (fun p => stateValue f p.1 + stateValue f p.2) ?_ ?_ (x,y)
  · simp [Lat.zero_bip_zero]
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨hac, hbd⟩
    have e := Lat.edge_difference (show a ≤ c from hac)
    have g := Lat.edge_difference (show b ≤ d from hbd)
    rw [hf.value_sub (e.bip g), hf.bip e.isLocal g.isLocal]
    linear_combination -hf.value_sub e - hf.value_sub g

theorem value_tensor (x : v.Lat A) (y : v.Lat B) :
    stateValue f (x.tensor y) = A.rank * stateValue f y + stateValue f x * B.rank := by
  refine connected (L := v.Lat A × v.Lat B) (fun p => stateValue f (p.1.tensor p.2))
    (fun p => A.rank * stateValue f p.2 + stateValue f p.1 * B.rank) ?_ ?_ (x,y)
  · simp [Lat.zero_tensor_zero]
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨hac, hbd⟩
    have e := Lat.edge_difference (show a ≤ c from hac)
    have g := Lat.edge_difference (show b ≤ d from hbd)
    rw [← sub_add_sub_cancel _ (stateValue f (c.tensor b)),
      hf.value_sub (g.tensor_left c), hf.value_sub (e.tensor_right b),
      hf.tensor _ g.isLocal, hf.iso (tBraid (a.difference c) _), hf.tensor _ e.isLocal,
      ← hf.value_sub e, ← hf.value_sub g]
    change A.rank * _ + B.rank * _ = _
    ring

end IsState

theorem stateValue_norm (x : v.Lat A) :
    stateValue v.normState x = Ranked.rk x := by
  have e := Lat.edge_difference (show 0 ≤ 0 ⊔ x from le_sup_left)
  have g := Lat.edge_difference (show x ≤ 0 ⊔ x from le_sup_right)
  rw [stateValue, v.normState_local e.isLocal, v.normState_local g.isLocal,
    ← e.rank_sub, ← g.rank_sub, Lat.rank_zero]
  ring

open MeasureTheory

namespace Eval

variable (e : v.Eval)

/-- Evaluated valuation of a lattice. -/
def value (x : v.Lat A) := stateValue e.len x

theorem continuous_value (x : v.Lat A) : Continuous fun e : v.Eval => e.value x :=
  (continuous_stateValue x).comp (continuous_pi (continuous_len v))

@[simp] theorem value_zero : e.value (0 : v.Lat A) = 0 := stateValue_zero _

theorem value_sub {x y : v.Lat A} (h : x.Edge y X) : e.value y - e.value x = e.len X :=
  e.isState.value_sub h

theorem value_mono : Monotone (e.value : v.Lat A → _) := e.isState.value_mono

theorem value_modular (x y : v.Lat A) :
    e.value (x ⊔ y) + e.value (x ⊓ y) = e.value x + e.value y :=
  e.isState.value_modular x y

theorem value_shift (x : v.Lat A) (a : ℝ) :
    e.value (BT.shift x a) = e.value x + A.rank * a := e.isState.value_shift x a

theorem value_scalar (A : R.Bundle) (a : ℝ) :
    e.value (v.scalarLat A a) = A.rank * a := e.isState.value_scalar A a

theorem value_grow (a b : ℝ) (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) :
    e.value (v.grow a b A U) = A.rank * min a b + e.len U.obj :=
  e.isState.value_grow ..

theorem value_act {A B : R.B} (i : IsoA A B) (x : v.Lat (R.asBundle A)) :
    e.value (Lat.act i x) = e.value x := e.isState.value_act ..

theorem value_bip (x : v.Lat A) (y : v.Lat B) :
    e.value (x.bip y) = e.value x + e.value y := e.isState.value_bip ..

theorem value_tensor (x : v.Lat A) (y : v.Lat B) :
    e.value (x.tensor y) = A.rank * e.value y + e.value x * B.rank :=
  e.isState.value_tensor ..

end Eval

theorem integrable_value (x : v.Lat A) : Integrable (fun e : v.Eval => e.value x) v.law :=
  (v.integrable_len _).sub (v.integrable_len _)

theorem integral_value (x : v.Lat A) :
    (∫ e : v.Eval, e.value x ∂v.law) = Ranked.rk x := by
  rw [← stateValue_norm]
  unfold Eval.value stateValue
  rw [integral_sub (v.integrable_len _) (v.integrable_len _), integral_len_eq_normState,
    integral_len_eq_normState]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
