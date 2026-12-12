module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Elementary
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open Function

universe u v
variable {r : ThermalInput} {q s t : GrowthTerm}

instance : Preorder ThermalInput := Preorder.lift fun r => (r.m,r.scale)

theorem WithinBound.up {X : Type u} [HeightBound X] {x : X} (h : WithinBound r x t) {r' : ThermalInput} (hr : r ≤ r') :
    WithinBound r' x t := h.extend hr.2 (t.mono hr.1)

/--
Iteration (DAG style).

Assign a quantity of some type to each node. At each node, assume that given any increased
fuel covering all child quantities, the assigned quantity is affordable. If child heights are
strictly less, every node of affordable height has affordable quantity.
-/
theorem WithinBound.height {I : Type v} {X : I → Type u} [∀ i, HeightBound (X i)]
    (height : I → ℕ) (f : ∀ i, X i) {i : I} (hn : WithinBound r (height i) s)
    (step : ∀ {r'}, r ≤ r' → ∀ i, (∀ j, height j < height i → WithinBound r' (f j) .base) →
      WithinBound r' (f i) t) :
    WithinBound r (f i) (t.chain (t.repeatUp.chain (s.join .base))) := by
  let m := Max.max (s.eval r.m) r.m
  let fee k := Max.max k (t.eval k)
  let cost (n : ℕ) := fee^[n] m
  have cm : Monotone cost := fun _ _ h =>
    monotone_iterate_of_id_le (f := fee) (fun _ => le_max_left ..) h m
  have goal (n) (i) (hi : height i ≤ n) :
      HeightBound.withinBound r.scale (t.eval (cost n)) (f i) := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      refine step (r' := ⟨cost n,r.scale⟩)
        ⟨(le_max_right ..).trans (cm (Nat.zero_le _)), le_rfl⟩ i ?_
      intro j hj
      unfold WithinBound; rw [GrowthTerm.eval]
      refine HeightBound.extend (ih (height j) (hj.trans_le hi) j le_rfl) le_rfl ?_
      apply le_trans _ (cm (hj.trans_le hi))
      unfold cost
      rw [iterate_succ_apply']
      exact le_max_right ..
  unfold WithinBound; simp only [GrowthTerm.eval, comp_apply, id_eq]
  exact goal m i (hn.le.trans (le_max_left ..))

/-- Algebraic operations affordable. Constant throughout, not depending on ThermalInput. -/
class BoundedArithmetic (X : Type u) [Semiring X] [HeightBound X] : Prop where
  add : Cheap (fun p : X × X => p.1 + p.2)
  mul : Cheap (fun p : X × X => p.1 * p.2)

/-- Also inversion. -/
class BoundedInverse (X : Type u) [Inv X] [HeightBound X] : Prop where
  inv : Cheap (fun x : X => x⁻¹)

namespace WithinBound
variable {X : Type u}
section
variable [Semiring X] [HeightBound X] [BoundedArithmetic X] {x y : X}

theorem add (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x+y) ((BoundedArithmetic.add (X := X)).bill.chain (s.join t)) :=
  BoundedArithmetic.add.run (hx.pair hy)

theorem mul (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x*y) ((BoundedArithmetic.mul (X := X)).bill.chain (s.join t)) :=
  BoundedArithmetic.mul.run (hx.pair hy)

theorem powCheap : Cheap (fun p : X × ℕ => p.1 ^ p.2) := by
  apply Cheap.intro
  start_ticket
  intro r p hp
  apply WithinBound.height id (fun n => p.1 ^ n) hp.snd
  intro r' hr n ih
  apply WithinBound.split (n = 0)
  · rintro rfl
    rw [pow_zero]
    exact .fixed
  · intro h
    rw [← Nat.succ_pred_eq_of_ne_zero h, pow_succ]
    exact (ih n.pred (Nat.pred_lt h)).mul (hp.fst.up hr)

theorem pow {n : ℕ} (hx : WithinBound r x s) (hn : WithinBound r n t) :
    WithinBound r (x ^ n) ((powCheap (X := X)).bill.chain (s.join t)) :=
  powCheap.run (hx.pair hn)

/-- Sum bill existence. -/
theorem sumPaid :
    BoundExists fun t => ∀ {r} {I : Type v} {S : Finset I} {f : I → X},
      WithinBound r S.card q → (∀ i ∈ S, WithinBound r (f i) s) → WithinBound r (∑ i ∈ S, f i) t := by
  start_ticket
  intro r I S f hn hf
  let A := {U : Finset I // U ⊆ S}
  apply WithinBound.height (fun U : A => U.1.card) (fun U => ∑ i ∈ U.1, f i) (i := ⟨S, le_rfl⟩) hn
  intro r' hr U ih
  obtain ⟨U,hU⟩ := U
  change WithinBound _ (∑ i ∈ U, _) _
  apply WithinBound.split (U = ∅)
  · rintro rfl
    rw [Finset.sum_empty]
    exact .fixed
  · intro h
    classical
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [← Finset.add_sum_erase _ _ hi]
    exact ((hf i (hU hi)).up hr).add (ih
      ⟨U.erase i, (Finset.erase_subset _ _).trans hU⟩ (Finset.card_erase_lt_of_mem hi))

theorem sum {I : Type v} {S : Finset I} {f : I → X}
    (hc : WithinBound r S.card q) (hf : ∀ i ∈ S, WithinBound r (f i) s) :
    WithinBound r (∑ i ∈ S, f i) (sumPaid.{u,v} (X := X) (q := q) (s := s)).bill :=
  sumPaid.pay hc hf

theorem sumAll {I : Type v} [Fintype I] {f : I → X}
    (hc : WithinBound r (Fintype.card I) q) (hf : ∀ i, WithinBound r (f i) s) :
    WithinBound r (∑ i, f i) (sumPaid.{u,v} (X := X) (q := q) (s := s)).bill :=
  sum hc (fun i _ => hf i)

end

section
variable [CommSemiring X] [HeightBound X] [BoundedArithmetic X]

/-- Product bill existence. -/
theorem prodPaid :
    BoundExists fun t => ∀ {r} {I : Type v} {S : Finset I} {f : I → X},
      WithinBound r S.card q → (∀ i ∈ S, WithinBound r (f i) s) → WithinBound r (∏ i ∈ S, f i) t := by
  start_ticket
  intro r I S f hn hf
  let A := {U : Finset I // U ⊆ S}
  apply WithinBound.height (fun U : A => U.1.card) (fun U => ∏ i ∈ U.1, f i) (i := ⟨S, le_rfl⟩) hn
  intro r' hr U ih
  obtain ⟨U,hU⟩ := U
  change WithinBound _ (∏ i ∈ U, _) _
  apply WithinBound.split (U = ∅)
  · rintro rfl
    rw [Finset.prod_empty]
    exact .fixed
  · intro h
    classical
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [← Finset.mul_prod_erase _ _ hi]
    exact ((hf i (hU hi)).up hr).mul (ih
      ⟨U.erase i, (Finset.erase_subset _ _).trans hU⟩ (Finset.card_erase_lt_of_mem hi))

theorem prod {I : Type v} {S : Finset I} {f : I → X}
    (hc : WithinBound r S.card q) (hf : ∀ i ∈ S, WithinBound r (f i) s) :
    WithinBound r (∏ i ∈ S, f i) (prodPaid.{u,v} (X := X) (q := q) (s := s)).bill :=
  prodPaid.pay hc hf

theorem prodAll {I : Type v} [Fintype I] {f : I → X}
    (hc : WithinBound r (Fintype.card I) q) (hf : ∀ i, WithinBound r (f i) s) :
    WithinBound r (∏ i, f i) (prodPaid.{u,v} (X := X) (q := q) (s := s)).bill :=
  prod hc (fun i _ => hf i)

end

theorem inv [Inv X] [HeightBound X] [BoundedInverse X] {x : X} (hx : WithinBound r x t) :
    WithinBound r x⁻¹ ((BoundedInverse.inv (X := X)).bill.chain t) :=
  BoundedInverse.inv.run hx

section
variable [Ring X] [HeightBound X] [BoundedArithmetic X] {x y : X}

theorem negCheap : Cheap (fun x : X => -x) := by
  apply Cheap.intro; start_ticket; intro r x hx
  rw [← neg_one_mul x]
  exact WithinBound.fixed.mul hx

theorem neg (hx : WithinBound r x t) :
    WithinBound r (-x) ((negCheap (X := X)).bill.chain t) :=
  negCheap.run hx

theorem subCheap : Cheap (fun p : X × X => p.1 - p.2) := by
  apply Cheap.intro; start_ticket; intro r x hx
  rw [sub_eq_add_neg]
  exact hx.fst.add hx.snd.neg

theorem sub (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x-y) ((subCheap (X := X)).bill.chain (s.join t)) :=
  subCheap.run (hx.pair hy)

end

section
variable [Semiring X] [HeightBound X] [BoundedArithmetic X]

theorem castNatCheap : Cheap (fun n : ℕ => (n : X)) := by
  apply Cheap.intro; start_ticket; intro r n hn
  have he : (n : X) = ∑ _i ∈ Finset.range n, (1 : X) := by simp
  rw [he]
  apply WithinBound.sum
  · rw [Finset.card_range]; exact hn
  intro _ _; exact .fixed

theorem castNat {n : ℕ} (hn : WithinBound r n t) :
    WithinBound r (n : X) ((castNatCheap (X := X)).bill.chain t) :=
  castNatCheap.run hn

end

section
variable [Ring X] [HeightBound X] [BoundedArithmetic X]

theorem castIntCheap : Cheap (fun z : ℤ => (z : X)) := by
  apply Cheap.intro; start_ticket; intro r z hz
  apply WithinBound.split (0 ≤ z)
  · intro h
    rw [← Int.natAbs_of_nonneg h, Int.cast_natCast]
    exact hz.natAbs.castNat
  · intro h
    rw [show z = -(z.natAbs : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
    exact hz.natAbs.castNat.neg

theorem castInt {z : ℤ} (h : WithinBound r z t) :
    WithinBound r (z : X) ((castIntCheap (X := X)).bill.chain t) :=
  castIntCheap.run h

end
end WithinBound

instance : BoundedArithmetic ℕ where
  add := by
    apply Cheap.intro; start_ticket; intro _ _ h; exact h.fst.natAdd h.snd
  mul := by
    apply Cheap.intro; start_ticket; intro _ _ h; exact h.fst.natMul h.snd

instance : BoundedArithmetic ℤ where
  add := by
    apply Cheap.intro; start_ticket; intro _ _ h
    exact (h.fst.natAbs.add h.snd.natAbs).smaller (Int.natAbs_add_le ..)
  mul := by
    apply Cheap.intro; start_ticket; intro _ _ h
    exact (h.fst.natAbs.mul h.snd.natAbs).smaller (Int.natAbs_mul ..).le
