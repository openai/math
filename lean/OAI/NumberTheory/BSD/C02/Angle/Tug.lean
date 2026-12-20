module
public import OAI.NumberTheory.BSD.C02.Chime.API

import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open RankCircuits (Cp)
open Filter Bell

variable {p : Nat.Primes} {α β : Type}

@[expose] public section

abbrev Toll (p : Nat.Primes) (α : Type) := Bell p (α → Cp p)

namespace FastToll
/- Scoped shortcuts for the instance-heavy calculations. -/
scoped instance (priority := 2000) : CommRing (α → Cp p) := inferInstance
scoped instance (priority := 2000) : Algebra (Cp p) (α → Cp p) := inferInstance

scoped instance (priority := 2000) : CommMonoid (Toll p α) := inferInstance
scoped instance (priority := 2000) : PartialOrder (Toll p α) := inferInstance
scoped instance (priority := 2000) : IsOrderedMonoid (Toll p α) := inferInstance

end FastToll

open scoped FastToll

/-- Purchasing relative to a base. -/
def Buys (x y : Toll p α) (c : ℝ) : Prop :=
  x * y ≤ x * cash c

namespace Buys

variable {x y z : Toll p α} {a b : ℝ}

lemma le (h : Buys x y a) : x * y ≤ x * cash a := h

lemma mono (h : Buys x y a) (e : a ≤ b) : Buys x y b :=
  h.le.trans (mul_le_mul_right (cash_le e) _)

lemma zero (h : x.Absorbs y) : Buys x y 0 := by rw [Buys,cash_zero,mul_one]; exact h

lemma right (h : Buys x y a) (z : Toll p α) : Buys (z*x) y a := by
  rw [Buys, mul_assoc, mul_assoc]; exact mul_le_mul_right h.le _

lemma left (h : Buys x y a) (z : Toll p α) : Buys (x*z) y a :=
  mul_comm z x ▸ h.right z

lemma trans (h : Buys x y a) (pos : 1 ≤ y) (i : Buys y z b) :
    Buys x z (a+b) := by
  rw [Buys, cash_add, ← mul_assoc]
  exact (mul_le_mul_left (le_mul_of_one_le_right' pos) _).trans
    ((i.right _).le.trans (mul_le_mul_left h.le _))

lemma join (h : Buys x y a) (i : Buys x z b) : Buys x (y*z) (a+b) := by
  rw [Buys, cash_add, ← mul_assoc, ← mul_assoc]
  exact (i.left _).le.trans (mul_le_mul_left h.le _)

lemma prod {ι : Type*} {s : Finset ι} {y : ι → Toll p α} {a : ι → ℝ}
    (h : ∀ i ∈ s, Buys x (y i) (a i)) :
    Buys x (∏ i ∈ s, y i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Buys]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact .join (h i (Finset.mem_insert_self ..)) (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

lemma pull (h : Buys x y a) (f : β → α) :
    Buys (Bell.pull p f x) (Bell.pull p f y) a := by
  rw [Buys, ← pull_cash p f, ← map_mul, ← map_mul]
  exact (Bell.pull p f).monotone' h.le

end Buys

lemma absorbs_pull {x y : Toll p α} (h : x.Absorbs y) (f : β → α) :
    (pull p f x).Absorbs (pull p f y) := h.send _

lemma absorbs_factor {ι : Type*} [Fintype ι] {x : ι → Toll p α} (i : ι)
    {y : Toll p α} (h : (x i).Absorbs y) :
    (∏ j, x j).Absorbs y := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact h.mul_left _

lemma buys_factor {ι : Type*} [Fintype ι] {x : ι → Toll p α} (i : ι)
    {y : Toll p α} {c} (h : Buys (x i) y c) :
    Buys (∏ j, x j) y c := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact h.right _

def sideBy (x : Toll p α) (y : Toll p β) : Toll p (α × β) :=
  pull p Prod.fst x * pull p Prod.snd y

lemma sideBy_left (x z : Toll p α) (y : Toll p β) :
    sideBy (x*z) y = sideBy x y * pull p Prod.fst z := by
  rw [sideBy, sideBy, map_mul, mul_right_comm]

lemma sideBy_right (x : Toll p α) (y z : Toll p β) :
    sideBy x (y*z) = sideBy x y * pull p Prod.snd z := by
  rw [sideBy, sideBy, map_mul, mul_assoc]

end

open scoped FastToll

namespace Tug

variable {ι : Type} [Fintype ι] {Z : ι → Type}

private lemma rho_core (s t : ℝ) :
    rho (scene.core s) (scene.core t) = |s-t| := by
  simp [rho, Site.dist_prod₂, RankCircuits.Scene.core, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- A family of records on the core. -/
@[expose] public def wires (p : Nat.Primes) (x : ∀ i, α → Z i) (t : ι → ℝ) :
    Toll p α :=
  ∏ i, record p (x i) (scene.core (t i))

private lemma wires_mix (p : Nat.Primes) (x : ∀ i, α → Z i)
    (t : ι → ℝ) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    Mix b (wires p x 0) (wires p x t) (wires p x (fun i => b * t i)) := by
  refine Mix.prod (fun i _ => mix_record _ _ ?_)
  constructor
  · rw [rho_core, rho_core, Pi.zero_apply, zero_sub, zero_sub,
      abs_neg, abs_neg, abs_mul, abs_of_nonneg hb.1]
  · rw [rho_core, rho_core, Pi.zero_apply,
      show b*t i - t i = (1-b) * (0-t i) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hb.2)]

public lemma wires_pos (p : Nat.Primes) [Finite α]
    (x : ∀ i, α → Z i) (t : ι → ℝ) : 1 ≤ wires p x t :=
  Finset.one_le_prod fun _ _ => one_le_record _ _ _

section
variable [Chime.API] [Finite α]

public lemma safe_wires {B : Toll p α} (h : B.Safe)
    (x : ∀ i, α → Z i) (t : ι → ℝ) :
    (B * wires p x t).Safe :=
  h.grow (Upper.prod (fun _ _ => upper_record ..)) (wires_pos ..)

@[expose] public def moveBound (x : ∀ i, α → Z i) (t : ι → ℝ) : ℝ :=
  ∑ i, |t i| * RankCircuits.Config.rangeLog (x i)

private lemma move {B : Toll p α} {x : ∀ i, α → Z i}
    (h : B.Absorbs (wires p x 0)) (t : ι → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Buys B (wires p x (fun i => b*t i)) (b * moveBound x t) := by
  have bd : wires p x (fun i => b*t i) ≤ wires p x 0 * cash (b * moveBound x t) := by
    rw [moveBound, Finset.mul_sum, cash_sum, wires, wires, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    simpa only [rho_core, zero_sub, abs_neg, abs_mul, abs_of_nonneg hb,
      mul_assoc, Pi.zero_apply] using
        record_move p (x i) (scene.core 0) (scene.core (b*t i))
  apply (mul_le_mul_right bd B).trans
  rw [← mul_assoc]
  exact mul_le_mul_left h.le _

end

variable [∀ i, AddCommGroup (Z i)]

@[expose] public def fuse (y : ∀ i, α → Z i) (x : ∀ i, β → Z i) (i) (z : α × β) :=
  x i z.2 + y i z.1

variable [Finite α] [Finite β]
variable {A : Toll p α} {B : Toll p β}
variable {y : ∀ i, α → Z i} {x : ∀ i, β → Z i}

private lemma swap (y : ∀ i, α → Z i) (x : ∀ i, β → Z i) (t : ι → ℝ) :
    sideBy A (B * wires p x t) * wires p (fuse y x) t =
      sideBy (A * wires p y t) (B * wires p x t) := by
  rw [sideBy_right, mul_assoc, sideBy_left, sideBy_right, mul_assoc]
  congr 1
  simp only [wires, map_prod, ← Finset.prod_mul_distrib, pull_record]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← record_pair, ← record_pair]
  refine record_congr _ _ fun a b => ?_
  simp only [fuse, Function.comp_apply, Prod.mk.injEq]
  exact and_congr_right fun h => by rw [h, add_right_inj]

private lemma absorbs_fused (hy : A.Absorbs (wires p y 0))
    (hx : B.Absorbs (wires p x 0)) :
    sideBy A B * wires p (fuse y x) 0 = sideBy A B := by
  simpa only [hy.eq (wires_pos ..), hx.eq (wires_pos ..)] using
    (swap (A := A) (B := B) y x 0)

/-- Increment lower bound for adding records of sums of symbols.
The full moves are `t`; `b` is an auxiliary fraction (to be
taken to zero, after taking packet clock limits). -/
public theorem bound [Chime.API] [Nonempty α] [Nonempty β]
    (M : Market p) (hA : A.Safe) (hB : B.Safe)
    (hy : A.Absorbs (wires p y 0)) (hx : B.Absorbs (wires p x 0))
    (t : ι → ℝ) {b : ℝ} (hb : b ∈ Set.Ioc 0 1) :
    M.cost A + M.cost B +
      (M.cost (A * wires p y (fun i => b*t i)) - M.cost A) / b ≤
      M.cost (sideBy A B * wires p (fuse y x) t) + b * moveBound x t := by
  let u i := b*t i
  let B' := B * wires p x u
  have hb' : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2⟩
  have safe : B'.Safe := safe_wires hB x _
  have side : (sideBy A B').Safe := hA.times safe
  have convex := M.convex (safe_wires side _ _) (safe_wires side _ _)
    (safe_wires side _ _) hb' ((Mix.refl _).mul (wires_mix p (fuse y x) t hb'))
  have zero := absorbs_fused (B := B') hy (hx.mul_right _)
  rw [zero, swap] at convex
  rw [sideBy, M.cost_times (safe_wires hA _ _) safe] at convex
  rw [show M.cost (sideBy A B') = _ from M.cost_times hA safe] at convex
  apply le_trans (b := M.cost (sideBy A B' * wires p (fuse y x) t))
  · have mono : M.cost B ≤ M.cost B' :=
      M.mono hB safe (le_mul_of_one_le_right' (wires_pos ..))
    cash only [convex, mono, hb.1]
  · have safe' : (sideBy A B).Safe := hA.times hB
    apply M.cost_bound (safe_wires side _ _) (safe_wires safe' _ _)
    rw [sideBy_right, mul_right_comm]
    exact ((((move hx t hb'.1).pull Prod.snd).right _).left _).le

end Tug

end OAI.NumberTheory.BSD.C02.Angle
