module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# A subalgebra constraint for the four-dimensional even-signs module
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.EvenSigns

set_option autoImplicit false

abbrev k := ZMod 2
abbrev I := Fin 5

def V : Submodule k (I → k) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' := by
    intro x y hx hy
    simp [Finset.sum_add_distrib, show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy]
  zero_mem' := by simp
  smul_mem' := by
    intro a x hx
    simp [← Finset.mul_sum, show ∑ i, x i = 0 from hx]

theorem sum_eq (x : V) : ∑ i, x.val i = 0 := x.property

theorem bit (a : k) : a = 0 ∨ a = 1 := by fin_cases a; exact .inl rfl; exact .inr rfl

abbrev M := Module.End k V

def act (σ : Equiv.Perm I) : M where
  toFun x := ⟨fun i => x.val (σ.symm i), (σ.symm.sum_comp x.val).trans (sum_eq x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Invariance under permutation conjugation; polynomial identity. -/
structure Constraint (S : Subring M) : Prop where
  symm (σ : Equiv.Perm I) {A} : A ∈ S → ∃ B ∈ S, ∀ x, B (act σ x) = act σ (A x)
  identity {A B C} : A ∈ S → B ∈ S → C ∈ S →
    (A * B - B * A) ^ 2 * C = C * (A * B - B * A) ^ 2

@[simp] theorem act_val (σ : Equiv.Perm I) (x : V) (i : I) :
    (act σ x).val (σ i) = x.val i := congrArg x.val (σ.symm_apply_apply i)

@[simp] theorem act_symm (σ : Equiv.Perm I) (x : V) :
    act σ (act σ.symm x) = x := by ext; simp [act]

theorem act_surjective (σ : Equiv.Perm I) : Function.Surjective (act σ) :=
  fun x => ⟨_, act_symm σ x⟩

def c (i j : I) : V :=
  ⟨fun l => (if i = l then 1 else 0) - (if j = l then 1 else 0),
    show ∑ l, _ = _ by simp [Finset.sum_sub_distrib]⟩

def d (i j : I) : V →ₗ[k] k where
  toFun x := x.val i - x.val j
  map_add' _ _ := by simp [add_sub_add_comm]
  map_smul' _ _ := by simp [mul_sub]

@[simp] theorem act_c (σ : Equiv.Perm I) (i j) :
    act σ (c i j) = c (σ i) (σ j) := by
  ext l
  obtain ⟨l,rfl⟩ := σ.surjective l
  simp only [act_val]; simp [c]

@[simp] theorem d_act (σ : Equiv.Perm I) (i j) (x : V) :
    d (σ i) (σ j) (act σ x) = d i j x := by simp [d]

open Equiv (swap)

theorem double_zero (x : k) : x + x = 0 := by rcases bit x with rfl|rfl <;> rfl

theorem act_swap (i j) (x : V) :
    act (swap i j) x = x - d i j x • c i j := by
  by_cases h : i = j
  · subst j; ext; simp [act,c]
  ext l
  by_cases hi : i = l
  · subst l; simp [act,c,d,Ne.symm h]
  by_cases hj : j = l
  · subst l
    simp [act,c,d,h]
    rw [sub_eq_add_neg,neg_sub,← add_sub_assoc,double_zero,zero_sub]
    exact eq_neg_iff_add_eq_zero.mpr (double_zero _)
  simp [act,c,Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj),hi,hj]

namespace Constraint

variable {S : Subring M} (hs : Constraint S)
include hs

theorem back (σ : Equiv.Perm I) {A} (h : A ∈ S) :
    ∃ B ∈ S, ∀ x, act σ (B x) = A (act σ x) := by
  obtain ⟨B,hB,hb⟩ := hs.symm σ.symm h
  refine ⟨B,hB,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := act_surjective σ.symm x
  rw [hb,act_symm,act_symm]

local notation "u" => c 0 1
local notation "v" => c 2 3
local notation "f" => d 0 1
local notation "g" => d 2 3

-- A pair-vector rank-one operator in S would contradict the identity.
theorem no_rank_one {A} (h : A ∈ S) (ha : ∀ x, A x = f x • u) : False := by
  have aux (σ : Equiv.Perm I) :
      ∃ B ∈ S, ∀ x, B x = d (σ 0) (σ 1) x • c (σ 0) (σ 1) := by
    obtain ⟨B,hB,hb⟩ := hs.symm σ h
    refine ⟨B,hB,fun x => ?_⟩
    obtain ⟨x,rfl⟩ := act_surjective σ x
    rw [hb,ha,map_smul,act_c,d_act]
  obtain ⟨B,hB,hb⟩ := aux (swap 0 2)
  obtain ⟨C,hC,hc⟩ := aux (swap 1 3 * swap 0 2)
  change ∀ x, B x = d 2 1 x • c 2 1 at hb
  change ∀ x, C x = g x • v at hc
  let D := A * B - B * A
  have hD (x : V) : D x = d 2 1 x • u - f x • c 2 1 := by
    simp only [D, LinearMap.sub_apply, Module.End.mul_apply, ha, hb, map_smul,
      show f (c 2 1) = 1 by decide, show d 2 1 u = 1 by decide]
    simp
  have hx : D (c 2 1) = - c 2 1 := by
    rw [hD, show f (c 2 1) = 1 by decide, show d 2 1 (c 2 1) = 0 by decide]; simp
  have e : D (D (C (c 2 1))) = C (D (D (c 2 1))) :=
    DFunLike.congr_fun (by simpa [pow_two] using hs.identity h hB hC) (c 2 1)
  rw [hx, map_neg, hx, neg_neg, hc, show g (c 2 1) = 1 by decide, one_smul, hD] at e
  apply (show (0 : k) ≠ (v).val 3 by decide)
  rw [← e]
  simp [c]

theorem diff {A} (h : A ∈ S) (i j) :
    ∃ B ∈ S, ∀ x,
      B x = -(d i j x • A (c i j)) -
        d i j (A x - d i j x • A (c i j)) • c i j := by
  obtain ⟨C,hC,hc⟩ := hs.symm (swap i j) h
  refine ⟨C - A,S.sub_mem hC h,fun x => ?_⟩
  specialize hc (act (swap i j).symm x)
  rw [act_symm, Equiv.symm_swap,act_swap,act_swap,map_sub,map_smul] at hc
  rw [LinearMap.sub_apply,hc]
  abel

-- Vanishing of disjoint cross coefficient via two successive differences.
theorem cross {A} (h : A ∈ S) : f (A v) = 0 := by
  rcases bit (f (A v)) with e|e
  · exact e
  exfalso
  have f0 : f v = 0 := by decide
  have g0 : g u = 0 := by decide
  let b := g (A u)
  obtain ⟨B,hB,hb⟩ := hs.diff h 0 1
  have bg (x) : g (B x) = -(f x * b) := by simp [hb,g0,b]
  have bv : B v = -u := by simp [hb,f0,e]
  obtain ⟨T,hT,ht⟩ := hs.diff hB 2 3
  replace ht (x) : T x = g x • u - (f x * b) • v := by
    simp [ht,bv,bg,g0]
  -- Move (u,v) to (24,u).
  let σ := swap (3 : I) 4 * (swap 0 2 * swap 1 3)
  obtain ⟨C,hC,hc⟩ := hs.symm σ hT
  have tc : T (c 2 4) = u := by
    rw [ht, show g (c 2 4) = 1 by decide, show f (c 2 4) = 0 by decide]; simp
  have tu : T u = 0 := by rw [ht,g0,show f u = 0 by decide]; simp
  apply hs.no_rank_one (S.mul_mem hT hC)
  intro x
  obtain ⟨x,rfl⟩ := act_surjective σ x
  rw [Module.End.mul_apply,hc,ht x,map_sub (act σ),map_smul,map_smul,act_c,act_c]
  change T (g x • c 2 4 - (f x * b) • u) = d (σ 2) (σ 3) (act σ x) • u
  simp [tu,tc]

theorem cross_more (σ : Equiv.Perm I) {A} (h : A ∈ S) :
    d (σ 0) (σ 1) (A (c (σ 2) (σ 3))) = 0 := by
  obtain ⟨B,hB,hb⟩ := hs.back σ h
  rw [← act_c,← hb,d_act,hs.cross hB]

theorem cross_at (σ : Equiv.Perm I) {A} (h : A ∈ S)
    {i j l m : I} (hi : σ 0 = i) (hj : σ 1 = j) (hl : σ 2 = l) (hm : σ 3 = m) :
    d i j (A (c l m)) = 0 := by
  subst i j l m
  exact hs.cross_more σ h

-- Shape of A u (constant off the pair, even).
omit hs in
theorem shape (x : V) (h : g x = 0) (h' : d 2 4 x = 0) :
    x = x.val 0 • u + x.val 2 • (c 1 4 + v) := by
  have h3 : x.val 3 = x.val 2 := (sub_eq_zero.mp h).symm
  have h4 : x.val 4 = x.val 2 := (sub_eq_zero.mp h').symm
  have s : x.val 0 + x.val 1 + x.val 2 = 0 := by
    simpa [Fin.sum_univ_five,h3,h4,add_assoc,double_zero] using sum_eq x
  ext i
  fin_cases i <;> simp [c,h3,h4]
  apply add_left_cancel (a := x.val 0 + x.val 2)
  rw [double_zero,add_right_comm,s]

-- A product in S tests that constant and forces it to vanish.
theorem eigen {A} (h : A ∈ S) : ∃ t : k, A u = t • u := by
  let a := (A u).val 2
  let t := (A u).val 0
  let σ := swap (0:I) 2 * swap 1 3
  have e : A u = t • u + a • (c 1 4 + v) := by
    have hh : g (A u) = 0 := by apply hs.cross_at σ h <;> rfl
    have hh' : d 2 4 (A u) = 0 := by apply hs.cross_at (swap 3 4 * σ) h <;> rfl
    exact shape _ hh hh'
  have fu : f (A u) = a := by
    conv_lhs => rw [e]
    rw [map_add,map_smul,map_smul,show f u = 0 by decide,
      show f (c 1 4 + v) = 1 by decide]
    simp
  obtain ⟨B,hB,hb⟩ := hs.symm σ h
  specialize hb u
  conv_rhs at hb => rw [e]
  simp only [act_c,map_add,map_smul] at hb
  change B v = t • v + a • (c 3 4 + u) at hb
  have aa := hs.cross (S.mul_mem h hB)
  have end34 : f (A (c 3 4)) = 0 := by
    apply hs.cross_at (swap 2 3 * swap 3 4) h <;> rfl
  simp [Module.End.mul_apply,hb,hs.cross h,fu,end34] at aa
  exact ⟨t,e.trans (by rw [aa]; simp)⟩

theorem eigen_more {A} (h : A ∈ S) (i j : I) (ne : i ≠ j) :
    ∃ t : k, A (c i j) = t • c i j := by
  let τ := swap (0:I) i
  let σ := swap (τ 1) j * τ
  have hτ : i ≠ τ 1 := by
    simpa [τ] using τ.injective.ne (show (0:I) ≠ 1 by decide)
  have eu : act σ u = c i j := by simp [σ,τ,Equiv.swap_apply_of_ne_of_ne hτ ne]
  obtain ⟨B,hB,hb⟩ := hs.back σ h
  obtain ⟨t,e⟩ := hs.eigen hB
  exact ⟨t,by rw [← eu,← hb,e,map_smul]⟩

/-- The constrained subalgebra consists of scalars. -/
theorem scalar {A} (h : A ∈ S) : A = 0 ∨ A = 1 := by
  obtain ⟨t,e⟩ := hs.eigen h
  have key (i : I) : A (c 0 i) = t • c 0 i := by
    by_cases h₀ : 0 = i
    · have : c 0 i = 0 := by ext; simp [c,h₀]
      simp [this]
    by_cases h₁ : 1 = i
    · exact h₁ ▸ e
    obtain ⟨a,ha⟩ := hs.eigen_more h _ _ h₀
    obtain ⟨b,hb⟩ := hs.eigen_more h _ _ h₁
    have : u = c 0 i - c 1 i := by ext; simp [c]
    rw [this,map_sub,ha,hb] at e
    have et : a = t := by
      simpa [c,Ne.symm h₀] using congrArg (fun z : V => z.val 0) e
    rwa [← et]
  have ax (x : V) : A x = t • x := by
    have : x = ∑ i, -x.val i • c 0 i := by
      ext j
      simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
        Pi.smul_apply,c,smul_eq_mul]
      simp [mul_sub,Finset.sum_sub_distrib,sum_eq]
    rw [this,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,key,smul_comm]
  rcases bit t with h'|h'
  · exact .inl (LinearMap.ext fun x => by simp [ax,h'])
  · exact .inr (LinearMap.ext fun x => by simp [ax,h'])

end Constraint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.EvenSigns
