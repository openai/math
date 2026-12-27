module
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed atomic laws of finite support

The finite-support counterpart of a signed measure is simply a linear
combination of point masses. It's convenient to keep them bundled (rather
than repeatedly spelling out sums); no integrability hypotheses needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open scoped Classical
open Finset hiding val

variable {X Y ι : Type*}

def finiteLawSpace (X : Type*) : Submodule ℝ ((X → ℝ) →ₗ[ℝ] ℝ) where
  carrier := {E | ∃ s : Finset X, ∀ f g : X → ℝ, (∀ x ∈ s, f x = g x) → E f = E g}
  zero_mem' := ⟨∅, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro E F ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s ∪ t, fun _ _ h => congrArg₂ (· + ·)
      (hs _ _ fun _ hx => h _ (mem_union_left _ hx))
      (ht _ _ fun _ hx => h _ (mem_union_right _ hx))⟩
  smul_mem' := by
    rintro r E ⟨s,hs⟩
    exact ⟨s, fun _ _ h => congrArg (r * ·) (hs _ _ h)⟩

/-- Signed measure of finite support as a linear functional on functions. -/
def FiniteLaw (X : Type*) : Type _ := finiteLawSpace X

namespace FiniteLaw

def eval (E : FiniteLaw X) : (X → ℝ) → ℝ := E.1

instance : CoeFun (FiniteLaw X) (fun _ => (X → ℝ) → ℝ) := ⟨eval⟩

instance : AddCommGroup (FiniteLaw X) := inferInstanceAs (AddCommGroup (finiteLawSpace X))
instance : Module ℝ (FiniteLaw X) := inferInstanceAs (Module ℝ (finiteLawSpace X))

@[ext] lemma ext {E F : FiniteLaw X} (h : ∀ f, E f = F f) : E = F :=
  Subtype.ext (LinearMap.ext h)

variable (E F : FiniteLaw X) (f g : X → ℝ)

@[simp] lemma zero_apply : (0 : FiniteLaw X) f = 0 := rfl

@[simp] lemma add_apply : (E + F) f = E f + F f := rfl

@[simp] lemma neg_apply : (-E) f = -E f := rfl

@[simp] lemma sub_apply : (E - F) f = E f - F f := rfl

@[simp] lemma smul_apply (r : ℝ) : (r • E) f = r * E f := rfl

@[simp] lemma sum_apply (s : Finset ι) (E : ι → FiniteLaw X) :
    (∑ i ∈ s, E i) f = ∑ i ∈ s, E i f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, add_apply, ih, sum_insert hi]

lemma eval_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : E f = E g :=
  congrArg _ (funext h)

@[simp] lemma eval_zero : E (fun _ => 0) = 0 := map_zero E.1

lemma eval_add : E (fun x => f x + g x) = E f + E g := map_add E.1 ..

lemma eval_sub : E (fun x => f x - g x) = E f - E g := map_sub E.1 ..

lemma eval_neg : E (fun x => -f x) = -E f := map_neg E.1 ..

lemma eval_const_mul (c : ℝ) : E (fun x => c * f x) = c * E f := map_smul E.1 c f

lemma eval_mul_const (c : ℝ) : E (fun x => f x * c) = E f * c := by
  simpa only [mul_comm c] using E.eval_const_mul f c

lemma eval_div (c : ℝ) : E (fun x => f x / c) = E f / c := by
  simp_rw [div_eq_mul_inv, eval_mul_const]

lemma eval_sum (s : Finset ι) (φ : ι → X → ℝ) :
    E (fun x => ∑ i ∈ s, φ i x) = ∑ i ∈ s, E (φ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi, eval_add, ih]

lemma eval_const (c : ℝ) : E (fun _ => c) = E (fun _ => 1) * c := by
  simpa using E.eval_mul_const (fun _ => 1) c

def On (s : Finset X) : Prop :=
  ∀ ⦃f g : X → ℝ⦄, (∀ x ∈ s, f x = g x) → E f = E g

lemma finite : ∃ s, E.On s := E.2

lemma On.mono {E : FiniteLaw X} {s t : Finset X} (hs : E.On s) (h : s ⊆ t) :
    E.On t := fun _ _ he => hs fun _ hx => he _ (h hx)

lemma finite₂ : ∃ s, E.On s ∧ F.On s := by
  obtain ⟨s,hs⟩ := E.finite
  obtain ⟨t,ht⟩ := F.finite
  exact ⟨s ∪ t, hs.mono subset_union_left, ht.mono subset_union_right⟩

def weight (x : X) : ℝ := E fun y => if x = y then 1 else 0

lemma On.eval {E : FiniteLaw X} {s : Finset X} (h : E.On s) (f : X → ℝ) :
    E f = ∑ x ∈ s, E.weight x * f x := by
  let δ (x y : X) := if x = y then (1 : ℝ) else 0
  calc
    E f = E (fun y => ∑ x ∈ s, δ x y * f x) := h fun y hy => by simp [δ, hy]
    _ = _ := by rw [eval_sum]; exact sum_congr rfl fun _ _ => E.eval_mul_const ..

lemma swap (F : FiniteLaw Y) (g : X → Y → ℝ) :
    E (fun x => F (fun y => g x y)) = F (fun y => E (fun x => g x y)) := by
  obtain ⟨s,hs⟩ := E.finite
  simp_rw [hs.eval, eval_sum, eval_const_mul]

def atom (x : X) : FiniteLaw X :=
  ⟨{ toFun := fun f => f x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
    {x}, fun _ _ h => h _ (mem_singleton_self _)⟩

@[simp] lemma atom_apply (x : X) : atom x f = f x := rfl

lemma exists_bind (F : X → FiniteLaw Y) :
    ∃ G : FiniteLaw Y, ∀ f, G f = E (fun x => F x f) := by
  obtain ⟨s,hs⟩ := E.finite
  refine ⟨∑ x ∈ s, E.weight x • F x, fun f => ?_⟩
  rw [hs.eval]
  simp

def bind (F : X → FiniteLaw Y) : FiniteLaw Y :=
  (E.exists_bind F).choose

@[simp] lemma bind_apply (F : X → FiniteLaw Y) (f : Y → ℝ) :
    E.bind F f = E (fun x => F x f) := (E.exists_bind F).choose_spec f

def map (φ : X → Y) : FiniteLaw Y := E.bind fun x => atom (φ x)

@[simp] lemma map_apply (φ : X → Y) (f : Y → ℝ) :
    E.map φ f = E (fun x => f (φ x)) := by simp [map]

lemma map_map {Z : Type*} (φ : X → Y) (ψ : Y → Z) :
    (E.map φ).map ψ = E.map fun x => ψ (φ x) := by ext; simp

def prod (F : FiniteLaw Y) : FiniteLaw (X × Y) :=
  E.bind fun x => F.map (Prod.mk x)

@[simp] lemma prod_apply (F : FiniteLaw Y) (f : X × Y → ℝ) :
    E.prod F f = E (fun x => F (fun y => f (x,y))) := by simp [prod]

def reweight (φ : X → ℝ) : FiniteLaw X := E.bind fun x => φ x • atom x

@[simp] lemma reweight_apply (φ : X → ℝ) : E.reweight φ f = E (fun x => φ x * f x) := by
  simp [reweight]

lemma ext_tail [PartialOrder X] [DecidableLE X] {E F : FiniteLaw X}
    (h : ∀ a, E (fun x => if a ≤ x then 1 else 0) = F (fun x => if a ≤ x then 1 else 0)) :
    E = F := by
  let G := E - F
  obtain ⟨s,hs⟩ := G.finite
  have hz : ∀ x ∈ s, G.weight x = 0 := by
    by_contra! hn
    obtain ⟨a,ha⟩ := (s.filter (fun x => G.weight x ≠ 0)).exists_maximal (by
      obtain ⟨x,hx⟩ := hn
      exact ⟨x, mem_filter.mpr hx⟩)
    obtain ⟨has,hne⟩ := mem_filter.mp ha.1
    apply hne
    calc
      _ = G (fun x => if a ≤ x then 1 else 0) := by
        rw [hs.eval, sum_eq_single_of_mem a has]
        · simp
        · intro y hy hne
          split
          · next h =>
              by_cases hw : G.weight y = 0
              · simp [hw]
              · exact (hne ((ha.2 (mem_filter.mpr ⟨hy,hw⟩) h).antisymm h)).elim
          · simp
      _ = 0 := by simp [G,h]
  suffices G = 0 from sub_eq_zero.mp this
  ext f
  rw [hs.eval, zero_apply]
  exact sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]

section Compare

private lemma via_successive (s : Finset ℝ) (P : ℝ → Prop) (Q : Prop)
    (h0 : ∀ a, (∀ x ∈ s, a ≤ x) → P a)
    (hs : ∀ a b, a < b → (∀ x ∈ s, x ≤ a ∨ b ≤ x) → P a → P b)
    (hf : ∀ a, (∀ x ∈ s, x ≤ a) → P a → Q) : Q := by
  classical
  by_cases h : s.Nonempty
  · have hn : (s.filter P).Nonempty :=
      ⟨_, mem_filter.mpr ⟨s.min'_mem h, h0 _ (fun x hx => s.min'_le x hx)⟩⟩
    let a := (s.filter P).max' hn
    have ha : P a := (mem_filter.mp (max'_mem _ hn)).2
    refine hf a ?_ ha
    by_contra! hn
    let t := s.filter (fun x => a < x)
    have ht : t.Nonempty := by
      obtain ⟨x,hx⟩ := hn
      exact ⟨_, mem_filter.mpr hx⟩
    let b := t.min' ht
    obtain ⟨hb,hab⟩ := mem_filter.mp (t.min'_mem ht)
    apply hab.not_ge
    exact le_max' _ _ (mem_filter.mpr ⟨hb, hs a b hab
      (fun x hx => or_iff_not_imp_left.mpr fun hx' => t.min'_le _ (mem_filter.mpr ⟨hx,not_le.mp hx'⟩)) ha⟩)
  · exact hf 0 (fun _ hx => (h ⟨_,hx⟩).elim) (h0 _ fun _ hx => (h ⟨_,hx⟩).elim)

variable {E F : FiniteLaw ℝ}

lemma tail_compare' {f : ℝ → ℝ}
    (hm : ∀ a, E (fun _ => f a) ≤ F (fun _ => f a))
    (ht : ∀ b, E (fun x => if b ≤ x then 1 else 0) ≤ F (fun x => if b ≤ x then 1 else 0))
    (hf : Monotone f) : E f ≤ F f := by
  obtain ⟨s,hs,hs'⟩ := E.finite₂ F
  let g a x := f (min a x)
  apply via_successive s (fun a => E (g a) ≤ F (g a))
  · intro a ha
    have hg : ∀ x ∈ s, g a x = f a := fun x hx => congrArg f (min_eq_left (ha x hx))
    rw [hs hg, hs' hg]
    exact hm _
  · intro a b hab he ha
    have hg : ∀ x ∈ s, g b x = g a x + (f b - f a) * (if b ≤ x then 1 else 0) := by
      intro x hx
      rcases he x hx with h|h
      · simp [g, min_eq_right h, min_eq_right (h.trans hab.le), (h.trans_lt hab).not_ge]
      · simp only [g,min_eq_left h,min_eq_left (hab.le.trans h),_root_.ite_eq_left h]; ring
    rw [hs hg, hs' hg, eval_add, eval_add, eval_const_mul, eval_const_mul]
    exact add_le_add ha (mul_le_mul_of_nonneg_left (ht b) (sub_nonneg.mpr (hf hab.le)))
  · intro a ha hp
    have hg : ∀ x ∈ s, f x = g a x := fun x hx => congrArg f (min_eq_right (ha x hx)).symm
    rw [hs hg, hs' hg]
    exact hp

lemma tail_compare {f : ℝ → ℝ}
    (hm : E (fun _ => 1) = F (fun _ => 1))
    (ht : ∀ b, E (fun x => if b ≤ x then 1 else 0) ≤ F (fun x => if b ≤ x then 1 else 0))
    (hf : Monotone f) : E f ≤ F f := by
  refine tail_compare' (fun a => ?_) ht hf
  rw [E.eval_const, F.eval_const, hm]

lemma call_compare {f : ℝ → ℝ}
    (hm : ∀ a, E (fun _ => f a) ≤ F (fun _ => f a))
    (ht : ∀ a, E (fun x => max (x - a) 0) ≤ F (fun x => max (x - a) 0))
    (hf : Monotone f)
    (hv : ∀ a b c, a < b → b < c → (f b-f a)/(b-a) ≤ (f c-f b)/(c-b)) :
    E f ≤ F f := by
  obtain ⟨s,hs,hs'⟩ := E.finite₂ F
  let g (a r x : ℝ) := f (min a x) + r * max (x-a) 0
  apply via_successive s (fun a => ∃ r, E (g a r) ≤ F (g a r) ∧ ∀ b, a < b → r ≤ (f b-f a)/(b-a))
  · intro a ha
    refine ⟨0, ?_, fun _ h => div_nonneg (sub_nonneg.mpr (hf h.le)) (sub_nonneg.mpr h.le)⟩
    have hg : ∀ x ∈ s, g a 0 x = f a := fun x hx => by simp [g,min_eq_left (ha x hx)]
    rw [hs hg,hs' hg]
    exact hm _
  · rintro a b hab he ⟨r,ha,hr⟩
    let t := (f b-f a)/(b-a)
    refine ⟨t, ?_, fun c hc => hv a b c hab hc⟩
    have hg : ∀ x ∈ s, g b t x = g a r x + (t-r) * max (x-a) 0 := by
      intro x hx
      rcases he x hx with h|h
      · simp [g,min_eq_right h,min_eq_right (h.trans hab.le),
          max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hab.le))]
      · simp only [g,min_eq_left h,min_eq_left (hab.le.trans h),
          max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr (hab.le.trans h))]
        have h' : t * (b-a) = f b-f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
        linarith only [h']
    rw [hs hg,hs' hg,E.eval_add,F.eval_add,E.eval_const_mul,F.eval_const_mul]
    exact add_le_add ha (mul_le_mul_of_nonneg_left (ht a) (sub_nonneg.mpr (hr b hab)))
  · rintro a ha ⟨r,h,_⟩
    have hg : ∀ x ∈ s, f x = g a r x := fun x hx => by
      simp [g,min_eq_right (ha x hx),max_eq_right (sub_nonpos.mpr (ha x hx))]
    rw [hs hg,hs' hg]
    exact h

/-- Calls for all strikes already imply comparison of total masses. -/
lemma mass_le_of_call
    (ht : ∀ a, E (fun x => max (x - a) 0) ≤ F (fun x => max (x - a) 0)) :
    E (fun _ => 1) ≤ F (fun _ => 1) := by
  obtain ⟨s,hs,hs'⟩ := E.finite₂ F
  by_contra! h
  let b := (E (fun x => x) - F (fun x => x)) / (E (fun _ => 1) - F (fun _ => 1))
  let a := (insert (b - 1) s).min' (insert_nonempty ..)
  have hab : a < b :=
    lt_of_le_of_lt (min'_le _ _ (mem_insert_self ..)) (sub_lt_self _ one_pos)
  have he : ∀ x ∈ s, max (x - a) 0 = x - a :=
    fun x hx => max_eq_left (sub_nonneg.mpr (min'_le _ _ (mem_insert_of_mem hx)))
  have hi := ht a
  rw [hs he,hs' he,E.eval_sub,F.eval_sub,E.eval_const,F.eval_const] at hi
  have hh := (lt_div_iff₀ (sub_pos.mpr h)).mp hab
  linarith only [hi,hh]

lemma call_compare_nonneg {f : ℝ → ℝ}
    (ht : ∀ a, E (fun x => max (x - a) 0) ≤ F (fun x => max (x - a) 0))
    (hn : ∀ a, 0 ≤ f a) (hf : Monotone f)
    (hv : ∀ a b c, a < b → b < c → (f b-f a)/(b-a) ≤ (f c-f b)/(c-b)) :
    E f ≤ F f := by
  refine call_compare (fun a => ?_) ht hf hv
  rw [E.eval_const,F.eval_const]
  exact mul_le_mul_of_nonneg_right (mass_le_of_call ht) (hn a)

end Compare

lemma ext_of_map_inj {E F : FiniteLaw X} {s : Finset X} {f : X → Y}
    (he : E.On s) (hf : F.On s)
    (hi : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) (h : E.map f = F.map f) : E = F := by
  ext g
  let k (y : Y) := if p : ∃ x ∈ s, f x = y then g p.choose else 0
  have hk : ∀ x ∈ s, g x = k (f x) := by
    intro x hx
    have p : ∃ z ∈ s, f z = f x := ⟨x,hx,rfl⟩
    simp only [k,_root_.dite_eq_left p, hi _ p.choose_spec.1 _ hx p.choose_spec.2]
  rw [he hk,hf hk,← map_apply E f k,← map_apply F f k,h]

lemma ext_combo {E F : FiniteLaw (ℝ × ℝ)}
    (h : ∀ c : ℝ, 0 < c → E.map (fun z => z.1 + c*z.2) = F.map (fun z => z.1 + c*z.2)) :
    E = F := by
  obtain ⟨s,hs,hs'⟩ := E.finite₂ F
  let f (x y : ℝ × ℝ) := (y.1 - x.1)/(x.2 - y.2)
  let t := insert (0:ℝ) (s.biUnion (fun x => s.image (f x)))
  let c := t.max' (insert_nonempty ..) + 1
  have hc : ∀ a ∈ t, a < c := fun _ ha => lt_of_le_of_lt (le_max' _ _ ha) (lt_add_one _)
  apply ext_of_map_inj hs hs' _ (h c (hc 0 (mem_insert_self ..)))
  intro x hx y hy he
  change x.1 + c*x.2 = y.1 + c*y.2 at he
  have h₂ : x.2 = y.2 := by
    by_contra hn
    apply (hc (f x y) (mem_insert_of_mem (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩))).ne
    exact (div_eq_iff (sub_ne_zero.mpr hn)).mpr (by linarith only [he])
  rw [h₂] at he
  exact Prod.ext (add_right_cancel he) h₂

end FiniteLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
