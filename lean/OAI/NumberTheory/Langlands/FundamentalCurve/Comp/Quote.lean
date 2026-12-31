module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.Fee
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
public import OAI.NumberTheory.Langlands.SatTensor

/-!
# Quoted prices
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit

variable {R : Arith} {I : Type*}

structure Quote (A : R.Bundle) (X : I → A.Cut) (p : I → ℝ) : Prop where
  rational (i) : A.Rational (X i)
  bound : ∃ c, ∀ i, charge A (X i) ≤ c + p i * rk (X i)

namespace Quote
variable {A B : R.Bundle} {X : I → A.Cut} {p q : I → ℝ}

lemma fixed {x} (h : A.Rational x) : Quote A (fun _ : I => x) 0 :=
  ⟨fun _ => h, _, fun _ => (by simp only [Pi.zero_apply,zero_mul,add_zero]; exact le_rfl)⟩

lemma reindex {J : Type*} (h : Quote A X p) (f : J → I) :
    Quote A (X ∘ f) (p ∘ f) :=
  ⟨fun _ => h.rational _,h.bound.imp fun _ w _ => w _⟩

lemma nn (h : Quote A X p) :
    ∃ c, 0 ≤ c ∧ ∀ i, charge A (X i) ≤ c + p i * rk (X i) := by
  obtain ⟨c,w⟩ := h.bound
  exact ⟨_,le_max_left _ c,fun i => (w i).trans (add_le_add (le_max_right ..) le_rfl)⟩

lemma charge_tensor {x y} (h : A.Rational x) (k : B.Rational y) :
    charge (A.tensor B) (x.tensor y) = charge A x * rk y + charge B y * rk x := by
  rw [charge,Arith.Bundle.d_tensor h k,charge,charge,h.d_eq,k.d_eq,
    ← EReal.coe_mul,← EReal.coe_mul, ← EReal.coe_add,
    EReal.toReal_coe,EReal.toReal_coe,EReal.toReal_coe,
    neg_mul,neg_mul,← neg_add]
  rfl

lemma tensor [Coherent R] {Y} (h : Quote A X p) (k : Quote B Y q) :
    Quote (A.tensor B) (fun i => (X i).tensor (Y i)) (p+q) := by
  obtain ⟨c,n,w⟩ := h.nn
  obtain ⟨d,m,z⟩ := k.nn
  refine ⟨fun i => (h.rational i).tensor (k.rational i),
    c*rk (⊤ : B.Cut) + d*rk (⊤ : A.Cut), fun i => ?_⟩
  rw [charge_tensor (h.rational i) (k.rational i),Sb.tensor_eq_inf,
    Sb.rk_cyl_inf,Pi.add_apply]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (w i) (rk_nonneg (Y i)))
    (mul_le_mul_of_nonneg_right (z i) (rk_nonneg (X i)))) ?_
  linear_combination (mul_le_mul_of_nonneg_left (rk_mono (show X i ≤ ⊤ from le_top)) m)
    + (mul_le_mul_of_nonneg_left (rk_mono (show Y i ≤ ⊤ from le_top)) n)

end Quote

variable (A B : R.Bundle)

/-- Generic amplification which also preserves the specialization
and pricing facts we need. -/
structure Carries (f : RankHom A.Cut B.Cut) : Prop where
  quoted {I : Type} {X p} : Quote A (I:=I) X p → Quote B (f ∘ X) p
  loc (v : R.Place) (s : Arith.Specialization v) [s.Good] (l d) :
    ∃ g : RankHom (Sb (v.reduce l d A.obj)) (Sb (v.reduce l d B.obj)),
      ∀ x, s.sp l d B (f x) = g (s.sp l d A x)

variable {A B} in
lemma Carries.rational {f} (h : Carries A B f) {x} (k : A.Rational x) :
    B.Rational (f x) := (h.quoted (Quote.fixed k)).rational ()

variable {A B} in
lemma Carries.shift {f} (h : Carries A B f) {v : R.Place}
    {s : Arith.Specialization v} [s.Good] {l d x y}
    (k : s.sp l d A x ≤ s.sp l d A y) : s.sp l d B (f x) ≤ s.sp l d B (f y) := by
  obtain ⟨g,w⟩ := h.loc v s l d
  rw [w,w]
  exact g.monotone k

variable [Coherent R]

def ambL : RankHom A.Cut (A.tensor B).Cut :=
  (Sb.pair ..).leftHom

def ambR : RankHom B.Cut (A.tensor B).Cut :=
  (Sb.pair ..).rightHom

lemma ambL_eq (x) : ambL A B x = x.tensor ⊤ :=
  (Sb.tensor_top ..).symm
lemma ambR_eq (y) : ambR A B y = Sb.tensor ⊤ y :=
  (Sb.top_tensor ..).symm

lemma amb_inf (x y) : ambL A B x ⊓ ambR A B y = x.tensor y :=
  (x.tensor_eq_inf y).symm

lemma amb_rk (x y) : rk (ambL A B x ⊓ ambR A B y) = rk x * rk y :=
  (Sb.pair ..).rk_inf x y

lemma carries_L : Carries _ _ (ambL A B) where
  quoted h := by
    simpa only [Function.comp_def,ambL_eq,add_zero] using
      h.tensor (Quote.fixed B.rational_top)
  loc v s _ l d := ⟨v.lftHom l d A B, fun x => by
    rw [ambL_eq]; exact s.sp_lft ..⟩

lemma carries_R : Carries _ _ (ambR A B) where
  quoted h := by
    simpa only [Function.comp_def,ambR_eq,zero_add] using
      (Quote.fixed A.rational_top).tensor h
  loc v s _ l d := ⟨v.rgtHom l d A B, fun x => by
    rw [ambR_eq]; exact s.sp_rgt ..⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
