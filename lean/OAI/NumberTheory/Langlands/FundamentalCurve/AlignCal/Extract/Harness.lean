module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extraction
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract.Stitch
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-! # Wiring harness on both sides of calibration -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract

open Entangle Matrix

variable {α I : Type}

def pm (d : Fin 2) : ℝ := if d = 0 then 1 else -1

def posA : Key I → Port I
  | .inl (i,d) => (d,0,i)
  | .inr (i,d) => (d,1,i)

lemma posA_inj : Function.Injective (@posA I) := by
  rintro (⟨i,d⟩|⟨i,d⟩) (⟨j,c⟩|⟨j,c⟩) <;> simp [posA] <;> aesop

def posB : Knob I ⊕ Knob I → Port I
  | .inl (i,d,_) => (d,0,i)
  | .inr (i,d,_) => (d,1,i)

private lemma posB_inj :
    Function.Injective (fun i => (@posB I i, (Sum.elim id id i).2.2)) := by
  rintro (⟨i,d,s⟩|⟨i,d,s⟩) (⟨j,c,t⟩|⟨j,c,t⟩) <;> simp [posB] <;> aesop

variable [DecidableEq I]

structure Harness (α I : Type) where
  L : Finset I
  R : Finset I
  sc : α → ℝ
  tag : α → Key I

namespace Harness

open Probability.Langlands

variable (h : Harness α I)

def a : Key I → ℝ
  | .inl (i,_) => if i ∈ h.L then 1 else 0
  | .inr (i,d) => if i ∈ h.R then pm d else 0

def b : Knob I ⊕ Knob I → ℝ
  | .inl (i,_,_) => if i ∈ h.L then 1/2 else 0
  | .inr (i,d,t) => if i ∈ h.R then -(bipolar t * pm d)/4 else 0

private lemma a_bound (k) : h.a k ^ 2 ≤ 1 := by
  rcases k with (⟨i,d⟩|⟨i,d⟩)
  all_goals simp [a, pm]
  all_goals split_ifs <;> norm_num

private lemma b_bound (k) : h.b k ^ 2 ≤ 1/2 := by
  rcases k with (⟨i,d,t⟩|⟨i,d,t⟩)
  all_goals simp [b, pm, div_pow]
  all_goals split_ifs <;> norm_num [div_pow]

private lemma b_rat (k) : ∃ q : ℚ, h.b k = q := by
  rcases k with (⟨i,d,t⟩|⟨i,d,t⟩)
  · exact ⟨if i ∈ h.L then 1/2 else 0, by simp [apply_ite ((↑) : ℚ → ℝ), b]⟩
  exact ⟨if i ∈ h.R then
      -((if t then -1 else 1) * (if d = 0 then 1 else -1))/4 else 0,
    by simp [apply_ite ((↑) : ℚ → ℝ), b, pm, bipolar]⟩

variable [DecidableEq α] [Fintype α] [Fintype I]

def wire : Wire I (Socket α I) :=
  ![ stitch (fun i => Pi.single (.inl i) (h.sc i)) (posA ∘ h.tag) (h.a ∘ h.tag),
     stitch (fun k => Pi.single (.inr k) 1) posB h.b ]


lemma rat : RatWire h.wire := by
  choose q hq using h.b_rat
  intro i j
  refine ⟨∑ k with posB k = j, q k * (if i = Sum.inr k then 1 else 0), ?_⟩
  push_cast
  simp [apply_ite ((↑) : ℚ → ℝ), wire, stitch, hq, Pi.single_apply]

lemma a_wire (z i) :
    (h.wire 0 *ᵥ z) (.inl i) =
      h.sc i * (h.a (h.tag i) * z (posA (h.tag i))) := by
  simp [wire, stitch_mul, Pi.single_apply]
  ring

lemma b_wire (z k) :
    (h.wire 1 *ᵥ z) (.inr k) = h.b k * z (posB k) := by
  simp [wire, stitch_mul, Pi.single_apply]

open scoped Matrix.Norms.Elementwise in
lemma difference (ht : Function.Injective h.tag) :
    fullTrace h.sc - rawTrace h.wire ∈ tests (Socket α I) := by
  rw [fullTrace, rawTrace, Fin.sum_univ_two, add_sub_add_comm]
  apply (tests_cone (Socket α I)).add
  · simp only [wire, cons_val_zero]
    refine stitch_tests _ _ _ (fun p => ?_) 0
    have hc : (Finset.univ.filter fun i => (posA ∘ h.tag) i = p).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ hi _ hj =>
        posA_inj.comp ht ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => h.a_bound _)).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  · simp only [wire, cons_val_one, cons_val_zero]
    refine stitch_tests _ _ _ (fun p => ?_) 1
    have hc : (Finset.univ.filter fun i => posB i = p).card ≤ 2 := by
      refine le_trans (b := (Finset.univ : Finset Bool).card) ?_ (by decide)
      refine Finset.card_le_card_of_injOn (fun i => (Sum.elim id id i).2.2)
        (fun _ _ => Finset.mem_univ _) (fun i hi j hj hij => ?_)
      exact posB_inj (Prod.ext
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij)
    refine (Finset.sum_le_card_nsmul _ _ (1/2) (fun _ _ => h.b_bound _)).trans ?_
    rw [nsmul_eq_mul, mul_one_div, div_le_one (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast hc

end Harness
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract
