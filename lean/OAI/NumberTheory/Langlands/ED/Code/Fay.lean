module

public import OAI.NumberTheory.Langlands.ED.Code.Lagrange
public import OAI.NumberTheory.Langlands.ED.Code.Phases

/-!
# Theta addition

The bracket θ(x+y)θ(x−y) has rank two by interpolation.
Its vanishing diagonal forces skew symmetry, whence Plücker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open Filter

variable [Division] [TorsionData]

def bracket (x y : P) := thetaFn (x+y) * thetaFn (x-y)

variable [TorsionLaws]

@[simp] lemma bracket_self (x : P) : bracket x x = 0 := by
  rw [bracket,sub_self,theta_zero_iff.mpr period_zero,mul_zero]

lemma bracket_gen (v : P) : ∀ᶠ x in gen, bracket x v ≠ 0 := by
  filter_upwards [(gen_add v).eventually theta_not_zero_gen,
    (gen_add (-v)).eventually theta_not_zero_gen] with x h k
  rw [bracket,sub_eq_add_neg]
  exact mul_ne_zero h k

omit [TorsionLaws] in
lemma bracket_swap_of {c : K0} (hc : ∀ x, thetaFn (-x) = c * thetaFn x) (x y : P) :
    bracket x y = c * bracket y x := by
  rw [bracket,bracket,add_comm,← neg_sub y x,hc]
  ring

lemma bracket_mem (y) : (fun x => bracket x y) ∈ sectionSpace 2 := section_pair y

lemma bracket_interp {c : K0} (hc : ∀ x, thetaFn (-x) = c * thetaFn x)
    {v} (hv : ¬Period v) (x y : P) :
    bracket v 0 * bracket x y =
      bracket y 0 * bracket x v + (c * bracket y v) * bracket x 0 := by
  let S := sectionSpace 2
  have e : bracket v 0 • (fun z => bracket z y) =
      bracket y 0 • (fun z => bracket z v) + (c * bracket y v) • (fun z => bracket z 0) := by
    refine (section_full (by decide : (0:ℤ)<2)).eq_two
      (S.smul_mem _ (bracket_mem _)) (S.add_mem (S.smul_mem _ (bracket_mem _))
        (S.smul_mem _ (bracket_mem _))) (x := v) (y := 0) ?_ ?_ (by simpa) (by simpa)
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bracket_self]
      rw [bracket_swap_of hc v y]; ring
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bracket_self]
      rw [bracket_swap_of hc 0 y,bracket_swap_of hc 0 v]; ring
  exact congrFun e x

lemma theta_neg (x : P) : thetaFn (-x) = -thetaFn x := by
  obtain ⟨r,-,hr⟩ := TorsionLaws.rotate
  let c := r*r
  have hc (y) : thetaFn (-y) = c * thetaFn y := by
    simpa only [← mul_assoc, GaussRat.I_mul_I,neg_one_mul] using
      (hr (GaussRat.I*y)).trans (congrArg (r*·) (hr y))
  obtain ⟨v,hv⟩ := gen_not_period.exists
  obtain ⟨y,h₁,h₂⟩ := ((bracket_gen 0).and (bracket_gen v)).exists
  have h : c = -1 := by
    apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
    have e := bracket_interp hc hv y y
    rw [bracket_self] at e
    linear_combination -e
  rw [hc,h,neg_one_mul]

lemma bracket_swap (x y : P) : bracket x y = -bracket y x := by
  rw [bracket,bracket,add_comm,← neg_sub y x,theta_neg,mul_neg]

lemma plucker (s t a b : P) :
    bracket s a * bracket t b - bracket s b * bracket t a =
      bracket s t * bracket a b := by
  obtain ⟨v,hv,hn⟩ := (gen_not_period.and (bracket_gen 0)).exists
  have e := bracket_interp (c := -1) (fun x => by rw [theta_neg,neg_one_mul]) hv
  apply mul_left_cancel₀ (mul_ne_zero hn hn)
  rw [mul_sub, mul_mul_mul_comm (bracket v 0) _ (bracket s a),
    mul_mul_mul_comm (bracket v 0) _ (bracket s b),
    mul_mul_mul_comm (bracket v 0) _ (bracket s t), e s a, e s b, e s t, e t a, e t b, e a b]
  ring

lemma fay (s t a b x y : P) :
    (thetaFn (x+(s+a)) * thetaFn (y+(s-a))) *
      (thetaFn (x+(t+b)) * thetaFn (y+(t-b))) -
    (thetaFn (x+(s+b)) * thetaFn (y+(s-b))) *
      (thetaFn (x+(t+a)) * thetaFn (y+(t-a))) =
        (thetaFn ((x+y)+(s+t)) * thetaFn (s-t)) *
          (thetaFn ((x-y)+(a+b)) * thetaFn (a-b)) := by
  have h := plucker (s+(x+y)/2) (t+(x+y)/2) (a+(x-y)/2) (b+(x-y)/2)
  unfold bracket at h
  ring_nf at h ⊢
  exact h

variable [Phases] [PhaseLaws]

lemma thetaBar_neg (s x : P) : thetaBar s (-x) = -thetaBar (-s) x := by
  rw [thetaBar, thetaBar, phase_neg_left, phase_neg_right, show -x+s = -(x+ -s) by abel,
    theta_neg,neg_div]

lemma fay_bar (s t a b x y : P) :
    (thetaBar (s+a) x * thetaBar (s-a) y) * (thetaBar (t+b) x * thetaBar (t-b) y) -
    (thetaBar (s+b) x * thetaBar (s-b) y) * (thetaBar (t+a) x * thetaBar (t-a) y) =
      (thetaBar (s+t) (x+y) * thetaFn (s-t)) *
        (thetaBar (a+b) (x-y) * thetaFn (a-b)) := by
  have m (u v : P) : phase (u+v) x * phase (u-v) y = phase u (x+y) * phase v (x-y) := by
    rw [phase_add_left,phase_sub_left,phase_add_right,phase_sub_right]
    ring
  have e (u v : P) : (phase (s+u) x * phase (s-u) y) * (phase (t+v) x * phase (t-v) y) =
      phase (s+t) (x+y) * phase (u+v) (x-y) := by
    rw [m,m,mul_mul_mul_comm,← phase_add_left, ← phase_add_left]
  simp only [thetaBar, div_mul_div_comm, e]
  rw [add_comm b a, ← sub_div, fay]
  ring

end OAI.NumberTheory.Langlands.ED.Code
