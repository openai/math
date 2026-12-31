module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss

/-!
# Bounded inputs and scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

variable {H T : Type}

theorem Scoring.bounded {φ : (T → ℝ) → ℝ} (h : Scoring φ) (B : ℝ) :
    ∃ D, ∀ s, (∀ i, |s i| ≤ B) → |φ s| ≤ D := by
  induction h with
  | read i => exact ⟨B, fun s hs => hs i⟩
  | const c => exact ⟨|c|, fun _ _ => le_rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨a + b, fun s hs => (abs_add_le ..).trans (add_le_add (ha s hs) (hb s hs))⟩
  | smul c _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨|c| * a, fun s hs => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_left (ha s hs) (abs_nonneg _))⟩

namespace Line

variable (r : Line p L H T) [Finite L] (w : Var → ℝ)
open MvPolynomial

private theorem lip (B : ℝ) (P : Poly p (r.X ⊕ H)) :
    ∃ d : ℝ, ∀ (u v : H → QpBar p), (∀ i, ‖u i‖ ≤ B) → (∀ i, ‖v i‖ ≤ B) →
      ∀ a, (∀ i, Grade (u i - v i) (a - B)) →
      ∀ l,
      let eval := fun x => aeval (Sum.elim (fun j => r.z j l) (C ∘ x)) P
      Gauss w (eval u) d ∧ Gauss w (eval v) d ∧ Gauss w (eval u - eval v) (a + d) := by
  induction P using induction_on with
  | C c =>
    obtain ⟨d, gd⟩ := exists_gauss w (C c)
    use d
    intro u v _ _ _ _ _
    simp [gd]
  | add P Q ih ik =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := ik
    use min d e
    intro u v hu hv a ha l
    simp only [map_add, add_sub_add_comm]
    obtain ⟨x,y,z⟩ := hd u v hu hv a ha l
    obtain ⟨m,n,t⟩ := he u v hu hv a ha l
    have lft := min_le_left d e
    have rgt := min_le_right d e
    exact ⟨(x.mono lft).add (m.mono rgt), (y.mono lft).add (n.mono rgt),
      (z.mono (by gcongr)).add (t.mono (by gcongr))⟩
  | mul_X P i ih =>
    obtain ⟨d, hd⟩ := ih
    cases i with
    | inl j =>
      obtain ⟨e, he⟩ := exists_gauss_all w (r.z j)
      use d + e
      intro u v hu hv a ha l
      obtain ⟨x,y,z⟩ := hd u v hu hv a ha l
      simp only [map_mul, aeval_X, Sum.elim_inl]
      exact ⟨x.mul (he l), y.mul (he l), by
        rw [← sub_mul, ← add_assoc]
        exact z.mul (he l)⟩
    | inr i =>
      use d + -B
      intro u v hu hv a ha l
      obtain ⟨x,y,z⟩ := hd u v hu hv a ha l
      have easy {c : QpBar p} (h : ‖c‖ ≤ B) : Gauss w (C c) (-B) := by
        refine gauss_C ?_
        rw [Grade, neg_neg]
        linarith [Real.add_one_le_exp B]
      simp only [map_mul, aeval_X, Sum.elim_inr, Function.comp_apply]
      refine ⟨x.mul (easy (hu i)), y.mul (easy (hv i)), ?_⟩
      rw [show ∀ x y a b : Poly p Var, x*a - y*b = (x-y)*a+y*(a-b) from by intros; ring,
        ← map_sub]
      exact ((z.mul (easy (hu i))).mono (by linarith)).add
        ((y.mul (gauss_C (ha i))).mono (by linarith))

theorem uniform (B D : ℝ) :
    ∃ δ > 0, ∀ u v : H → QpBar p, (∀ i, ‖u i‖ ≤ B) → (∀ i, ‖v i‖ ≤ B) →
      (∀ i, dist (u i) (v i) ≤ δ) → ∀ l,
        Gauss w (r.request u l - r.request v l) D := by
  obtain ⟨d, hd⟩ := lip r w B r.poly
  refine ⟨Real.exp (-(D-d-B)), Real.exp_pos _, fun u v hu hv h l => ?_⟩
  exact ((hd u v hu hv (D-d) (by simpa only [Grade, dist_eq_norm] using h) l).2.2).mono
    (by linarith)

end Line

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
