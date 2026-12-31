module

public import OAI.NumberTheory.Langlands.Calibration.Floor
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Admitted directions are bounded charges

On a suitable heart the broadness hypothesis reduces the bound on
the alternating sum to a bound on two terms. We also record a useful
sufficient condition for admission by a nearby lit price.
-/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open Price

variable {C : TriCat.{0}} {P Q : Price C} {x y : C → ℝ} {a b : ℝ}

structure Vector (P : Price C) (x : C → ℝ) : Prop where
  charge : IsCharge x
  bound : ∃ a, Bound P x a

namespace Bound

lemma mono (h : Bound P x a) (le : a ≤ b) : Bound P x b :=
  fun X => (h X).trans (mul_le_mul_of_nonneg_right le (P.mass_nonneg X))

lemma add (h : Bound P x a) (k : Bound P y b) : Bound P (x+y) (a+b) := by
  intro X
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h X) (k X))

lemma smul (h : Bound P x a) (c : ℝ) : Bound P (c • x) (|c| * a) := by
  intro X
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h X) (abs_nonneg _)

lemma neg (h : Bound P x a) : Bound P (-x) a := fun X => by simpa using h X

lemma zero (P : Price C) : Bound P 0 0 := fun X => by simp

end Bound

lemma Vector.zero (P : Price C) : Vector P 0 := ⟨by intro _ _ _ _; simp, _, .zero P⟩

lemma Vector.add (h : Vector P x) (k : Vector P y) : Vector P (x+y) :=
  ⟨fun _ _ _ t => by simp [h.charge t, k.charge t, add_add_add_comm],
    _, h.bound.choose_spec.add k.bound.choose_spec⟩

lemma Vector.smul (h : Vector P x) (c : ℝ) : Vector P (c • x) :=
  ⟨fun _ _ _ t => by simp [h.charge t, mul_add], _, h.bound.choose_spec.smul c⟩

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] {S : ActionA C.ac A}

theorem Probe.mem_dir (h : Probe S x) (k : Broad P x) : chi x ∈ dir S P :=
  Submodule.subset_span ⟨x, h, k, rfl⟩

variable [TensorMeasured A] [Law.Calc]

theorem Probe.vector (h : Probe S x) (k : Broad P x) : Vector P (chi x) := by
  obtain ⟨p,s⟩ : ∃ p, Supported P x p (p+2) := by
    rcases k.supported with s|s <;> exact ⟨_, s.wide le_rfl (by norm_num)⟩
  obtain ⟨a,b⟩ := k.bound
  refine ⟨h.charge, a+a, ?_⟩
  refine heart_induction P p (R := fun X => |chi x X| ≤ (a+a)*P.mass X) ?_ ?_ ?_
  · intro X i
    rw [s.chi_pair i, add_mul]
    refine (abs_sub _ _).trans (add_le_add (b X) ?_)
    simpa only [P.mass_susp (C.shift_one X)] using b (C.shift X 1)
  · intro X Y t
    rw [h.charge.susp t, P.mass_susp t, abs_neg]

  · intro _ _ _ _ t b c
    rw [h.charge t.ext, P.mass_split t, mul_add]
    exact (abs_add_le _ _).trans (add_le_add b c)

theorem vector_of_dir (m : x ∈ dir S P) : Vector P x := by
  induction m using Submodule.span_induction with
  | zero => exact .zero P
  | mem y h => obtain ⟨_, h, k, rfl⟩ := h; exact h.vector k
  | add _ _ _ _ h k => exact h.add k
  | smul _ _ _ h => exact h.smul _

theorem Lit.admits_near (l : Lit S Q)
    (d : P.Disp Q (1/4)) (bound : ∀ X, Q.mass X ≤ a * P.mass X) :
    Admits S P Q.Z := by
  have f (p : ℝ) (e : p = 0 ∨ p = 0 - 1/2) :
      (fun X => turnIm p (Q.Z X)) ∈ dir S P := by
    rw [← funext (l p).chi_floor]
    refine (l p).mem_dir ⟨?_, a, fun X => ?_⟩
    · have s : Supported P (Q.r p) (p-1/4) (p+1+1/4) := by
        constructor
        · intro X h
          exact Q.r_low (Q.low_mono (d.low h) (by linarith))
        · intro X h
          exact Q.r_ge (Q.high_ge (Q.high_mono (d.high h) (by linarith)))
      rcases e with rfl|rfl
      · left; exact s.wide (by norm_num) (by norm_num)
      · right; exact s.wide (by norm_num) (by norm_num)
    · rw [abs_of_nonneg (Q.r_nonneg ..)]
      exact (Q.r_le_mass ..).trans (bound X)

  constructor
  · simpa only [turnIm_sub_half, turnRe_zero_left] using f _ (.inr rfl)
  · simpa only [turnIm_zero_left] using f _ (.inl rfl)

theorem Lit.admits (l : Lit S P) : Admits S P P.Z :=
  l.admits_near (a := 1) ((Disp.refl P).mono (by norm_num)) (fun _ => by simp)

end OAI.NumberTheory.Langlands.Calibration
