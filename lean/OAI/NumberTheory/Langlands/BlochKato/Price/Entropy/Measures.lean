module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Statements
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Square
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe

/-!
# Singular measure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set MeasureTheory
open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {X Y Z W : C}
variable {r : Rank C} {q : Rank D} {F : TFun C D}
variable {μ ν : Measure unitInterval} {f : Mor X Y}

private lemma hinge_integral [IsFiniteMeasure μ] (a : ℝ) :
    ∫ x : unitInterval, max ((x : ℝ) - a) 0 ∂μ =
      (∫ x : unitInterval, max a (x : ℝ) ∂μ) - a * μ.real univ := by
  have e (x : ℝ) : max (x - a) 0 = max a x - a := by rw [←max_sub_sub_right, sub_self, max_comm]
  simp only [e]
  rw [integral_sub (integrable (by fun_prop)) (integrable_const _), integral_const,
    smul_eq_mul, mul_comm]

private lemma cash_integral (h : Singular r f μ) {a} (ha : 0 ≤ a) :
    ∫ x : unitInterval, max a (x : ℝ) ∂μ = entropy r (probe f) (duo a 1) := by
  let := h.1
  have e := h.2.2 a ha
  rw [hinge_integral, h.2.1, tail] at e
  linarith only [e]

lemma Singular.unique (h : Singular r f μ) (h' : Singular r f ν) : μ = ν := by
  let := h.1
  let := h'.1
  exact ext_max_integral (fun _ ha => (cash_integral h ha).trans (cash_integral h' ha).symm)

private lemma of_model [IsFiniteMeasure μ] (h : Model (entropy r (probe f)) μ) :
    Singular r f μ := by
  have mass : μ.real univ = (r.dim X : ℝ) := by
    have e := h.dom zero_le_one le_rfl
    rw [one_mul, probe_top] at e
    exact e.symm
  refine ⟨inferInstance, mass, ?_⟩
  intro a ha
  rw [hinge_integral, mass, tail, h ha zero_le_one]
  simp only [one_mul]

private lemma unique_model (r : Rank C) (f : Mor X Y) :
    Singular r f (law r f) ∧ Model (entropy r (probe f)) (law r f) := by
  have lo (x : ℝ) (hx : x ≤ 0) :
      entropy r (probe f) (duo x 1) = entropy r (probe f) (duo 0 1) := by
    rw [←entropy_clamp]
    congr 1
    funext i; cases i <;> simp [hx]
  obtain ⟨μ, fin, _, m⟩ := (entropy_shape r _).exists_model lo (probe_high r f)
  have k := of_model m
  have h : Singular r f (law r f) := Classical.epsilon_spec ⟨μ, k⟩
  rw [h.unique k]
  exact ⟨k, m⟩

lemma singular_law (r : Rank C) (f : Mor X Y) : Singular r f (law r f) :=
  (unique_model r f).1

lemma law_model (r : Rank C) (f : Mor X Y) : Model (entropy r (probe f)) (law r f) :=
  (unique_model r f).2

lemma Singular.eq_law (h : Singular r f μ) : μ = law r f :=
  h.unique (singular_law ..)

variable (r) (f : Mor X Y)

instance : IsFiniteMeasure (law r f) := (singular_law r f).1

lemma law_mass : (law r f).real univ = (r.dim X : ℝ) := (singular_law r f).2.1

lemma law_hinge {a} (ha : 0 ≤ a) :
    tail r f a = ∫ x : unitInterval, max ((x : ℝ) - a) 0 ∂(law r f) :=
  (singular_law r f).2.2 a ha

lemma law_mean : (∫ x : unitInterval, (x : ℝ) ∂(law r f)) = (r.val f : ℝ) := by
  have e := law_hinge r f (a := 0) le_rfl
  rw [tail_zero] at e
  have p (x : unitInterval) : max ((x : ℝ) - 0) 0 = (x : ℝ) := by rw [sub_zero, max_eq_left x.2.1]
  simp only [p] at e
  exact e.symm

lemma law_natural (k : r.Keeps q F) : law q (F.map f) = law r f := by
  symm
  apply Singular.eq_law
  apply of_model
  rw [show entropy q (probe (F.map f)) = _ from funext (probe_natural k f)]
  exact law_model r f

lemma law_id (X : C) :
    law r (aid X) = ENNReal.ofReal (r.dim X) • Measure.dirac 1 := by
  symm
  apply Singular.eq_law
  let : IsFiniteMeasure (ENNReal.ofReal (r.dim X) • Measure.dirac (1 : unitInterval)) :=
    ⟨by simp⟩
  apply of_model
  intro a b ha hb
  rw [probe_id r X ha hb, integral_smul_measure, integral_dirac, smul_eq_mul]
  simp [mul_comm]

lemma law_scalar (s : Scalars C) (c : unitInterval) (hc : (r.val s : ℝ) = c) :
    law r (byScalar s f) = (law r f).map (fun x => c * x) := by
  symm
  apply Singular.eq_law
  apply of_model
  intro a b ha hb
  rw [integral_map (by fun_prop) (by fun_prop), probe_scalar,
    show cost r s = (c : ℝ) from hc, law_model r f ha (mul_nonneg hb c.2.1)]
  simp only [mul_assoc]
  rfl

theorem measureTheorem : MeasureTheorem r f where
  unique μ := ⟨Singular.eq_law, by rintro rfl; exact singular_law ..⟩
  integral ha hb := law_model _ _ ha hb
  natural _ _ k := law_natural _ _ k
  scalar := law_scalar r f

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
