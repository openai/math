module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Model
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Families: uniqueness from laws of scalar linear combinations. Gaussian process law. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory

variable {ι κ J : Type*}

/-- Expanding duals of finite real families. -/
lemma coeffs [Fintype J] (L : StrongDual ℝ (J → ℝ)) :
    ∃ a : J → ℝ, ∀ x, L x = ∑ j, a j * x j := by
  classical
  let e (j : J) : J → ℝ := fun k => if j = k then 1 else 0
  refine ⟨fun j => L (e j), fun x => ?_⟩
  have h : x = ∑ j, x j • e j := by
    ext j
    simp [Finset.sum_apply, e]
  conv_lhs => rw [h, map_sum]
  simp [mul_comm]

lemma sample_ext {P Q : Measure (Sample ι)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (I : Finset ι) (a : I → ℝ),
      P.map (fun ω => ∑ j : I, a j * ω j) = Q.map (fun ω => ∑ j : I, a j * ω j)) :
    P = Q := by
  let F (I : Finset ι) : Measure (I → ℝ) := P.map I.restrict
  have hp : IsProjectiveLimit P F := fun _ => rfl
  apply hp.unique
  intro I
  unfold F
  symm
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨a, ha⟩ := coeffs L
  have e : L ∘ I.restrict = fun ω : Sample ι => ∑ j : I, a j * ω j := funext fun ω => ha _
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable I.measurable_restrict,
    Measure.map_map L.continuous.measurable I.measurable_restrict, e, h]

lemma sample_ext_RV {P Q : Measure (Sample ι)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ X : RV ι, P.map X = Q.map X) :
    P = Q := by
  apply sample_ext
  intro I a
  have e : (fun ω => ∑ j : I, a j * ω j) = (∑ j : I, a j • coord j.val) := by
    funext ω
    simp
  rw [e, h]

namespace Model

variable (S : Model ι)

lemma process (X : J → RV ι) : IsGaussianProcess (fun j => (X j : Sample ι → ℝ)) S.P := by
  refine ⟨fun I => ?_⟩
  let f (ω : Sample ι) (j : I) := X j ω
  have m : Measurable f := by unfold f; fun_prop
  refine ⟨m.aemeasurable, ⟨fun L => ?_⟩⟩
  obtain ⟨a, ha⟩ := coeffs L
  have h : HasGaussianLaw L (S.P.map f) := by
    have e : L ∘ f = (∑ j : I, a j • X j) := by
      funext ω
      simp [ha, f]
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    rw [Measure.map_map L.continuous.measurable m, e]
    exact (S.normal _).gaussian.isGaussian_map
  exact h.map_eq_gaussianReal

/-- Families of observables have identical law if covariances match. -/
lemma families (T : Model κ) (X : J → RV ι) (Y : J → RV κ)
    (h : ∀ i j, S.c (X i) (X j) = T.c (Y i) (Y j)) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) S.P T.P := by
  refine ⟨Measurable.aemeasurable (by fun_prop),
    Measurable.aemeasurable (by fun_prop), sample_ext ?_⟩
  intro I a
  have eX : (fun x : Sample J => ∑ j : I, a j * x j) ∘ (fun ω i => X i ω) =
      (∑ j : I, a j • X j) := by funext ω; simp
  have eY : (fun x : Sample J => ∑ j : I, a j * x j) ∘ (fun ω i => Y i ω) =
      (∑ j : I, a j • Y j) := by funext ω; simp
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), eX, eY,
    (S.law _).map_eq, (T.law _).map_eq]
  simp [h]

lemma indep {K : Type*} (X : J → RV ι) (Y : K → RV ι)
    (h : ∀ i j, S.c (X i) (Y j) = 0) :
    (fun ω i => X i ω) ⟂ᵢ[S.P] (fun ω j => Y j ω) := by
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero ?_ (by fun_prop) (by fun_prop) h
  convert! S.process (Sum.elim X Y) using 1
  funext i
  cases i <;> rfl

end Model
end OAI.NumberTheory.HeckeWeil.M.Gauss
