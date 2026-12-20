module

public import OAI.NumberTheory.BSD.C11.B.Noise
import OAI.NumberTheory.BSD.C11.B.NoiseSmooth
import Mathlib.MeasureTheory.Integral.Pi

/-!
## Noise calculus lemmas

Including products over coordinate blocks. No integrability hypotheses
needed for these real product identities.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Noise
open MeasureTheory

variable (N : Noise) {ι κ Λ : Type} [Fintype ι] [Fintype κ] [Fintype Λ]

/-! ### Transport and product decomposition -/

lemma E_reindex (e : ι ≃ κ) (f : (ι → Θ) → ℝ) :
    N.E (fun x => f (fun i => x (e i))) = N.E f :=
  (measurePreserving_piCongrLeft (fun _ => N.law) e).symm.integral_comp' _

/-- Fubini currying an array. -/
lemma measurePreserving_curry {Ω : Type*} [MeasurableSpace Ω]
    (μ : ι → κ → Measure Ω) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ Ω)
      (Measure.pi (fun p => μ p.1 p.2)) (Measure.pi (fun i => Measure.pi (μ i))) := by
  let e := (MeasurableEquiv.curry ι κ Ω).symm
  suffices MeasurePreserving e
      (Measure.pi (fun i => Measure.pi (μ i))) (Measure.pi (fun p => μ p.1 p.2)) from
    this.symm
  refine ⟨e.measurable, (Measure.pi_eq (fun s _ => ?_)).symm⟩
  have pre : e ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
    rfl
  rw [e.map_apply, pre, Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [Measure.pi_pi]

lemma E_curry (e : ι × κ ≃ Λ) (f : (ι → κ → Θ) → ℝ) :
    N.E (fun x => f (fun i j => x (e (i,j)))) =
      ∫ y, f y ∂Measure.pi (fun _ => N.prod κ) :=
  (N.E_reindex e (fun x => f (Function.curry x))).trans
    ((measurePreserving_curry (fun _ _ => N.law)).integral_comp' f)

lemma E_prod (e : ι × κ ≃ Λ) (f : ι → (κ → Θ) → ℝ) :
    N.E (fun x => ∏ i, f i (fun j => x (e (i,j)))) = ∏ i, N.E (f i) :=
  (N.E_curry e (fun y => ∏ i, f i (y i))).trans (integral_fintype_prod_eq_prod f)

lemma D_reindex (e : ι ≃ κ) (i : ι) (f : (ι → Θ) → ℝ) :
    N.D (e i) (fun x => f (fun j => x (e j))) = N.D i f :=
  N.E_reindex e (fun x => N.score (x i) * f x)

lemma DD_reindex (e : ι ≃ κ) (i j : ι) (f : (ι → Θ) → ℝ) :
    N.DD (e i) (e j) (fun x => f (fun k => x (e k))) = N.DD i j f := by
  classical
  unfold DD
  rw [← N.E_reindex e (fun y => weightTwo N.score N.accel i j y * f y)]
  simp only [weightTwo, e.injective.eq_iff]

/-! ### Linear operations -/

variable {f g : (ι → Θ) → ℝ}

lemma integrable (hf : Continuous f) : Integrable f (N.prod ι) :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

lemma E_pos (hf : Continuous f) (h : ∀ x, 0 < f x) : 0 < N.E f := by
  have : Function.support f = Set.univ := Set.eq_univ_of_forall (fun x => (h x).ne')
  refine (integral_pos_iff_support_of_nonneg (fun x => (h x).le) (N.integrable hf)).mpr ?_
  rw [this, measure_univ]
  exact one_pos

lemma E_mono (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) : N.E f ≤ N.E g :=
  integral_mono (N.integrable hf) (N.integrable hg) h

lemma E_const (c : ℝ) : N.E (fun _ : ι → Θ => c) = c := by simp [E]

lemma D_const (i : ι) (c : ℝ) : N.D i (fun _ => c) = 0 :=
  (N.hasDerivAt_E i (fun _ _ => c) continuous_const
    (Filter.Eventually.of_forall fun _ _ _ _ => rfl)).unique
    (hasDerivAt_const _ _)

lemma DD_const (i j : ι) (c : ℝ) : N.DD i j (fun _ => c) = 0 :=
  (N.hasDerivAt_D i j (fun _ _ => c) continuous_const
    (Filter.Eventually.of_forall fun _ _ _ _ => rfl)).unique
    (hasDerivAt_const _ _)

lemma integrable_D (i : ι) (hf : Continuous f) :
    Integrable (fun x => N.score (x i) * f x) (N.prod ι) :=
  integrable_weight_cont (N.integrable_score_prod i) hf

lemma integrable_DD (i j : ι) (hf : Continuous f) :
    Integrable (fun x => weightTwo N.score N.accel i j x * f x) (N.prod ι) :=
  integrable_weight_cont (N.integrable_weightTwo i j) hf

lemma E_add (hf : Continuous f) (hg : Continuous g) :
    N.E (fun x => f x + g x) = N.E f + N.E g := by
  exact integral_add (N.integrable hf) (N.integrable hg)

lemma E_sub (hf : Continuous f) (hg : Continuous g) :
    N.E (fun x => f x - g x) = N.E f - N.E g := by
  exact integral_sub (N.integrable hf) (N.integrable hg)

lemma E_mul_const (f : (ι → Θ) → ℝ) (c : ℝ) :
    N.E (fun x => f x * c) = N.E f * c := by
  exact integral_mul_const _ _

lemma E_const_mul (c : ℝ) (f : (ι → Θ) → ℝ) :
    N.E (fun x => c * f x) = c * N.E f := by
  simp_rw [mul_comm c]
  exact N.E_mul_const f c

lemma E_sum {α : Type*} [Fintype α] {f : α → (ι → Θ) → ℝ}
    (hf : ∀ r, Continuous (f r)) :
    N.E (fun x => ∑ r, f r x) = ∑ r, N.E (f r) := by
  exact integral_finsetSum _ (fun r _ => N.integrable (hf r))

lemma D_add (i : ι) (hf : Continuous f) (hg : Continuous g) :
    N.D i (fun x => f x + g x) = N.D i f + N.D i g := by
  simp only [D, mul_add]
  exact integral_add (N.integrable_D i hf) (N.integrable_D i hg)

lemma D_sub (i : ι) (hf : Continuous f) (hg : Continuous g) :
    N.D i (fun x => f x - g x) = N.D i f - N.D i g := by
  simp only [D, mul_sub]
  exact integral_sub (N.integrable_D i hf) (N.integrable_D i hg)

lemma D_mul_const (i : ι) (f : (ι → Θ) → ℝ) (c : ℝ) :
    N.D i (fun x => f x * c) = N.D i f * c := by
  simp only [D, ← mul_assoc]
  exact integral_mul_const _ _

lemma D_const_mul (i : ι) (c : ℝ) (f : (ι → Θ) → ℝ) :
    N.D i (fun x => c * f x) = c * N.D i f := by
  simp_rw [mul_comm c]
  exact N.D_mul_const i f c

lemma D_sum (i : ι) {α : Type*} [Fintype α] {f : α → (ι → Θ) → ℝ}
    (hf : ∀ r, Continuous (f r)) :
    N.D i (fun x => ∑ r, f r x) = ∑ r, N.D i (f r) := by
  simp only [D, Finset.mul_sum]
  exact integral_finsetSum _ (fun r _ => N.integrable_D i (hf r))

lemma DD_add (i j : ι) (hf : Continuous f) (hg : Continuous g) :
    N.DD i j (fun x => f x + g x) = N.DD i j f + N.DD i j g := by
  simp only [DD, mul_add]
  exact integral_add (N.integrable_DD i j hf) (N.integrable_DD i j hg)

lemma DD_sub (i j : ι) (hf : Continuous f) (hg : Continuous g) :
    N.DD i j (fun x => f x - g x) = N.DD i j f - N.DD i j g := by
  simp only [DD, mul_sub]
  exact integral_sub (N.integrable_DD i j hf) (N.integrable_DD i j hg)

lemma DD_mul_const (i j : ι) (f : (ι → Θ) → ℝ) (c : ℝ) :
    N.DD i j (fun x => f x * c) = N.DD i j f * c := by
  simp only [DD, ← mul_assoc]
  exact integral_mul_const _ _

lemma DD_const_mul (i j : ι) (c : ℝ) (f : (ι → Θ) → ℝ) :
    N.DD i j (fun x => c * f x) = c * N.DD i j f := by
  simp_rw [mul_comm c]
  exact N.DD_mul_const i j f c

lemma DD_sum (i j : ι) {α : Type*} [Fintype α] {f : α → (ι → Θ) → ℝ}
    (hf : ∀ r, Continuous (f r)) :
    N.DD i j (fun x => ∑ r, f r x) = ∑ r, N.DD i j (f r) := by
  simp only [DD, Finset.mul_sum]
  exact integral_finsetSum _ (fun r _ => N.integrable_DD i j (hf r))

/-! ### Scores for products -/

omit [Fintype κ] in
private lemma prod_update [DecidableEq ι] (f : ι → (κ → Θ) → ℝ)
    (s : (κ → Θ) → ℝ) (i : ι) (x : ι → κ → Θ) :
    s (x i) * ∏ k, f k (x k) =
      ∏ k, Function.update f i (fun y => s y * f i y) k (x k) := by
  conv_lhs =>
    rhs
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self, ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun k h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]

private lemma E_prod_one (e : ι × κ ≃ Λ) (f : ι → (κ → Θ) → ℝ)
    (s : (κ → Θ) → ℝ) (i : ι) [DecidableEq ι] :
    N.E (fun x =>
        s (fun j => x (e (i,j))) * ∏ k, f k (fun j => x (e (k,j)))) =
      N.E (fun y => s y * f i y) * ∏ k ∈ Finset.univ.erase i, N.E (f k) := by
  refine Eq.trans
    (congrArg N.E (funext fun x => prod_update f s i (fun k j => x (e (k,j)))))
    ((N.E_prod e _).trans ?_)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]

variable [DecidableEq ι]

lemma D_prod (e : ι × κ ≃ Λ) (f : ι → (κ → Θ) → ℝ)
    (i : ι) (j : κ) :
    N.D (e (i,j)) (fun x => ∏ k, f k (fun l => x (e (k,l)))) =
      N.D j (f i) * ∏ k ∈ Finset.univ.erase i, N.E (f k) :=
  N.E_prod_one e f (fun y => N.score (y j)) i

lemma DD_prod (e : ι × κ ≃ Λ) (f : ι → (κ → Θ) → ℝ)
    (i : ι) (j j' : κ) :
    N.DD (e (i,j)) (e (i,j')) (fun x => ∏ k, f k (fun l => x (e (k,l)))) =
      N.DD j j' (f i) * ∏ k ∈ Finset.univ.erase i, N.E (f k) := by
  classical
  simpa only [DD, weightTwo, e.injective.eq_iff, Prod.mk.injEq, true_and] using
    N.E_prod_one e f (weightTwo N.score N.accel j j') i

lemma DD_prod_ne (e : ι × κ ≃ Λ) (f : ι → (κ → Θ) → ℝ)
    {i i' : ι} (h : i ≠ i') (j j' : κ) :
    N.DD (e (i,j)) (e (i',j')) (fun x => ∏ k, f k (fun l => x (e (k,l)))) =
      N.D j (f i) * N.D j' (f i') *
        ∏ k ∈ (Finset.univ.erase i).erase i', N.E (f k) := by
  let g := Function.update f i' (fun y => N.score (y j') * f i' y)
  have h' : e (i,j) ≠ e (i',j') := fun h' => h (congr_arg Prod.fst (e.injective h'))
  refine Eq.trans ?_ ((N.D_prod e g i j).trans ?_)
  · unfold DD D
    refine congrArg N.E (funext fun x => ?_)
    rw [weightTwo, ite_eq_right h', mul_assoc]
    congr 1
    exact prod_update f (fun y => N.score (y j')) i' (fun k l => x (e (k,l)))
  · dsimp only [g]
    rw [Function.update_of_ne h,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ i'⟩),
      Function.update_self, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

end OAI.NumberTheory.BSD.C10.Noise
