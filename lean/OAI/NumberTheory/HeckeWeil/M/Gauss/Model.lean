module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Centered

/-! Centered Gaussian model on coordinate space, given its law on linear forms. Also
deducing this from marginal laws on cone. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory Real Filter Set

variable {ι : Type*}

/-- Outcome type. -/
abbrev Sample (ι : Type*) := ι → ℝ

/-- Span of coordinate functions. -/
def rvSpan (ι : Type*) : Submodule ℝ (Sample ι → ℝ) :=
  Submodule.span ℝ (range fun i ω => ω i)

/-- Linear forms in model outcomes. -/
def RV (ι : Type*) := ↥(rvSpan ι)

instance : AddCommGroup (RV ι) := inferInstanceAs (AddCommGroup (rvSpan ι))

instance : Module ℝ (RV ι) := inferInstanceAs (Module ℝ (rvSpan ι))

/-- Evaluation at one outcome. -/
def RV.eval (X : RV ι) (ω : Sample ι) : ℝ := X.val ω

instance : CoeFun (RV ι) (fun _ => Sample ι → ℝ) := ⟨RV.eval⟩

/-- Coordinate projection as linear form. -/
def coord (i : ι) : RV ι :=
  ⟨_, Submodule.subset_span (mem_range_self i)⟩

namespace RV

@[simp] lemma coord_eval (i : ι) (ω : Sample ι) : coord i ω = ω i := rfl

variable (X Y : RV ι) (r : ℝ) (ω : Sample ι)

@[simp] lemma zero_eval : (0 : RV ι) ω = 0 := rfl

@[simp] lemma add_eval : (X + Y) ω = X ω + Y ω := rfl

@[simp] lemma sub_eval : (X - Y) ω = X ω - Y ω := rfl

@[simp] lemma neg_eval : (-X) ω = -X ω := rfl

@[simp] lemma smul_eval : (r • X) ω = r * X ω := rfl

@[simp] lemma sum_eval {α : Type*} (A : Finset α) (f : α → RV ι) :
    (∑ i ∈ A, f i) ω = ∑ i ∈ A, f i ω := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert i A hi ih => simp [hi, ih]

@[ext] lemma ext {X Y : RV ι} (e : ∀ ω, X ω = Y ω) : X = Y := Subtype.ext (funext e)

@[elab_as_elim]
lemma induction {p : RV ι → Prop}
    (coord : ∀ i : ι, p (coord i))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (r : ℝ) x, p x → p (r • x))
    (X : RV ι) : p X := by
  refine Submodule.span_induction (p := fun x hx => p ⟨x, hx⟩) ?_ zero
    (fun _ _ hx hy => add ⟨_, hx⟩ ⟨_, hy⟩) (fun r _ hx => smul r ⟨_, hx⟩) X.property
  rintro _ ⟨i, rfl⟩
  exact coord i

@[fun_prop]
lemma measurable : Measurable X := by
  induction X using induction with
  | coord i => exact measurable_pi_apply i
  | zero => exact measurable_const
  | add x y hx hy => exact hx.add hy
  | smul r x hx => exact measurable_const.mul hx

end RV

/-- Joint centered Gaussian law, specified via finite linear combinations of coordinates.
Use product σ-algebra even with many coordinates. -/
structure Model (ι : Type*) where
  P : Measure (Sample ι)
  prob : IsProbabilityMeasure P
  normal : ∀ X : RV ι, Centered P X

attribute [instance] Model.prob

namespace Model

/-- Constructing from cone closure a.e. of coordinate family. -/
lemma cone {P : Measure (Sample ι)}
    (normal : ∀ i, Centered P (fun ω => ω i))
    (zero : ∃ i, ∀ᵐ ω ∂P, ω i = 0)
    (add : ∀ i j, ∃ k, ∀ᵐ ω ∂P, ω k = ω i + ω j)
    (mul : ∀ i (s : ℝ), 0 ≤ s → ∃ j, ∀ᵐ ω ∂P, ω j = s * ω i)
    (X : RV ι) : Centered P X := by
  obtain ⟨z, hz⟩ := zero
  -- Each linear combination = difference of two coordinates a.s.
  obtain ⟨i, j, e⟩ : ∃ i j, ∀ᵐ ω ∂P, ω i - ω j = X ω := by
    induction X using RV.induction with
    | zero => exact ⟨z, z, Eventually.of_forall (fun ω => by simp)⟩
    | coord i =>
      refine ⟨i, z, ?_⟩
      filter_upwards [hz] with ω h using by simp [h]
    | add X Y hx hy =>
      obtain ⟨i, j, h⟩ := hx
      obtain ⟨k, l, g⟩ := hy
      obtain ⟨a, e⟩ := add i k
      obtain ⟨b, f⟩ := add j l
      refine ⟨a, b, ?_⟩
      filter_upwards [h, g, e, f] with ω h g e f
      rw [RV.add_eval, ← h, ← g, e, f]
      ring
    | smul s X h =>
      obtain ⟨i, j, h⟩ := h
      rcases le_total 0 s with hs | hs
      · obtain ⟨a, e⟩ := mul i _ hs
        obtain ⟨b, f⟩ := mul j _ hs
        refine ⟨a, b, ?_⟩
        filter_upwards [h, e, f] with ω h e f
        rw [RV.smul_eval, ← h, e, f, mul_sub]
      · obtain ⟨a, e⟩ := mul i _ (neg_nonneg.mpr hs)
        obtain ⟨b, f⟩ := mul j _ (neg_nonneg.mpr hs)
        refine ⟨b, a, ?_⟩
        filter_upwards [h, e, f] with ω h e f
        rw [RV.smul_eval, ← h, e, f]
        ring
  -- Analytic continuation.
  refine ((normal i).sub_of_add (normal j) ?_).congr e
  intro s hs
  obtain ⟨k, h⟩ := mul j s hs
  obtain ⟨l, g⟩ := add i k
  apply (normal l).congr
  filter_upwards [g, h] with ω g h using g.trans (congrArg (ω i + ·) h)

variable (S : Model ι) (X Y Z : RV ι) (r : ℝ)

/-- Covariance of two linear forms in the model. -/
def c : ℝ := cov[X, Y; S.P]

lemma L2 : MemLp X 2 S.P := (S.normal X).gaussian.memLp_two

lemma symm : S.c X Y = S.c Y X := covariance_comm X Y

@[simp] lemma c_zero_left : S.c 0 Z = 0 :=
  covariance_zero_left

@[simp] lemma c_neg_left : S.c (-X) Z = -S.c X Z :=
  covariance_neg_left

@[simp] lemma c_smul_left : S.c (r • X) Z = r * S.c X Z :=
  covariance_smul_left r

@[simp] lemma c_add_left : S.c (X + Y) Z = S.c X Z + S.c Y Z :=
  covariance_add_left (S.L2 X) (S.L2 Y) (S.L2 Z)

@[simp] lemma c_sub_left : S.c (X - Y) Z = S.c X Z - S.c Y Z :=
  covariance_sub_left (S.L2 X) (S.L2 Y) (S.L2 Z)

@[simp] lemma c_sum_left {α : Type*} (A : Finset α) (f : α → RV ι) :
    S.c (∑ i ∈ A, f i) Z = ∑ i ∈ A, S.c (f i) Z := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert i A hi ih => simp [hi, ih]

@[simp] lemma c_zero_right : S.c Z 0 = 0 :=
  covariance_zero_right

@[simp] lemma c_neg_right : S.c Z (-X) = -S.c Z X :=
  covariance_neg_right

@[simp] lemma c_smul_right : S.c Z (r • X) = r * S.c Z X :=
  covariance_smul_right r

@[simp] lemma c_add_right : S.c Z (X + Y) = S.c Z X + S.c Z Y :=
  covariance_add_right (S.L2 Z) (S.L2 X) (S.L2 Y)

@[simp] lemma c_sub_right : S.c Z (X - Y) = S.c Z X - S.c Z Y :=
  covariance_sub_right (S.L2 Z) (S.L2 X) (S.L2 Y)

@[simp] lemma c_sum_right {α : Type*} (A : Finset α) (f : α → RV ι) :
    S.c Z (∑ i ∈ A, f i) = ∑ i ∈ A, S.c Z (f i) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert i A hi ih => simp [hi, ih]

lemma variance_eq : Var[X; S.P] = S.c X X :=
  (covariance_self X.measurable.aemeasurable).symm

lemma psd : 0 ≤ S.c X X := by rw [← S.variance_eq]; exact variance_nonneg ..

lemma mean : ∫ ω, X ω ∂S.P = 0 := (S.normal X).mean

lemma law : HasLaw X (gaussianReal 0 (S.c X X).toNNReal) S.P := by
  rw [← S.variance_eq]
  exact (S.normal X).law

lemma mgf_eq : mgf X S.P r = exp (S.c X X * r ^ 2 / 2) := by
  rw [(S.normal X).mgf_eq, S.variance_eq]

lemma moment_eq : ∫ ω, X ω * Y ω ∂S.P = S.c X Y := by
  simp [c, covariance, mean]

lemma c_congr {X₁ X₂ Y₁ Y₂ : RV ι}
    (hx : X₁ =ᵐ[S.P] X₂) (hy : Y₁ =ᵐ[S.P] Y₂) :
    S.c X₁ Y₁ = S.c X₂ Y₂ := by
  rw [← S.moment_eq, ← S.moment_eq]
  exact integral_congr_ae (hx.mul hy)

lemma zero_ae (h : S.c X X = 0) : ∀ᵐ ω ∂S.P, X ω = 0 := by
  rw [← S.mean X]
  exact ae_eq_integral_of_variance_eq_zero (S.L2 X) ((S.variance_eq X).trans h)

end Model
end OAI.NumberTheory.HeckeWeil.M.Gauss
