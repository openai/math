module

public import OAI.NumberTheory.Langlands.Dot
public import OAI.NumberTheory.Langlands.EvalDefs
public import OAI.NumberTheory.Langlands.Layout.Align
public import OAI.NumberTheory.Langlands.SplitBuild

/-!
# Helpers for evaluations
-/

@[expose] public section
noncomputable section

/-!
## Scalar product estimates on pages
-/

namespace OAI.NumberTheory.Langlands.Page

variable {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Fintype ι] (p : Page Ω ι)

theorem dot_self_mono_abs {x y : ι → ℝ} (h : ∀ i, |x i| ≤ |y i|) :
    p.dot x x ≤ p.dot y y := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc, mul_assoc, ← sq, ← sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h i)) (p.weight_nonneg i)

theorem dot_self_mono {x y : ι → ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    p.dot x x ≤ p.dot y y :=
  p.dot_self_mono_abs (fun i => by
    rw [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (h i))]
    exact h i)

theorem dot_cs (x y : ι → ℝ) : p.dot x y ≤ √(p.dot x x) * √(p.dot y y) := by
  let f (x : ι → ℝ) (i : ι) := √(p.weight i) * x i
  have h (a b) : p.dot a b = ∑ i, f a i * f b i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [f]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (p.weight_nonneg i), mul_assoc]
  simp only [h]
  simpa only [sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (f x) (f y)

theorem sqrt_dot_add_le (x y : ι → ℝ) :
    √(p.dot (x + y) (x + y)) ≤ √(p.dot x x) + √(p.dot y y) := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [dot_add_left, dot_add_right, dot_add_right, p.dot_comm y x,
    add_sq, Real.sq_sqrt (p.dot_self_nonneg _), Real.sq_sqrt (p.dot_self_nonneg _)]
  linarith [p.dot_cs x y]

end OAI.NumberTheory.Langlands.Page

/-!
## Amplitude estimates
-/

namespace OAI.NumberTheory.Langlands.Panel

variable {Ω : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] (P : Panel Ω C D)

theorem amp_nonneg (z) : 0 ≤ P.amp z := Real.sqrt_nonneg _

theorem amp_le_iff (z) (A) : P.amp z ≤ A ↔ 0 ≤ A ∧ P.rate * z.energy ≤ A ^ 2 :=
  Real.sqrt_le_iff

theorem amp_mono {z w : BookPoint Ω} (h : z.energy ≤ w.energy) :
    P.amp z ≤ P.amp w :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h P.rate_nonneg)

theorem calm_const {z : BookPoint Ω} {A} {ι : Type*} (h : P.amp z ≤ A) :
    P.Calm (fun _ : ι => z) A :=
  ⟨(P.amp_nonneg z).trans h, fun _ => h⟩

theorem Calm.comp {P : Panel Ω C D} {ι κ : Type*} {x : ι → BookPoint Ω} {A}
    (h : P.Calm x A) (f : κ → ι) : P.Calm (x ∘ f) A :=
  ⟨h.1, fun _ => h.2 _⟩

theorem Calm.mono {P : Panel Ω C D} {ι : Type*} {x : ι → BookPoint Ω} {A B}
    (h : P.Calm x A) (hAB : A ≤ B) : P.Calm x B :=
  ⟨h.1.trans hAB, fun i => (h.2 i).trans hAB⟩

variable [Finite Ω] [Nonempty Ω]

@[simp] theorem amp_zero : P.amp 0 = 0 := by simp [amp]

theorem calm_zero {ι : Type*} {A} (h : 0 ≤ A) :
    P.Calm (fun _ : ι => 0) A :=
  P.calm_const (by simpa)

theorem sq_amp (z) : P.amp z ^ 2 = P.rate * z.energy :=
  Real.sq_sqrt (mul_nonneg P.rate_nonneg z.energy_nonneg)

theorem amp_scale (z) {t : ℝ} (ht : 0 ≤ t) :
    P.amp (BookPoint.scale z t) = t * P.amp z := by
  rw [amp, BookPoint.energy_scale z ht, mul_left_comm, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ht]; rfl

theorem Calm.scale {P : Panel Ω C D} {ι : Type*} {x : ι → BookPoint Ω} {A}
    (h : P.Calm x A) {t : ℝ} (ht : 0 ≤ t) :
    P.Calm (fun i => (x i).scale t) (t * A) :=
  ⟨mul_nonneg ht h.1, fun i => by
    rw [P.amp_scale _ ht]
    exact mul_le_mul_of_nonneg_left (h.2 i) ht⟩

theorem amp_reading (r : Reading Ω) :
    P.amp r.point = √(P.rate * r.part.mass) := by rw [amp, Reading.energy_point]

variable {ι : Type} [Fintype ι] (p : Page Ω ι)

theorem amp_point (x) : P.amp (p.point x) = √P.rate * √(p.dot x x) := by
  rw [amp, Page.energy_point, Real.sqrt_mul P.rate_nonneg]

theorem amp_point_add_le (x y) :
    P.amp (p.point (x + y)) ≤ P.amp (p.point x) + P.amp (p.point y) := by
  rw [amp_point, amp_point, amp_point, ← mul_add]
  exact mul_le_mul_of_nonneg_left (p.sqrt_dot_add_le x y) (Real.sqrt_nonneg _)

@[simp] theorem amp_point_neg (x) : P.amp (p.point (-x)) = P.amp (p.point x) := by
  rw [amp_point, amp_point, Page.dot_neg_left, Page.dot_neg_right, neg_neg]

theorem amp_point_smul (t : ℝ) (x) : P.amp (p.point (t • x)) = |t| * P.amp (p.point x) := by
  rw [amp_point, amp_point, Page.dot_smul_left, Page.dot_smul_right, ← mul_assoc t,
    ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_left_comm]

theorem amp_point_mono_abs {x y} (h : ∀ i, |x i| ≤ |y i|) :
    P.amp (p.point x) ≤ P.amp (p.point y) :=
  P.amp_mono (by simpa only [Page.energy_point] using p.dot_self_mono_abs h)

theorem amp_point_mono {x y} (hx : 0 ≤ x) (h : x ≤ y) :
    P.amp (p.point x) ≤ P.amp (p.point y) :=
  P.amp_mono (by simpa only [Page.energy_point] using p.dot_self_mono hx h)

theorem amp_point_sum_le {κ : Type*} (s : Finset κ) (x : κ → ι → ℝ) :
    P.amp (p.point (∑ i ∈ s, x i)) ≤ ∑ i ∈ s, P.amp (p.point (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (P.amp_point_add_le ..).trans (add_le_add le_rfl ih)

end OAI.NumberTheory.Langlands.Panel

/-!
## Trivial layout
-/

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] {ι κ : Type*} {X : C} {ℓ : Length C ℝ}

theorem refines_single (L : Layout X ι) (j : κ) {ε : ℝ} (h : L.defect ℓ ≤ ε) :
    L.Refines ℓ (Split.single X j).layout (fun _ => j) ε := by
  apply Aligns.of_rel L.pack
  · simp
  · simpa [defect] using h

/-- Single block, indexed on `Unit`. -/
def triv (X : C) : Layout X Unit :=
  (Split.single X ()).layout

@[simp] theorem defect_triv (X : C) : (triv X).defect ℓ = 0 :=
  defect_layout ..

theorem refines_triv (L : Layout X ι) {ε : ℝ} (h : L.defect ℓ ≤ ε) :
    L.Refines ℓ (triv X) (fun _ => ()) ε :=
  refines_single L () h

end OAI.NumberTheory.Langlands.Layout

/-!
## Fine layouts
-/

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] [Measured C] {X : C} {ι κ : Type*}
  {L : Layout X ι} {η θ : ℝ}

namespace Fine

theorem mono (h : L.Fine η) (h₁ : η ≤ θ) (h₂ : θ ≤ 1) : L.Fine θ :=
  ⟨h.pos.trans_le h₁, h₂, h.size, h.defect.trans (pow_le_pow_left₀ h.pos.le h₁ _)⟩

theorem defect_le_one (h : L.Fine η) : L.defect (len C) ≤ 1 :=
  h.defect.trans (pow_le_one₀ h.pos.le h.one)

theorem map (h : L.Fine η) (f : ι → κ) : (L.map f).Fine η :=
  ⟨h.pos, h.one, h.size, h.defect⟩

theorem split (S : Split X ι) (h₁ : 0 < η) (h₂ : η ≤ 1) (hX : len C X ≤ 16) : S.layout.Fine η :=
  ⟨h₁, h₂, hX, by rw [defect_layout]; positivity⟩

theorem trivial (h₁ : 0 < η) (h₂ : η ≤ 1) (hX : len C X ≤ 16) : (triv X).Fine η :=
  split _ h₁ h₂ hX

theorem of_sq (h : L.Fine (η ^ 2)) (hp : 0 < η) : L.Fine η := by
  have he : η ≤ 1 := by nlinarith [h.one]
  exact h.mono (by nlinarith) he

end Fine
end OAI.NumberTheory.Langlands.Layout
