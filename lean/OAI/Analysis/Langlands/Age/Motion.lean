module

public import OAI.Analysis.Langlands.AgeBasic

/-!
# Moving ages

Left/right shifts translate the **signal**; multiply by `rt` to translate
the age itself. Inversion swaps axes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup
open MeasureTheory.Measure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem int_mp {μ : Measure X} {ν : Measure Y} {q : X → Y} (hq : MeasurePreserving q μ ν)
    {f : Y → E} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (q x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hq.map_eq] at hf ⊢
  exact (integral_map hq.measurable.aemeasurable hf).symm

end

variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G'] [MeasurableSpace G'] [BorelSpace G']
variable {P : Path G} {B : ℝ}

/-- Transport a modulus bound by a measure preserving map intertwining the shifts. -/
theorem Modulus.transport {E : Type*} [NormedAddCommGroup E] {F : TimeGroup G → E}
    (h : Modulus F P B) (hf : Integrable F (kappa G))
    {Q : Path G'} {q : TimeGroup G' → TimeGroup G}
    (hq : MeasurePreserving q (kappa G') (kappa G))
    (hs : ∀ t a s, ∃ u b r, |u| = |t| ∧ ∀ z, q (shift Q t a s z) = shift P u b r (q z)) :
    Modulus (F ∘ q) Q B := by
  intro t a s ht
  obtain ⟨u, b, r, htu, hz⟩ := hs t a s
  simp_rw [Function.comp_apply, hz]
  rw [← htu] at ht ⊢
  rw [int_mp hq (int_delta hf P u b r).aestronglyMeasurable]
  exact h u b r ht

section
variable {E : Type*} [NormedAddCommGroup E] {F : TimeGroup G → E}

theorem Modulus.inv (h : Modulus F P B) (hf : Integrable F (kappa G)) :
    Modulus (fun z => F z⁻¹) P B := by
  apply h.transport hf (measurePreserving_inv _)
  intro t a s
  refine ⟨-t, a, !s, abs_neg t, fun z => ?_⟩
  cases s <;> simp [shift, mul_assoc]

theorem Modulus.left (h : Modulus F P B) (hf : Integrable F (kappa G)) (x : TimeGroup G) :
    Modulus (fun z => F (x * z)) P B := by
  apply h.transport hf (measurePreserving_mul_left _ x)
  intro t a s
  cases s
  · exact ⟨t, x * a, false, rfl, fun z => by simp [shift, mul_assoc]⟩
  · exact ⟨t, a, true, rfl, fun z => by simp [shift, mul_assoc]⟩

theorem Modulus.right (h : Modulus F P B) (hf : Integrable F (kappa G)) (x : TimeGroup G) :
    Modulus (fun z => F (z * x)) P B := by
  apply h.transport hf (measurePreserving_mul_right _ x)
  intro t a s
  cases s
  · exact ⟨t, a, false, rfl, fun z => by simp [shift, mul_assoc]⟩
  · exact ⟨t, x⁻¹ * a, true, rfl, fun z => by simp [shift, mul_assoc]⟩

theorem Modulus.pull (q : G' →ₜ* G) (hq : Function.Surjective q) (P : Path G')
    (h : Modulus F ((TimeGroup.map q).comp P) B) (hf : Integrable F (kappa G)) :
    Modulus (F ∘ TimeGroup.map q) P B := by
  apply h.transport hf (kappa_preserving q hq)
  intro t a s
  refine ⟨t, TimeGroup.map q a, s, rfl, fun z => ?_⟩
  cases s <;> simp [shift]

end

theorem ae_cont_mp {q : TimeGroup G' → TimeGroup G}
    (hq : MeasurePreserving q (kappa G') (kappa G)) (hc : Continuous q)
    {F : TimeGroup G → ℝ} (hf : ∀ᵐ z ∂kappa G, ContinuousAt F z) :
    ∀ᵐ z ∂kappa G', ContinuousAt (F ∘ q) z :=
  (hq.quasiMeasurePreserving.ae hf).mono fun _ hz => hz.comp hc.continuousAt

/-- Shifted exponential envelope. -/
theorem env_shift (x y : ℝ) : Real.exp (-|x + y|) ≤ Real.exp |x| * Real.exp (-|y|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := abs_sub (x + y) x
  rw [add_sub_cancel_left] at h
  linarith

variable {F : TimeGroup G → ℝ}

theorem Regular.inv (h : Regular F) : Regular (fun z => F z⁻¹) where
  measurable := h.measurable.comp measurable_inv
  ae_cont := ae_cont_mp (measurePreserving_inv _) continuous_inv h.ae_cont
  bound := by
    obtain ⟨C, hC, hb⟩ := h.bound
    exact ⟨C, hC, fun z => by simpa using hb z⁻¹⟩
  modulus P := by
    obtain ⟨B, hB, hm⟩ := h.modulus P
    exact ⟨B, hB, hm.inv h.integrable⟩

theorem Regular.left (h : Regular F) (x : TimeGroup G) :
    Regular (fun z => F (x * z)) where
  measurable := h.measurable.comp (measurable_const_mul x)
  ae_cont := ae_cont_mp (measurePreserving_mul_left _ x) (by fun_prop) h.ae_cont
  bound := by
    obtain ⟨C, hC, hb⟩ := h.bound
    refine ⟨C * Real.exp |x.1.toAdd|, by positivity, fun z => (hb _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (env_shift x.1.toAdd z.1.toAdd) hC
  modulus P := by
    obtain ⟨B, hB, hm⟩ := h.modulus P
    exact ⟨B, hB, hm.left h.integrable x⟩

theorem Regular.right (h : Regular F) (x : TimeGroup G) :
    Regular (fun z => F (z * x)) := by
  simpa using (h.inv.left x⁻¹).inv

theorem Regular.pull (h : Regular F) (q : G' →ₜ* G) (hq : Function.Surjective q) :
    Regular (F ∘ TimeGroup.map q) where
  measurable := h.measurable.comp (TimeGroup.map q).continuous.measurable
  ae_cont := ae_cont_mp (kappa_preserving q hq) (TimeGroup.map q).continuous h.ae_cont
  bound := by
    obtain ⟨C, hC, hb⟩ := h.bound
    exact ⟨C, hC, fun z => hb (TimeGroup.map q z)⟩
  modulus P := by
    obtain ⟨B, hB, hm⟩ := h.modulus ((TimeGroup.map q).comp P)
    exact ⟨B, hB, Modulus.pull _ hq _ hm h.integrable⟩

/-- Axis swap. -/
def check (f : Age G) : Age G := ofSig _ f.regular.inv

/-- Left translate the signal. -/
def left (f : Age G) (a : TimeGroup G) : Age G := ofSig _ (f.regular.left a⁻¹)

/-- Right translate the signal. -/
def right (f : Age G) (a : TimeGroup G) : Age G := ofSig _ (f.regular.right a⁻¹)

/-- Pullback along a label quotient. -/
def pull (f : Age G) (q : G' →ₜ* G) (hq : Function.Surjective q) : Age G' :=
  mk (f ∘ TimeGroup.map q) (f.regular.pull q hq)

variable (f : Age G) (a b z : TimeGroup G)

@[simp] theorem sig_check : f.check.sig z = f.sig z⁻¹ := by simp [check]
@[simp] theorem sig_left : (f.left a).sig z = f.sig (a⁻¹ * z) := by simp [left]
@[simp] theorem sig_right : (f.right a).sig z = f.sig (z * a⁻¹) := by simp [right]

theorem check_apply : f.check z = u z⁻¹ * f z⁻¹ := by
  rw [f.check.apply_eq, sig_check, ← rt_inv, rt_mul_sig]

theorem left_apply : f.left a z = (rt a)⁻¹ * f (a⁻¹ * z) := by
  rw [(f.left a).apply_eq, sig_left, f.sig_apply, rt_mul, rt_inv, ← mul_assoc,
    mul_left_comm (rt z)⁻¹, inv_mul_cancel₀ (rt_pos z).ne', mul_one]

theorem right_apply : f.right a z = (rt a)⁻¹ * f (z * a⁻¹) := by
  rw [(f.right a).apply_eq, sig_right, f.sig_apply, rt_mul, rt_inv, ← mul_assoc,
    inv_mul_cancel_left₀ (rt_pos z).ne']

@[simp] theorem check_check : f.check.check = f := sig_ext (by simp)
@[simp] theorem left_one : f.left 1 = f := sig_ext (by simp)
@[simp] theorem right_one : f.right 1 = f := sig_ext (by simp)

theorem left_left : (f.left a).left b = f.left (b * a) := sig_ext (by simp [mul_assoc])
theorem right_right : (f.right a).right b = f.right (a * b) := sig_ext (by simp [mul_assoc])
theorem right_left : (f.right a).left b = (f.left b).right a := sig_ext (by simp [mul_assoc])

theorem left_check : (f.left a).check = f.check.right a⁻¹ := sig_ext (by simp)
theorem right_check : (f.right a).check = f.check.left a⁻¹ := sig_ext (by simp)

@[simp] theorem H_check : H f.check = V f := by
  simp_rw [H_def, check_apply]
  exact int_mp (measurePreserving_inv _) f.integrable_u.aestronglyMeasurable

@[simp] theorem V_check : V f.check = H f := by rw [← H_check, check_check]

@[simp] theorem H_left : H (f.left a) = (rt a)⁻¹ * H f := by
  simp_rw [H_def, left_apply, integral_const_mul]
  rw [int_mp (measurePreserving_mul_left _ a⁻¹) f.integrable.aestronglyMeasurable]

@[simp] theorem H_right : H (f.right a) = (rt a)⁻¹ * H f := by
  simp_rw [H_def, right_apply, integral_const_mul]
  rw [int_mp (measurePreserving_mul_right _ a⁻¹) f.integrable.aestronglyMeasurable]

@[simp] theorem V_left : V (f.left a) = rt a * V f := by rw [← H_check, left_check]; simp
@[simp] theorem V_right : V (f.right a) = rt a * V f := by rw [← H_check, right_check]; simp

section pull

variable (q : G' →ₜ* G) (hq : Function.Surjective q)

@[simp] theorem sig_pull (z) : (f.pull q hq).sig z = f.sig (TimeGroup.map q z) := rfl
theorem pull_apply (z) : f.pull q hq z = f (TimeGroup.map q z) := rfl

@[simp] theorem H_pull : H (f.pull q hq) = H f :=
  int_mp (kappa_preserving q hq) f.integrable.aestronglyMeasurable
@[simp] theorem V_pull : V (f.pull q hq) = V f :=
  int_mp (kappa_preserving q hq) f.integrable_u.aestronglyMeasurable

theorem pull_check : (f.pull q hq).check = f.check.pull q hq := sig_ext (by simp)
theorem pull_left (a) : (f.pull q hq).left a = (f.left (TimeGroup.map q a)).pull q hq :=
  sig_ext (by simp)
theorem pull_right (a) : (f.pull q hq).right a = (f.right (TimeGroup.map q a)).pull q hq :=
  sig_ext (by simp)

def pullLinear : Age G →ₗ[ℝ] Age G' where
  toFun f := f.pull q hq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end pull

variable (g : Age G) (c : ℝ)

@[simp] theorem check_zero : (0 : Age G).check = 0 := sig_ext (by simp)
@[simp] theorem check_add : (f + g).check = f.check + g.check := sig_ext (by simp)
@[simp] theorem check_sub : (f - g).check = f.check - g.check := sig_ext (by simp)
@[simp] theorem check_neg : (-f).check = -f.check := sig_ext (by simp)
@[simp] theorem check_smul : (c • f).check = c • f.check := sig_ext (by simp)
@[simp] theorem check_abs : (|f|).check = |f.check| := sig_ext (by simp)
@[simp] theorem check_sup : (f ⊔ g).check = f.check ⊔ g.check := sig_ext (by simp)
@[simp] theorem check_inf : (f ⊓ g).check = f.check ⊓ g.check := sig_ext (by simp)

@[simp] theorem left_zero : (0 : Age G).left a = 0 := sig_ext (by simp)
@[simp] theorem left_add : (f + g).left a = f.left a + g.left a := sig_ext (by simp)
@[simp] theorem left_sub : (f - g).left a = f.left a - g.left a := sig_ext (by simp)
@[simp] theorem left_neg : (-f).left a = -f.left a := sig_ext (by simp)
@[simp] theorem left_smul : (c • f).left a = c • f.left a := sig_ext (by simp)
@[simp] theorem left_abs : (|f|).left a = |f.left a| := sig_ext (by simp)
@[simp] theorem left_sup : (f ⊔ g).left a = f.left a ⊔ g.left a := sig_ext (by simp)
@[simp] theorem left_inf : (f ⊓ g).left a = f.left a ⊓ g.left a := sig_ext (by simp)

@[simp] theorem right_zero : (0 : Age G).right a = 0 := sig_ext (by simp)
@[simp] theorem right_add : (f + g).right a = f.right a + g.right a := sig_ext (by simp)
@[simp] theorem right_sub : (f - g).right a = f.right a - g.right a := sig_ext (by simp)
@[simp] theorem right_neg : (-f).right a = -f.right a := sig_ext (by simp)
@[simp] theorem right_smul : (c • f).right a = c • f.right a := sig_ext (by simp)
@[simp] theorem right_abs : (|f|).right a = |f.right a| := sig_ext (by simp)
@[simp] theorem right_sup : (f ⊔ g).right a = f.right a ⊔ g.right a := sig_ext (by simp)
@[simp] theorem right_inf : (f ⊓ g).right a = f.right a ⊓ g.right a := sig_ext (by simp)

variable (q : G' →ₜ* G) (hq : Function.Surjective q)

@[simp] theorem pull_zero : (0 : Age G).pull q hq = 0 := rfl
@[simp] theorem pull_add : (f + g).pull q hq = f.pull q hq + g.pull q hq := rfl
@[simp] theorem pull_sub : (f - g).pull q hq = f.pull q hq - g.pull q hq := rfl
@[simp] theorem pull_neg : (-f).pull q hq = -f.pull q hq := rfl
@[simp] theorem pull_smul : (c • f).pull q hq = c • f.pull q hq := rfl
@[simp] theorem pull_abs : (|f|).pull q hq = |f.pull q hq| := rfl
@[simp] theorem pull_sup : (f ⊔ g).pull q hq = f.pull q hq ⊔ g.pull q hq := rfl
@[simp] theorem pull_inf : (f ⊓ g).pull q hq = f.pull q hq ⊓ g.pull q hq := rfl

theorem check_mono : Monotone (check (G := G)) := by
  intro f g h
  rw [← sup_eq_right, ← check_sup, sup_eq_right.mpr h]

theorem left_mono : Monotone (fun f : Age G => f.left a) := by
  intro f g h
  show f.left a ≤ g.left a
  rw [← sup_eq_right, ← left_sup, sup_eq_right.mpr h]

theorem right_mono : Monotone (fun f : Age G => f.right a) := by
  intro f g h
  show f.right a ≤ g.right a
  rw [← sup_eq_right, ← right_sup, sup_eq_right.mpr h]

theorem pull_mono : Monotone (fun f : Age G => f.pull q hq) :=
  fun _ _ h _ => le_iff.mp h _

def checkLinear : Age G →ₗ[ℝ] Age G :=
  ⟨⟨check, fun _ _ => check_add ..⟩, fun _ _ => check_smul ..⟩

def leftLinear : Age G →ₗ[ℝ] Age G :=
  ⟨⟨fun f => f.left a, fun _ _ => left_add ..⟩, fun _ _ => left_smul ..⟩

def rightLinear : Age G →ₗ[ℝ] Age G :=
  ⟨⟨fun f => f.right a, fun _ _ => right_add ..⟩, fun _ _ => right_smul ..⟩

end OAI.Analysis.Langlands.Age
