module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Paying bills

A bill for a measure μ is a linear functional on real-valued functions,
with two rules:

* on integrable functions, it's the integral;
* on functions dominated a.e. in absolute value by an integrable function,
  it's monotone.

Such extensions always exist; it's useful to just choose one in advance.
This way you don't have to pass around integrability conditions to do algebra.
You can also work without measurability inside a bill.

Used in Paper 9.
-/

@[expose] public section

open Filter MeasureTheory

namespace OAI.Analysis.Langlands

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Dominated a.e. by an integrable function. -/
def Funded (f : Ω → ℝ) : Prop := ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, |f x| ≤ g x

variable {μ} {f g : Ω → ℝ}

theorem Funded.of_integrable (h : Integrable f μ) : Funded μ f :=
  ⟨_, h.abs, .of_forall fun _ => le_rfl⟩

theorem Funded.mono (hg : Funded μ g) (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : Funded μ f := by
  obtain ⟨G, hi, hb⟩ := hg
  exact ⟨G, hi, by filter_upwards [h, hb] using fun _ => le_trans⟩

@[simp] theorem Funded.zero : Funded μ 0 := of_integrable (integrable_zero ..)

theorem Funded.add (hf : Funded μ f) (hg : Funded μ g) : Funded μ (f + g) := by
  obtain ⟨F, hi, hb⟩ := hf
  obtain ⟨G, hi', hb'⟩ := hg
  refine ⟨_, hi.add hi', ?_⟩
  filter_upwards [hb, hb'] with x a b using (abs_add_le ..).trans (add_le_add a b)

theorem Funded.neg (hf : Funded μ f) : Funded μ (-f) :=
  hf.mono (.of_forall fun _ => le_of_eq (abs_neg _))

theorem Funded.sub (hf : Funded μ f) (hg : Funded μ g) : Funded μ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Funded.smul (hf : Funded μ f) (c : ℝ) : Funded μ (c • f) := by
  obtain ⟨F, hi, hb⟩ := hf
  refine ⟨_, hi.const_mul |c|, ?_⟩
  filter_upwards [hb] with x h
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

variable (μ)

/-- A positive extension of the integral, linear on all functions and
positive on the funded ones. -/
structure Bill where
  toLinearMap : (Ω → ℝ) →ₗ[ℝ] ℝ
  integral {f : Ω → ℝ} (hf : Integrable f μ) : toLinearMap f = ∫ x, f x ∂μ
  nonneg {f : Ω → ℝ} (hf : Funded μ f) : (∀ᵐ x ∂μ, 0 ≤ f x) → 0 ≤ toLinearMap f

namespace Bill

variable {μ} (b : Bill μ)

instance : CoeFun (Bill μ) (fun _ => (Ω → ℝ) → ℝ) where
  coe b := b.toLinearMap

theorem mono_diff (hfg : Funded μ (g - f)) (hle : f ≤ᵐ[μ] g) : b f ≤ b g := by
  rw [← sub_nonneg, ← map_sub]
  exact b.nonneg hfg (hle.mono fun _ => sub_nonneg.mpr)

theorem mono (hf : Funded μ f) (hg : Funded μ g) : f ≤ᵐ[μ] g → b f ≤ b g :=
  b.mono_diff (hg.sub hf)

theorem abs_le (hg : Funded μ g) (h : ∀ᵐ x ∂μ, |f x| ≤ g x) : |b f| ≤ b g := by
  have hf : Funded μ f := hg.mono (h.mono fun _ hx => hx.trans (le_abs_self _))
  refine abs_le'.mpr ⟨b.mono hf hg (h.mono fun _ hx => (abs_le'.mp hx).1), ?_⟩
  rw [← map_neg]
  exact b.mono hf.neg hg (h.mono fun _ hx => (abs_le'.mp hx).2)

theorem congr (h : f =ᵐ[μ] g) : b f = b g := by
  rw [← sub_eq_zero, ← map_sub]
  apply abs_nonpos_iff.mp
  have : |b (f - g)| ≤ b 0 :=
    b.abs_le .zero (h.mono fun x hx => by simp [hx])
  simpa only [map_zero] using this

variable (μ)

instance : Nonempty (Bill μ) := by
  let V : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | Funded μ f}
    zero_mem' := Funded.zero
    add_mem' := Funded.add
    smul_mem' := fun c _ hf => Funded.smul hf c }
  let W : Submodule ℝ V := {
    carrier := {f | Integrable f.val μ}
    zero_mem' := integrable_zero ..
    add_mem' := fun hf hg => Integrable.add hf hg
    smul_mem' := fun c _ hf => Integrable.const_mul hf c }
  let I : W →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f.val.val x ∂μ
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun c f => integral_const_mul _ _ }
  let K : PointedCone ℝ V := {
    carrier := {f | ∀ᵐ x ∂μ, 0 ≤ f.val x}
    zero_mem' := show ∀ᵐ _ ∂μ, (0:ℝ) ≤ 0 from Eventually.of_forall fun _ => le_rfl
    add_mem' := by
      rintro f g (hf : ∀ᵐ x ∂μ, 0 ≤ _) (hg : ∀ᵐ x ∂μ, 0 ≤ _)
      exact (hf.and hg).mono fun _ h => add_nonneg h.1 h.2
    smul_mem' := by
      rintro ⟨c, hc⟩ f (hf : ∀ᵐ x ∂μ, 0 ≤ _)
      exact hf.mono fun _ h => mul_nonneg hc h }
  have dense (y : V) : ∃ x : W, x.val + y ∈ K := by
    obtain ⟨g, hi, hb⟩ := y.property
    exact ⟨⟨⟨g, Funded.of_integrable hi⟩, hi⟩, hb.mono fun _ h =>
      neg_le_iff_add_nonneg.mp (abs_le'.mp h).2⟩

  obtain ⟨J, hJ, hJ'⟩ := riesz_extension K ⟨W, I⟩ (fun _ => integral_nonneg_of_ae) dense
  obtain ⟨L, hL⟩ := J.exists_extend
  subst J
  exact ⟨⟨L, fun {f} hf => hJ ⟨⟨f, Funded.of_integrable hf⟩, hf⟩, fun h => hJ' ⟨_, h⟩⟩⟩

/-- A default bill. -/
noncomputable def chosen : Bill μ := Classical.ofNonempty

end Bill
end OAI.Analysis.Langlands
