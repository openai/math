module
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Algebraic raw moments

A linear extension of the integral to all scalar functions, to organize
calculations for polynomial moments of tags. This agrees with the actual
integral for integrable functions, and similarly for the successive-use
expression on products if the whole function is integrable. Thus, when
expanding an integrable polynomial for linear cancellation, we avoid
repeatedly justifying integrability of individual terms.

No boundedness or positivity is asserted.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace OAI.NumberTheory.BSD.C11

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

@[expose] public section

/-- A linear functional on all scalar functions. -/
def RawMean (Ω : Type*) := (Ω → ℝ) →ₗ[ℝ] ℝ

namespace RawMean

-- Function-like notation for calculations; intentionally not bundled syntax.
section
variable {X : Type*}

def eval (L : RawMean X) : (X → ℝ) → ℝ :=
  (show (X → ℝ) →ₗ[ℝ] ℝ from L)

instance : CoeFun (RawMean X) (fun _ => (X → ℝ) → ℝ) where
  coe := eval

variable (L : RawMean X) (f g : X → ℝ) (c : ℝ)

def linear (L : RawMean X) : (X → ℝ) →ₗ[ℝ] ℝ := L

theorem zero : L (fun _ => 0) = 0 := map_zero L.linear

theorem neg : L (fun x => -f x) = -L f := map_neg L.linear f

theorem add : L (fun x => f x + g x) = L f + L g := map_add L.linear f g

theorem sub : L (fun x => f x - g x) = L f - L g := map_sub L.linear f g

theorem cmul : L (fun x => c * f x) = c * L f := map_smul L.linear c f

theorem mulc : L (fun x => f x * c) = L f * c := by
  simp_rw [mul_comm _ c]
  exact L.cmul f c

theorem divc : L (fun x => f x / c) = L f / c := by
  simp_rw [div_eq_mul_inv]
  exact L.mulc f c⁻¹

theorem cong {f g : X → ℝ} (h : ∀ x, f x = g x) : L f = L g :=
  congrArg _ (funext h)

theorem sum {ι : Type*} (s : Finset ι) (p : ι → X → ℝ) :
    L (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, L (p i) := by
  simp_rw [← Finset.sum_apply]
  exact map_sum L.linear p s

variable {Y : Type*}

/-- Product mean, integrating the right variable first. -/
def prod (M : RawMean Y) : RawMean (X × Y) :=
  show _ →ₗ[ℝ] ℝ from
  { toFun := fun p => L fun x => M fun y => p (x,y)
    map_add' := by intros; simp only [Pi.add_apply, add]
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, cmul] }

variable (M : RawMean Y)

theorem prod_apply (p : X × Y → ℝ) : L.prod M p = L (fun x => M fun y => p (x,y)) := rfl

theorem prod_factor (f : X → ℝ) (g : Y → ℝ) :
    L.prod M (fun z => f z.1 * g z.2) = L f * M g := by
  simp only [prod_apply, cmul, mulc]

end
end RawMean
end

private theorem raw_exists : ∃ L : RawMean Ω, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  let V : Submodule ℝ (Ω → ℝ) :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun h k => Integrable.add h k
      smul_mem' := fun c _ h => Integrable.smul c h }
  let p : V →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f.1 x ∂μ
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun c f => integral_smul c f.1 }
  obtain ⟨L, h⟩ := p.exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun h (⟨f,hf⟩ : V)⟩

public section

/-- An arbitrary algebraic linear extension of the integral. -/
def rawMean : RawMean Ω := (raw_exists μ).choose

variable {μ} {f g : Ω → ℝ}

theorem raw_eq (hf : Integrable f μ) : rawMean μ f = ∫ x, f x ∂μ :=
  (raw_exists μ).choose_spec f hf

theorem raw_const [IsProbabilityMeasure μ] (c : ℝ) : rawMean μ (fun _ => c) = c := by
  rw [raw_eq (integrable_const _)]
  simp

theorem raw_congr (h : f =ᵐ[μ] g) : rawMean μ f = rawMean μ g := by
  have hd : (fun x => f x - g x) =ᵐ[μ] fun _ => 0 :=
    h.mono fun _ e => sub_eq_zero.mpr e
  rw [← sub_eq_zero, ← RawMean.sub, raw_eq ((integrable_zero ..).congr hd.symm),
    integral_congr_ae hd]
  exact integral_zero ..

theorem raw_le (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ᵐ[μ] g) :
    rawMean μ f ≤ rawMean μ g := by
  rw [raw_eq hf, raw_eq hg]
  exact integral_mono_ae hf hg h

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}

theorem raw_prod_eq [SFinite μ] [SFinite ν] {p : Ω × Ω' → ℝ} (hp : Integrable p (μ.prod ν)) :
    (rawMean μ).prod (rawMean ν) p = ∫ z, p z ∂(μ.prod ν) := by
  rw [integral_prod p hp, RawMean.prod_apply, ← raw_eq hp.integral_prod_left]
  apply raw_congr
  exact hp.prod_right_ae.mono fun x hx => raw_eq hx

theorem raw_prod_fst [IsProbabilityMeasure ν] (f : Ω → ℝ) :
    (rawMean μ).prod (rawMean ν) (fun z => f z.1) = rawMean μ f := by
  simp only [RawMean.prod_apply, raw_const]

theorem raw_prod_snd [IsProbabilityMeasure μ] (g : Ω' → ℝ) :
    (rawMean μ).prod (rawMean ν) (fun z => g z.2) = rawMean ν g := by
  simp only [RawMean.prod_apply, raw_const]

end
end OAI.NumberTheory.BSD.C11
