module

public import OAI.NumberTheory.Langlands.FRep.Swan
import OAI.NumberTheory.Langlands.FRep.FixedTensor
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Bounds for the Swan conductor of tensor products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open UpperRam Filter MeasureTheory Module

variable {k : Type} [Field k] {W : Type*} [Group W] {X Y : FRep k W}

theorem Embeds.codim_fixed_le (h : X.Embeds Y) (S : Subgroup W) :
    X.dim + Y.fixedDim S ≤ Y.dim + X.fixedDim S := by
  obtain ⟨f, hf⟩ := h
  let A := X.fixedSubmodule S
  let B := Y.fixedSubmodule S
  let i := A.mapQ B f.toLinearMap (fun x hx => (f.fixedSubmodule S ⟨x, hx⟩).2)
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m
    obtain ⟨x, rfl⟩ := A.mkQ_surjective m
    intro e
    have hx := (Submodule.Quotient.mk_eq_zero B (x := f x)).mp e
    apply (Submodule.Quotient.mk_eq_zero A).mpr
    intro g
    apply hf
    rw [f.isIntertwining]
    exact hx g
  change finrank k X + finrank k B ≤ finrank k Y + finrank k A
  have := A.finrank_quotient_add_finrank
  have := B.finrank_quotient_add_finrank
  have := LinearMap.finrank_le_finrank_of_injective hi
  omega

variable [TopologicalSpace W] [WeilDegree W] [UpperRam W]

theorem Embeds.ramCodim_le (h : X.Embeds Y) (r : ℝ) : X.ramCodim r ≤ Y.ramCodim r := by
  rw [ramCodim, ramCodim, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
  exact_mod_cast h.codim_fixed_le (ram r)

theorem RamFinite.of_embeds (hy : Y.RamFinite) (h : X.Embeds Y) : X.RamFinite := by
  rw [ramFinite_iff] at hy ⊢
  filter_upwards [hy] with r hr
  exact le_antisymm ((h.ramCodim_le r).trans hr.le) (X.ramCodim_nonneg r)

theorem Embeds.swan_le (h : X.Embeds Y) (hy : Y.RamFinite) : X.swan ≤ Y.swan :=
  integral_mono (hy.of_embeds h).integrable hy.integrable h.ramCodim_le

theorem RamFinite.tensor (hx : X.RamFinite) (hy : Y.RamFinite) : (X.tensor Y).RamFinite := by
  filter_upwards [hx, hy] with r hr hr'
  exact le_ker_tensor _ _ _ hr hr'

section

variable (X Y) (r : ℝ)

theorem ramCodim_tensor_trivial (hx : ram r ≤ X.ρ.ker) :
    (X.tensor Y).ramCodim r = X.dim * Y.ramCodim r := by
  rw [ramCodim, ramCodim, dim_tensor, fixedDim_tensor_trivial _ _ _ hx,
    Nat.cast_mul, Nat.cast_mul, mul_sub]

theorem ramCodim_tensor_le :
    (X.tensor Y).ramCodim r ≤ X.dim * Y.ramCodim r + Y.dim * X.ramCodim r := by
  have h : (X.fixedDim (ram r) : ℝ) * Y.fixedDim (ram r) ≤ (X.tensor Y).fixedDim (ram r) := by
    exact_mod_cast X.mul_fixedDim_le Y (ram r)
  have h' := mul_nonneg (X.ramCodim_nonneg r) (Y.ramCodim_nonneg r)
  unfold ramCodim at *
  rw [dim_tensor, Nat.cast_mul]
  linarith

theorem le_ramCodim_tensor :
    X.dim * Y.ramCodim r ≤ (X.tensor Y).ramCodim r + Y.dim * X.ramCodim r := by
  have h := ((X.embeds_fixed (ram r)).tensor (.refl Y)).ramCodim_le r
  rw [ramCodim_tensor_trivial _ _ _ (X.le_ker_fixed _), dim_fixed] at h
  have h' := mul_le_mul_of_nonneg_right (Y.ramCodim_le r) (X.ramCodim_nonneg r)
  unfold ramCodim at *
  linarith

end

theorem swan_tensor_le (hx : X.RamFinite) (hy : Y.RamFinite) :
    (X.tensor Y).swan ≤ X.dim * Y.swan + Y.dim * X.swan := by
  have hf := Integrable.const_mul hy.integrable (X.dim : ℝ)
  have hg := Integrable.const_mul hx.integrable (Y.dim : ℝ)
  rw [swan, swan, swan, ← integral_const_mul, ← integral_const_mul, ← integral_add hf hg]
  exact integral_mono (hx.tensor hy).integrable (hf.add hg) (X.ramCodim_tensor_le Y)

theorem le_swan_tensor (hx : X.RamFinite) (hy : Y.RamFinite) :
    X.dim * Y.swan ≤ (X.tensor Y).swan + Y.dim * X.swan := by
  have hf := Integrable.const_mul hy.integrable (X.dim : ℝ)
  have hg := Integrable.const_mul hx.integrable (Y.dim : ℝ)
  rw [swan, swan, swan, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hx.tensor hy).integrable hg]
  exact integral_mono hf ((hx.tensor hy).integrable.integrable.add hg) (X.le_ramCodim_tensor Y)

end OAI.NumberTheory.Langlands.FRep
