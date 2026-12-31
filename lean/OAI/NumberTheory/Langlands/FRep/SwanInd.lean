module

public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
public import OAI.NumberTheory.Langlands.FRep.Swan
public import OAI.NumberTheory.Langlands.FixedInd

/-!
# Swan conductor of an induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open UpperRam Filter MeasureTheory

variable {k : Type} [Field k]
  {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']
  (X : FRep k W')
  {f : W' →ₜ* W} [f.toMonoidHom.range.FiniteIndex]
  {g : ℝ ≃o ℝ} {e δ : ℕ} (hf : Extension f g e δ)

theorem ramCodim_ind (r : ℝ) :
    (X.ind f.toMonoidHom).ramCodim r =
      hf.compatible.d * (((e : ℝ) / ramIndex f r) * X.ramCodim (g r)) +
      (hf.compatible.d * X.dim * e) * (1 - (ramIndex f r : ℝ)⁻¹) := by
  have h := X.relIndex_mul_fixedDim_ind f.toMonoidHom (ram r)
  rw [hf.index, hf.comap_ram] at h
  change ramIndex f r * _ = _ at h
  apply_fun (fun n : ℕ => (n : ℝ)) at h
  push_cast at h
  have hi : Function.Injective f.toMonoidHom := hf.isOpenEmbedding.injective
  have hr : (ramIndex f r : ℝ) ≠ 0 := by exact_mod_cast (hf.ramIndex_pos r).ne'
  rw [ramCodim, ramCodim, dim_ind _ hi, hf.index]
  push_cast
  field_simp
  linear_combination -h

variable {X}

include hf in
theorem RamFinite.ind (hx : X.RamFinite) : (X.ind f.toMonoidHom).RamFinite := by
  rw [ramFinite_iff] at *
  filter_upwards [g.tendsto_atTop.eventually hx, hf.eventually_ramIndex] with r h1 h2
  rw [ramCodim_ind _ hf, h1, h2]
  simp

/-- Induction formula for the Swan conductor. -/
theorem swan_ind (hx : X.RamFinite) :
    (X.ind f.toMonoidHom).swan =
      hf.compatible.d * (X.swan + X.dim * ((δ : ℝ) + 1 - e)) := by
  let a := (hf.compatible.d : ℝ) * X.dim * e
  have h : hf.compatible.d * X.swan = ∫ r in Set.Ioi (0 : ℝ),
      (X.ind f.toMonoidHom).ramCodim r - a * (1 - (ramIndex f r : ℝ)⁻¹) := by
    rw [swan, hf.integral_change, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only [a]
    rw [ramCodim_ind _ hf, add_sub_cancel_right]
  rw [integral_sub (hx.ind hf).integrable (hf.integrable_different.const_mul a),
    integral_const_mul] at h
  rw [← hf.different, mul_add, h, swan]
  unfold a
  ring

end OAI.NumberTheory.Langlands.FRep
