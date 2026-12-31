module

public import OAI.NumberTheory.Langlands.ArchRS.Balance
public import OAI.NumberTheory.Langlands.Arch.Tensor
public import OAI.NumberTheory.Langlands.ArchRS.GJ.Basic
public import OAI.NumberTheory.Langlands.Arch.Rect.RectBasic
public import OAI.NumberTheory.Langlands.Arch.Rect.RectFormula
import OAI.NumberTheory.Langlands.HaarBasic
import OAI.NumberTheory.Langlands.MGL.UnipQLemmas
import OAI.NumberTheory.Langlands.Arch.Rect.RectCovariant
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.Topology.Langlands.SubgroupSecondCountable

/-!
# Rank step identities via rectangular kernel

Assuming convergence here. Inserting the rectangular kernel for one
Whittaker function expresses a Rankin–Selberg integral as one of
lower rank with `GJ.T` on the other Whittaker function.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS

open Arch MGL RS Arch.Rect GJ Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise _root_.Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]

variable {a : LocalChar K} {s : ℂ} {ψ : AddCharacter K}

private def kernel (ψ : AddCharacter K) (P : Test n K) (h g : MGL n K) : ℂ :=
  ∫ u : unip n K, P ((h⁻¹).val * u.val.val * g.val) * ψ⁻¹.whit u ∂(du _)

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] in
private lemma nu_det {g : MGL m K} {h : MGL n K} (he : det g = det h) (t : ℂ) :
    nu t g = nu t h := by
  have : detNorm g = detNorm h := congrArg uvol he
  simp [nu_apply, this]

private lemma integral_kernel {Y : MGL n K → ℂ} (hY : ψ⁻¹.IsWhittaker Y)
    (hi : Converges a Y s) (P : Test n K) (h : MGL n K) :
    ∫ g, kernel ψ P h g * Y g * wt a s g ∂(unipLocalQ n K) =
      wt a s h * T P a Y s h := by
  rw [T, Z_translate, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
      Z, (isQHaar_unipLocalQ _ _).integral measurable_subtype_coe (hi _)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [kernel, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  have he : det (u.val * g) = det g := by rw [map_mul, det_of_mem_unip u.prop, one_mul]
  simp only [fn, left_apply, Subgroup.coe_subtype, hY u g, Units.val_mul, Matrix.mul_assoc,
    wt_apply, nu_det he, he]
  ring

variable {b : ℝ} {X : MGL m K → ℂ} {Φ : 𝓢(Rect.Mat m K, ℂ)}

private lemma fold (he : Estimates m ψ) (hx : Input m ψ b X)
    {j : MGL n K → MGL (m+1) K} (hj : Continuous j)
    {S : MGL n K → ℂ} (hc : Continuous S)
    (hi : Integrable (fun g => dAbs ψ Φ X a (j g) * S g) (unipLocalQ n K))
    {F : MGL n K → ℂ} {G : MGL m K → ℂ} (hF : ∀ g, D ψ Φ X a (j g) * S g = F g)
    (hG : ∀ h, ∫ g, dFn ψ Φ X a (j g) h * S g ∂(unipLocalQ n K) = G h) :
    Balance (unipLocalQ n K) F (unipLocalQ m K) G := by
  refine balance_fubini (fun g h => dFn ψ Φ X a (j g) h * S g) ?_
    (fun g => by rw [integral_mul_const]; exact hF g) hG
  rw [integrable_prod_iff]
  · refine ⟨.of_forall fun g => (he.integrable_dFn hx Φ a (j g)).mul_const (S g), ?_⟩
    apply hi.norm.congr
    filter_upwards with g
    simp [dAbs, Function.uncurry, integral_mul_const]
    exact .inl (integral_nonneg fun _ => norm_nonneg _)
  · exact (((measurable_dFn ψ Φ a hx.continuous.measurable).comp
      ((hj.measurable.comp measurable_fst).prodMk measurable_snd)).mul
          (hc.measurable.comp measurable_fst)).aestronglyMeasurable

private def tailWt (a : LocalChar K) (h : MGL m K) : ℂ :=
  (a (det h) : ℂ)⁻¹ * nu (-((m+1)/2)) h

local notation "d" => embedUL (Nat.le_succ m)

section Equal

variable {P : Test (m+1) K} {f : 𝓢(Fin (m+1) → K, ℂ)}

private lemma kernel_embed (hp : RowSplit P Φ f) (h : MGL m K) (g : MGL (m+1) K) :
    kernel ψ P (d h) g = A ψ Φ h g * f (lastRow g) := by
  rw [A, ← integral_mul_const, kernel]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  have he : ((d h⁻¹).val * u.val.val * g.val) (Fin.last m) = lastRow g := by
    rw [← Units.val_mul, ← Units.val_mul, ← funext (lastRow_apply _), mul_assoc,
      lastRow_mul_of_mem_mirab (embedUL_mem_mirab _ _ (Nat.lt_succ_self _)),
      lastRow_mul_of_mem_unip u.prop]
  rw [← map_inv, hp, he, ← frame_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, frame_embed, aFn]
  ring

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] in
private lemma tail_embed (a : LocalChar K) (s : ℂ) (h : MGL m K) :
    tailWt a h * wt a s (d h) = nu (s - 1/2) h := by
  rw [tailWt, wt_apply, nu_det (det_embedUL _ _), det_embedUL, mul_mul_mul_comm,
    inv_mul_cancel₀ (Units.ne_zero _), one_mul, ← nu_add]
  push_cast
  ring_nf

variable {Y : MGL (m+1) K → ℂ}

/-- Rank step for equal-rank integral. -/
lemma balance_equal (he : Estimates m ψ) (hx : Input m ψ b X) (hp : RowSplit P Φ f)
    (hy : ψ⁻¹.IsWhittaker Y) (hc : Continuous Y) (hg : Converges a Y s)
    (hi : Integrable (equalL Y f s (fun g => dAbs ψ Φ X a g)) (unipLocalQ _ K)) :
    Balance (unipLocalQ _ K) (equalL Y f s (D ψ Φ X a))
      (unipLocalQ _ K) (adjL X s (T P a Y s)) := by
  let S g := Y g * f (lastRow g) * nu s g
  have hS : Continuous S := by unfold S; fun_prop
  have e (Z : MGL (m+1) K → ℂ) (g) : Z g * S g = equalL Y f s Z g := by
    change _ = ieqFn Y Z f s g
    unfold ieqFn S
    ring
  refine fold he hx continuous_id hS ?_ (e _) (fun h => ?_)
  · exact hi.congr (.of_forall fun g => (e _ g).symm)
  calc
    _ = X h * tailWt a h * ∫ g, kernel ψ P (d h) g * Y g * wt a s g ∂(unipLocalQ _ K) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g => ?_)
      dsimp only [id, S]
      rw [kernel_embed hp, wt_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, nu_add]
      unfold dFn tailWt
      ring
    _ = iadjFn (T P a Y s) X s h := by
      rw [integral_kernel hy hg, iadjFn, ← tail_embed a]
      ring

end Equal

section Adj

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] in
private lemma tail_mul (a : LocalChar K) (s : ℂ) (h : MGL m K) :
    tailWt a h * wt a s h * detNorm h = nu s h := by
  have : (detNorm h : ℂ) = nu 1 h := by simp [nu_apply]
  rw [tailWt, wt_apply, mul_mul_mul_comm, inv_mul_cancel₀ (Units.ne_zero _), one_mul,
    this, ← nu_add, ← nu_add]
  ring_nf

variable {P : Test m K} {f : 𝓢(Fin m → K, ℂ)} {Y : MGL m K → ℂ}

/-- Rank step for adjacent-rank integral. -/
lemma balance_adj (hstd : ψ = stdCharacter K ∨ ψ = (stdCharacter K)⁻¹)
    (he : Estimates m ψ) (hf : Formulas m ψ) (hx : Input m ψ b X) (hp : ColSplit Φ P f)
    (hy : ψ⁻¹.IsWhittaker Y) (hc : Continuous Y) (hg : Converges a Y s)
    (hi : Integrable (adjL Y s (fun g => dAbs ψ Φ X a g)) (unipLocalQ _ K)) :
    Balance (unipLocalQ _ K) (adjL Y s (D ψ Φ X a))
      (unipLocalQ _ K) (equalL X (vecFT ψ⁻¹ f) s (T P a Y s)) := by
  let S g := Y g * nu (s - 1/2) g
  have hS : Continuous S := by unfold S; fun_prop
  have e (Z : MGL (m+1) K → ℂ) (g) : Z (d g) * S g = adjL Y s Z g :=
    (mul_assoc ..).symm
  refine fold he hx (continuous_embedUL _) hS ?_ (e _) (fun h => ?_)
  · exact hi.congr (.of_forall fun g => (e _ g).symm)
  calc
    _ = X h * tailWt a h * detNorm h * vecFT ψ⁻¹ f (lastRow h) *
          ∫ g, kernel ψ P h g * Y g * wt a s g ∂(unipLocalQ _ K) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g => ?_)
      dsimp only [S]
      have ha : A ψ Φ h (d g) = detNorm h * vecFT ψ⁻¹ f (lastRow h) * kernel ψ P h g :=
        hf.A_embed hstd Φ P f hp h g
      rw [dFn, ha, nu_det (det_embedUL _ _), det_embedUL, wt_apply,
        show s + (m-1)/2 = (s - 1/2) + m/2 by ring, nu_add, tailWt]
      ring
    _ = ieqFn X (T P a Y s) (vecFT ψ⁻¹ f) s h := by
      rw [integral_kernel hy hg, ieqFn, ← tail_mul a]
      ring

end Adj

end OAI.NumberTheory.Langlands.ArchRS
