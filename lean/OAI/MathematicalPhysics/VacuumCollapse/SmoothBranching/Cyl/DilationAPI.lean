module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks

/-!
# Changing scale on a torus patch

A torus analysis device for cylinder estimates (see `Cyl.Defs`):
pull a field back by a dilation *on a patch*, cutting off smoothly
and extending periodically. In particular this is the transition
`look` after `patch`, with dyadic scale.

The API includes ordinary Sobolev bounds with **sharp leading
constant modulo a lower norm**. This sharpness lets us transfer
high-frequency small-error estimates between a wide patch and the
unit scale, even when the dilation itself would not be harmless in
the constants. Used for the high part of the C-method linear
solver (manuscript Zb).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Micro
open scoped ContDiff Topology

variable {n : ℕ} {E F : Type*} {x : V n} {a : ℝ} {η θ : V n → ℝ}

/-- Mask is safe also on the other scale: no overlaps on either side. -/
structure Portal (a : ℝ) (η : V n → ℝ) : Prop where
  pos : 0 < a
  mask : Mask η
  small : ∀ ⦃x⦄, x ∈ tsupport η → ‖a • x‖ < 1 / 4

theorem Mask.portal (h : Mask η) (ha : 0 < a) (hs : a ≤ 1) :
    Portal a η :=
  ⟨ha, h, fun _ hx => by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt (h.region hx).2⟩

def revMask (a : ℝ) (η : V n → ℝ) (y : V n) : ℝ := η (a⁻¹ • y)

theorem revMask_apply (ha : a ≠ 0) (η : V n → ℝ) (x : V n) :
    revMask a η (a • x) = η x := by rw [revMask, inv_smul_smul₀ ha]

theorem revMask_revMask (ha : a ≠ 0) (η : V n → ℝ) :
    revMask a⁻¹ (revMask a η) = η := by
  funext x
  change revMask a η (a⁻¹⁻¹ • x) = η x
  rw [inv_inv, revMask_apply ha]

theorem Portal.rev (h : Portal a η) : Portal a⁻¹ (revMask a η) := by
  let K := (a • ·) '' tsupport η
  have hc : IsCompact K := h.mask.annular.compact.image ((continuous_id (X := V n)).const_smul a)
  have hs : Function.support (revMask a η) ⊆ K :=
    fun x hx => ⟨_, subset_tsupport η hx, smul_inv_smul₀ h.pos.ne' x⟩
  refine ⟨inv_pos.mpr h.pos, ⟨h.mask.smooth.comp (contDiff_id.const_smul a⁻¹),
    K, hc, ?_, hs⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨smul_ne_zero h.pos.ne' (h.mask.region hx).1, h.small hx⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := closure_minimal hs hc.isClosed hy
    rw [inv_smul_smul₀ h.pos.ne']
    exact (h.mask.region hx).2

theorem Portal.of_subset (h : Portal a η) (hs : Function.support θ ⊆ tsupport η)
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ θ x) : Portal a θ :=
  ⟨h.pos, h.mask.of_subset hs hd, fun _ hx =>
    h.small (closure_minimal hs (isClosed_tsupport η) hx)⟩

theorem Portal.mul_off (h : Portal a η) (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ θ x) :
    Portal a (η * θ) :=
  h.of_subset (fun _ hx => subset_tsupport η (left_ne_zero_of_mul hx))
    fun _ hx => h.mask.smooth.contDiffAt.mul (hd _ hx)

/-- Overlap of two masks on different scales. -/
theorem portal_mul (ha : 0 < a) (hη : Mask η) (hθ : Mask θ) :
    Portal a (fun x => η x * θ (a • x)) := by
  refine ⟨ha, hη.mul_off (θ := fun x => θ (a • x)) fun _ _ =>
    (hθ.smooth.comp (contDiff_id.const_smul a)).contDiffAt, ?_⟩
  have hs : Function.support (fun x => η x * θ (a • x)) ⊆ (a • ·) ⁻¹' tsupport θ :=
    fun _ hx => subset_tsupport θ (right_ne_zero_of_mul hx)
  exact fun _ hx => (hθ.region (closure_minimal hs
    ((isClosed_tsupport θ).preimage ((continuous_id (X := V n)).const_smul a)) hx)).2

section

variable [AddCommMonoid E] [Module ℝ E]

def cutScale (a : ℝ) (η : V n → ℝ) : (V n → E) →ₗ[ℝ] (V n → E) where
  toFun f := wrapFun fun x => η x • f (a • x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

theorem cutScale_def (a : ℝ) (η : V n → ℝ) (f : V n → E) :
    cutScale a η f = wrapFun (fun x => η x • f (a • x)) := rfl

attribute [irreducible] cutScale

theorem tPer_cutScale (a : ℝ) (η : V n → ℝ) (f : V n → E) : TPer (cutScale a η f) := by
  rw [cutScale_def]; exact tPer_wrapFun _

theorem cutScale_apply (a : ℝ) (η : V n → ℝ) (f : V n → E) (x : V n) :
    cutScale a η f x = η (wrap x) • f (a • wrap x) := by rw [cutScale_def]; rfl

theorem cutScale_eq (a : ℝ) (η : V n → ℝ) (f : V n → E) (hx : ‖x‖ < 1 / 2) :
    cutScale a η f x = η x • f (a • x) := by rw [cutScale_apply, wrap_eq hx]

theorem cutScale_map [AddCommMonoid F] [Module ℝ F]
    (a : ℝ) (η : V n → ℝ) (f : V n → E) (L : E →ₗ[ℝ] F) :
    cutScale a η (L ∘ f) = L ∘ (cutScale a η f) := by
  funext x
  simp only [cutScale_apply, Function.comp_apply, map_smul]

theorem look_patch (i j : ℤ) (η θ : V n → ℝ) (v : V n → E) :
    look i η (patch j θ v) =
      cutScale (2 ^ (i - j)) (fun x => η x * θ (dy (i - j) x)) v := by
  funext x
  rw [look_apply, patch_apply, ← dy_add, ← sub_eq_neg_add, cutScale_apply, mul_smul]
  rfl

theorem Portal.cutScale_cutScale (h : Portal a η) (b : ℝ) (θ : V n → ℝ) (f : V n → E) :
    cutScale a η (cutScale b θ f) = cutScale (b * a) (fun x => η x * θ (a • x)) f := by
  funext y
  rw [cutScale_apply, cutScale_apply (b * a), mul_smul b a, mul_smul]
  by_cases hy : η (wrap y) = 0
  · rw [hy, zero_smul, zero_smul]
  rw [cutScale_eq _ _ _ ((h.small (subset_tsupport η hy)).trans (by norm_num))]

end

theorem Mask.contDiff_cutScale [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    (h : Mask η) (hk : k ≤ ∞) (a : ℝ) {f : V n → E} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (cutScale a η f) := by
  rw [cutScale_def]
  exact (h.short.smul_left (fun x => f (a • x))).contDiff_wrap
    ((h.smooth.of_le hk).smul (hf.comp (contDiff_id.const_smul a)))

/-- Matrix coefficient of a rescaling. -/
def cutScaleK (a : ℝ) (η : V n → ℝ) (i j : Λ n) : ℂ :=
  ft (fun y => (η y : ℂ)) (freq i - a • freq j)

class DilationAPI : Prop where
  dilatePair {n : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
      [CompleteSpace G] {a : ℝ} {η : V n → ℝ} (h : Portal a η) (B : E →L[ℝ] F →L[ℝ] G)
      {f : V n → E} {g : V n → F}
      (pf : TPer f) (pg : TPer g) (cf : Continuous f) (cg : Continuous g) :
    (∫ x, B (cutScale a η f x) (g x) ∂tvol) =
      (a ^ n)⁻¹ • ∫ x, B (f x) (cutScale a⁻¹ (revMask a η) g x) ∂tvol

  analyze_cutScale {n : ℕ} {a : ℝ} {η : V n → ℝ} (h : Portal a η)
      {f : V n → ℂ} (pf : TPer f) (cf : Continuous f) (i : Λ n) :
    HasSum (fun j => cutScaleK a η i j * analyze f j) (analyze (cutScale a η f) i)

  cutScaleK_bound {n : ℕ} {η : V n → ℝ} (hη : Mask η) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a (i j : Λ n),
      ‖cutScaleK a η i j‖ ≤ C * brk (freq i - a • freq j) ^ s

  /-- Sharp scaling bound with a lower-norm remainder, uniform on bounded
  ranges of scale for fixed masks. -/
  cutScale_bound {n : ℕ} {η : V n → ℝ} (hη : Mask η) {M : ℝ}
      (hm : ∀ y, |η y| ≤ M) (s : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a}, Portal a η → a ∈ Icc A⁻¹ A →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V n → E} {r₁ r₂},
        TorBall (sob s) f r₁ → TorBall (sob (s - 1)) f r₂ →
        TorBall (sob s) (cutScale a η f) (M * a ^ (s - (n : ℝ) / 2) * r₁ + C * r₂)

namespace Portal
export DilationAPI (dilatePair analyze_cutScale)
end Portal

export DilationAPI (cutScaleK_bound cutScale_bound)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
