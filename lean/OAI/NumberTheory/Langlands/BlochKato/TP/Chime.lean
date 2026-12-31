module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Marker heights, via Gram data

One **fixed** list is used throughout TP, even as the Lie level
rises. The time part acts trivially on these particular markers in
normalized coordinates: they're in the very center of the spectrum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped InnerProductSpace ComplexConjugate
open TimeGroup

/-- The height Gram data. Intended meaning:
`gram g i j = ⟪ρ(g⁻¹)vᵢ,vⱼ⟫ = ⟪vᵢ,ρ(g)vⱼ⟫`. -/
structure Chime (K d : Type) where
  gram : K → Matrix d d ℂ

namespace Chime

variable {K d : Type} (χ : Chime K d)

def cross [Fintype d] (r s : d → ℂ) (g : K) : ℂ :=
  ∑ i, ∑ j, conj (r i) * s j * χ.gram g i j

variable [Group K]

/-- A unit marker is available. -/
def Spare : Prop :=
  ∃ i : d, χ.gram 1 i i = 1

def wt [Fintype d] (r : d → ℂ) : ℝ := (χ.cross r r 1).re

def pair [Fintype d] (r s : d → ℂ) (z : TimeGroup K) : ℝ :=
  scale z * χ.wt r + χ.wt s + 2 * Real.sqrt (scale z) * (χ.cross r s z.2).re

variable [TopologicalSpace K]

def Lesser (q : LieQuotient K) : Prop :=
  ∀ g h : K, q.proj g = q.proj h → χ.gram g = χ.gram h

def push (q : LieQuotient K) : Chime q.G d where
  gram g := χ.gram (q.proj_surjective g).choose

variable {χ} {q : LieQuotient K}

theorem Lesser.mono (h : χ.Lesser q) {q'} (le : q ≤ q') : χ.Lesser q' := by
  intro a b e
  apply h
  simpa using congrArg (LieQuotient.projOfLE le) e

theorem Lesser.push_gram (h : χ.Lesser q) (g : K) :
    (χ.push q).gram (q.proj g) = χ.gram g :=
  h _ _ (q.proj_surjective _).choose_spec

variable [Fintype d]

theorem Lesser.push_cross (h : χ.Lesser q) (r s : d → ℂ) (g : K) :
    (χ.push q).cross r s (q.proj g) = χ.cross r s g := by
  simp only [cross, h.push_gram]

theorem Lesser.push_wt (h : χ.Lesser q) (r : d → ℂ) :
    (χ.push q).wt r = χ.wt r := by
  rw [wt, ← map_one q.proj, h.push_cross, wt]

theorem Lesser.push_pair (h : χ.Lesser q) (r s : d → ℂ) (z : TimeGroup K) :
    (χ.push q).pair r s (TimeGroup.map q.proj z) = χ.pair r s z := by
  rw [pair, h.push_wt, h.push_wt, map_apply_snd, h.push_cross, scale_map, pair]

variable (χ)

structure Sound : Prop where
  continuous_cross (r s : d → ℂ) : Continuous (χ.cross r s)
  herm (r s : d → ℂ) (g : K) : conj (χ.cross r s g) = χ.cross s r g⁻¹
  wt_nonneg (r : d → ℂ) : 0 ≤ χ.wt r
  pair_nonneg (r s : d → ℂ) (z : TimeGroup K) : 0 ≤ χ.pair r s z

/-- Realization by a finite list of vectors (recorded by the linear extension `v`).
See `cross_inv_v`, `wt_v`, `pair_v` for the right-action formulas. -/
structure Implements (H : HilbRep (TimeGroup K))
    (v : (d → ℂ) →ₗ[ℂ] H) : Prop where
  unitary : H.Unitary
  cross_v (r s : d → ℂ) (z : TimeGroup K) :
    ⟪v r, H.ρ z (v s)⟫_ℂ = χ.cross r s z.2

variable {χ}

theorem Sound.continuous_pair (h : χ.Sound) (r s : d → ℂ) :
    Continuous (χ.pair r s) := by
  have := h.continuous_cross r s
  unfold pair
  fun_prop

variable {H : HilbRep (TimeGroup K)} {v : (d → ℂ) →ₗ[ℂ] H}

theorem Implements.cross_inv_v (h : χ.Implements H v) (r s : d → ℂ) (z : TimeGroup K) :
    ⟪H.ρ z⁻¹ (v r), v s⟫_ℂ = χ.cross r s z.2 := by
  let f : H →ₗᵢ[ℂ] H := ⟨(H.ρ z).toLinearMap, h.unitary z⟩
  rw [← f.inner_map_map]
  change ⟪H.ρ z (H.ρ z⁻¹ (v r)), H.ρ z (v s)⟫_ℂ = _
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self, h.cross_v]

theorem Implements.wt_v (h : χ.Implements H v) (r : d → ℂ) :
    ‖v r‖ ^ 2 = χ.wt r := by
  have t := h.cross_v r r 1
  rw [map_one, one_apply_eq_self] at t
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), t]
  rfl

theorem Implements.pair_v (h : χ.Implements H v) (r s : d → ℂ) (z : TimeGroup K) :
    ‖(Real.sqrt (scale z) : ℂ) • H.ρ z⁻¹ (v r) + v s‖ ^ 2 = χ.pair r s z := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (scale_pos z).le, inner_smul_left,
    h.unitary, h.wt_v, h.wt_v, h.cross_inv_v, pair]
  simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

theorem Implements.sound (h : χ.Implements H v) : χ.Sound where
  continuous_cross r s := by
    rw [show χ.cross r s = (fun g => ⟪v r, H.ρ (1,g) (v s)⟫_ℂ) from
      funext fun g => (h.cross_v r s (1,g)).symm]
    exact continuous_const.inner ((H.continuous_ρ _).comp (continuous_const.prodMk continuous_id))
  herm r s g := by
    have t := h.cross_inv_v r s (1,g)
    change conj (χ.cross r s (1, g).2) = _
    rw [← t, inner_conj_symm, h.cross_v]
    rfl
  wt_nonneg r := by rw [← h.wt_v]; positivity
  pair_nonneg r s z := by rw [← h.pair_v]; positivity

end Chime
end OAI.NumberTheory.Langlands.BlochKato.TP
