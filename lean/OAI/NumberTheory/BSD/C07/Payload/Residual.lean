module

public import OAI.NumberTheory.BSD.C07.Payload.Moment
public import OAI.NumberTheory.BSD.C06.Poly.Pair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrated mask squeeze for quaternionic cone calibration

For a mask of phases, the singleton paired cone has quaternionic
matrix entries (on a marker pair y,z) given by its zeroth, first and
second masked moments. This file proves the small-residual assertion
needed for a *simultaneous* paired cone, assuming its masked form is
positive and dominated by the singleton's. The estimate is proportional
to the measure of the mask; hence summable even with arbitrarily many
pieces at each level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open MeasureTheory Filter Topology
open scoped Quaternion RealInnerProductSpace

variable {G : PhaseGroup}

/-- Compress the three entries of the singleton cone matrix furnished by
calibration. `d` includes the width factor of unpaired axes. -/
structure MaskMoments (γ : G → UQuat) (μ : Measure (Z G)) (d : ℝ) (s : Set (Z G)) (H : QPair)
    (y z : Axis) : Prop where
  yy : H.diag y.qrow = d * ∫ p in s, p.freq ∂μ
  yz : H.entry y z = d • ∫ p in s, p.scale γ ∂μ
  zz : H.diag z.qrow = d * μ.real s

namespace MaskMoments

theorem expand (H : QPair) (y z : Axis) (q : ℍ) :
    H.diag (y.qrow - q • z.qrow) =
      H.diag y.qrow - 2 * ⟪q, H.entry y z⟫ + ‖q‖^2 * H.diag z.qrow := by
  have h : (H (q • z.qrow) (q • z.qrow)).re = ‖q‖^2 * H.diag z.qrow := by
    rw [H.smul_right, ← Quaternion.inner_def, H.smul_left, H.self_eq_diag z.qrow]
    have : q * (H.diag z.qrow : ℍ) = H.diag z.qrow • q := by ext <;> simp [mul_comm]
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_comm]
  rw [QPair.diag, H.sub_left, H.sub_right, H.sub_right]
  simp only [Quaternion.re_sub, h]
  rw [← H.herm (q • z.qrow), Quaternion.re_star, H.smul_left, ← H.herm y.qrow z.qrow,
    ← Quaternion.inner_def]
  unfold QPair.diag QPair.entry
  ring

variable {γ : G → UQuat} {L : LayerLaw G} {B : Box} {l e d : ℝ} {y z : Axis} {s : Set (Z G)} {H : QPair}

theorem diag (h : MaskMoments γ (L.coneMoment B l e) d s H y z) (hγ : Measurable γ) (q : ℍ) :
    H.diag (y.qrow - q • z.qrow) =
      d * ∫ p in s, ‖p.scale γ - q‖^2 ∂(L.coneMoment B l e) := by
  rw [expand, h.yy, h.yz, h.zz, real_inner_smul_right]
  have iQ := L.integrable_scale B l e hγ
  have iV := (L.integrable_coneMoment B l e Z.continuous_freq).restrict (s := s)
  have iC := ((innerSL ℝ q).integrable_comp iQ).restrict (s := s)
  have iD : Integrable (fun p : Z G => 2 * ⟪q, p.scale γ⟫) ((L.coneMoment B l e).restrict s) :=
    iC.const_mul _
  have hi : ⟪q, ∫ p in s, p.scale γ ∂(L.coneMoment B l e)⟫ =
      ∫ p in s, ⟪q, p.scale γ⟫ ∂(L.coneMoment B l e) :=
    (innerSL ℝ q).integral_comp_comm iQ.restrict |>.symm
  simp_rw [norm_sub_sq_real, Z.norm_scale, Z.rho_sq, real_inner_comm q (Z.scale _ _)]
  rw [integral_add (iV.sub' iD) (integrable_const _), integral_sub iV iD,
    integral_const_mul, setIntegral_const, hi, smul_eq_mul]
  ring

theorem diag_le (h : MaskMoments γ (L.coneMoment B l e) d s H y z)
    (hγ : Measurable γ) (hd : 0 ≤ d) (hs : MeasurableSet s) {q : ℍ} {ε : ℝ}
    (hε : ∀ p ∈ s, p ∈ B.band.zone G → ‖p.scale γ - q‖ ≤ ε) :
    H.diag (y.qrow - q • z.qrow) ≤ d * ((L.coneMoment B l e).real s * ε^2) := by
  rw [h.diag hγ]
  refine mul_le_mul_of_nonneg_left ?_ hd
  rw [← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _) ?_
  refine (ae_restrict_iff' hs).mpr ?_
  exact (L.ae_coneMoment B l e).mono fun p hp hz =>
    pow_le_pow_left₀ (norm_nonneg _) (hε p hz hp) 2

/-- Squeeze total residual by the singleton moments. -/
theorem squeeze {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    {H H' : ∀ n, ι n → QPair} {s : ∀ n, ι n → Set (Z G)} {q : ∀ n, ι n → ℍ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hγ : Measurable γ) (hd : 0 ≤ d)
    (hs : ∀ n i, MeasurableSet (s n i))
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (s n i) (s n j))
    (hq : ∀ n i, ∀ p ∈ s n i, p ∈ B.band.zone G → ‖p.scale γ - q n i‖ ≤ ε n)
    (hH : ∀ n i, MaskMoments γ (L.coneMoment B l e) d (s n i) (H n i) y z)
    (hp : ∀ n i, (H' n i).Pos)
    (hle : ∀ n i, (H n i - H' n i).Pos) :
    Tendsto (fun n => ∑ i, (H' n i).diag (y.qrow - q n i • z.qrow)) atTop (𝓝 0) := by
  let μ := L.coneMoment B l e
  have ht : Tendsto (fun n => d * (μ.real Set.univ * (ε n)^2)) atTop (𝓝 0) := by
    simpa using ((hε.pow 2).const_mul (μ.real Set.univ)).const_mul d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun n => Finset.sum_nonneg fun i _ => hp n i _) (.of_forall fun n => ?_)
  calc
    ∑ i, (H' n i).diag (y.qrow - q n i • z.qrow)
        ≤ ∑ i, d * (μ.real (s n i) * (ε n)^2) := by
          refine Finset.sum_le_sum fun i _ =>
            le_trans ?_ ((hH n i).diag_le hγ hd (hs n i) (hq n i))
          have h := hle n i (y.qrow - q n i • z.qrow)
          rwa [QPair.diag, QPair.sub_apply, Quaternion.re_sub, sub_nonneg] at h
    _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul,
            ← measureReal_iUnion_fintype (hdisj n) (hs n)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (sq_nonneg _)) hd

end MaskMoments

end OAI.NumberTheory.BSD.C07
