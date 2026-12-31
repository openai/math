module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintCovariance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Folio
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward

/-!
# Boosting a formal wave

Formal-series counterpart of `Fits.pull_density`; includes reparametrization
of the oscillatory inputs by arbitrary constant factors.
Compare ADS bchirp: transaction on the stencil.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Boost.Fits

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Filter Cal
open EE.Formal Solo
open scoped Matrix

variable [Zoom] [ZoomTheory] {σ : Type} [Finite σ]
variable {f : K4 → Frame} {x : K4 → K4} {y : K4} (e : Fits f x y)
variable {g G : Tensor σ (Fin 4) K KC} (hg : IsMetricAt g (x y))
include e hg

private def localPull (f : Frame) (x : K4 → K4) (g : Tensor σ (Fin 4) K KC) :=
  (((f.α : KC) ^ 2)⁻¹) • pull x g

private theorem upper_pull [EE.Theory] (n : MI σ) :
    upper (pull x g) n y =
      (f y).j⁻¹ * upper g n (x y) * ((f y).j⁻¹)ᵀ := by
  have h := (pullFacts e.chart hg).inv_pull
  rw [← upper_eq_inv hg.det_ne, ← upper_eq_inv (hg.pull e.chart).det_ne,
    EE.Formal.jac, Coeff.map_transpose, ← e.j] at h
  have h' := congrArg (fun B => Series.mat B n) h
  rw [Coeff.right, Coeff.left] at h'
  change _ * upper (pull x g) n y * _ = upper g n (x y) at h'
  rw [← h', Frame.Valid.sandwich e.valid.left e.valid.right_t]

private theorem upper_localPull [EE.Theory] (n : MI σ) :
    upper (localPull (f y) x g) n y =
      ((f y).α ^ 2 : KC) • ((f y).j⁻¹ * upper g n (x y) * ((f y).j⁻¹)ᵀ) := by
  rw [← upper_pull e hg]
  have h := congrArg (fun B => Series.mat B n) ((hg.pull e.chart).upper_smul e.weight_ne)
  rw [localPull]
  rw [Coeff.smul, inv_inv] at h
  exact h

private theorem density_localPull [EE.Theory] (n : MI σ)
    (Λ : KC) {b c : K4 → KC} (hv : c y = (f y).volume (b (x y))) :
    density (Series.C ((f y).cosmo Λ)) (vol (localPull (f y) x g) c) (localPull (f y) x g) n y =
      (f y).charge (density (Series.C Λ) (vol g b) g n (x y)) := by
  have hv' : c y = (((f y).α ^ 2 : KC)⁻¹) ^ 2 * (f y).fee * b (x y) := by
    rw [hv, Frame.volume, inv_pow, ← pow_mul]
  symm
  apply e.valid.charge_eq
  rw [localPull, Frame.cosmo, map_mul, e.j]
  have h := density_smul_pull e.chart hg e.weight_ne (Series.C Λ) b _ hv' n
  dsimp only at h
  rw [inv_inv] at h
  exact h

variable {L : Finset σ} (θ : σ → KC)
variable (hm : ∀ I, I ⊆ L → G (MI.mark I) =ᶠ[hood y] fun z =>
  (∏ i ∈ I, θ i) • (f z).metric (g (MI.mark I) (x z)))
include hm

omit [Finite σ] in
private theorem rotation (Λ : KC) (b : K4 → KC) :
    (Coffer.form Λ b (localPull (f y) x g) y).Rotation (Coffer.form Λ b G y) L 1 1 θ where
  Λ := by rw [one_pow, one_mul]; rfl
  μ := by rw [one_mul]; rfl
  jet I hI := by
    have hn : IsMetricAt (localPull (f y) x g) y :=
      (hg.pull e.chart).smul e.weight_ne
    rw [Coffer.form_jet, Coffer.form_jet, Rod.scale_one, ← Rod.spot_const_smul _ (hn.nice _)]
    symm
    apply Rod.spot_congr ((hn.nice _).smul (nice_const _))
    filter_upwards [hm I hI, e.jac, e.scale] with z hz hj hs
    rw [hz, Frame.metric_apply, Frame.j, hj, hs]
    rfl

variable [EE.Theory] [FolioTheory]

/-- Squarefree upper coefficient in boost coordinates. -/
theorem upper_form :
    upper G (MI.mark L) y =
      (∏ i ∈ L, θ i) • ((f y).α ^ 2 : KC) •
        ((f y).j⁻¹ * upper g (MI.mark L) (x y) * ((f y).j⁻¹)ᵀ) := by
  have h := (rotation e hg θ hm 0 (fun _ => 0)).facts.upper
  rw [Coffer.form_upper, Coffer.form_upper, upper_localPull e hg] at h
  exact h

/-- Squarefree density coefficient in boost coordinates. -/
theorem density_form (Λ : KC) {b c : K4 → KC}
    (hv : c y = (f y).volume (b (x y))) :
    density (Series.C ((f y).cosmo Λ)) (vol G c) G (MI.mark L) y =
      (∏ i ∈ L, θ i) •
        (f y).charge (density (Series.C Λ) (vol g b) g (MI.mark L) (x y)) := by
  have h := (rotation e hg θ hm ((f y).cosmo Λ) c).facts.density
  rw [one_pow, one_mul, one_mul, Coffer.form_density, Coffer.form_density,
      density_localPull e hg _ Λ hv] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Boost.Fits
