module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStripProbes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Feeding slice bounds into bulk with a slab envelope

Multiplying a field uniformly controlled on slices by any ℓ² envelope
(on time slabs) gives a bulk estimate. We also bound radial powers in
slice L² uniformly at the truncation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching

open MeasureTheory Set SmoothBranching.Ultra Filter

namespace Tube

private lemma Good.xpower_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Tube} {T : ℝ} (h : u.Good T)
    {f : V 4 → E} (hf : Integrable f (u.slice T)) :
    (∫ z, f z ∂u.slice T) = ∫ r in u.b T..u.a,
      (2 - r)^2 • ∫ q, f (polar T r (sph.incl q)) ∂sph.area 2 :=
  (u.integral_slice f).trans ((sph.annulus_integral (n := 2) (sub_nonneg.mpr h.a_lt.le)
    (sub_le_sub_left h.gap.le _) (u.integrable_slice_iff.mp hf)).trans
    (intervalIntegral.integral_comp_sub_left _ _).symm)

public lemma slice_x_rpow_bound {p : ℝ} (hp : -1 < p) :
    ∃ C : ℝ, ∀ (u : Tube) (T : ℝ), u.Good T → (∫ z, x z ^ p ∂u.slice T) ≤ C := by
  let M := (sph.area 2).real univ
  let f (r : ℝ) := (2 - r)^2 * (M * r^p)
  refine ⟨∫ r in 0..(2:ℝ), f r, fun u T h => ?_⟩
  have hf : ContinuousOn (fun z => x z ^ p) (u.face T) :=
    continuous_x.continuousOn.rpow_const fun _ hz =>
      Or.inl (h.x_pos (u.face_subset h.top_mem hz)).ne'
  rw [h.xpower_polar (u.integrable_slice hf)]
  have he (r : ℝ) (hr : r ∈ uIcc (u.b T) u.a) :
      (2 - r)^2 • (∫ q, x (polar T r (sph.incl q)) ^ p ∂sph.area 2) = f r := by
    rw [uIcc_of_le h.gap.le] at hr
    have he (q : sph 2) := x_polar T (hr.2.trans_lt h.a_lt) (sph.rad_incl q)
    simp only [he, integral_const]
    rfl
  rw [intervalIntegral.integral_congr he]
  apply intervalIntegral.integral_mono_interval (h.b_pos _).le h.gap.le h.a_lt.le
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hr =>
      mul_nonneg (sq_nonneg _) (mul_nonneg measureReal_nonneg (Real.rpow_nonneg hr.1.le _))
  · exact ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul M).continuousOn_mul
      ((continuous_const.sub continuous_id').pow 2).continuousOn

end Tube

namespace Drum.Time

variable {d : Drum} (t : d.Time)

public lemma slice_x_rpow {a : ℝ} (ha : -1/2 < a) :
    ∀ᶠ p in t.slice.probes, x p.x ^ a ≲ p.A := by
  obtain ⟨C,hC⟩ := Tube.slice_x_rpow_bound (show -1 < a+a by linarith)
  have hc : ∀ [UIdx], Continuous (fun z : d.zone.Loc => x z ^ a) :=
    (continuous_x.comp continuous_subtype_val).rpow_const fun z =>
      Or.inl (d.good.x_pos z.property).ne'
  have hint [UIdx] : (∫ z, (x (d.zone.loc z) ^ a)^2 ∂t.slice.m) ≤ C := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hC _ _ t.good)
    filter_upwards [t.slice.lives] with z hz
    let y : d.zone.Loc := ⟨z,hz⟩
    change (x (d.zone.loc y) ^ a)^2 = x z ^ (a+a)
    rw [d.zone.loc_val, Real.rpow_add (d.good.x_pos hz), pow_two]
  have hm : √(∫ z, (x (d.zone.loc z) ^ a)^2 ∂t.slice.m) ≲{false} 1 :=
    Bound.of_at √C (.of_forall (by
      intro i
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hint))
  simpa only [one_mul, Rel] using (t.slice.mass_iff hc).mp hm

open Kerr.Gauge

/-- Charge a slice bound to bulk after multiplying by a slab envelope `g`. -/
public lemma envelope_bulkOn {ε : Hy ℝ} {θ : Bool}
    (g : Hy (ℕ → ℝ)) (hg : Often fun k A => g k ≲ A)
    (s : Hy (Set (V 4))) (hs : Ev (MeasurableSet s))
    (f : ∀ [UIdx], d.zone.Loc → ℝ) (hf : ∀ [UIdx], Continuous f)
    (h : ∀ u : d.Time, u ≤ t → ∀ᶠ p in u.slice.probes,
      Ev (p.x.val ∈ s) → f p.x ≲{θ} ε * p.A) :
    ∀ᶠ p in t.bulk.probes,
      Ev (p.x.val ∈ s) → g (current (p.x.val 0)) * f p.x ≲{θ} ε * p.A := by
  apply t.bulk_of_oftenOn (fun z => g (current (z.val 0)) * f z) (fun z => z.val ∈ s)
  refine hg.mono ?_
  intro k A hk
  filter_upwards [t.strip_current k, t.strip_of_slicesOn (k := k) hf hs
    (fun u hu => h u (hu.mono fun hu => (slab_subset hu).2))] with p hep hp hs
  have he : Ev (g (current (p.x.val 0)) = g k) := hep.mono fun h => congrArg _ h
  exact (Rel.mul_right ((Bound.of_ev_eq he).trans hk) (hp hs)).trans
    (Bound.of_ev_eq (.of_forall (by intro i; rw [← mul_assoc, mul_comm A])))

end Drum.Time

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
