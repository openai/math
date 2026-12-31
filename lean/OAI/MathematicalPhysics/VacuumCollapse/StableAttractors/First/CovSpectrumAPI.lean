module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfFrameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Banked
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.SpectrumWork -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Gas

-- internal

/-!
# Frozen spectrum regularity

[V] D2.1. Evaluate
`spectrum` using the root, polarization frame, and aggregate density of
`Roll` divided by temporal flux (`Beam.fluxwt`).

Regularity and a positivity criterion for this spectrum, and two lemmas
for the abstract covariance. Uses `Cov.SpectrumWork`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

-- begin internal

open Filter MeasureTheory Gauge Roll Cov
open scoped ComplexConjugate

-- end internal

section
variable [Trial]

theorem spectrum_k (c : Cell) (x : X 4) (ξ : X 3) :
    (spectrum c).k x ξ = Ray.cov (c.g x) 0 ξ := /-impl-/ (rfl)

theorem spectrum_pol (c : Cell) (x : X 4) (ξ : X 3) :
    (spectrum c).pol x ξ = Root.pol (c.g x) ((spectrum c).k x ξ) := /-impl-/ (rfl)

theorem spectrum_d (c : Cell) (x : X 4) (ξ : X 3) :
    (spectrum c).d x ξ =
      Roll.density c 0 x ξ / Beam.fluxwt (c.g x) ξ := /-impl-/ (rfl)

end

section
open scoped Dominance
variable [Run]
attribute [local instance] Run.curr
variable {c : ℋ Cell}

-- begin internal

private theorem d_support (hc : Background c) {x : ℋ (X 4)} {ξ : ℋ (X 3)}
    (hd : Ev (density c 0 x ξ ≠ 0)) : N.Mag 0 ξ :=
  hc.density_hard (variation_zero _ 1) (by dominance only) (x, ξ)
    (hd.mono fun h => subset_tsupport _ h)

private theorem density_right_zero (hc : Background c) :
    Ev (∀ x, density c 0 x 0 = 0) := by
  refine Ev.forall_iff.mpr fun x => ?_
  by_contra h
  dominance only [d_support hc (Ev.not_iff.mpr h)]

attribute [local instance] Root.matAxes
open Beam.Path

private theorem spot_spectrum {g : ℋ Met} (hg : Climate g) {x : ℋ (X 4)}
    (hx : Ev (x ≠ 0)) {ξ : ℋ (X 3)} (hξ : N.Mag 0 ξ) : Spot (g x) ξ :=
  ⟨hg.banked hx, hξ⟩

private theorem fits_spectrum {g : ℋ Met} (hg : Climate g) {x : ℋ (X 4)}
    (hx : Ev (x ≠ 0)) {ξ : ℋ (X 3)} :
    N.g.Fits ⊤ (fun q => (g q.1, q.2)) (x, ξ) (bid x) 1 := by
  have hp : N.g.Fits ⊤ (fun q => q) (x, ξ) (bid x) (bid x) := Fits.id
  have hl : N.g.Sym ⊤ (fun q => g q.1) (x, ξ) (bid x) 1 :=
    thenSym hp.fst (by simpa only [one_div] using hg.metric x hx)
  exact fits_pair hl.drift.fits_one hp.snd

-- end internal

/-- Regularity. For the density: off the support of the Roll density we
don't need to estimate flux; on it, frequency size and its inverse cost
subpower, so the flux likewise and the symbol estimates apply. -/
theorem spectrum_regular (hc : Roll.Background c) :
    Spectrum.Regular N (spectrum c) := /-impl-/ {
  d_nonneg := by
    evt [density_right_zero hc, hc.climate.temporal] with hz ht
    intro x hx ξ
    change 0 ≤ density c 0 x ξ / Beam.fluxwt (c.g x) ξ
    by_cases h : ξ = 0
    · rw [h, hz, zero_div]
    · exact div_nonneg (density_nonneg ..) (Venue.fw ⟨(ht x hx).1, h⟩).le
  d_hard x _ ξ hd := d_support hc (hd.mono fun h => (div_ne_zero_iff.mp h).1)
  k_time := Ev.all (fun _ _ _ _ => X.tail_cons _ _)
  k_sym _ hx _ hξ :=
    (thenSym (fits_spectrum hc.climate hx) (spot_spectrum hc.climate hx hξ).cov_sym :)
  pol_sym _ hx _ hξ :=
    (thenSym (fits_spectrum hc.climate hx) (spot_spectrum hc.climate hx hξ).pol_sym :)
  d_sym x hx ξ := by
    by_cases hs : Ev ((x, ξ) ∈ tsupport (Function.uncurry (density c 0)))
    · have hd := hc.density_sym (variation_zero _ 1) (by dominance only) hx ξ
      have hξ : N.Mag 0 ξ := hc.density_hard (variation_zero _ 1) (by dominance only) (x, ξ) hs
      have hs' := spot_spectrum hc.climate hx hξ
      have hm := hs'.flux_mag.2
      have hw := thenSym (fits_spectrum hc.climate hx) hs'.flux_sym
      refine (hd.div hw ?_ hm.ne_zero).mono (by dominance only)
      simpa only [Function.uncurry, Real.rpow_zero] using hm.dom
    · refine Sym.zero.congr ?_
      evt [Ev.not_iff.mpr hs] with hn
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with q hq
      exact div_eq_zero_iff.mpr (.inl hq) }

/-- Positive spectral density somewhere in frequency given macro brightness
at this event, with inverse-subpower margins. -/
theorem spectrum_bright (hc : Roll.Background c) {a : ℋ Red.Anchor} (ha : Red.Banked a c)
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) {ξ : ℋ (X 3)} (hξ : N.Mag 0 ξ)
    (hb : N.Lo 0 (Red.bright c x ξ)) :
    Spectrum.Bright N (spectrum c) x := /-impl-/ by
  obtain ⟨η, h⟩ := hc.bright ha hx hξ hb
  have hη : N.Mag 0 η := d_support (x := x) hc (by dominance only [h])
  have hw : N.Mag 0 (Beam.fluxwt (c.g x) η) :=
    (spot_spectrum hc.climate hx hη).flux_mag
  exact ⟨η, show N.Lo 0 (density c 0 x η / Beam.fluxwt (c.g x) η) by dominance only [h, hw]⟩

theorem spectrum_per (hc : Roll.Background c) :
    Ev (DSS.Per per (spectrum c).d ∧ DSS.Per per (spectrum c).k ∧
      DSS.Per per (spectrum c).pol) := /-impl-/ by
  evt [hc.inputs.per_g, hc.density_per (variation_zero _ 1) (by dominance only)] with hg hd
  simp only [DSS.Per, spectrum, hg _, hd _, implies_true, and_self]

theorem continuous_spectrum_d {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
    {b : ℋ (A → Cell)} (hb : Roll.JCell b) (hc : ∀ z : ℋ A, Roll.Background (b z)) :
    Ev (∀ x, Continuous (fun z => (spectrum (b z)).d x)) := /-impl-/ by
  have hr : Ev (∀ z, ∀ x, density (b z) 0 x 0 = 0) :=
    Ev.forall_dep.mpr fun z => density_right_zero (hc z)
  have ht : Ev (∀ z, ∀ x ≠ 0, Temporal ((b z).g x)) :=
    Ev.forall_dep.mpr fun z => (hc z).climate.temporal.mono fun h x hx => (h x hx).1
  evt [hr, ht, hb.metric 0, hb.density_family hc jcell_zero 0] with zr temp gm de
  refine fun x => continuous_pi fun ξ => ?_
  change Continuous (fun z => density (b z) 0 x ξ / Beam.fluxwt ((b z).g x) ξ)
  by_cases hx : x = 0
  · simp only [hx, density_zero, zero_div]; exact continuous_const
  by_cases hv : ξ = 0
  · simp only [hv, zr, zero_div]; exact continuous_const
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hs := Venue.mk (temp z x hx) hv
  have hw : ContinuousAt (fun z => Beam.fluxwt ((b z).g x) ξ) z :=
    let hh : ContinuousAt (Function.uncurry Beam.fluxwt) ((b z).g x, ξ) := hs.flux_smooth.continuousAt
    hh.comp_of_eq (f := fun a => ((b a).g x, ξ))
      ((jointParam (gm z x hx)).prodMk continuousAt_const) rfl
  exact (jointParam (de z (x, ξ) hx)).div hw hs.fw.ne'

end

namespace Spectrum

/-- Transfer a derivative to the other leg, paying the sign. -/
theorem cov_cons (s : Spectrum) (x : X 4) (i : Fin 4) (p : JetProbe) (b : X 4)
    (q : JetProbe) (c : X 4) :
    s.cov x {p with w := i :: p.w} b q c = -s.cov x p b {q with w := i :: q.w} c := /-impl-/ by
  unfold Spectrum.cov
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have step (p : JetProbe) (b : X 4) :
      s.mode x ξ a {p with w := i :: p.w} b =
        Complex.I * (s.k x ξ i) * s.mode x ξ a p b := by
    simp only [Spectrum.mode, JetProbe.plane, List.map_cons, List.prod_cons]
    ring
  have sign (r : ℝ) (u v : ℂ) :
      Complex.I * r * u * conj v = -(u * conj (Complex.I * r * v)) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  dsimp only
  rw [step, step, sign, Complex.neg_re, mul_neg, mul_neg]

/-- Smooth variation of covariance for the zero-offset probes. -/
theorem Regular.cov_sym {N : Scale} {s : ℋ Spectrum} (hs : Regular N s)
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) (p q : JetProbe) :
    N.g.Sym ⊤ (fun x => s.cov x p 0 q 0) x (fun _ => (len x)⁻¹) 1 := /-impl-/ by
  unfold Spectrum.cov
  refine Sym.sum _ fun a _ => sym_over hs hx (fun ξ hξ => ?_)
  have hm (p : JetProbe) : N.g.Sym ⊤ (fun z => s.mode z.1 z.2 a p 0) (x, ξ) (bid x) 1 :=
    symPlane (b := 0) (hs.k_sym x hx ξ hξ)
      (by simp only [dotProduct_zero]; exact Drift.const _)
      ((hs.pol_sym x hx ξ hξ).apply a) p
  have hm' := mulUnit (hm p) ((hm q).clm Complex.conjCLE.toContinuousLinearMap)
  exact mulUnit (Sym.fixed 2) (hm'.clm Complex.reCLM)

end Spectrum

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
