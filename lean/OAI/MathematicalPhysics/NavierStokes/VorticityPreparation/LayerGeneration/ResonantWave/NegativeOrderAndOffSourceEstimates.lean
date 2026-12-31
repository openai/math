module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.ResonantWave.Impulse
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Fourier.RectangularTorus.Integral


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.ResonantWave

open Set Filter VortexLayer
open scoped ContDiff FastVector Real Topology

open Metric _root_.MeasureTheory

/-- Budget for projection estimates; fixed constants. -/
public class SmallChange (p : TierBudgets) : Prop where
  tail : TailBS.C ≤ p.tierBudget 0
  near : shellC 3 * newtonC ≤ p.tierBudget 0

public lemma eventually_small : ∀ᶠ p in funded, SmallChange p := by
  filter_upwards [pennies TailBS.C, pennies (shellC 3 * newtonC)] with p h h' using ⟨h, h'⟩

section

/-!
## Off-field consequences of divergence-form estimates

The weak price is the cost of writing an impulse as a sum of bounded
fields and derivatives of bounded fields. We check the estimates we
need (moment and velocity tail) on these building blocks separately;
no geometry here.
-/

def outer (L r : ℝ) (m : R3 → R3) := biotSavart L (curl m) - biotSavart r (curl m)

local notation "C" => TailBS.C

def loss (L r : ℝ) := (9 / (r / TailBS.C)) * (TailBS.C * (1 + Real.log (L / r)))

/-- Package of linear weak estimates. -/
structure Weak (L : ℝ) (m : R3 → R3) (P : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  moment {J : R3 → R3} (hs : ContDiff ℝ 1 J) (hp : IsPer L J)
      (hb : ∀ x, max ‖J x‖ ‖fderiv ℝ J x‖ ≤ 1) :
    |∫ x in perBox L, dot (m x) (J x)| ≤ P * L ^ 3
  tail {r : ℝ} (hr : 0 < r) (hrL : r ≤ L) (hr' : r ≤ 1) (x : R3) :
    JetBoundAt 2 2 (r / TailBS.C) (outer L r m) x (loss L r * P)

namespace Weak

variable {L P Q : ℝ} {m n : R3 → R3}

lemma moment_aux (hL : 0 < L) (hm : ∀ x, ‖m x‖ ≤ P) (hn : ∀ x, ‖n x‖ ≤ 1) :
    |∫ x in perBox L, dot (m x) (n x)| ≤ P * L ^ 3 := by
  rw [← real_volume_perBox hL]
  exact norm_setIntegral_le_of_norm_le_const (volume_perBox_lt_top L) fun x _ =>
    (norm_dot_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (hn x)).trans (hm x))

variable [KernelTheory]

lemma of_size (hL : 0 < L) (hm : ContDiff ℝ ∞ m) (hs : ∀ x, ‖m x‖ ≤ P) : Weak L m P where
  smooth := hm
  moment _ _ hb := moment_aux hL hs fun x => (le_max_left ..).trans (hb x)
  tail := by
    intro r hr hrL hr' x
    have h := TailBS.jetNorm (x := x) hr hrL (hm.of_le (by simp)) (fun y _ => hs y) 2
    refine h.weaken ?_
    rw [loss, mul_assoc (9 / _)]
    refine le_mul_of_one_le_left h.nonneg ?_
    have hc := TailBS.one_le
    exact (one_le_div (by positivity)).mpr
      (((div_le_one (by positivity)).mpr (hr'.trans hc)).trans (by norm_num))

lemma of_pd (hL : 0 < L) (hm : ContDiff ℝ ∞ m) (hp : IsPer L m)
    (hs : ∀ x, ‖m x‖ ≤ P) (i) : Weak L (partialDeriv i m) P where
  smooth := contDiff_partialDeriv hm _ (by simp)
  moment {J} hJ hper hb := by
    have e := integral_perBox_partialDeriv_bil hL (dotCLM ℝ) (hm.of_le (by simp)) hJ hp hper i
    change (∫ x in perBox L, dot (partialDeriv i m x) (J x)) = _ at e
    rw [e, abs_neg]
    exact moment_aux (n := partialDeriv i J) hL hs
      fun x => (norm_partialDeriv_le i).trans ((le_max_right ..).trans (hb x))
  tail := by
    intro r hr hrL _ x
    -- Put the derivative on the velocity tail instead.
    have hc : ContDiff ℝ 1 (curl m) := contDiff_curl hm (by decide)
    have hd a (ha : 0 < a) (y) : DifferentiableAt ℝ (biotSavart a (curl m)) y :=
      (contDiff_biotSavart (k := 1) hc (.inl ha)).differentiable (by simp) _
    have hc' : partialDeriv i (curl m) = curl (partialDeriv i m) :=
      funext fun _ => curl_op.partialDeriv_comm i (hm.contDiffAt.of_le (by decide))
    have e : outer L r (partialDeriv i m) = partialDeriv i (outer L r m) := by
      unfold outer
      rw [← hc', biotSavart_partialDeriv hc (.inl hL), biotSavart_partialDeriv hc (.inl hr)]
      exact funext fun _ => (partialDeriv_sub i (hd L hL _) (hd r hr _)).symm
    rw [e]
    have hc₀ := TailBS.one_le
    exact ((TailBS.jetNorm hr hrL (hm.of_le (by simp)) (fun y _ => hs y) 3).partialDeriv i
      (by positivity)).weaken (by norm_num [pdCost, loss, mul_assoc])

lemma add (hm : Weak L m P) (hn : Weak L n Q) : Weak L (m + n) (P + Q) where
  smooth := hm.smooth.add hn.smooth
  moment {J} hJ hp hb := by
    simp_rw [Pi.add_apply, dot_add_left]
    have hh {f : R3 → R3} (hf : ContDiff ℝ ∞ f) :
        IntegrableOn (fun x => dot (f x) (J x)) (perBox L) volume := by
      apply continuous_integrableOn_perBox
      exact ((dotCLM ℝ).continuous.comp hf.continuous).clm_apply hJ.continuous
    rw [integral_add (hh hm.smooth) (hh hn.smooth), add_mul]
    exact (abs_add_le ..).trans (add_le_add (hm.moment hJ hp hb) (hn.moment hJ hp hb))
  tail := by
    intro r hr hrL hr' x
    rw [outer, biotSavart_curl_add hm.smooth hn.smooth (.inl (hr.trans_le hrL)),
      biotSavart_curl_add hm.smooth hn.smooth (.inl hr), add_sub_add_comm, mul_add]
    exact (hm.tail hr hrL hr' x).add (hn.tail hr hrL hr' x)

lemma of_divergence (hL : 0 < L) (hm : ContDiff ℝ ∞ m)
    {H : Fin 3 → R3 → R3} (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hp : ∀ i, IsPer L (H i))
    (h : ∀ x, (∀ i, ‖H i x‖ ≤ P) ∧ ‖m x - ∑ i, partialDeriv i (H i) x‖ ≤ P) :
    Weak L m (4 * P) := by
  let D := ∑ i, partialDeriv i (H i)
  have hd (i) := of_pd hL (hH i) (hp i) (fun x => (h x).1 i) i
  have hD : Weak L D (P + P + P) := by
    unfold D
    rw [Fin.sum_univ_three]
    exact ((hd 0).add (hd 1)).add (hd 2)
  have hG : Weak L (m - D) P := of_size hL (hm.sub hD.smooth)
    fun x => by simpa [D] using (h x).2
  simpa only [sub_add_cancel, show P + (P + P + P) = 4 * P by ring] using hG.add hD

lemma off (hm : Weak L m P) {r : ℝ} (hr : 0 < r) (hrL : r ≤ L) (hr' : r ≤ 1)
    {x} (hx : ∀ y ∈ ball x (2 * r), m y = 0) :
    JetBoundAt 2 2 (r / TailBS.C) (biotSavart L (curl m)) x (loss L r * P) := by
  refine (hm.tail hr hrL hr' x).congr ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  have ha z (hz : z ∈ closedBall y r) : ‖curl m z‖ ≤ 0 := by
    have h : z ∈ ball x (2 * r) := (dist_triangle z y x).trans_lt
      (by rw [two_mul]; exact add_lt_add_of_le_of_lt hz hy)
    have he : m =ᶠ[𝓝 z] 0 := (isOpen_ball.eventually_mem h).mono hx
    rw [curl_op.congr he, curl_op.zero, Pi.zero_apply, norm_zero]
  have he : biotSavart r (curl m) y = 0 := by simpa using TailBS.near_le hr ha
  rw [outer, Pi.sub_apply, he, sub_zero]

end Weak

end

/-! ## Weak estimate for the spectator -/

section
variable (d : Rigging) (w : Resonance) (t : ℝ)

def stripe (x : R3) := (A d * w.τ) • Profile.g d (w.read x)

def primitive := d.spec.push d.L t (stripe d w)

def coef (i : Fin 3) (x : R3) :=
  (d.spec.L t x ez i) • transp (d.spec.L t x).inverse ez

/-- The slow matrix (the i index is for divergence). Estimates as a
smooth coefficient are only needed inside the chart image. -/
def matrix (i : Fin 3) := d.spec.push d.L t (coef d t i)
end

lemma ax_ez {c : Chart} {t} (hr : 0 < c.R t) :
    c.ax t ez = (c.R t ^ 2)⁻¹ • ez := by
  rw [Chart.ax, smul_apply, vertScale_ez, smul_smul]
  congr 1; field_simp

namespace Setup
variable {d : Rigging} {w : Resonance} (s : Setup d w)
variable {t : ℝ} {x y : R3}
include s

lemma stripe_desc : d.spec.Descends (stripe d w) :=
  ((s.striped (f := Profile.g d) (fun x => (Profile.periods d x).2.1)).post
    (fun z => (A d * w.τ) • z)).descends

lemma stripe_supp :
    d.spec.Supported (tsupport d.specBase.hot) (stripe d w) := by
  intro x _ hx; rw [stripe, (s.quiet hx).2, smul_zero]

lemma coef_desc (ht : t ∈ Span d) (i) : d.spec.Descends (coef d t i) := by
  intro x y hx hy h
  rw [coef, coef, s.hd.chartSpec.fits.descends_L ht hx hy h]

lemma primitive_smooth (ht : t ∈ Span d) : ContDiff ℝ ∞ (primitive d w t) :=
  have hc : ContDiff ℝ ∞ (stripe d w) :=
    contDiff_const.fun_smul ((Profile.smooth_g d).comp w.read.contDiff)
  (s.hd.chartSpec.fits.cx_push s.hd.chartSpec.interior le_rfl
    (cxOn_space fun _ _ _ => hc.contDiffAt) (fun _ _ => s.stripe_desc)
    (fun _ _ => s.stripe_supp)).contDiff ht

lemma primitive_deriv (ht : t ∈ Span d) (hx : d.spec.LabelAt d.L t y x) :
    fderiv ℝ (primitive d w t) y (d.spec.L t x ez) =
      source d w x * (d.W t ^ 2)⁻¹ := by
  obtain ⟨hx, k, rfl⟩ := hx
  have c := s.hd.chartSpec.fits
  let v := perShift d.L k
  have he : (fun z => primitive d w t (d.spec.F t z + v)) =ᶠ[𝓝 x] stripe d w :=
    (c.dom_open.eventually_mem hx).mono fun _ hz =>
      c.push_labelAt ht s.stripe_desc ⟨hz, k, rfl⟩
  have h := ((s.primitive_smooth ht).differentiable (by simp) _).hasFDerivAt.comp x
    ((c.diff ht hx).hasFDerivAt.add_const v)
  calc
    _ = fderiv ℝ (stripe d w) x (d.spec.ax t ez) := by
      rw [(h.congr_of_eventuallyEq he.symm).fderiv]; rfl
    _ = _ := by
      have hg := ((Profile.smooth_g d).differentiable (by simp) _).hasFDerivAt.comp x
        w.read.hasFDerivAt
      rw [ax_ez (c.R_pos ht)]
      have hd : HasFDerivAt (stripe d w) _ x := hg.const_smul (A d * w.τ)
      rw [map_smul, hd.fderiv, smul_apply, ContinuousLinearMap.comp_apply, read_ez, map_smul]
      change (d.W t ^ 2)⁻¹ * ((A d * w.τ) * (w.a₂ * partialDeriv 2 (Profile.g d) _)) = _
      rw [Profile.g_pd, source]; ring

lemma reconstruct (ht : t ∈ Span d) (hx : d.spec.LabelAt d.L t y x) :
    ∑ i, partialDeriv i (primitive d w t) y • matrix d t i y = m d w t y := by
  rw [s.m_axes ht hx, ← s.primitive_deriv ht hx, fderiv_eq_sum_partialDeriv, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [matrix, s.hd.chartSpec.fits.push_labelAt ht (s.coef_desc ht i) hx, coef, smul_smul,
      smul_eq_mul, mul_comm]

variable {K : ℝ}

lemma matrix_jet (ht : t ∈ Span d) (hk : d.p.tierBudget 98200 ≤ K)
    (c : ChartBound d.spec {t} K) (hx : d.spec.LabelAt d.L t y x) (i) (k) :
    JetBoundAt k 2 (K ^ 16)⁻¹ (matrix d t i) y (K ^ 10) := by
  have hfit : ChartFits d.spec {t} d.L := ⟨c.toIsChart, s.hd.chartSpec.fits.pos,
    by rintro _ rfl; exact s.hd.chartSpec.fits.small _ ht⟩
  have hm : JetBoundAt k 2 (4 * K)⁻¹ (fun z => coef d t i (x + d.spec.ax t z)) 0 (K ^ 10) :=
    ((((c.jet_L rfl hx.1 k).clm_apply (.const ez)).coord i).smul
      ((c.jet_inverse_L rfl hx.1 k).map_of_le_one
        Blueprint.verticalRow Blueprint.row_norm)).weaken (by rw [norm_ez]; payfund [hk])
  exact (hfit.jet_push c rfl (s.coef_desc ht i) hx le_rfl
    (by payfund [hk]) (by payfund [hk]) hm).shrink (by payfund [hk])

lemma primitive_size (ht : t ∈ Span d) (hk : d.p.tierBudget 98200 ≤ K)
    (hx : d.spec.LabelAt d.L t y x) : ‖primitive d w t y‖ ≤ K ^ 2 * A d / d.q := by
  rw [primitive, s.hd.chartSpec.fits.push_labelAt ht s.stripe_desc hx, stripe, norm_smul,
    Real.norm_of_nonneg (mul_nonneg s.A_pos.le s.τ_pos.le)]
  payfund [Profile.g_size d (w.read x), s.scale, s.hd.q, s.A_pos, hk]

variable [KernelTheory]

lemma weak (ht : t ∈ Span d) (hk : d.p.tierBudget 98200 ≤ K)
    (c : ChartBound d.spec {t} K) :
    Weak d.L (m d w t) (4 * (K ^ 30 * A d / d.q)) := by
  let H i (y : R3) := primitive d w t y • matrix d t i y
  let P := K ^ 30 * A d / d.q
  have point y :
      (∀ i, ContDiffAt ℝ ∞ (H i) y) ∧
      (∀ i, ‖H i y‖ ≤ P) ∧ ‖m d w t y - ∑ i, partialDeriv i (H i) y‖ ≤ P := by
    by_cases hy : y ∈ d.spec.inside d.L t (tsupport d.specBase.hot)
    · obtain ⟨x, _, hx⟩ := hy
      have hp := s.primitive_smooth ht
      have hs := s.primitive_size ht hk hx
      have hj := s.matrix_jet ht hk c hx
      refine ⟨fun i => hp.contDiffAt.smul
        (contDiffAt_infty.mpr fun k => (hj i k).smooth), fun i => ?_, ?_⟩
      · unfold H P; rw [norm_smul]
        payfund [hs, (hj i 1).norm_le, hk, s.A_pos, s.hd.q]
      -- Only the divergence-of-matrix term remains.
      · have he i := partialDeriv_smul i (hp.differentiable (by simp) y)
          ((hj i 1).smooth.differentiableAt (by simp))
        simp_rw [H, he, Finset.sum_add_distrib, s.reconstruct ht hx]
        rw [sub_add_cancel_left, norm_neg]
        refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (P / 3) ?_).trans ?_)
        · intro i _
          rw [norm_smul]
          have hd := (norm_partialDeriv_le i).trans ((hj i 1).fderiv_le (by payfund [hk]) le_rfl)
          unfold P
          payfund [hs, hd, hk, s.A_pos, s.hd.q]
        · simp; linarith
    -- Off the source set. Even though 'matrix' needn't be smooth, the product is.
    · have he : primitive d w t =ᶠ[𝓝 y] 0 :=
        s.hd.chartSpec.fits.push_outside_space s.hd.chartSpec.interior s.stripe_supp ht hy
      have he' i : H i =ᶠ[𝓝 y] 0 := he.mono (fun z hz => by simp [H, hz])
      have hm : m d w t y = 0 := ((s.print_spec ht).outside hy).self_of_nhds
      have hP : 0 ≤ P := by unfold P; payfund [hk, s.A_pos, s.hd.q]
      refine ⟨fun i => contDiffAt_const.congr_of_eventuallyEq (he' i), ?_⟩
      simp [fun i => (he' i).self_of_nhds, fun i => partialDeriv_eq_of_eventuallyEq (he' i) i, hm, hP]
  exact Weak.of_divergence s.hd.chartSpec.fits.pos (s.m_reg.contDiff ht)
    (fun i => contDiff_iff_contDiffAt.mpr fun y => (point y).1 i)
    (fun i => (s.hd.chartSpec.fits.per_push ht s.stripe_desc).smul
      (s.hd.chartSpec.fits.per_push ht (s.coef_desc ht i)))
    (fun y => (point y).2)

lemma u_reg : CxPer ∞ d.L ((ripple d w).u d) (Span d) :=
  (s.m_reg.lin s.hd.chartSpec.fits.pos .curl (by simp)).biotSavart s.hd.chartSpec.fits.pos

omit [KernelTheory] in
public lemma log_le {r : ℝ} (hr : d.p.V⁻¹ / 2 ≤ r) (hr' : r ≤ d.L) :
    0 ≤ Real.log (d.L / r) ∧ Real.log (d.L / r) ≤ d.p.tierBudget 0 :=
  log_cost _ _ (by payfund [hr, hr']) (by payfund [hr, hr', s.hd.lengthShort])

variable [SmallChange d.p]

/-- Off-source estimate. For gap ρ one gains `1 / (q ρ)` relative to A,
modulo controlled factors. This works even if that ratio isn't small. -/
lemma off (ht : t ∈ Span d) (hk : d.p.tierBudget 98200 ≤ K)
    (c : ChartBound d.spec {t} K) {ρ : ℝ} (hρ : d.p.V⁻¹ ≤ ρ) (hρ' : ρ ≤ 1)
    (hy : ‖y‖ ≤ d.L / 3)
    (ho : ∀ x ∈ d.spec.dom, ρ ≤ dist y (d.spec.F t x)) :
    JetBoundAt 2 2 (ρ / K) ((ripple d w).u d t) y (K ^ 40 * A d / (d.q * ρ)) := by
  have hp : 0 < ρ / 2 := by payfund [hρ]
  have hL : 12 ≤ d.L := by payfund [s.hd.length_lower]
  have hx : ∀ z ∈ ball y (2 * (ρ / 2)), m d w t z = 0 := by
    intro z hz
    rw [mem_ball, show 2 * (ρ / 2) = ρ by ring] at hz
    have hb : z ∈ perBox d.L := by
      apply ball_subset_perBox
      exact (dist_triangle z y 0).trans_lt (by
        rw [dist_zero_right]
        linarith only [hz, hy, hρ', hL])
    by_contra hn
    obtain ⟨x, hx, _⟩ := s.label ht hn
    obtain ⟨hx', rfl⟩ := (s.hd.chartSpec.fits.labelAt_of_mem ht hb).mp hx
    exact hz.not_ge (by rw [dist_comm]; exact ho x hx')
  have hle : ρ / 2 ≤ d.L := by payfund [hρ, hρ', hL]
  have hj := (s.weak ht hk c).off hp hle (by payfund [hρ, hρ']) hx
  have hl := s.log_le (by gcongr) hle
  refine (hj.shrink ?_).weaken ?_
  · payfund [hρ, hk, TailBS.one_le, SmallChange.tail (p := d.p)]
  · unfold loss
    payfund [hρ, hk, TailBS.one_le, SmallChange.tail (p := d.p), hl, s.A_pos, s.hd.q]

public lemma ideal : (ripple d w).Ideal d where
  reg := s.m_reg.mono s.span
  passive := s.passive.mono s.span
  inside _ ht _ h := s.inside (s.span ht) h
  u_reg := s.u_reg.mono s.span
  moment t ht _ hJ hb := by
    have hw := s.weak (s.span ht) (by payfund [])
      (s.hd.chartSpec.chart.of_subset (singleton_subset_iff.mpr (s.span ht)))
    exact (hw.moment hJ.smooth hJ.per hb).trans
      (by payfund [s.hd.length_lower, s.hd.lengthShort, s.hd.pitch, s.hd.q])
  far t ht y hy ho := by
    have h := s.off (s.span ht) (by payfund [])
      (s.hd.chartSpec.chart.of_subset (singleton_subset_iff.mpr (s.span ht)))
      (by payfund [s.hd.q]) (by payfund [s.hd.q]) hy ho
    exact ⟨h.norm_le.trans (by payfund [s.hd.q, s.hd.pitch]),
      (h.fderiv_le (by payfund [s.hd.q]) (by decide)).trans (by payfund [s.hd.q, s.hd.pitch])⟩

end Setup

/-!
## Transport size and derivatives on the data strand

Pull back off-source bounds in axes. A single estimate interpolates
(in the sense of bookkeeping, not analytic interpolation) between

* joint excursion: separation ≳ 1/q, sharper chart prices so that
  the two brief transits have negligible total contribution;
* solo: separation ≳ 1, hence stronger amplitude gain.

Horizontal velocities here are still nominal (passive spectator).
This file supplies both the size part of GoodArea and the sharper
bounds we need to eventually extract the hold contribution.
-/

/-- Jet in data axes. -/
def Rail (d : Rigging) (t : ℝ) (x : R3) (k : ℕ) (r : ℝ) (f : R3 → R2) (P : ℝ) :=
  JetBoundAt k 2 r (fun y => f (x + d.U.ax t y)) 0 P

namespace Rail

variable {d : Rigging} {t : ℝ} {x : R3} {k : ℕ} {r P : ℝ} {f : R3 → R2}

lemma size (h : Rail d t x k r f P) : ‖f x‖ ≤ P := by
  simpa using JetBoundAt.norm_le h

lemma weaker {P'} (h : Rail d t x k r f P) (hp : P ≤ P') : Rail d t x k r f P' :=
  JetBoundAt.weaken h hp

lemma slope (h : Rail d t x (k + 1) r f P) (hi : (d.U.ax t).IsInvertible)
    (hr : 0 < r) {a : ℝ} {v y : R3} (hy : d.U.ax t y = a • v) :
    Rail d t x k r (fun z => a • fderiv ℝ f z v)
      (((k : ℝ) + 1) ^ 2 / r * P * ‖y‖) := by
  have hj := JetBoundAt.dir h hr y
  simp only [fderiv_on_axis hi, ContinuousLinearMap.comp_apply, hy, map_smul] at hj
  simpa [Rail] using hj

end Rail

public abbrev v (d : Rigging) (w : Resonance) := (ripple d w).v d
public abbrev vp (d : Rigging) (w : Resonance) := (ripple d w).vp d

/-- Common hypotheses for both regimes; b is 1 (joint) or q (solo). -/
public structure Band (d : Rigging) (t K b : ℝ) : Prop where
  fast : t ∈ Fast d
  price : d.p.tierBudget 98200 ≤ K ∧ K ≤ d.p.geo
  gain : 1 ≤ b ∧ b ≤ d.q
  data : ChartBound d.U {t} K
  spec : ChartBound d.spec {t} K
  depth : d.R t ≤ K * d.Sc
  gap : Rigging.Gap d.U d.spec t (b / (K * d.q))

/-- Raw velocity requirements plus the time-local bound used during area extraction. -/
public structure Guided (d : Rigging) (f : ℝ → R3 → R2) : Prop extends Ripple.Weaves d f where
  bound {t K b x} : Band d t K b → x ∈ d.U.dom → ‖f t x‖ ≤ K ^ 70 * d.p.r / b

namespace Setup
variable {d : Rigging} {w : Resonance} (s : Setup d w)
variable {t : ℝ} {x y : R3}
include s

public lemma both (ht : t ∈ d.joint) : Band d t (d.p.tierBudget 98200) 1 where
  fast := s.joint ht
  price := ⟨le_rfl, by payfund []⟩
  gain := ⟨le_rfl, by payfund [s.hd.q]⟩
  data := s.hw.times.u.of_subset (singleton_subset_iff.mpr ht)
  spec := s.hw.times.spec.of_subset (singleton_subset_iff.mpr ht)
  depth := s.hw.times.depth t ht
  gap := by rw [one_div]; exact s.hw.times.gap t ht

public lemma solo (ht : t ∈ Fast d) (hn : t ∉ d.joint) : Band d t d.p.geo d.q where
  fast := ht
  price := ⟨by payfund [], le_rfl⟩
  gain := ⟨by payfund [s.hd.q], le_rfl⟩
  data := s.hd.chartU.chart.of_subset (singleton_subset_iff.mpr (s.data ht))
  spec := s.hd.chartSpec.chart.of_subset (singleton_subset_iff.mpr (s.fast ht))
  depth := (s.hd.r_fast ht).2
  gap := fun x hx y hy => le_trans (by payfund [s.hd.q]) (s.hd.safe.away t ht hn x hx y hy)

/-! ### Reading out anisotropic derivatives -/

variable {K b : ℝ}

lemma vertical {f : R3 → R2} {k : ℕ} (hk : k ≤ 1) {P : ℝ}
    (h : Band d t K b)
    (hj : Rail d t x (k + 1) (K ^ 6 * d.q)⁻¹ f P) :
    Rail d t x k (K ^ 6 * d.q)⁻¹ (fun z => d.Q⁻¹ • partialDeriv 2 f z) (K ^ 10 * P) := by
  have hr : 0 < d.R t := h.data.R_pos rfl
  have hy : d.U.ax t ((d.Q⁻¹ * d.R t ^ 2) • ez) = d.Q⁻¹ • ez := by
    rw [map_smul, ax_ez hr, smul_smul, mul_assoc]
    change (_ * (d.R t ^ 2 * (d.R t ^ 2)⁻¹)) • ez = _
    rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  refine (hj.slope (h.data.inv_ax rfl) (by payfund [h.price, s.hd.q]) hy).weaker ?_
  rw [norm_smul, norm_ez, Real.norm_of_nonneg (by payfund [hr, s.hd.pitch, s.hd.q])]
  payfund [hk', hr, h.price, h.depth, s.hd.pitch, s.hd.q, JetBoundAt.nonneg hj]

lemma band (ht : t ∈ Fast d) : ∃ K b, Band d t K b := by
  by_cases h : t ∈ d.joint
  · exact ⟨_, _, s.both h⟩
  · exact ⟨_, _, s.solo ht h⟩

lemma of_rail {f : ℝ → R3 → R2} (hf : SpatialContDiffOn ∞ f (Fast d ×ˢ d.U.dom))
    (hj : ∀ {t K b x}, Band d t K b → x ∈ d.U.dom →
      Rail d t x 1 (K ^ 6 * d.q)⁻¹ (f t) (K ^ 70 * d.p.r / b)) :
    Guided d f where
  bound h hx := (hj h hx).size
  reg := hf
  size _ ht _ hx := by
    obtain ⟨_, _, h⟩ := s.band ht
    exact (hj h hx).size.trans (by payfund [h.price, h.gain])
  vertical _ ht _ hx := by
    obtain ⟨_, _, h⟩ := s.band ht
    exact (s.vertical (k := 0) (by decide) h (hj h hx)).size.trans (by payfund [h.price, h.gain])
  horiz t ht _ hx z hz := by
    obtain ⟨K, b, h⟩ := s.band ht
    have hy : d.U.ax t z = d.R t • z := by
      rw [Chart.ax, smul_apply, vertScale_apply,
        show (d.U.R t ^ 3)⁻¹ * z 2 = z 2 by simp [hz], put_hor]; rfl
    have hd := ((hj h hx).slope (k := 0) (h.data.inv_ax rfl)
      (by payfund [h.price, s.hd.q]) hy).size
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ d.R t from (h.data.R_pos rfl).le)] at hd
    payfund [hd, h.price, h.gain, s.hd.q, s.hd.r_fast ht]

/-! ### Velocity in data frame -/

variable [KernelTheory]

lemma v_reg : SpatialContDiffOn ∞ (v d w) (Fast d ×ˢ d.U.dom) :=
  have c := s.hd.chartU.chart.of_subset s.data
  have u := s.u_reg.toSpatialContDiffOn.comp c.smooth (fun _ h => ⟨s.fast h.1, trivial⟩)
  (c.cx_ax.clm_apply (c.cx_inverse_L.clm_apply u)).postcomp _ hor.contDiff

lemma vp_reg : SpatialContDiffOn ∞ (vp d w) (Fast d ×ˢ d.U.dom) :=
  (cxOn_const _).smul ((s.v_reg.fderiv (by simp)).clm_apply (cxOn_const ez))

variable [SmallChange d.p]

lemma v_rail (h : Band d t K b) (hx : x ∈ d.U.dom) :
    Rail d t x 2 (K ^ 6 * d.q)⁻¹ (v d w t) (K ^ 59 * d.p.r / b) := by
  have hy := (s.hd.chartU.fits.small t (s.data h.fast) x hx).trans
    (show _ ≤ d.L / 3 by payfund [s.hd.length_lower])
  have ju := s.off (s.fast h.fast) h.price.1 h.spec
    (by payfund [h.price, h.gain, s.hd.q]) (by payfund [h.price, h.gain, s.hd.q]) hy (h.gap x hx)
  have ja := h.data.jet_pull rfl hx le_rfl
    (by payfund [h.price, h.gain, s.hd.q]) (by payfund [h.price, h.gain, s.hd.q]) ju
  have jl := h.data.jet_inverse_L (t := t) rfl hx 2
  have hn : ‖d.U.ax t‖ ≤ K * d.Sc := (h.data.norm_ax rfl).trans h.depth
  refine ((((jl.shrink ?_).clm_apply (ja.shrink ?_)).map (d.U.ax t)).map_of_le_one
    hor norm_hor_le_one).weaken ?_
  · payfund [h.price, s.hd.q]
  · payfund [h.price, h.gain, s.hd.q]
  · payfund [hn, h.price, h.gain, s.hd.pitch, s.hd.q]

public lemma guided : Guided d (v d w) :=
  s.of_rail s.v_reg (fun h hx =>
    (JetBoundAt.order (s.v_rail h hx) (by decide)).weaken (by payfund [h.price, h.gain]))

public lemma guided' : Guided d (vp d w) :=
  s.of_rail s.vp_reg (fun h hx =>
    (s.vertical le_rfl h (s.v_rail h hx)).weaker (by payfund [h.price, h.gain]))

end Setup
end VorticityPreparation.LayerGeneration.ResonantWave

end

end OAI.MathematicalPhysics.NavierStokes
