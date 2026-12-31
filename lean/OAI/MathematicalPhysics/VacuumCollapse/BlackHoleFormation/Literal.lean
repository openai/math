module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Strength
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ADMFlux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Moment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsCalculus
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Pulse strength supplement

A lemma allowing the literal manuscript ansatz (not needed in the existence proof).
The strength argument here follows VI:

1. Match the model mass to the invariant of the four moments of the
   incoming energy in the fixed inertial marking.
2. This is also the ADM rest mass. In checking that the TT term does
   not contribute, we use a slightly different argument for momentum.
3. Directly check the assertions on memory, energy, and the derivative
   of mass on the unperturbed segments.
4. Add common perturbations (here using general stability by openness).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Literal

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching.Plane in
/-- Just the leading TT terms with convention `Plane.data`. -/
@[expose] public def angular (B : V 3 → Mat 3 3) : Data :=
  fun x => (L B (tx 0 x), (2⁻¹ : ℝ) • pd 0 (L B) (tx 0 x))

open SmoothBranching.NP SmoothBranching.News
open SmoothBranching.NP.Alt.Sphere

@[expose] public section

/-- In a fixed boosted frame (Lorentz action `A` on rays `(1,n)`), the burst
has zero time integral and positive energy `c` at every angle.
This is formulated directly in screen components. At angle `aim A n`
take the orthogonal identification of screens induced from `n`.
In this identification (with the common Cartesian tangential representation
at `n`) the pullback of the profile tensor multiplies by the conformal
factor squared. We don't need angular regularity of the profiles separately;
they can be given generator by generator. Cut shifts are allowed. -/
structure BoostPulse (p : News) (A : Mat 4 4) (c : ℝ) : Prop where
  frame : Frame A
  positive : 0 < c
  burst (n) (hn : n ∈ sky) :
    let r := (factor A n)⁻¹
    ∃ q : ℝ → Mat 3 3, ∃ u : ℝ,
      (∫ v, q v) = 0 ∧ (∫ v, fluxPair (q v) (q v)) = c ∧
      ∀ v, p (tx v n) = r ^ 2 • q (r * v + u)

/-- Line of compact (or more generally Schwartz) news from
modulating such a burst. `a` is the positive fractional step per unit b. -/
def Burst (f : ℝ → News) (b : ℝ) : Prop :=
  ∃ (p base : News) (a : ℝ), ∃ A c,
    p.Schwartz ∧ base.Schwartz ∧ (∀ z, base z = 0 ∨ p z = 0) ∧ BoostPulse p A c ∧
    0 < a ∧ 0 < 1 + b * a ∧ ∀ t, f t = base + (1 + t * a) • p

/-- Model slice prescription of VI: in an intermediate boosted frame,
the fitted boosted mass and integrated news energy have the same four moments.
The chart on the slice is the near-Schwarzschild rest chart, with general TT term.
`HasProfile` just asks for leading-order spatial asymptotics after scaling;
the remainder in VI's (JN-remainder) is smaller still. -/
def Fitted (f : News) (d : Data) : Prop :=
  ∃ (m : ℝ) (A G : Mat 4 4), ∃ B, 0 ≤ m ∧ Frame A ∧ Frame G ∧
      mom (move A f.energy) = mom (move G fun _ => m) ∧
      Plane.TT ∞ B ∧ ADMFlux.HasProfile d (ADMFlux.rest m + angular B)

/-- Candidate ADM momentum in the rest-frame chart. -/
def rest (f : News) : V 4 :=
  tx (restMass (mom f.energy)) 0

/-- Literal pulse-strength lemma, including arbitrary (even y-dependent)
fixed boosts allowed in `Burst`. The marking is fixed along any segment,
including in all measurements and the common additive perturbation.
News here are functions of `tx v n`; our real-time coordinate `v`
represents *negative* advanced time, making no change in these
integrals (and any overall news sign convention gives the same result).

The lemma concerns families as constructed in VI, conditional on the
profile prescription and model fit. It requires no differentiability of
the corresponding family of spacetime metrics or even of the family
of slice data. The last clause means any data as in the model fit have
ADM four-vector `rest (g z.1)` in this slice chart.
-/
def Supplement : Prop :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
  ∀ (f : ℝ × Y → News), PulseFamily univ f →
  ∀ K : Set (ℝ × Y), IsCompact K →
    (∀ z ∈ K, Burst (fun t => f (t, z.2)) z.1) →
    ∀ᶠ s in newsSmall, ∀ z ∈ K,
      let g := fun t => f (t, z.2) + s
      (∀ t n, n ∈ sky → memory (g t) n = memory (g z.1) n) ∧
      StrengthAt g (fun t => rest (g t)) z.1 ∧
      ∀ d : Data, Fitted (g z.1) d → d.HasADM (rest (g z.1))

end

/-! ## Model fit -/

namespace Spatial
open SmoothBranching.Plane

/-!
Checking both ADM fluxes for the model profile.

For energy, the trace and divergence of TT vanish. For momentum:
consider the spherical flux of TT itself in the linear spacetime model.
At small positive times this vanishes, by comparing to the inner sphere
at radius=time (where radial components vanish) by the divergence theorem.
Now differentiate the flux in time at 0.
-/

-- Work with `L` extended to the light cone.

def cut : Mat 4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => Matrix.of fun i j => A i.succ j.succ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

def S (B : V 3 → Mat 3 3) (z : V 4) := cut (sail B z)

lemma slice {x : V 3} (hx : 0 < rad x) : tx 0 x ∈ wedge := by
  simpa [wedge] using hx

variable {B : V 3 → Mat 3 3} {z : V 4} {x : V 3}

lemma S_symm (B z) : (S B z).IsSymm := by
  ext i j; exact (sail_symm ..).apply i.succ j.succ

variable [NP.Alt.CircleAPI] (h : TT ∞ B)
include h

lemma smoothS (hz : z ∈ closedWedge) : ContDiffAt ℝ ∞ (S B) z :=
  cut.contDiff.comp_contDiffAt z (h.sail_smooth hz)

lemma diffS (hz : z ∈ closedWedge) : DifferentiableAt ℝ (S B) z :=
  (smoothS h hz).differentiableAt (by decide)

lemma L_eq (hz : z ∈ wedge) : L B =ᶠ[𝓝 z] S B := by
  filter_upwards [isOpen_wedge.mem_nhds hz] with y hy
  rw [S, h.lower.sail_wedge hy]
  ext i j
  exact (pad_succ ..).symm

lemma smoothL (hz : z ∈ wedge) : ContDiffAt ℝ ∞ (L B) z :=
  (smoothS h (wedge_closed hz)).congr_of_eventuallyEq (L_eq h hz)

lemma divS (hz : z ∈ closedWedge) :
    ∑ i : Fin 3, pd i.succ (S B) z i = 0 := by
  unfold S
  simp_rw [pd_clm_comp cut ((h.sail_smooth hz).differentiableAt (by decide))]
  ext j
  rw [Finset.sum_apply]
  exact h.lower.sail_div hz j.succ

lemma symm_pd (hz : z ∈ closedWedge) (i) : (pd i (S B) z).IsSymm := by
  unfold Matrix.IsSymm
  rw [← pd_matrix_transpose (diffS h hz), funext (S_symm B)]

lemma trace_pd (hz : z ∈ wedge) (i) : (pd i (S B) z).trace = 0 := by
  let tr := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have eq : (fun y => tr (S B y)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_wedge.mem_nhds hz] with y hy
    rw [← h.lower.sail_trace (wedge_closed hy), Matrix.trace, Fin.sum_univ_succ,
      Matrix.diag_apply, sail_zero_left, zero_add]
    rfl
  change tr (pd _ _ _) = 0
  rw [← pd_clm_comp tr (diffS h (wedge_closed hz)), eq.pd_eq, pd_const]

lemma k_eq (hx : 0 < rad x) : (angular B).k x = (2⁻¹ : ℝ) • pd 0 (S B) (tx 0 x) := by
  rw [← (L_eq h (slice hx)).pd_eq]
  rfl

lemma energy (hx : 0 < rad x) : (angular B).admEnergy x = 0 := by
  funext i
  have hz := slice hx
  have hz' := wedge_closed hz
  have eq (j) : pd j (angular B).h x = pd j.succ (S B) (tx 0 x) :=
    (pd_tx_right ((smoothL h hz).differentiableAt (by decide)) j).trans (L_eq h hz).pd_eq
  rw [Data.admEnergy, Finset.sum_sub_distrib]
  simp_rw [eq]
  apply sub_eq_zero.mpr
  calc
    _ = (∑ j, pd j.succ (S B) (tx 0 x) j) i := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (symm_pd h hz' _).apply _ _
    _ = 0 := by rw [divS h hz']; rfl
    _ = _ := (trace_pd h hz _).symm

-- Inner radius t > 0 equals time; at such points radial slots vanish.

variable {t : ℝ}

lemma inner (ht : 0 < t) (hx : rad x = 1) :
    S B (tx t (t • x)) *ᵥ x = 0 := by
  have rd : rad (sp (tx t (t • x))) = t := by simp [rad_smul, abs_of_pos ht, hx]
  have H := h.lower.hem_eq (by rw [rd]; exact ht)
  rw [sheet, rd, tx_zero, sub_self, zero_smul] at H
  apply (smul_eq_zero.mp ?_).resolve_left ht.ne'
  rw [← Matrix.mulVec_smul]
  ext i
  have := congrFun H i.succ
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sail_zero_right, zero_mul, zero_add] at this
  exact this

lemma flux (ht : 0 < t) (htR : t ≤ 1) :
    (∫ n, S B (tx t n) *ᵥ n ∂roundArea 3) = 0 := by
  have hz (x : V 3) (hx : rad x ∈ Icc t 1) : tx t x ∈ closedWedge :=
    ⟨by simpa [abs_of_pos ht] using hx.1, by simpa using ht.trans_le hx.1⟩
  let f : V 3 → Fin 3 → V 3 := fun x => S B (tx t x)
  have hdiv : (∫ x in rad ⁻¹' Icc t 1, ∑ i, pd i f x i) = 0 := by
    refine (setIntegral_congr_fun sph.isCompact_annulus.measurableSet
      (g := fun _ => 0) (fun x hx => ?_)).trans (integral_zero _ _)
    change ∑ i, pd i (fun y => S B (tx t y)) x i = 0
    simp_rw [pd_tx_right (diffS h (hz x hx))]
    exact divS h (hz x hx)
  have cd (x) (hx : rad x ∈ Icc t 1) : ContDiffAt ℝ 1 f x :=
    ((smoothS h (hz x hx)).of_le (by decide)).comp _ (contDiffAt_const.tx contDiffAt_id)
  have eq := (sph.annulus_div ht.le htR cd).symm.trans hdiv
  have alg (n x : V 3) : ∑ i, n i • f x i = S B (tx t x) *ᵥ n := by
    rw [← (S_symm B _).eq, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  simp_rw [alg, fun q => inner h ht (sph.rad_incl q)] at eq
  rw [integral_zero, smul_zero, sub_zero, one_pow, one_smul] at eq
  rw [← sph.mp_incl.integral_comp sph.me_incl]
  simpa only [one_smul] using eq

omit [NP.Alt.CircleAPI] h in
lemma radius (hx : rad x = 1) : 0 < rad x :=
  hx.symm ▸ zero_lt_one

lemma momentum :
    (∫ n, (angular B).k n *ᵥ n ∂roundArea 3) = 0 := by
  let F (t : ℝ) (n : V 3) := S B (tx t n) *ᵥ n
  have hz (n : V 3) (hn : rad n = 1) := wedge_closed (slice (radius hn))
  have cd n (hn : rad n = 1) :
      ContDiffAt ℝ 1 (fun p : ℝ × V 3 => F p.1 p.2) (0, n) := by
    have hS : ContDiffAt ℝ 1 (fun p : ℝ × V 3 => S B (tx p.1 p.2)) (0, n) :=
      without_expected_type
        ((smoothS h (hz n hn)).of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).comp (0, n)
          (contDiffAt_fst.tx contDiffAt_snd)
    exact hS.matrix_mulVec contDiffAt_snd
  have D := hasDerivAt_setIntegral_compact (μ := roundArea 3) (f := F)
    (isCompact_rad_eq 1) cd
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ n ∂roundArea 3, n ∈ {n | rad n = 1}
    from Round.ae_unit)] at D
  have eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫ n, F t n ∂roundArea 3) = 0 :=
    mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ ht => flux h ht.1 ht.2
  have D0 := D.deriv.symm.trans
    (deriv_zero_of_frequently_const (eq.frequently.filter_mono (nhdsGT_le_nhdsNE _)))
  apply Eq.trans _ ((congrArg ((2⁻¹ : ℝ) • ·) D0).trans (smul_zero _))
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Round.ae_unit] with n hn
  rw [k_eq h (radius hn), Matrix.smul_mulVec]
  let ev : Mat 3 3 →L[ℝ] V 3 :=
    ((Matrix.mulVecBilin ℝ ℝ).flip n).toContinuousLinearMap
  exact congrArg ((2⁻¹ : ℝ) • ·) (ev.hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_tx_left (diffS h (hz n hn)))).deriv.symm

lemma rest_flux (m : ℝ) :
    (ADMFlux.rest m + angular B).admFlux 1 = (ADMFlux.rest m).admFlux 1 := by
  set d := ADMFlux.rest m
  have he n (hn : rad n = 1) : (d + angular B).admEnergy n = d.admEnergy n := by
    have hp := radius hn
    have h₁ : ContDiffAt ℝ 1 d.h n :=
      (contDiffAt_const.div (contDiffAt_rad (rad_pos_iff.mp hp)) hp.ne').smul contDiffAt_const
    have h₂ : ContDiffAt ℝ ∞ (angular B).h n :=
      (smoothL h (slice hp)).comp n (contDiffAt_const.tx contDiffAt_id)
    have eq i : pd i (d + angular B).h n = pd i d.h n + pd i (angular B).h n :=
      pd_add (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))
    conv_rhs => rw [← add_zero (d.admEnergy n), ← energy h (radius hn)]
    funext i
    simp only [Data.admEnergy, Pi.add_apply, ← Finset.sum_add_distrib, eq, Matrix.add_apply]
    exact Finset.sum_congr rfl fun _ _ => add_sub_add_comm ..
  have hm n (hn : rad n = 1) : (d + angular B).admMom n = -(angular B).k n := by
    change ((0 + (angular B).k n).trace • 1 - (0 + (angular B).k n)) = _
    rw [zero_add, k_eq h (radius hn), Matrix.trace_smul, trace_pd h (slice (radius hn)),
      smul_zero, zero_smul, zero_sub]
  simp only [Data.admFlux, one_smul]
  apply congrArg₂ tx
  · apply congrArg
    apply integral_congr_ae
    filter_upwards [Round.ae_unit] with n hn
    rw [he n hn]
  · apply congrArg
    have eq n : d.admMom n = 0 := by
      change ((0 : Mat 3 3).trace • 1 - 0) = _
      simp
    simp_rw [eq, Matrix.zero_mulVec, integral_zero]
    rw [← neg_zero, ← momentum h, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Round.ae_unit] with n hn
    rw [hm n hn, Matrix.neg_mulVec]

end Spatial

lemma invariant {A} (h : Frame A) (x : V 4) : restMass (A *ᵥ x) = restMass x := by
  have eq := h.bil_mul x x
  rw [bil_eta, bil_eta] at eq
  unfold restMass
  congr 1
  linarith only [eq]

lemma static_mass {m : ℝ} (hm : 0 ≤ m) : restMass (tx m 0) = m := by
  simp [restMass, Real.sqrt_sq hm]

-- Invariance and the four moments identify the profile mass; read by ADM.

lemma fit [Alt.CircleAPI]
    {f : News} (hf : Sm f.energy) {d : Data} (hd : Fitted f d) :
    d.HasADM (rest f) := by
  obtain ⟨m, A, G, B, hm, hA, hG, eq, hB, hd⟩ := hd
  rw [law hA hf, law hG (fun _ _ => contDiffAt_const), mom_const, e,
    ← tx_smul, smul_zero, mul_one] at eq
  rw [rest, ← invariant hA, eq, invariant hG, static_mass hm]
  suffices flux : (ADMFlux.rest m + angular B).admFlux 1 = tx m 0 from
    flux ▸ hd.adm
  exact (Spatial.rest_flux hB m).trans
    (ADMFlux.IsRest.flux_eq (fun _ _ => EventuallyEq.rfl))

/-! ## Unperturbed strength -/

lemma ne {n} (hn : n ∈ sky) : n ≠ 0 :=
  rad_eq_zero.not.mp (ne_of_eq_of_ne hn one_ne_zero)

lemma sm (f : News) (hf : f.Schwartz) : Sm f.energy := by
  intro n hn
  have h := (SNews.PlotOn.const ⟨f, hf⟩).energy isOpen_univ (mem_univ (0 : ℝ)) (ne hn)
  exact h.comp n (contDiffAt_const.prodMk contDiffAt_id)

lemma reparam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    (∫ v, q (r * v + u)) = r⁻¹ • ∫ v, q v := by
  rw [Measure.integral_comp_mul_left (fun s => q (s + u)) r, integral_add_right_eq_self,
    abs_of_pos (inv_pos.mpr hr)]

lemma pulse {p : News} {A c} (bp : BoostPulse p A c) {n : V 3} (hn : n ∈ sky) :
    memory p n = 0 ∧ energy p n = (factor A n)⁻¹ ^ 3 * c := by
  have hr := inv_pos.mpr (bp.frame.pos _ hn)
  obtain ⟨q, u, hq, hc, eq⟩ := bp.burst n hn
  constructor
  · simp only [memory, eq, integral_smul, reparam q hr, hq, smul_zero]
  · simp only [energy, bracket, eq, pair_smul_left, pair_smul_right, integral_const_mul]
    rw [reparam (fun v => fluxPair (q v) (q v)) hr, hc, smul_eq_mul]
    generalize (factor A n)⁻¹ = r at *
    field_simp

-- A positive density gives a timelike vector of moments.

lemma timelike {g : V 3 → ℝ} (hg : Sm g) (hp : ∀ n ∈ sky, 0 < g n) :
    rad (sp (mom g)) < mom g 0 := by
  set x := sp (mom g)
  rw [mom_time]
  by_cases hx : x = 0
  · obtain ⟨n, hn⟩ := connected_sky.nonempty
    rw [hx, rad_zero]
    exact M_pos hg.co (fun _ hm => (hp _ hm).le) hn (hp _ hn)
  have hn : rad (dir x) = 1 := rad_dir hx
  have hneg : -dir x ∈ sky := (rad_neg _).trans hn
  have eq : rad x = dir x ⬝ᵥ x := by
    rw [dir, smul_dotProduct, smul_eq_mul, ← rad_sq, sq,
      inv_mul_cancel_left₀ (rad_eq_zero.not.mpr hx)]
  rw [eq, ← sub_pos, ← one_mul (M g), ← M_aff_mul 1 (dir x) g]
  apply M_pos ((sm_aff 1 (dir x)).co.mul hg.co) _ hneg
  · refine mul_pos ?_ (hp _ hneg)
    rw [aff, dotProduct_neg, rad_eq_one.mp hn]
    norm_num
  · intro n hn'
    refine mul_nonneg (sub_nonneg.mpr ((dotProduct_le ..).trans ?_)) (hp n hn').le
    rw [hn, show rad n = 1 from hn', one_mul]

lemma inner_pos {p q : V 4} (hp : rad (sp p) < p 0) (hq : rad (sp q) < q 0) :
    0 < p 0 * q 0 - sp p ⬝ᵥ sp q :=
  sub_pos.mpr ((dotProduct_le ..).trans_lt
    (mul_lt_mul_of_nonneg hp hq (rad_nonneg _) (rad_nonneg _)))

lemma mass_pos {p : V 4} (hp : rad (sp p) < p 0) : 0 < restMass p :=
  Real.sqrt_pos_of_pos (by rw [sq]; exact inner_pos hp hp)

lemma deriv_mass {p : ℝ → V 4} {q b} (h : HasDerivAt p q b)
    (hp : rad (sp (p b)) < p b 0) (hq : rad (sp q) < q 0) :
    0 < deriv (fun t => restMass (p t)) b := by
  have h0 := hasDerivAt_pi.mp h 0
  have hs := (spCLM 3).hasFDerivAt.comp_hasDerivAt b h
  let dot : V 3 →L[ℝ] V 3 →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)).toContinuousLinearMap
  have hd : HasDerivAt (fun t => sp (p t) ⬝ᵥ sp (p t))
      (sp q ⬝ᵥ sp (p b) + sp (p b) ⬝ᵥ sp q) b :=
    (dot.hasFDerivAt.comp_hasDerivAt b hs).clm_apply hs
  simp only [restMass, sq]
  refine LT.lt.trans_eq ?_ ((((h0.mul h0).sub hd).sqrt (inner_pos hp hp).ne').deriv.symm)
  exact div_pos ((add_pos (inner_pos hq hp) (inner_pos hp hq)).trans_eq (sub_add_sub_comm ..))
    (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (inner_pos hp hp)))

lemma center {f : ℝ → News} {b} (hb : Burst f b) :
    StrengthAt f (fun t => mom (f t).energy) b ∧
      ∀ s : News, s.Schwartz → ∀ t n, n ∈ sky →
        memory (f t + s) n = memory (f b + s) n := by
  obtain ⟨p, g, a, A, c, hp, hg, hd, bp, ha, hba, eq⟩ := hb
  have mem (s : News) (hs : s.Schwartz) (t n) (hn : n ∈ sky) :
      memory (f t + s) n = memory g n + memory s n := by
    rw [eq, memory_add (hg.add (hp.smul _)) hs, memory_add hg (hp.smul _), memory_smul]
    simp [Pi.add_apply, (pulse bp hn).1]
  refine ⟨?_, fun s hs t n hn => (mem _ hs t n hn).trans (mem _ hs b n hn).symm⟩
  -- Disjointness gives an exact quadratic, with timelike moment derivative.
  let w t := (1 + t * a) ^ 2
  have dw : HasDerivAt w (2 * (1 + b * a) * a) b := by
    simpa using (((hasDerivAt_id' b).mul_const a).const_add 1).fun_pow 2
  have dw0 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hba) ha
  have he (t) : (f t).energy = g.energy + w t • p.energy := by
    rw [eq, energy_add_disjoint hg (hp.smul _), energy_smul]
    exact fun z => (hd z).imp_right fun h => by simp [h]
  have hpos n (hn : n ∈ sky) : 0 < p.energy n := by
    rw [(pulse bp hn).2]
    exact mul_pos (pow_pos (inv_pos.mpr (bp.frame.pos _ hn)) _) bp.positive
  have hf : (f b).Schwartz := by rw [eq]; exact hg.add (hp.smul _)
  have fpos n (hn : n ∈ sky) : 0 < (f b).energy n := by
    rw [he]
    exact add_pos_of_nonneg_of_pos (energy_nonneg ..) (mul_pos (sq_pos_of_pos hba) (hpos _ hn))
  have ht := timelike (sm _ hf) fpos
  refine ⟨ht, deriv_mass (q := (2 * (1 + b * a) * a) • mom p.energy) ?_ ht ?_, ?_⟩
  · have hm : (fun t => mom (f t).energy) = fun t => mom g.energy + w t • mom p.energy := by
      simp only [he]; ext t i; simp only [mom, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← M_smul, ← M_add]
      apply M_congr; intros; ring
    rw [hm]
    exact (dw.smul_const _).const_add _
  · rw [sp_smul, rad_smul, abs_of_pos dw0]
    exact mul_lt_mul_of_pos_left (timelike (sm _ hp) hpos) dw0
  · intro n hn
    simp only [he]
    exact (mul_pos dw0 (hpos _ hn)).trans_eq ((dw.mul_const _).const_add _).deriv.symm

/-! ## Perturbations -/

lemma rest_strength {g : ℝ → News} {b} (h : StrengthAt g (fun t => mom (g t).energy) b) :
    StrengthAt g (fun t => rest (g t)) b where
  energy := h.energy
  timelike := by simpa [rest] using mass_pos h.timelike
  mass := by
    have eq : ∀ f, restMass (rest f) = restMass (mom f.energy) :=
      fun _ => static_mass (Real.sqrt_nonneg _)
    simp_rw [eq]
    exact h.mass

-- To appeal to stability, check smoothness on two-dimensional plots.

lemma smooth_moment {f : ℝ × ℝ → V 3 → ℝ}
    (hf : ∀ x n, n ∈ sky → ContDiffAt ℝ ∞ (Function.uncurry f) (x, n)) :
    ContDiff ℝ 1 (fun x => mom (f x)) := by
  apply contDiff_pi.mpr
  intro i
  let g x n := ray n i * f x n
  have hc x n (hn : n ∈ sky) :
      ContDiffAt ℝ 1 (Function.uncurry g) (x, n) := by
    have hs : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × V 3 => ray z.2) (x, n) :=
      contDiffAt_const.tx contDiffAt_snd
    exact (contDiffAt_pi.mp hs i).mul ((hf x n hn).of_le (by decide))
  let c := (sph.area 2 univ)⁻¹.toReal
  have eq (x) : mom (f x) i = c • ∫ n in sky, g x n ∂roundArea 3 := by
    have cont : ContinuousOn (g x) sky := fun n hn =>
      ((hc x n hn).comp n (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
    rw [Measure.restrict_eq_self_of_ae_mem (s := sky) Round.ae_unit]
    exact (M_eq cont).trans (by
      rw [sph.prob, integral_smul_measure,
        ← sph.mp_incl.integral_comp sph.me_incl (g x)])
  simp_rw [eq]
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (contDiffAt_setIntegral_compact (isCompact_rad_eq 1) (hc x) (by decide)).const_smul _

public theorem supplement [Alt.CircleAPI] [StrengthAPI] : Supplement := by
  intro Y _ _ _ f hf K hK hb
  have c z (hz : z ∈ K) := center (hb z hz)
  let p (f : News) := mom f.energy
  have hp : ∀ g : ℝ × ℝ → SNews, SNews.PlotOn g univ →
      ContDiff ℝ 1 (fun x => p (g x).val) :=
    fun g hg => smooth_moment (fun x _ hn => hg.energy isOpen_univ (mem_univ x) (ne hn))
  filter_upwards [StrengthAPI.stable hK hf hp (fun z hz => (c z hz).1),
    eventually_newsSmall_schwartz] with s strict hs
  intro z hz
  exact ⟨(c z hz).2 s hs, rest_strength (strict z hz),
    fun _ => fit (sm _ ((hf.schwartz (mem_univ z)).add hs))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Literal
