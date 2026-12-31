module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.PersistentFrames
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Unforced
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Tail
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Flux
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ShapeChange
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses

/-!
# Size of the profile orbits

Proposition 9.5, Paper V. We complete Epic (boxed conclusions).

* `Flux.back`: energy in a big ball.
* `Tale.ball`: ball of high velocity at every phase by applying
  the energy argument under the appropriate physical zoom.
* `Tale.sizes`: Proposition 9.5.
* `boxTheory`: adds the conclusions to the story.

Integration with §8 in Produce.

## Going back from a large velocity

Local energy inequality and Proposition 9.5's estimate on the energy
entering a ball. We use global L⁴ since we only need to go as far
forward as the measurement.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter _root_.MeasureTheory Metric
open Real (exp)
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

variable {ν P : ℝ}

namespace Flux

open SobolevSolution

def energy (r : ℝ) (u : R3 → R3) : ℝ :=
  ∫ x in closedBall (0 : R3) (2*r), cutoff r x * K u x

def current (u : R3 → R3) (p : R3 → ℝ) : R3 → R3 :=
  K u • u + (2 : ℝ) • (p • u)

/-- Local energy inequality. -/
theorem local_energy {v : ℝ → R3 → R3} {π : ℝ → R3 → ℝ} {t r : ℝ}
    (hν : 0 ≤ ν) (hr : 0 < r) {S} (h : ClassicalOn ν 1 S v π) (ht : S ∈ nhds t) :
    ∃ b, HasDerivAt (fun s => energy r (v s)) b t ∧
      b ≤ ∫ x in closedBall (0 : R3) (2*r),
        ν * (factor / r^2 * ‖K (v t) x‖) + factor / r * ‖current (v t) (π t) x‖ := by
  let u := v t
  let p := π t
  let f (x) := 2 * dot (u x) (ν • coordLaplacian u x - (advect u u x + grad p x))
  have joint x : S ×ˢ univ ∈ nhds (t, x) := prod_mem_nhds ht (univ_mem (α := R3))
  have j : JointC 1 (closedBall 0 (2*r)) (fun x s => cutoff r x * K (v s) x) t := by
    intro x _
    have c := (h.smooth.contDiffAt (joint x)).of_le (show 1 ≤ _ by decide)
    exact ((cutoff_smooth.of_le (by decide)).comp contDiff_fst).contDiffAt.mul
      ((c.comp (x, t) (contDiff_snd.prodMk contDiff_fst).contDiffAt).norm_sq ℝ)
  have mem := mem_of_mem_nhds ht
  refine ⟨_, j.integral_hasDerivAt (g' := fun x => cutoff r x * f x) volume
    (isCompact_closedBall ..) (fun x _ => ?_), ?_⟩
  · have b := (h.equation t mem x).hasDerivAt ht
    rw [one_smul] at b
    rw [show f x = _ from congrArg (2 * ·) (dot_eq_inner ..)]
    exact b.norm_sq.const_mul _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun hy => hx (radius hr hy))) (f x))]
  have uu : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun x =>
    ((h.smooth.contDiffAt (joint x)).of_le (by decide)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have cp : ContDiff ℝ 1 p := contDiff_iff_contDiffAt.mpr fun x =>
    ((h.smooth_p.contDiffAt (joint x)).of_le (by decide)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have cu := uu.of_le (show 1 ≤ 2 by decide)
  have c₁ : ContDiff ℝ 1 (K u • u) := ((smooth uu).of_le (by decide)).smul cu
  have c₂ : ContDiff ℝ 1 ((2 : ℝ) • (p • u)) := contDiff_const.smul (cp.smul cu)
  refine test hr hν (smooth uu) (F := current u p) (c₁.add c₂) ?_ (fun x => ?_)
  · simp only [f, dot_eq_inner]
    exact continuous_const.mul (cu.continuous.inner
      (((continuous_const (y := ν)).smul (contDiff_coordLaplacian uu (m := 0) (by decide)).continuous).sub
        ((contDiff_advect cu uu (by decide)).continuous.add
          (contDiff_grad cp (k := 0) (by decide)).continuous)))
  have hz : ∀ x, coordDivergence u x = 0 := h.div t mem
  have dv : coordDivergence (p • u) x = dot (u x) (grad p x) := by
    rw [show p • u = fun y => p y • u y from rfl,
      coordDivergence_smul (cp.differentiable one_ne_zero x) (cu.differentiable one_ne_zero x),
      hz, mul_zero, add_zero, advect_eq_dot]
  rw [current, coordDivergence_op.add_pi (c₁.differentiable one_ne_zero x)
      (c₂.differentiable one_ne_zero x), coordDivergence_op.const_smul_pi, Pi.smul_apply, dv, smul_eq_mul]
  unfold f
  rw [← sub_sub, dot_sub_right]
  linarith [transport cu hz uu ν x, show 0 ≤ 2*ν*D u x by unfold D; positivity]

def vol : ℝ := volume.real (ball (0 : R3) 1)

theorem vol_pos : 0 < vol :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_eq (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^3 * vol := by
  rw [Measure.real, Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

abbrev c := LerayHopf.TailProof.pressure_bound.choose

/-- Absorb all universal constants so far. -/
def threshold := max (max 64 factor) (max (max vol vol⁻¹) (c^2))

theorem large (h : threshold ≤ P) : 64 ≤ P ∧ vol ≤ P ∧ vol⁻¹ ≤ P := by
  simp only [threshold, max_le_iff] at h; exact ⟨h.1.1, h.2.1⟩

/-- We work with cutoff radius P^600. Fourth-order Young/Hölder gives
a gain of order P^-150 (before charging for coefficients). -/
theorem young (h : threshold ≤ P) (hν : ν ∈ Ioc 0 1)
    (u : R3 → R3) (p : R3 → ℝ) (x : R3) :
    ν * (factor / (P^600)^2 * ‖K u x‖) + factor / P^600 * ‖current u p x‖ ≤
      (P^145)⁻¹ * ((P^1800)⁻¹ + ‖u x‖^4 + ‖p x‖^2) := by
  simp only [threshold, max_le_iff] at h
  have t := norm_add_le (K u x • u x) ((2 : ℝ) • p x • u x)
  change ‖current u p x‖ ≤ _ at t
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t
  pay [h.1.1, h.1.2, hν.2, hν.1, factor_pos, t,
    show ‖K u x‖ = ‖u x‖^2 by rw [K, Real.norm_of_nonneg (sq_nonneg _)]]

theorem cost (h : threshold ≤ P) (hν : ν ∈ Ioc 0 1) (u : Sobolev 3 R3)
    (bound : ∫ x, ‖u x‖^4 ≤ P^40) :
    (∫ x in closedBall (0 : R3) (2*P^600),
      ν * (factor / (P^600)^2 * ‖K u x‖) + factor / P^600 * ‖current u (pressure u) x‖) ≤
        (P^80)⁻¹ := by
  obtain ⟨hi, hv, _⟩ := large h
  have vp := hν.1
  have fp := factor_pos
  let p := pressure u
  let B := closedBall (0 : R3) (2*P^600)
  have ic : IntegrableOn (fun _ => (P^1800)⁻¹) B :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall ..)
  have iu : Integrable (fun x => ‖u x‖^4) := by
    have : Fact (1 ≤ ((4 : ℕ):ENNReal)) := ⟨by norm_num⟩
    exact MemLp.integrable_norm_pow
      ((Lp.memLp _).ae_eq (HartleySpace.toLp_ae (by decide) (by norm_num) u)) (by decide)
  have ip : Integrable (fun x => ‖p x‖^2) := p.memLp.integrable_norm_pow (by decide)
  refine (integral_mono_of_nonneg (.of_forall fun _ => by dsimp; positivity)
    (((ic.integrable.add iu.integrableOn).add ip.integrableOn).const_mul _)
    (.of_forall (young h hν u p))).trans ?_
  dsimp only [Pi.add_apply]
  have ii : IntegrableOn (fun x => (P^1800)⁻¹ + ‖u x‖^4) B :=
    ic.integrable.add iu.integrableOn
  rw [integral_const_mul, integral_add ii ip.integrableOn,
    integral_add ic iu.integrableOn, setIntegral_const, volume_eq _ (by positivity), smul_eq_mul]
  have bc : c^2 ≤ P := by simp only [threshold, max_le_iff] at h; exact h.2.2
  have bu : ∫ x in B, ‖u x‖^4 ≤ P^40 :=
    (setIntegral_le_integral iu (.of_forall fun _ => by dsimp; positivity)).trans bound
  have bp : ∫ x in B, ‖p x‖^2 ≤ P^41 := by
    refine (setIntegral_le_integral ip (.of_forall fun _ => sq_nonneg _)).trans ?_
    have a : Real.sqrt (∫ x, ‖p x‖^2) ≤ c * Real.sqrt (∫ x, ‖u x‖^4) :=
      LerayHopf.TailProof.pressure_bound.choose_spec.2 u
    pay [hi, a, bc, bound]
  pay [hi, bu, bp, hv, vol_pos]

variable {a b : ℝ} (f : Sobolev 3 R3)

theorem flux (h : threshold ≤ P) (hν : ν ∈ Ioc 0 1) (df : Solenoidal f)
    (ha : 0 < a) (hab : a ≤ b) (hl : b-a ≤ 1) (hb : b < SobolevSolution.lifespan ν 1 f)
    (bound : ∀ t ∈ Icc a b, ∫ x, ‖solution ν 1 f t x‖^4 ≤ P^40) :
    energy (P^600) (solution ν 1 f b) ≤ energy (P^600) (solution ν 1 f a) + (P^80)⁻¹ := by
  have hi := (large h).1
  rcases hab.eq_or_lt with rfl|hab
  · exact le_add_of_nonneg_right (by positivity)
  obtain ⟨a', ha', lt⟩ := exists_between ha
  obtain ⟨b', lt', hb'⟩ := EReal.exists_between_coe_real hb
  replace lt' := EReal.coe_lt_coe_iff.mp lt'
  have c := (unforced_bridge le_rfl hν.1 1 df).classical ha'.le
    (lt.trans (hab.trans lt')) hb' (.inl ha')
  let E (t : ℝ) := energy (P^600) (solution ν 1 f t)
  have rate t (ht : t ∈ Icc a b) : HasDerivAt E (deriv E t) t ∧ deriv E t ≤ (P^80)⁻¹ := by
    obtain ⟨z, d, u⟩ := local_energy hν.1.le (r := P^600) (by positivity) c
      (Icc_mem_nhds (lt.trans_le ht.1) (ht.2.trans_lt lt'))
    rw [show deriv E t = _ from d.deriv]
    exact ⟨d, u.trans (cost h hν _ (bound t ht))⟩
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope E (deriv E) hab
    (fun t ht => (rate t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (rate t (Ioo_subset_Icc_self ht)).1)
  rw [← sub_le_iff_le_add']
  exact ((div_le_iff₀ (sub_pos.mpr hab)).mp (eq.symm.trans_le
    (rate t (Ioo_subset_Icc_self ht)).2)).trans
    (mul_le_of_le_one_right (by positivity) hl)

def gentle (P : ℝ) (u : R3 → R3) : Prop :=
  ∀ x y, ‖u x‖ ≤ ‖u y‖ + P^6 * dist y x

theorem high (h : threshold ≤ P) (lip : gentle P f)
    {x₀} (hx : ‖x₀‖ ≤ P) (peak : P⁻¹ ≤ ‖f x₀‖) :
    (P^40)⁻¹ ≤ energy (P^600) f := by
  obtain ⟨hi, _, hv⟩ := large h
  let B := closedBall x₀ (P^8)⁻¹
  have small x (xx : x ∈ B) : ‖x‖ ≤ P^600 :=
    (show ‖x‖ ≤ dist x x₀ + ‖x₀‖ by simpa using dist_triangle x x₀ 0).trans
      (by pay [hi, hx, mem_closedBall.mp xx])
  have i := cut_integrable (r := P^600) (by positivity) (f := K f)
    ((HartleySpace.continuous (by decide) f).norm.pow 2)
  calc
    _ ≤ ∫ _x in B, (P^4)⁻¹ := by
      rw [setIntegral_const, volume_eq _ (by positivity), smul_eq_mul]; pay [hi, hv, vol_pos]
    _ ≤ ∫ x in B, cutoff (P^600) x * K f x := by
      refine setIntegral_mono_on (continuousOn_const.integrableOn_compact
        (isCompact_closedBall ..)) i.integrableOn measurableSet_closedBall (fun x xx => ?_)
      rw [full (by positivity) (small x xx), K]
      pay [hi, lip x₀ x, peak, mem_closedBall.mp xx]
    _ ≤ _ := setIntegral_mono_set i.integrableOn
      (.of_forall fun x => mul_nonneg (light x).1 (sq_nonneg _))
      (.of_forall fun x xx => mem_closedBall_zero_iff.mpr (by pay [hi, small x xx]))

theorem low (h : threshold ≤ P) (small : ∀ x, ‖f x‖ ≤ (P^1000)⁻¹) :
    energy (P^600) f ≤ (P^80)⁻¹ := by
  obtain ⟨hi, hv, _⟩ := large h
  have i := cut_integrable (r := P^600) (by positivity) (f := K f)
    ((HartleySpace.continuous (by decide) f).norm.pow 2)
  calc
    _ ≤ ∫ _x in closedBall (0 : R3) (2*P^600), (P^2000)⁻¹ :=
      setIntegral_mono_on i.integrableOn (continuousOn_const.integrableOn_compact
        (isCompact_closedBall ..)) measurableSet_closedBall (fun x _ => by
          rw [K]
          pay [hi, small x, (light (r := P^600) x).2])
    _ ≤ _ := by
      rw [setIntegral_const, volume_eq _ (by positivity), smul_eq_mul]
      pay [hi, hv, vol_pos]

/-- Proposition 9.5's energy argument at positive times of a physical
solution. -/
theorem back (h : threshold ≤ P) (hν : ν ∈ Ioc 0 1) (hf : Solenoidal f)
    (ha : 0 < a) (hab : a ≤ b) (hl : b-a ≤ 1) (hb : b < SobolevSolution.lifespan ν 1 f)
    (bound : ∀ t ∈ Icc a b, ∫ x, ‖solution ν 1 f t x‖^4 ≤ P^40)
    (la : gentle P (solution ν 1 f a)) (lb : gentle P (solution ν 1 f b))
    {x₀} (hx : ‖x₀‖ ≤ P) (peak : P⁻¹ ≤ ‖solution ν 1 f b x₀‖) :
    ∃ y, ∀ x, dist x y ≤ (P^1010)⁻¹ → (P^1001)⁻¹ ≤ ‖solution ν 1 f a x‖ := by
  have hi := (large h).1
  obtain ⟨y, hy⟩ : ∃ y, (P^1000)⁻¹ < ‖solution ν 1 f a y‖ := by
    by_contra! no
    pay [hi, low _ h no, high _ h lb hx peak, Flux.flux f h hν hf ha hab hl hb bound]
  exact ⟨y, fun x xx => by pay [hi, hy, xx, la y x]⟩

end Flux

/-!
## A ball with high velocity at every phase

Paper V Proposition 9.5. Local energy argument on the approximating
(physical) flows themselves, scaled bounds on pressure there following
just from the speed and kinetic energy envelopes.
-/

open Flux

variable {n Q V : ℝ} {A : Set (Plume ν)}

namespace Tale

open SobolevSolution

variable (d : Tale A n P V)

def budget := max Flux.threshold (∫ x, tail x ^ 4)

def launch (r : ℝ) := rescale r r d.p.z d.p.f

/-- Event-centered flow, seen at length r, still labeled by lab time. -/
def u (r a : ℝ) := rescale r r d.p.z (solution ν 1 d.p.f a)

variable {r a : ℝ}

theorem flows (hr : 0 < r) (ha : a ∈ Ico 0 d.p.T) :
    ((a/r^2 : ℝ) : EReal) < SobolevSolution.lifespan ν 1 (d.launch r) ∧
    solution ν 1 (d.launch r) (a/r^2) = d.u r a := by
  have z : Resize ν 1 ν 1 r (r^2) r :=
    ⟨d.visc.1, hr.ne', by positivity, hr, mul_comm .., by ring⟩
  have e : r^2 * (a/r^2) = a := by field_simp
  have b : ((r^2 * (a/r^2):ℝ) : EReal) < SobolevSolution.lifespan ν 1 d.p.f := by
    rw [e, d.good.life]; exact EReal.coe_lt_coe ha.2
  exact ⟨(z.lifespan_iff (k := 3) (by decide) _ _ _).mpr b, (z.solution_eq (k := 3) (by decide) _
    (div_nonneg ha.1 (sq_nonneg _)) b).trans (by rw [e]; rfl)⟩

theorem point (hr : 0 < r) (a) (x) :
    d.u r a x = r • d.p.vel a (d.p.z + r • x) := by
  rw [u, rescale_apply (by decide) _ hr, add_comm]
  rfl

theorem slope (hi : 64 ≤ P) (hr : 0 < r) {i}
    (ht : a ∈ d.p.epoch i) (small : r ≤ P^2 * d.p.ℓ i) :
    gentle P (d.u r a) := by
  have c : ContDiff ℝ 1 (d.p.vel a) := HartleySpace.contDiff (k := 1) (by decide) _
  intro x y
  have b : dist (d.u r a y) (d.u r a x) ≤ P^6 * dist y x := by
    have lip := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => c.differentiable one_ne_zero z) (fun z _ => d.good.grad i a ht z)
      (mem_univ (d.p.z + r • x)) (mem_univ (d.p.z + r • y))
    rw [← dist_eq_norm, ← dist_eq_norm, dist_add_left, dist_smul₀,
      Real.norm_of_nonneg hr.le] at lip
    rw [d.point hr, d.point hr, dist_smul₀, Real.norm_of_nonneg hr.le]
    pay [lip, small, hi, hr, d.good.pos i]
  simpa using (dist_triangle 0 (d.u r a y) (d.u r a x)).trans (add_le_add le_rfl b)

theorem kinetic (hr : 0 < r) (ha : a ∈ Ico 0 d.p.T) :
    ∫ x, ‖d.u r a x‖^2 ≤ r⁻¹ * ‖d.p.f.toL2‖^2 := by
  simp only [d.point hr, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _
    (fun x => ‖d.p.vel a (d.p.z+x)‖^2) _ (hR := hr.le), finrank_euclideanSpace_fin,
    integral_add_left_eq_self (fun x => ‖d.p.vel a x‖^2), smul_eq_mul,
    Plume.vel, ← HartleySpace.norm_toL2_sq]
  pay [hr, d.good.kinetic a ha]

/-- ‖u‖ is controlled by an L⁴ tail plus the (small) constant
r P. Where the latter dominates, test the fourth power against
(r P)² ‖u‖². -/
theorem fourth (h : budget ≤ P) (hr : 0 < r) (ha : a ∈ Ico 0 d.p.T)
    (tiny : r * ‖d.p.f.toL2‖^2 ≤ 1) (slow : r^2 ≤ P^8 * (d.p.T-a)) :
    ∫ x, ‖d.u r a x‖^4 ≤ P^40 := by
  obtain ⟨h, w⟩ := max_le_iff.mp h
  have hi := (large h).1
  have i : Integrable (fun x => (r^2 * P^3) * ‖d.u r a x‖^2) :=
    ((d.u r a).memLp.integrable_norm_pow (by decide)).const_mul _
  have j := four (P^32)
  refine (integral_mono_of_nonneg (.of_forall fun _ => by dsimp; positivity)
    (i.add j) (.of_forall fun x => ?_)).trans ?_
  · have f := d.good.speed a ha (d.p.z + r • x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at f
    dsimp only [Pi.add_apply, tail]
    rw [d.point hr, norm_smul, Real.norm_of_nonneg hr.le]
    pay [f, hr, hi, slow, sub_pos.mpr ha.2]
  · dsimp only [Pi.add_apply]
    rw [integral_add i j, integral_const_mul, integral_const_mul]
    pay [w, hr, hi, tiny, d.kinetic hr ha]

/-- Look to the next epoch for a large velocity, still a power
distance from the singular time (in present units). -/
theorem future (hi : 64 ≤ P) (hr : 0 < r) (ha : a ∈ Ico 0 d.p.T)
    (eqr : d.p.T - a = r^2/2) :
    gentle P (d.u r a) ∧
    ∃ b ∈ Ico a d.p.T, r^2 ≤ P^8 * (d.p.T-b) ∧ gentle P (d.u r b) ∧
      ∃ x, ‖x‖ ≤ P ∧ P⁻¹ ≤ ‖d.u r b x‖ := by
  obtain ⟨i, ia⟩ := d.good.cover ha
  obtain ⟨b, hb, y, hy, peak⟩ := d.good.peak (i+1) (by lia)
  have valid := hb.2.trans (d.good.time _).2
  have pos j := d.good.pos j
  have lo : d.p.ℓ (i+1) ≤ r := by
    rw [← sq_le_sq₀ (pos _).le hr.le]
    linarith [(d.good.remaining (i+1)).1, ia.2]
  have upper : r ≤ 4 * d.p.ℓ i := by
    rw [← sq_le_sq₀ hr.le (mul_nonneg (by norm_num) (pos i).le)]
    linarith [(d.good.remaining i).2, ia.1, sq_nonneg (d.p.ℓ i)]
  have next j : d.p.ℓ j ≤ 2 * P * d.p.ℓ (j+1) := by
    have f := (d.good.ratio j).1
    rw [Plume.μ] at f
    pay [d.high, d.bill, pos j, pos (j+1), f]
  have rem := (d.good.remaining _).1.trans (sub_le_sub_left hb.2.le d.p.T)
  refine ⟨d.slope hi hr ia (by pay [upper, hi, pos i]), b, ⟨ia.2.trans hb.1, valid⟩,
    by pay [upper, next i, next (i+1), rem, hi, hr],
    d.slope hi hr (i := i+1) ⟨hb.1, hb.2.le⟩ (by pay [upper, next i, hi, hr]),
    r⁻¹ • (y - d.p.z), ?_, ?_⟩
  · have near := d.good.near (i+1) (by lia) b ⟨hb.1, valid⟩ y hy
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    pay [near, lo, hr, hi]
  · rw [d.point hr, smul_inv_smul₀ hr.ne', add_sub_cancel, norm_smul,
      Real.norm_of_nonneg hr.le]
    pay [peak, lo, hr, hi]

theorem present (h : budget ≤ P) (hr : 0 < r) (ha : a ∈ Ioo 0 d.p.T)
    (eqr : d.p.T - a = r^2/2) (tiny : r * ‖d.p.f.toL2‖^2 ≤ 1) :
    ∃ y, ∀ x, dist x y ≤ (P^1010)⁻¹ → (P^1001)⁻¹ ≤ ‖d.u r a x‖ := by
  have h' := (le_max_left ..).trans h
  obtain ⟨la, b, hb, slow, lb, z, hz, peak⟩ :=
    d.future (large h').1 hr (Ioo_subset_Ico_self ha) eqr
  have ub := d.flows hr ⟨ha.1.le.trans hb.1, hb.2⟩
  have ua := d.flows hr (Ioo_subset_Ico_self ha)
  rw [← ua.2]
  refine back _ h' d.visc (solenoidal_rescale _ hr _ d.good.sol)
    (div_pos ha.1 (by positivity)) (by gcongr; exact hb.1)
    ?_ ub.1 ?_ (ua.2.symm ▸ la) (ub.2.symm ▸ lb) hz (ub.2.symm ▸ peak)
  · rw [← sub_div, div_le_iff₀ (by positivity)]
    linarith [hb.2, sq_nonneg r]
  · intro t ht
    have lower := (div_le_iff₀ (by positivity)).mp ht.1
    have upper := (le_div_iff₀ (by positivity)).mp ht.2
    have valid : t*r^2 ∈ Ico 0 d.p.T := ⟨ha.1.le.trans lower, upper.trans_lt hb.2⟩
    have e := (d.flows hr valid).2
    rw [mul_div_cancel_right₀ _ (by positivity)] at e
    rw [e]
    exact d.fourth h hr valid tiny (slow.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left upper _) (by positivity)))

theorem ball (h : budget ≤ P) (s : ℝ) :
    ∃ z, ∀ x, dist x z ≤ (P^1010)⁻¹ → (P^1002)⁻¹ < ‖d.W s x‖ := by
  have hi := (large (h := (le_max_left ..).trans h)).1
  have tiny := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (‖d.p.f.toL2‖^2)
  rw [zero_mul] at tiny
  obtain ⟨k, ⟨ht, hk⟩, he⟩ := ((d.later s).eventually
    ((((tendsto_zoomTime _).eventually (lt_mem_nhds d.good.toGood.T_pos)).and
      (tiny.eventually (ge_mem_nhds one_pos))).and
      (d.error_small 1 (ε := (P^1002)⁻¹) (by positivity)))).exists
  let g := d.fitted k
  have hr := Real.exp_pos (-d.σ k s)
  obtain ⟨y, hy⟩ := d.present h hr ⟨ht, zoomTime_lt ..⟩ (sub_sub_cancel ..) hk
  refine ⟨g⁻¹ y, fun x hx => ?_⟩
  rw [← g.dist_map, show g (g⁻¹ y) = y by simp] at hx
  have big := hy (g x) hx
  have eq : d.p.Z (d.σ k s) (g x) = g (d.W s x) + d.error (d.σ k s) (g x) := by
    rw [sub_eq_iff_eq_add.mp (d.tracked k s).symm, Pi.add_apply,
      show g⁻¹ (g x) = x by simp]
  rw [d.point hr] at big
  change _ ≤ ‖d.p.Z (d.σ k s) _‖ at big
  rw [eq] at big
  pay [hi, big, (he (g x)).norm_le, g.norm_map (d.W s x)]

end Tale

/-!
## The size estimates
-/

open scoped FastSpace ENNReal

/-- Pointwise certificate: speed bound and large values on a ball. -/
structure Wide (P Q V : ℝ) (f : R3 → R3) : Prop where
  pos : 0 < V
  high : threshold ≤ P
  rich : P^100000 ≤ Q
  upper (x) : ‖f x‖ ≤ (P^2 * V) * tail (V⁻¹ • x)
  lower : ∃ z, ∀ x, dist x z ≤ (P^1010)⁻¹ * V → (P^1002)⁻¹ * V < ‖f x‖

namespace Wide

variable {f : R3 → R3} {a : ℝ≥0∞} (h : Wide P Q V f)
include h

omit h in
theorem range (ha : 3 < a) : 3 * a⁻¹.toReal < 1 := by
  have e : a⁻¹.toReal < ((3 : ℝ≥0∞)⁻¹).toReal :=
    ENNReal.toReal_strict_mono (by finiteness) ((ENNReal.inv_lt_inv).mpr ha)
  norm_num at e ⊢; linarith

theorem upper_lp (hf : AEStronglyMeasurable f volume) (ha : 3 < a) :
    eLpNorm f a volume ≤ ENNReal.ofReal (sizeFee a * Q * V ^ (1 + 3 * a⁻¹.toReal)) := by
  have vp := h.pos
  have hi := (large h.high).1
  have neat : MemLp tail a volume := by
    rw [show tail = KernelOperators.weight 1 by
      ext; rw [KernelOperators.weight, Real.rpow_neg (by positivity), Real.rpow_one, tail]]
    exact KernelOperators.memLp_weight (by simpa using range ha)
  refine (eLpNorm_mono_real (g := (P^2 * V) • (tail ∘ fun x => V⁻¹ • x)) hf h.upper).trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
    KernelOperators.eLpNorm_dilate vp continuous_tail,
    ← ENNReal.ofReal_toReal neat.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_add vp, Real.rpow_one, ENNReal.toReal_inv]
  push_cast
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (1 + (eLpNorm tail a volume).toReal) * Q * _
  pay [vp, hi, h.rich, ENNReal.toReal_nonneg (a := eLpNorm tail a volume),
    show 0 < V ^ (3 * a.toReal⁻¹) by positivity]

omit h in
theorem mass {r b : ℝ} (z : R3) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    volume (closedBall z r) ^ b = ENNReal.ofReal ((r^3 * vol) ^ b) := by
  rw [← volume_eq z hr, Measure.real, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hb,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem lower_cost (z : R3) {b : ℝ} (hb : b ∈ Icc 0 1) :
    ENNReal.ofReal (Q⁻¹ * V ^ (1 + 3 * b)) ≤
      ENNReal.ofReal ((P^1002)⁻¹ * V) * volume (closedBall z ((P^1010)⁻¹*V)) ^ b := by
  have vp := h.pos
  obtain ⟨hi, v, vi⟩ := large h.high
  have pos := vol_pos
  rw [mass z (by positivity) hb.1, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_add vp, Real.rpow_one, Real.rpow_mul vp.le, Real.rpow_ofNat,
    mul_pow, mul_right_comm _ (V^3), Real.mul_rpow (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  pay [hi, vi, pos, vp, h.rich, show 0 < (V^3)^b by positivity,
    Real.self_le_rpow_of_le_one (x := (P^1010)⁻¹^3 * vol)
      (by positivity) (by pay [hi, v]) hb.2]

theorem lower_lp (ha : 3 < a) :
    ENNReal.ofReal (Q⁻¹ * V ^ (1 + 3 * a⁻¹.toReal)) ≤ eLpNorm f a volume := by
  obtain ⟨z, peak⟩ := h.lower
  have vp := h.pos
  have hi := (large h.high).1
  let B := closedBall z ((P^1010)⁻¹*V)
  let t := (P^1002)⁻¹ * V
  have pos : 0 ≤ t := by unfold t; positivity
  refine (h.lower_cost z ⟨by positivity, by linarith [range ha]⟩).trans ?_
  calc
    _ = eLpNorm (B.indicator fun _ => t) a volume := by
      rw [eLpNorm_indicator_const' measurableSet_closedBall.nullMeasurableSet
        (measure_closedBall_pos volume z (by positivity)).ne'
        ((by norm_num : (0 : ℝ≥0∞) < 3).trans ha).ne',
        Real.enorm_of_nonneg pos, one_div, ENNReal.toReal_inv]
    _ ≤ _ := eLpNorm_mono (aestronglyMeasurable_const.indicator measurableSet_closedBall) fun x => by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, Real.norm_of_nonneg pos]
        exact (peak x hx).le
      · simp [hx]

theorem lower_weak : ENNReal.ofReal (Q⁻¹ * V^2) ≤ weakSize f := by
  obtain ⟨z, peak⟩ := h.lower
  have vp := h.pos
  have hi := (large h.high).1
  have g : V ^ (1+3*(1/3 : ℝ)) = V^2 := by norm_num
  rw [← g]
  refine (h.lower_cost z ⟨by norm_num, by norm_num⟩).trans (le_iSup₂_of_le
    ((P^1002)⁻¹ * V) (by positivity) ?_)
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono (fun x hx => peak x hx)) (by norm_num))

theorem upper_weak : weakSize f ≤ ENNReal.ofReal (Q * V^2) := by
  obtain ⟨hi, v, _⟩ := large h.high
  have vp := h.pos
  refine iSup₂_le fun t ht => ?_
  have sub : {x | t < ‖f x‖} ⊆ closedBall 0 (P^2 * V^2/t) := by
    intro x hx
    have b := (show t < _ from hx).trans_le (h.upper x)
    rw [tail, norm_smul, norm_inv, Real.norm_of_nonneg vp.le] at b
    rw [mem_closedBall_zero_iff]
    pay [b, vp, ht, hi]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono sub) (by norm_num))).trans ?_
  rw [mass _ (by positivity) (by norm_num), ← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal (by pay [hi, v, vp, h.rich, ht, vol_pos])

end Wide


namespace Tale

variable [SpaceTheory] [FlowTheory]

variable (d : Tale A n P V)

theorem wide (h : budget ≤ P) (rich : P^100000 ≤ Q)
    {y} (hy : y ∈ d.profile.poses) : Wide P Q V y.bcf := by
  have ht := (le_max_left ..).trans h
  have hi := (large ht).1
  obtain ⟨g, s, rfl⟩ := d.profile.relate d.mem hy
  have vp := d.posV
  have e x : ‖(rotate g (F s d.y)).bcf x‖ = V * ‖d.W s (V⁻¹ • g⁻¹ x)‖ := by
    rw [bcf_rotate, LinearIsometryEquiv.norm_map, d.converted, norm_smul,
      Real.norm_of_nonneg vp.le]
  refine ⟨vp, ht, rich, ?_, ?_⟩
  · intro x
    let r := exp (-s)
    have hr : 0 < r := Real.exp_pos _
    have f := d.envelope _ (negative s) (r • V⁻¹ • g⁻¹ x)
    rw [show -t s = r ^ 2 / 2 by simp [t, r], norm_smul, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr.le] at f
    rw [e, formula, norm_smul, Real.norm_of_nonneg hr.le, tail, norm_smul]
    pay [hi, f, hr, vp]
  · obtain ⟨z, hz⟩ := d.ball h s
    refine ⟨V • g z, fun x hx => ?_⟩
    rw [e, mul_comm _ V]
    refine mul_lt_mul_of_pos_left (hz _ ?_) vp
    rw [← g.dist_map, map_smul, show g (g⁻¹ x) = x by simp]
    rw [← inv_smul_smul₀ vp.ne' (g z), dist_smul₀, norm_inv,
      Real.norm_of_nonneg vp.le]
    pay [hx, vp, hi]

theorem sizes (h : budget ≤ P) (rich : P^100000 ≤ Q) :
    Sizes d.profile Q V :=
  ⟨fun y hy _ ha => by
    have w := d.wide h rich hy
    exact ⟨w.lower_lp ha, w.upper_lp y.bcf.continuous.aestronglyMeasurable ha⟩,
   fun _ hy => by
    have w := d.wide h rich hy
    exact ⟨w.lower_weak, w.upper_weak⟩⟩

theorem escapes (rich : P^100000 ≤ Q) (big : Q ≤ V)
    (h : Sizes d.profile Q V) : ∀ y ∈ d.profile.poses, n ≤ ‖y‖ := by
  intro y hy
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg y)]
  have l := (h.strong y hy 4 (by norm_num)).1
  rw [← eLpNorm_congr_ae (d.profile.returning hy).goodRep.ae, ← Lp.enorm_def,
    ← ofReal_norm] at l
  refine (ENNReal.ofReal_le_ofReal ?_).trans l
  norm_num
  pay [d.high, d.bill, rich, big]

end Tale

/-! ## Closing -/

public theorem boxTheory [SpaceTheory] [FlowTheory] [PoseGeometry] [StoryTheory] : BoxTheory := by
  have l : 64 ≤ Tale.budget := (large (le_max_left ..)).1
  refine ⟨Tale.budget, by positivity, ?_⟩
  intro n P Q V hn np h rich big A a
  have pp : 0 < P := by linarith
  have hv : 1 ≤ V := by pay [hn, np, rich, big]
  have vp : 0 < V := by positivity
  have pulls p (hp : p ∈ A) : ∃ q ∈ a.histories, Persistence.toPlume q = p :=
    a.projects.ge hp
  obtain ⟨starts, ⟨story⟩⟩ := StoryTheory.tell vp rfl hn pp (A := A)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := pulls p hp; exact (a.good q hq).toGood)
    a.starter (by
      intro p hp q hq k hk
      obtain ⟨f, hf, rfl⟩ := pulls p hp
      obtain ⟨g, hg, rfl⟩ := pulls q hq
      exact (a.locks f hf g hg k hk).toLocksWith)
  obtain ⟨p, hp⟩ := starts
  obtain ⟨q, hq, rfl⟩ := pulls p hp
  let d : Tale A n P V := ⟨story, ⟨by positivity, inv_le_one_of_one_le₀ (by pay [hv])⟩,
    hn, np, vp, q, a.grid, hp, a.good q hq⟩
  have sizes := d.sizes h rich
  exact ⟨⟨hn, ⟨_, hp⟩, d.toStory, d.tests, d.unit_tests, d.shape, sizes, d.escapes rich big sizes⟩⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
