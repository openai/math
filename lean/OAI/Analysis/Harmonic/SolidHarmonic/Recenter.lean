module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.Harmonic.SolidHarmonic.Projection
import OAI.Analysis.Harmonic.SolidHarmonic.Kelvin
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds

/-! # The exterior velocity tail

To track the multipoles we first apply Kelvin inversion to the
*scalar* `q(x) = v(x) · x`. We truncate its scalar potential series,
then get a remainder estimate for the original velocity by integration
along rays, since
`∂ₜ(t v(tx)) = ∇q(tx)`.

We identify the coefficients by the exterior reading criterion.

Then we recognize homogeneous fields;
and we deduce all compatibility identities for shifting and scaling
from uniqueness of exterior expansions, obtaining polynomial dependence
of the translation operator on the center.

Finally we check the decay of Biot–Savart velocity with
compact solenoidal source (`Harmonic.SolidHarmonic.VJet.biotSavart_decays`).
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

noncomputable section

open Bornology Filter Metric Set Asymptotics
open scoped Topology ContDiff

namespace SolidHarmonic.HarmProof

open VJet
open scoped FastNormed FastVector FastRealJet

variable {x : R3} {v : R3 → R3}

def rate (k : ℕ) (x : R3) := ‖x‖⁻¹ ^ k

theorem rate_strict {a b : ℕ} (h : a < b) : rate b =o[cobounded R3] rate a :=
  (isLittleO_pow_pow h).comp_tendsto tendsto_norm_cobounded_atTop.inv_tendsto_atTop

theorem rate_mono {a b : ℕ} (h : a ≤ b) : rate b =O[cobounded R3] rate a := by
  rcases h.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (rate_strict h).isBigO

variable {F : Type} [NormedAddCommGroup F]

abbrev Fast (k : ℕ) (f : R3 → F) := f =O[cobounded R3] rate k

theorem fast_of_bound {k} {f : R3 → F} (R C : ℝ)
    (h : ∀ x, R < ‖x‖ → ‖f x‖ ≤ C * ‖x‖⁻¹ ^ k) : Fast k f := by
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with x hx
  rw [rate, Real.norm_of_nonneg (by positivity)]
  exact h x hx

theorem InverseJet.fast [NormedSpace ℝ F] {k d} {f : R3 → F} (h : InverseJet d k f) :
    Fast k f := by
  obtain ⟨C, _, h⟩ := h 0
  refine fast_of_bound 1 C (fun x hx => ?_)
  have hb := (h x (norm_pos_iff.mp (one_pos.trans hx))).norm_le
  simpa [max_eq_left (inv_le_one_of_one_le₀ hx.le)] using hb

theorem Fast.pull {k} (hv : Fast k v) {α : Type} {l : Filter α} {r : α → ℝ} {g : α → R3}
    (hr : Tendsto r l atTop) (hg : g =Θ[l] r) :
    (fun x => v (g x)) =O[l] fun x => (r x)⁻¹ ^ k := by
  have ht := tendsto_norm_atTop_iff_cobounded.mp
    (hg.tendsto_norm_atTop_iff.mpr (tendsto_atTop_mono (fun _ => le_abs_self _) hr))
  exact (hv.comp_tendsto ht).trans (hg.norm_left.inv.pow k).1

theorem radial_decay (hv : Decays v 1) : Fast 2 (radialOf v) := by
  refine (isBigO_of_le (g := fun x => ‖v x‖ * ‖x‖) _
    (fun x => (norm_dot_le _ _).trans (le_abs_self _))).trans ?_
  refine (hv.decay.norm_left.mul (isBigO_refl norm _)).congr (fun _ => rfl) fun x => ?_
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [rate, h]
  rw [pow_succ, inv_mul_cancel_right₀ h]
  rfl

/-! ### Reconstruction along a ray -/

theorem ray_fence {f f' : ℝ → R3} {A : ℝ}
    (hd : ∀ t, 1 ≤ t → HasDerivAt f (f' t) t)
    (hb : ∀ t, 1 ≤ t → ‖f' t‖ ≤ A * t⁻¹ ^ 2)
    (ht : Tendsto f atTop (𝓝 0)) :
    ‖f 1‖ ≤ A := by
  have hm (t : ℝ) (ht : 1 ≤ t) : ‖f t - f 1‖ ≤ A * (1 - t⁻¹) := by
    have hg (s) (hs : 1 ≤ s) : HasDerivAt (fun x => A * (1 - x⁻¹)) (A * s⁻¹ ^ 2) s := by
      simpa using ((hasDerivAt_inv (one_pos.trans_le hs).ne').const_sub 1).const_mul A
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun x => f x - f 1) (B := fun x => A * (1 - x⁻¹))
      (fun x hx => ((hd x hx.1).sub_const _).continuousAt.continuousWithinAt)
      (fun x hx => ((hd x hx.1).sub_const _).hasDerivWithinAt)
      (by simp)
      (fun x hx => (hg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hg x hx.1).hasDerivWithinAt)
      (fun x hx => hb x hx.1) (right_mem_Icc.mpr ht)
  simpa using le_of_tendsto_of_tendsto (ht.sub_const (f 1)).norm
    ((tendsto_inv_atTop_zero.const_sub 1).const_mul A) ((eventually_ge_atTop 1).mono hm)

theorem ray_vanish (k) (h : Fast (k + 1) v) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => t ^ k • v (t • x)) atTop (𝓝 0) := by
  have hg : (fun t : ℝ => t • x) =Θ[atTop] id := by
    apply isTheta_norm_left.mp
    simp_rw [norm_smul, mul_comm _ ‖x‖]
    exact (isTheta_refl _ _).norm_left.const_mul_left (norm_ne_zero_iff.mpr hx)
  have hl : (fun t : ℝ => t⁻¹ ^ (k + 1)) =o[atTop] fun t => t⁻¹ ^ k :=
    (isLittleO_pow_pow (Nat.lt_succ_self k)).comp_tendsto tendsto_inv_atTop_zero
  simpa using ((h.pull tendsto_id hg).trans_isLittleO hl).tendsto_inv_smul_nhds_zero

theorem ray_bound (hv : Decays v 1)
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : 2 ≤ k)
    (hb : ∀ x, 2 ≤ ‖x‖ → ‖grad (radialOf v) x‖ ≤ B * ‖x‖⁻¹ ^ k)
    (hx : 2 ≤ ‖x‖) :
    ‖v x‖ ≤ B * ‖x‖⁻¹ ^ k := by
  have hm (t : ℝ) (ht : 1 ≤ t) : 2 ≤ ‖t • x‖ := by
    rw [norm_smul_of_nonneg (one_pos.trans_le ht).le]
    exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) ht)
  suffices ‖(1 : ℝ) • v ((1 : ℝ) • x)‖ ≤ B * ‖x‖⁻¹ ^ k by simpa
  apply ray_fence (f := fun t => t • v (t • x)) (f' := fun t => grad (radialOf v) (t • x))
  · exact fun t ht => radial_ray (hv.pot _ (one_lt_two.trans_le (hm t ht)))
  · intro t ht
    have ht0 := one_pos.trans_le ht
    apply (hb _ (hm t ht)).trans
    rw [norm_smul_of_nonneg ht0.le, mul_inv, mul_pow, mul_comm (t⁻¹ ^ k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hk)
      (by positivity)
  · have hx₀ := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
    simpa using ray_vanish 1 (hv.decay.trans (rate_mono (by decide))) hx₀

section

variable [HarmTheory]

theorem radial_estimate (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {v} {B : ℝ}, Decays v 1 → 0 ≤ B →
    (∀ x, 3 / 2 ≤ ‖x‖ → ‖radialOf v x‖ ≤ B * ‖x‖⁻¹ ^ (d + 3)) →
    ∀ x, 2 ≤ ‖x‖ → ‖v x‖ ≤ C * B * ‖x‖⁻¹ ^ (d + 4) := by
  have hc := harmC_pos
  refine ⟨2 * 2 ^ (d + 3) * (4 * harmC), by positivity, ?_⟩
  intro v B hv hB hb x hx
  apply ray_bound hv (by positivity) (by omega) _ hx
  intro z hz
  have hz₀ : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 2).trans_le hz
  have hy {y} (hy : y ∈ ball z (‖z‖ / 4)) : 3 / 2 ≤ ‖y‖ ∧ ‖y‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    have hh := norm_sub_norm_le z y
    refine ⟨by linarith, ?_⟩
    rw [← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hg : IsHarmonicOn (radialOf v) (ball z (‖z‖ / 4)) := fun y h =>
    radial_harm (hv.pot _ (lt_of_lt_of_le (by norm_num) (hy h).1))
  have hb' : ∀ y ∈ ball z (‖z‖ / 4), ‖radialOf v y‖ ≤ B * (2 * ‖z‖⁻¹) ^ (d + 3) :=
    fun y h => (hb y (hy h).1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hy h).2 _) hB)
  have hj := hg.interior_bound (by positivity) hb' 1
  rw [norm_grad_real]
  apply (hj.fderiv_le (by positivity) le_rfl).trans_eq
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  ring

theorem match_radial {d} (p : VJet d) :
    ∃ j : VJet d, ∀ x, x ≠ 0 → radialOf j.outer x = p.outerPotential x := by
  let j : VJet d := fun i => (-((i.1 : ℝ) + 2))⁻¹ • p i
  refine ⟨j, fun x hx => ?_⟩
  rw [radialOf, outer_eq_sum, outerPotential_eq_sum]
  change (dotCLM ℝ).flip x _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dot ((j i).outerGrad x) x = _
  rw [Region.dot_outer _ hx, Solid.outer, Solid.outer]
  dsimp only [j]
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀]
  exact neg_ne_zero.mpr (by positivity)

theorem decay_outer {d} (j : VJet d) : Decays j.outer 0 := by
  refine ⟨fun _ hx => j.pot_outer (norm_pos_iff.mp hx), ?_⟩
  exact ((ContinuousLinearMap.apply ℝ R3 j).isBigO_comp outerL _).trans (inverse_outer d).fast

theorem decay_sub_outer {d} (hv : Decays v 1) (j : VJet d) : Decays (fun x => v x - j.outer x) 1 :=
  ⟨fun x hx => (hv.pot _ hx).sub ((decay_outer j).pot _ (show 0 < ‖x‖ from one_pos.trans hx)),
    hv.decay.sub (decay_outer j).decay⟩

end

/-! ### Recognizing expansions -/

section

def Expansion {d : ℕ} (v : R3 → R3) (j : VJet d) :=
  Fast (d + 4) (fun x => v x - j.outer x)

variable {d k : ℕ} {w : R3 → R3} {j l : VJet d}

theorem Fast.scale (hv : Fast k v) {r : ℝ} (hr : 0 < r) : Fast k (fun x => v (r • x)) := by
  apply hv.pull tendsto_norm_cobounded_atTop
  exact (isTheta_refl _ _).norm_right.const_smul_left hr.ne'

theorem Expansion.scale (hv : Expansion v j) {r : ℝ} (hr : 0 < r) :
    Expansion (fun x => v (r • x)) (scaleOut r j) := by
  unfold Expansion
  simp_rw [outer_scaleOut _ hr]
  exact Fast.scale hv hr

theorem Expansion.change (hv : Expansion v j) (hw : Fast (d + 4) (fun x => w x - v x)) :
    Expansion w j := by
  simpa [Expansion] using hw.add hv

theorem Expansion.read [HarmFrame] (h : Expansion v j)
    (hv : IsPotentialOn v {x | 1 < ‖x‖}) :
    readOut d v = j := by
  apply readOut_of_expansion hv
  exact IsBigO.trans_isLittleO h (rate_strict (Nat.lt_succ_self _))

theorem Expansion.unique [HarmTheory] [HarmFrame]
    (h : Expansion v j) (g : Expansion v l) : j = l := by
  have hw : Expansion l.outer j := by
    simpa [Expansion] using IsBigO.sub h g
  have hp : IsPotentialOn l.outer {x | 1 < ‖x‖} :=
    fun x hx => l.pot_outer (norm_pos_iff.mp (one_pos.trans hx))
  simpa [readOut_outer] using (hw.read hp).symm

end

variable [HarmTheory] [HarmFrame] [KernelTheory]

/-! ### The quantitative tail -/

theorem tail_bound (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {v}, Decays v 1 →
      ∃ y, ‖y‖ = 6 / 5 ∧ ∀ x, 2 ≤ ‖x‖ →
        ‖v x - (readOut d v).outer x‖ ≤ C * ‖v y‖ * ‖x‖⁻¹ ^ (d + 4) := by
  obtain ⟨C, hC, he⟩ := Kelvin.scalar_tail d
  obtain ⟨D, hD, hr⟩ := radial_estimate d
  refine ⟨D * (C * (6 / 5)), by positivity, ?_⟩
  intro v hv
  obtain ⟨p, y, hy, hp⟩ := he (fun _ hx => radial_harm (hv.pot _ hx)) (radial_decay hv)
  obtain ⟨j, hj⟩ := match_radial p
  have hr' : ∀ x, 3 / 2 ≤ ‖x‖ →
      ‖radialOf (fun z => v z - j.outer z) x‖ ≤ C * ((6 / 5) * ‖v y‖) * ‖x‖⁻¹ ^ (d + 3) := by
    intro x hx
    have hx₀ := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
    rw [radialOf, dot_sub_left, ← radialOf, ← radialOf, hj x hx₀]
    apply (hp hx).trans
    gcongr
    rw [mul_comm, ← hy]
    exact norm_dot_le _ _
  have hb := hr (decay_sub_outer hv j) (by positivity) hr'
  have h : Expansion v j := fast_of_bound 2 _ (fun x hx => hb x hx.le)
  refine ⟨y, hy, ?_⟩
  rw [h.read hv.pot, mul_assoc D _ ‖v y‖, mul_assoc C]
  exact hb

theorem exterior (d : ℕ) : ∃ C : ℝ, 0 < C ∧ TailBound d C := by
  obtain ⟨C, hC, tail⟩ := tail_bound d
  refine ⟨C, hC, ?_⟩
  intro v s r t hs hsr ht h
  have hw : Decays (fun x => v (s • x)) 1 := by
    refine ⟨fun x hx => (h.pot _ ?_).comp_smul, Fast.scale h.decay hs⟩
    change s < _
    rw [norm_smul_of_nonneg hs.le]
    exact lt_mul_of_one_lt_right hs hx
  obtain ⟨y, hy, he⟩ := tail hw
  refine ⟨s • y, by rw [norm_smul_of_nonneg hs.le, hy], ?_⟩
  intro x hx
  have hr := hs.trans_le hsr
  have hx' : 2 ≤ ‖s⁻¹ • x‖ := by
    rwa [norm_smul_of_nonneg (by positivity), le_inv_mul_iff₀ hs, mul_comm]
  have b := he _ hx'
  rw [smul_inv_smul₀ hs.ne', norm_smul_of_nonneg (by positivity),
    mul_inv, inv_inv, ← div_eq_mul_inv] at b
  rw [readOutAt, outAt_scale d hs hsr h.pot, scaleOut_scaleOut,
    outer_scaleOut _ (by positivity), smul_smul, show r / s * (t / r) * t⁻¹ = s⁻¹ by field_simp]
  exact b

theorem expansion {r : ℝ} (hr : 0 < r) (hv : Decays v r) (d : ℕ) :
    Expansion v (readOutAt d r 1 v) := by
  obtain ⟨C, _, he⟩ := exterior d
  obtain ⟨y, -, h⟩ := he hr le_rfl one_pos hv
  apply fast_of_bound (2 * r) (C * ‖v y‖ * r ^ (d + 4))
  intro x hx
  rw [mul_assoc _ (r ^ _), ← mul_pow, ← div_eq_mul_inv]
  simpa using h x hx.le

theorem homogeneous (hv : IsPotentialOn v {0}ᶜ) {k d : ℕ} (hk : k ≤ d)
    (h : ∀ r : ℝ, 0 < r → ∀ x, v (r • x) = r⁻¹ ^ (k + 3) • v x) :
    ∃ j : VJet d, EqOn v j.outer {0}ᶜ := by
  have hd : Decays v 1 := by
    refine ⟨fun x hx => hv x (norm_pos_iff.mp (one_pos.trans hx)), ?_⟩
    have hi : InverseJet 0 (k + 3) v := by
      refine inverse_of_radial (fun x hx => (hv x hx).contDiffAt) (fun r hr => ?_)
      refine ⟨r⁻¹ ^ (k + 3) • .id ℝ _, ?_, h _ hr⟩
      rw [norm_smul_of_nonneg (by positivity)]
      simp
    exact hi.fast.trans (rate_mono (by omega))
  let j := readOutAt k 1 1 v
  have hj : Expansion v j := expansion one_pos hd k
  refine ⟨cut d j, fun x hx => ?_⟩
  rw [outer_cut j hk, ← sub_eq_zero]
  refine tendsto_nhds_unique tendsto_const_nhds ((ray_vanish (k + 3) hj hx).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs : scaleOut t j = t⁻¹ ^ (k + 3) • j := by
    apply (hj.scale ht).unique
    simpa [Expansion, h _ ht, VJet.outer, ← smul_sub] using!
      (IsBigO.const_smul_left hj (t⁻¹ ^ (k + 3)))
  rw [h _ ht, ← outer_scaleOut _ ht, hs]
  simp only [VJet.outer, map_smul, ← smul_sub, inv_pow]
  exact smul_inv_smul₀ (pow_ne_zero _ ht.ne') _

end SolidHarmonic.HarmProof

namespace SolidHarmonic.HarmProof

open _root_.MeasureTheory
open scoped FastNormed FastVector FastRealJet

/-! ### Shifting an exterior expansion -/

open VJet

variable {d : ℕ}

/-- Translating preserves decay rate at infinity. -/
theorem Fast.shift {v : R3 → R3} {k} (h : Fast k v) (p : R3) :
    Fast k (fun x => v (p + x)) := by
  have he : (fun x => p + x) ~[cobounded R3] id :=
    IsEquivalent.refl.const_add_of_norm_tendsto_atTop tendsto_norm_cobounded_atTop
  exact h.pull tendsto_norm_cobounded_atTop he.isTheta.norm_right

def probe (d : ℕ) (R : ℝ) (x p : R3) : VJet d →L[ℝ] VJet d :=
  (outKernel d x).comp (outerL (p + R • x))

def shiftRead (d : ℕ) (R : ℝ) (p : R3) : VJet d →L[ℝ] VJet d :=
  (scaleOut R⁻¹).comp (∫ x, probe d R x p)

theorem translateOut_def (d) (p) :
    translateOut (d := d) p = shiftRead d (1 + ‖p‖) p := rfl

abbrev S := Region.shell

theorem probe_supp (d R p) : S.Supp (fun x => probe d R x p) := by
  intro x hx
  change probe .. = 0
  rw [probe, outKernel_supp d x hx, ContinuousLinearMap.zero_comp]

section

variable [HarmTheory] [HarmFrame] {R : ℝ} {p : R3}

theorem probe_smooth (d R) :
    SmoothIntegrand ∞ (probe d R) (volume.restrict S.K) (ball 0 R) := by
  apply SpatialContDiffOn.smoothIntegrand _ le_rfl S.compact isOpen_ball
  apply cxOn_of_contDiffAt
  rintro ⟨x, p⟩ ⟨hx, hp⟩
  have hn := mem_ball_zero_iff.mp hp
  have hr := (norm_nonneg _).trans_lt hn
  have hne : p + R • x ≠ 0 := by
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (sub_le_iff_le_add.mpr (norm_le_add_norm_add' ..))
    rw [norm_smul_of_nonneg hr.le]
    exact sub_pos.mpr (hn.trans_le
      (le_mul_of_one_le_right hr.le (Region.shell_bounds hx).1.le))
  unfold probe
  apply ContDiffAt.clm_comp
  · exact ((contDiff_outKernel d).comp contDiff_fst).contDiffAt
  · let f := fun z : R3 × R3 => z.2 + R • z.1
    have hf : ContDiffAt ℝ ∞ f (x, p) := by unfold f; fun_prop
    have hg : ContDiffAt ℝ ∞ (outerL (d := d)) (f (x, p)) :=
      (contDiffAt_outerL d hne).of_le le_top
    exact hg.comp (x, p) (f := f) (g := outerL (d := d)) hf

theorem shiftRead_apply (j : VJet d) (h : ‖p‖ < R) :
    shiftRead d R p j = readOutAt d R 1 (fun x => j.outer (p + x)) := by
  rw [shiftRead, (probe_supp d R p).integral_eq,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply ((probe_smooth d R).integrable
      (mem_ball_zero_iff.mpr h)),
    setIntegral_eq_integral_of_forall_compl_eq_zero,
    readOutAt, one_div]
  · rfl
  · intro x hx
    rw [(probe_supp d R p).off hx]
    rfl

theorem shiftRead_smooth (d) (h : ‖p‖ < R) :
    ContDiffAt ℝ ∞ (shiftRead d R) p := by
  unfold shiftRead
  apply contDiffAt_const.clm_comp
  rw [funext fun q => (probe_supp d R q).integral_eq]
  exact (probe_smooth d R).contDiffAt (mem_ball_zero_iff.mpr h)

omit [HarmFrame] in
theorem shift_decay {v} {r} (hv : Decays v r) (h : ‖p‖ + r ≤ R) :
    Decays (fun x => v (p + x)) R := by
  refine ⟨fun x hx => (hv.pot _ ?_).comp_add_left, Fast.shift hv.decay p⟩
  change R < ‖x‖ at hx
  change r < _
  linarith [norm_le_add_norm_add' p x]

variable [KernelTheory]

theorem shiftRead_exp (j : VJet d) (h : ‖p‖ < R) :
    Expansion (fun x => j.outer (p + x)) (shiftRead d R p j) := by
  rw [shiftRead_apply _ h]
  exact expansion ((norm_nonneg _).trans_lt h)
    (shift_decay (decay_outer j) (by simpa using h.le)) _

theorem translate_exp (j : VJet d) (p : R3) :
    Expansion (fun x => j.outer (p + x)) (translateOut p j) := by
  rw [translateOut_def]
  exact shiftRead_exp _ (lt_add_of_pos_left _ one_pos)

theorem translate_smooth (d : ℕ) :
    ContDiff ℝ ∞ (translateOut (d := d)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h : ‖p‖ < 1 + ‖p‖ := lt_add_of_pos_left _ one_pos
  apply (shiftRead_smooth d h).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with q hq
  exact ContinuousLinearMap.ext fun j => (translate_exp j q).unique (shiftRead_exp j hq)

theorem Expansion.shift {v} {j : VJet d} (h : Expansion v j) (p : R3) :
    Expansion (fun x => v (p + x)) (translateOut p j) :=
  (translate_exp j p).change (Fast.shift h p)

theorem outer_exp (j : VJet d) (e) : Expansion j.outer (cut e j) := by
  have hv : Decays j.outer 1 :=
    ⟨fun x hx => (decay_outer j).pot _ (show 0 < ‖x‖ from one_pos.trans hx),
      (decay_outer j).decay⟩
  simpa only [readOutAt_outer j e one_pos, scaleOut_one] using expansion one_pos hv e

theorem Expansion.cut {v} {j : VJet d} (h : Expansion v j) {e} (he : e ≤ d) :
    Expansion v (cut e j) :=
  (outer_exp j e).change (IsBigO.trans h (rate_mono (by omega)))

theorem translate_scale (j : VJet d) {r : ℝ} (hr : 0 < r) (p) :
    scaleOut r (translateOut (r • p) j) = translateOut p (scaleOut r j) := by
  apply ((translate_exp _ _).scale hr).unique
  simpa only [outer_scaleOut _ hr, smul_add] using translate_exp (scaleOut r j) p

/-! ### Apply dilation lemma

Exterior scaling is regular scaling times a scalar; the scalar
cancels in the conjugation.
-/

theorem dilation_translateOut (d : ℕ) : Dilation d (translateOut (d := d)) := by
  apply dilation_clm (translate_smooth d)
  intro r hr
  refine ⟨scale r, scale r⁻¹, ?_, ?_⟩
  · rw [mul_comm]; exact scale_inv_mul d hr
  · intro p j
    have h := translate_scale j (one_pos.trans_le hr) p
    simp only [scaleOut_eq, smul_apply, map_smul] at h
    have hr₀ := (one_pos.trans_le hr).ne'
    rw [← smul_right_injective _ (by positivity : r⁻¹ ^ 3 ≠ 0) h,
      scale_scale, inv_mul_cancel₀ hr₀, scale_one]

public theorem shift : HarmShift where
  decays_outer := decay_outer
  decays_shift hv _ h := shift_decay hv h
  exterior_tail := exterior
  expansion := expansion
  outer_homogeneous := homogeneous
  read_shift d _ _ hr _ hv _ hR :=
    (expansion ((add_pos_of_nonneg_of_pos (norm_nonneg _) hr).trans_le hR)
      (shift_decay hv hR) d).unique ((expansion hr hv d).shift _)
  read_outer_shift j e _ _ hR :=
    (expansion ((norm_nonneg _).trans_lt hR)
      (shift_decay (decay_outer j) (by simpa using hR.le)) e).unique ((outer_exp j e).shift _)
  expansion_translateOut := translate_exp
  translateOut_cut j _ h p :=
    ((translate_exp j p).cut h).unique ((outer_exp j _).shift p)
  scaleOut_translateOut := translate_scale
  contDiff_translateOut := translate_smooth
  poly_translateOut d := (dilation_translateOut d).bound

end

end SolidHarmonic.HarmProof

/-! ### Compact vorticity sources -/

namespace SolidHarmonic.VJet

open Bornology Filter _root_.MeasureTheory Metric Set Asymptotics
open scoped ContDiff Topology FastNormed FastVector

variable [KernelTheory]

private theorem biotSavart_curl_decay {f : R3 → R3} {R : ℝ} (hr : 0 < R) (hf : ContDiff ℝ 1 f)
    (hs : Function.support f ⊆ closedBall 0 R) :
    biotSavart 0 (curl f) =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ 3) := by
  have ht : tsupport f ⊆ closedBall 0 R := closure_minimal hs isClosed_closedBall
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hs
  apply HarmProof.fast_of_bound (2 * R) (newtonC * 8 * ∫ y, ‖f y‖)
  intro x hx
  have xp : 0 < ‖x‖ := by linarith
  have hn : x ∉ tsupport f := fun h =>
    (mem_closedBall_zero_iff.mp (ht h)).not_gt (by linarith)
  rw [biotSavart_curl_off hf (.inr hc) hn]
  refine (lerayKernel_bound.jetNorm_conv_far (by norm_num) hf.continuous hs (half_pos xp)
    (by linarith : R + ‖x‖ / 2 ≤ ‖x‖) 0 0).norm_le.trans ?_
  rw [zero_sub, Real.rpow_neg (half_pos xp).le, Real.rpow_natCast, ← inv_pow, inv_div]
  exact le_of_eq (by ring)

/-- Biot–Savart of a smooth compactly supported solenoidal source
has the exterior-tail property. Use a compact vector potential to
see the extra order of decay. -/
public theorem biotSavart_decays {g : R3 → R3} {R : ℝ} (hr : 0 < R) (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ closedBall 0 R) (hd : coordDivergence g = 0) :
    Decays (biotSavart 0 g) R := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hs
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by decide)
  have sm : ContDiff ℝ ∞ (biotSavart 0 g) := contDiff_biotSavart hg (.inr hc)
  constructor
  · intro x hx
    refine ⟨(sm.of_le (by decide)).contDiffAt, ?_, ?_⟩
    · rw [coordDivergence_biotSavart hg1 (.inr hc)]
      exact Eventually.of_forall fun _ => rfl
    · rw [curl_biotSavart_solenoidal hg1 hc hd]
      exact (continuous_norm.continuousAt.eventually
        (lt_mem_nhds (show R < ‖x‖ from hx))).mono fun y hy =>
          not_not.mp fun ne => hy.not_ge (mem_closedBall_zero_iff.mp (hs ne))
  · rw [← Bog.curl_bogCurl_solution hr hg1 hs hd]
    exact biotSavart_curl_decay hr ((Bog.bogCurl_est ℝ 0 hr).global (by decide) hg1)
      (Bog.support_bogCurl hr hs)

end SolidHarmonic.VJet

end

end OAI.Analysis.Harmonic
