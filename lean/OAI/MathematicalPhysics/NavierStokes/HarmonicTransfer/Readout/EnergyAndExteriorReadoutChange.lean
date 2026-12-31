module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PotentialsOfIncidentPortFields
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
public import OAI.Analysis.Harmonic.SolidHarmonic.Moments
public import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.Length

/-!
# Energy and exterior readout change

Paper II A17.2 in Col calculus.

* Stress fluxes: local algebra for integrating by parts
  against the Lamb vector and its incident interaction
  (quiet readout A6.7, energy A17.2).
* Charging integrals in a big cutoff, splitting between a
  positive reference integrand and a borderline decay rate.
* The resulting instantaneous energy and exterior moment costs
  for a velocity snapshot at zero imposed stress (`Breezy` incident):
  A17.2 in nearly-internal calculus. No dependence on particular
  layer geometry here.
* Initial energy estimate criterion.
* Then: `Flow` in time, differentiating the energy and multipoles.
  The instantaneous estimates are integrated across both remaining
  clocks of the slot, keeping a single very large energy cutoff
  (`Flow.late_read`).
* Finally passing through all degrees to exterior point bounds.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Readout

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

section Spatial

/-! ## Stress identities -/

def halfSq (u : AsymptoticVector3) : 𝓡 := 2⁻¹ * (u ⬝ᵥ u)

lemma norm_halfSq (u : AsymptoticVector3) : ‖halfSq u‖ = ‖u‖ ^ 2 := by
  unfold halfSq
  trop [norm_dotProduct_self u]

lemma halfSq_nonneg (u : AsymptoticVector3) : 0 ≤ halfSq u :=
  mul_nonneg (by positivity) (asymptoticVector_dot_self_nonneg _)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {u : X → AsymptoticVector3} {S : Set X} {x : X}

theorem halfSq_regularOn (hu : RegularOn u S) : RegularOn (fun x => halfSq (u x)) S :=
  .mul (.const _) (hu.dot hu)

theorem halfSq_regularAt (hu : RegularAt u x) : RegularAt (fun x => halfSq (u x)) x :=
  .mul (.const _) (hu.dot hu)

theorem dirDerivWithin_halfSq (hu : RegularAt u x) (v : X) :
    dirDerivWithin univ v (fun x => halfSq (u x)) x = u x ⬝ᵥ dirDerivWithin univ v u x := by
  unfold halfSq
  rw [(hu.dot hu).cdr.dirDerivWithin_const_mul, hu.cdr.dirDerivWithin_dot hu.cdr,
    dotProduct_comm (dirDerivWithin _ _ _ _), ← two_mul]
  exact inv_mul_cancel_left₀ (by norm_num) _

end

section FluxAndCutoff

variable {b h j : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

private theorem cross_expand (b : AsymptoticVector3 → AsymptoticVector3) (x j h : AsymptoticVector3) :
    j ⬝ᵥ h ⨯₃ ccurl univ b x = h ⬝ᵥ dirDerivWithin univ j b x - j ⬝ᵥ dirDerivWithin univ h b x := by
  rw [← cross_anticomm, cross_ccurl, Matrix.sub_mulVec, neg_sub, dotProduct_sub,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, jacobianWithin_mulVec, jacobianWithin_mulVec,
    dotProduct_comm (dirDerivWithin _ _ _ _)]

/-- Momentum stress against test `j`. -/
def flux (j b : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  halfSq (b x) • j x - (j x ⬝ᵥ b x) • b x

def mixFlux (j b h : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  (h x ⬝ᵥ b x) • j x - (j x ⬝ᵥ b x) • h x

theorem flux_regular (hj : Regular j) (hb : Regular b) : Regular (flux j b) :=
  ((halfSq_regularOn hb).smul hj).sub ((hj.dot hb).smul hb)

theorem mixFlux_regular (hj : Regular j) (hb : Regular b) (hh : Regular h) :
    Regular (mixFlux j b h) :=
  ((hh.dot hb).smul hj).sub ((hj.dot hb).smul hh)

/-- The self-interaction up to a divergence. -/
theorem stress (hj : RegularAt j x) (hb : RegularAt b x) (hz : cdiv univ b x = 0) :
    j x ⬝ᵥ b x ⨯₃ ccurl univ b x - cdiv univ (flux j b) x =
      dirDerivWithin univ (b x) j x ⬝ᵥ b x - halfSq (b x) * cdiv univ j x := by
  unfold flux
  rw [cross_expand, ((halfSq_regularAt hb).smul hj).cdiv_sub ((hj.dot hb).smul hb),
    RegularAt.cdiv_smul (halfSq_regularAt hb) hj,
      RegularAt.cdiv_smul (hj.dot hb) hb, dirDerivWithin_halfSq hb,
    hj.cdr.dirDerivWithin_dot hb.cdr, hz, mul_zero]
  abel

theorem norm_dirDerivWithin_le (j : AsymptoticVector3 → AsymptoticVector3) (v x : AsymptoticVector3) :
    ‖dirDerivWithin univ v j x‖ ≤ ‖jacobianWithin univ j x‖ * ‖v‖ :=
  jacobianWithin_mulVec univ j x v ▸ norm_mulVec_le _ _

theorem norm_cdiv_le (j : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :
    ‖cdiv univ j x‖ ≤ ‖jacobianWithin univ j x‖ :=
  norm_trace_ultra (jacobianWithin univ j x)

attribute [local trop_rule] norm_dotProduct_le norm_dirDerivWithin_le norm_cdiv_le norm_halfSq

theorem stress_le (hj : RegularAt j x) (hb : RegularAt b x) (hz : cdiv univ b x = 0) :
    ‖j x ⬝ᵥ b x ⨯₃ ccurl univ b x - cdiv univ (flux j b) x‖ ≤
      cost j x * ‖b x‖ ^ 2 := by
  rw [stress hj hb hz, cost]
  trop []

theorem mix_le (hj : RegularAt j x) (hb : RegularAt b x) (hh : RegularAt h x) :
    ‖j x ⬝ᵥ h x ⨯₃ ccurl univ b x - cdiv univ (mixFlux j b h) x‖ ≤
      cost j x * cost h x * ‖b x‖ := by
  let work (u v : AsymptoticVector3 → AsymptoticVector3) :=
    dirDerivWithin univ (v x) u x ⬝ᵥ b x + (u x ⬝ᵥ b x) * cdiv univ v x
  have e : j x ⬝ᵥ h x ⨯₃ ccurl univ b x - cdiv univ (mixFlux j b h) x =
      work j h - work h j := by
    unfold mixFlux work
    rw [cross_expand, ((hh.dot hb).smul hj).cdiv_sub ((hj.dot hb).smul hh),
      RegularAt.cdiv_smul (hh.dot hb) hj, RegularAt.cdiv_smul (hj.dot hb) hh,
      hh.cdr.dirDerivWithin_dot hb.cdr, hj.cdr.dirDerivWithin_dot hb.cdr]
    abel
  rw [e]
  unfold work cost
  trop []

/-! ## Cutoffs and clipping test fields -/

open Filter

/-- Cutoff to a ball of larger-than-unit radius. -/
structure Glow (R : ℝ) where
  one_lt : 1 < R
  χ : AsymptoticVector3 → 𝓡
  mask : BallMask 0 R χ

theorem exists_glow {R : ℝ} (hR : 1 < R) : Nonempty (Glow R) :=
  (exists_ballMask _ (one_pos.trans hR)).elim fun χ h => ⟨⟨hR, χ, h⟩⟩

namespace Glow

variable {R : ℝ} (G : Glow R)

lemma space : Spaceable G.χ :=
  ⟨G.mask.reg.ni, R, fun _ => G.mask.vanishes⟩

def clip (j : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) := G.χ x • j x

lemma clip_regular (hj : Regular j) : Regular (G.clip j) := G.mask.reg.smul hj

lemma clip_inner (j : AsymptoticVector3 → AsymptoticVector3) (hx : ‖x‖ < R) :
    G.clip j x = j x := by rw [clip, G.mask.one hx, one_smul]

lemma clip_outer (j : AsymptoticVector3 → AsymptoticVector3) (hx : R < ‖x‖) :
    G.clip j x = 0 := by rw [clip, G.mask.vanishes hx, zero_smul]

lemma clip_cost_outer (j : AsymptoticVector3 → AsymptoticVector3) (hx : R < ‖x‖) :
    cost (G.clip j) x = 0 := by
  have h : G.clip j =ᶠ[nhds x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => G.clip_outer j hy
  rw [cost, jacobianWithin_congr h, jacobianWithin_const_univ,
    G.clip_outer _ hx, norm_zero, norm_zero, max_self]

lemma clip_cost_le (hj : RegularAt j x) : cost (G.clip j) x ≤ cost j x := by
  unfold cost clip
  refine max_le ?_ ((Matrix.norm_le_iff (le_max_of_le_left (norm_nonneg _))).mpr ?_)
  · trop [G.mask.cost x]
  intro i k
  rw [jacobianWithin_apply, (G.mask.reg.regAt univ_mem).cdr.dirDerivWithin_smul hj.cdr]
  refine (norm_le_pi_norm _ _).trans ?_
  have d := (G.mask.jetNorm x).cd (v := asymptoticUnitVec k)
    ((norm_asymptoticUnitVec k).trans_le G.one_lt.le)
  trop [G.mask.cost x, d.norm, norm_asymptoticUnitVec k]

variable {f g : AsymptoticVector3 → 𝓡}

/-- Test against the cutoff. -/
def sumSpace (f : AsymptoticVector3 → 𝓡) := spaceIntegral fun x => G.χ x * f x

theorem sum_eq (hs : ∀ x : AsymptoticVector3, R ≤ ‖x‖ → f x = 0) :
    G.sumSpace f = spaceIntegral f := NearlyInternal.BallMask.spaceIntegral_mul_eq G.mask hs

theorem space_mul (hf : NearlyInternal f) :
    Spaceable (fun x => G.χ x * f x) :=
  G.space.smul_right hf

private theorem sum_sub (hf : NearlyInternal f) (hg : NearlyInternal g) :
    G.sumSpace (fun x => f x - g x) = G.sumSpace f - G.sumSpace g := by
  unfold sumSpace
  simp only [mul_sub, spaceIntegral_sub (G.space_mul hf) (G.space_mul hg)]

/-- Split at an NI threshold. Pay separately for the signed remainder
and excess, using only valuation-norm bounds. -/
theorem split_sum (hf : NearlyInternal f) (hg : NearlyInternal g) (hn : ∀ x, 0 ≤ g x) {A : ℝ}
    (lo : ∀ r, NearlyInternal r → (∀ x, ‖r x‖ ≤ min ‖f x‖ ‖g x‖) → ‖G.sumSpace r‖ ≤ A)
    (hi : ∀ s, NearlyInternal s →
      (∀ x, s x ≠ 0 → max ‖g x‖ ‖s x‖ ≤ ‖f x‖) → ‖G.sumSpace s‖ ≤ A) :
    ‖G.sumSpace f‖ ≤ A := by
  let r x := max (-(g x)) (min (f x) (g x))
  have hr : NearlyInternal r := hg.neg.max (hf.min hg)
  have bd x : ‖r x‖ ≤ ‖g x‖ := by
    rw [← norm_abs_eq_norm (r x)]
    exact norm_mono (abs_nonneg _) (abs_le.mpr ⟨le_max_left ..,
      max_le ((neg_nonpos.mpr (hn x)).trans (hn x)) (min_le_right ..)⟩)
  have eq x (hx : ‖f x‖ < ‖g x‖) : r x = f x := by
    have h : |f x| ≤ g x :=
      le_of_not_gt fun hh => hx.not_ge ((norm_mono (hn x) hh.le).trans_eq (norm_abs_eq_norm _))
    unfold r
    rw [min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  have h₁ := lo _ hr fun x => le_min
    ((lt_or_ge ‖f x‖ ‖g x‖).elim (fun h => by rw [eq x h]) ((bd x).trans ·)) (bd x)
  have h₂ := hi _ (hf.sub hr) fun x hx => by
    have h : ‖g x‖ ≤ ‖f x‖ :=
      le_of_not_gt fun h => hx (sub_eq_zero.mpr (eq x h).symm)
    exact max_le h (by trop [h, bd x])
  rw [G.sum_sub hf hr] at h₂
  trop [h₁, h₂]

theorem decay (hf : NearlyInternal f) {B : ℝ} (o : AsymptoticVector3)
    (h : ∀ x, ‖x - o‖ ^ 3 * ‖f x‖ ≤ B) :
    ‖G.sumSpace f‖ ≤ B := by
  refine norm_spaceIntegral_le_of_center (G.space_mul hf) o fun x => ?_
  trop [G.mask.cost x, h x]

/-- Estimate a cutoff integral modulo a divergence. The divergence potential
`j` may be noncompact, in which case we incur the boundary error `C/R`. -/
theorem sum_bound (hf : NearlyInternal f) (hj : Regular j) {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ x, R ≤ ‖x‖ → ‖x‖ ^ 3 * ‖j x‖ ≤ C)
    (hg : NearlyInternal g) (hn : ∀ x, 0 ≤ g x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (o : AsymptoticVector3)
    (h : ∀ x, A * ‖g x‖ ≤ ‖f x - cdiv univ j x‖ →
      ‖x - o‖ ^ 3 * ‖f x - cdiv univ j x‖ ≤ B) :
    ‖G.sumSpace f‖ ≤ max (max (A * ‖G.sumSpace g‖) B) (C / R) := by
  have hj' := (hj.cdiv uniqueDiffOn_univ).ni
  nth_rw 1 [← sub_add_cancel (G.sumSpace f) (G.sumSpace (cdiv univ j)), ← G.sum_sub hf hj']
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max ?_
    (NearlyInternal.boundary_flux (one_pos.trans G.one_lt) G.mask hj hC ht))
  let c := cpowN (Real.log A)
  have hc : ‖c‖ = A := norm_cpowN_log hA
  refine G.split_sum (hf.sub hj') ((NearlyInternalOn.const c).mul hg)
    (fun x => mul_nonneg (cpowN_pos _).le (hn x)) ?_ ?_
  · intro r hr hlo
    refine le_max_of_le_left (norm_spaceIntegral_le_norm_spaceIntegral
      (G.space_mul hr) (G.space_mul hg) (fun x => mul_nonneg (G.mask.nonneg x) (hn x)) hA.le ?_)
    intro x
    rw [norm_mul, norm_mul, mul_left_comm A]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← hc, ← norm_mul]
    exact (hlo x).trans (min_le_right ..)
  · intro s hs hhi
    refine le_max_of_le_right (G.decay hs o fun x => ?_)
    by_cases hz : s x = 0
    · rwa [hz, norm_zero, mul_zero]
    obtain ⟨hl, hr⟩ := max_le_iff.mp (hhi x hz)
    rw [norm_mul, hc] at hl
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (h x hl)

end Glow

def Decay (b : AsymptoticVector3 → AsymptoticVector3) (M : ℝ) :=
  ∀ x, 1 < ‖x‖ → ‖x‖ ^ 2 * ‖b x‖ ≤ M

theorem Decay.bound {M : ℝ} (h : Decay b M) (x : AsymptoticVector3) (hx : 1 < ‖x‖) : ‖b x‖ ≤ M := by
  trop [h x hx, hx]

/-- Testing the self-interaction against a constant gives zero in
inverse-square decay. This is used for the constant-velocity axial test. -/
theorem test_const (v : AsymptoticVector3) (hb : Regular b) (hz : ∀ x, cdiv univ b x = 0)
    {M : ℝ} (ht : Decay b M)
    (hc : ∀ x, 1 < ‖x‖ → ccurl univ b x = 0) :
    spaceIntegral (fun x => v ⬝ᵥ b x ⨯₃ ccurl univ b x) = 0 := by
  let F := flux (fun _ => v) b
  have he (x) : v ⬝ᵥ b x ⨯₃ ccurl univ b x = cdiv univ F x := by
    rw [← sub_eq_zero, stress (.const _) (hb.regAt univ_mem) (hz x),
      dirDerivWithin_const, zero_dotProduct, cdiv_const, mul_zero, sub_self]
  rw [funext he]
  apply NearlyInternal.spaceIntegral_cdiv_decay (a := 1) (C := ‖v‖ * M ^ 2)
    (flux_regular (.const _) hb) _ (by positivity)
  · intro x hx
    unfold flux
    trop [ht x hx, hx]
  · exact ⟨1, fun x hx => by rw [← he, hc _ hx, map_zero, dotProduct_zero]⟩

end FluxAndCutoff

/-! ## Instantaneous estimates -/

open Filter

/-- Self field and forcing for the projected Euler equation. -/
structure Snapshot (b f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  rb : Regular b
  rf : Regular f
  div : ∀ x, cdiv univ b x = 0
  bs : b = NearlyInternal.cBs (ccurl univ b)
  curl : ∀ x, 1 < ‖x‖ → ccurl univ b x = 0
  force : ∀ x, 1 < ‖x‖ → f x = 0

variable {R : ℝ}

def Glow.energy (G : Glow R) (b : AsymptoticVector3 → AsymptoticVector3) :=
  G.sumSpace fun x => halfSq (b x)

variable [NearlyInternal.ColKernelTheory]

omit [NearlyInternal.ColKernelTheory] in
private lemma local_support {u : AsymptoticVector3 → AsymptoticVector3} (h : ∀ x, 1 < ‖x‖ → u x = 0) :
    Function.support u ⊆ Metric.closedBall 0 1 :=
  fun y hy => mem_closedBall_zero_iff.mpr (le_of_not_gt fun hy' => hy (h y hy'))

namespace Snapshot

variable {b f : AsymptoticVector3 → AsymptoticVector3} (S : Snapshot b f)
include S

omit [NearlyInternal.ColKernelTheory] in
lemma forc_supp : BoundedSupport f := ⟨1, S.force⟩

lemma b_far {M : ℝ} (hm : ∀ y, ‖ccurl univ b y‖ ≤ M) : Decay b M := by
  intro x hx
  have h := NearlyInternal.cBs_decay (S.rb.ccurl uniqueDiffOn_univ) one_pos (local_support S.curl) hm
    (x := x) (by rwa [dist_zero_right])
  rw [← S.bs, one_pow, one_mul, dist_zero_right] at h
  exact (le_div_iff₀' (pow_pos (one_pos.trans hx) _)).mp h

/-! Work with an incident extension yielding this interaction.
It may be changed freely outside the unit ball. -/

def Driven (b f h : AsymptoticVector3 → AsymptoticVector3) :=
  ∀ x, f x = (b x + h x) ⨯₃ ccurl univ b x

variable {h : AsymptoticVector3 → AsymptoticVector3}

omit [NearlyInternal.ColKernelTheory] in
lemma clip (G : Glow R) (hd : Driven b f h) :
    Driven b f (G.clip h) := by
  intro x
  rw [hd x]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [G.clip_inner _ (hx.trans_lt G.one_lt)]
  · rw [S.curl _ hx, map_zero, map_zero]

private def Eflux (b f h : AsymptoticVector3 → AsymptoticVector3) (x) :=
  NearlyInternal.cNewtonDiv f x • b x - flux h b x

private lemma pressure_regular : Regular (NearlyInternal.cNewtonDiv f) :=
  NearlyInternal.cNewtonDiv_op.reg S.rf S.forc_supp

private lemma rate_local (hd : Driven b f h) (hr : Regular h) (x) :
    ‖b x ⬝ᵥ NearlyInternal.cLeray f x - cdiv univ (Eflux b f h) x‖ ≤
      cost h x * ‖halfSq (b x)‖ := by
  have hb := S.rb.regAt (x := x) univ_mem
  have hp := S.pressure_regular.regAt (x := x) univ_mem
  have hi : b x ⬝ᵥ f x = -(h x ⬝ᵥ b x ⨯₃ ccurl univ b x) := by
    rw [hd x, map_add, LinearMap.add_apply, dotProduct_add, dot_self_cross, zero_add,
      triple_product_permutation, ← cross_anticomm, dotProduct_neg]
  unfold Eflux
  rw [show NearlyInternal.cLeray f x = f x + cgrad univ (NearlyInternal.cNewtonDiv f) x from rfl,
    dotProduct_add, hi, dotProduct_cgrad,
    (hp.smul hb).cdiv_sub ((flux_regular hr S.rb).regAt univ_mem),
    hp.cdiv_smul hb, S.div x, mul_zero, add_zero,
    sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right,
    neg_add_eq_sub, norm_sub_rev, norm_halfSq]
  exact stress_le (hr.regAt univ_mem) hb (S.div x)

omit [NearlyInternal.ColKernelTheory]
variable {j : AsymptoticVector3 → AsymptoticVector3}

private lemma test_local (hd : Driven b f h) (hr : Regular h) (hj : Regular j) (x) :
    ‖j x ⬝ᵥ f x - cdiv univ (fun y => flux j b y + mixFlux j b h y) x‖ ≤
      max (cost j x * ‖b x‖ ^ 2) (cost j x * cost h x * ‖b x‖) := by
  rw [((flux_regular hj S.rb).regAt univ_mem).cdiv_add ((mixFlux_regular hj S.rb hr).regAt univ_mem),
    hd x, map_add, LinearMap.add_apply, dotProduct_add, add_sub_add_comm]
  have hb := S.rb.regAt (x := x) univ_mem
  have hj := hj.regAt (x := x) univ_mem
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (stress_le hj hb (S.div x)) (mix_le hj hb (hr.regAt univ_mem)))

end Snapshot

/-! ## Specializing the exponents -/

/-- On a leg costing at most `n^(-ℓ)` time, where we use
`ℓ = 1` through slot time 1 and `ℓ = 2` after, for the final
interval of compressed child time. -/
def Beat (s : 𝓡) (ℓ : ℝ) :=
  (ℓ = 1 ∧ s ≤ 1) ∨ ℓ = 2

/-- Forcing consistent with some incident extension satisfying
`Ventilated` costs. -/
def Breezy [Params] (s : 𝓡) (b f : AsymptoticVector3 → AsymptoticVector3) :=
  ∃ h, Regular h ∧ Snapshot.Driven b f h ∧ Ventilated s h

omit [NearlyInternal.ColKernelTheory] in
@[local trop_rule] private theorem cost_nonneg (h) (x : AsymptoticVector3) :
    Tropical.Trop.Trigger (cost h x) (0 ≤ cost h x) :=
  le_max_of_le_left (norm_nonneg _)

namespace Breezy

variable [Params] {s : 𝓡} {ℓ : ℝ} {b f : AsymptoticVector3 → AsymptoticVector3}

open Snapshot

omit [NearlyInternal.ColKernelTheory] in
private theorem clip (hv : Breezy s b f) (S : Snapshot b f) (hl : Beat s ℓ) :
    ∃ h o, Regular h ∧ Snapshot.Driven b f h ∧
      (∀ x, scalePowerNorm 0.001 < ‖x‖ → h x = 0) ∧
      ∀ x, cost h x < scalePowerNorm (ℓ - 0.1) ∧
        ‖x - o‖ ^ 3 * cost h x ^ 2 ≤ scalePowerNorm (2 * ℓ - 3.5) := by
  obtain ⟨h, hr, hd, hv⟩ := hv
  obtain ⟨G⟩ := exists_glow (show 1 < scalePowerNorm 0.001 by trop [])
  suffices ∃ o, ∀ x, ‖x‖ ≤ scalePowerNorm 0.001 →
      cost h x < scalePowerNorm (ℓ - 0.1) ∧ ‖x - o‖ ^ 3 *
        cost h x ^ 2 ≤ scalePowerNorm (2 * ℓ - 3.5) by
    obtain ⟨o, ho⟩ := this
    refine ⟨_, o, G.clip_regular hr, S.clip G hd, fun _ => G.clip_outer _, fun x => ?_⟩
    rcases le_or_gt ‖x‖ (scalePowerNorm 0.001) with hx | hx
    · constructor <;> trop [ho x hx, G.clip_cost_le (hr.regAt (x := x) univ_mem)]
    rw [G.clip_cost_outer h hx]
    constructor <;> trop []
  rcases hl with ⟨rfl, hs⟩ | rfl
  · refine ⟨0, fun x hx => ?_⟩
    rw [sub_zero]
    constructor <;> trop [hx, hv.pre hs x hx]
  · refine ⟨Slot.center s, fun x hx => ?_⟩
    constructor <;> trop [hv.full x hx, hv.energy x hx]

/-- Energy production estimate. -/
theorem rate (hv : Breezy s b f) (S : Snapshot b f) (G : Glow R)
    (hR : scalePowerNorm 0.001 < R) (hl : Beat s ℓ)
    {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (hb : ∀ x, ‖ccurl univ b x‖ ≤ M) :
    ‖G.sumSpace (fun x => b x ⬝ᵥ NearlyInternal.cLeray f x)‖ ≤
      max (scalePowerNorm (ℓ - 0.1) * ‖G.energy b‖) (M ^ 2 / R) := by
  obtain ⟨h, _, hr, hd, ht, hm⟩ := hv.clip S hl
  have hf' := NearlyInternal.cLeray_op.reg S.rf S.forc_supp
  have he : Regular (Eflux b f h) := (S.pressure_regular.smul S.rb).sub (flux_regular hr S.rb)
  refine (G.sum_bound (S.rb.dot hf').ni he (sq_nonneg M) ?_ (halfSq_regularOn S.rb).ni
    (fun _ => halfSq_nonneg _) (A := scalePowerNorm (ℓ - 0.1))
      (Real.exp_pos _) (le_refl _) 0 ?_).trans ?_
  · intro x hx
    rw [Eflux, flux, ht x (hR.trans_le hx), smul_zero, zero_dotProduct, zero_smul,
      sub_zero, sub_zero]
    have hx' := G.one_lt.trans_le hx
    have h := NearlyInternal.cNewtonDiv_decay S.rf one_pos (local_support S.force) hf
      (x := x) (by rwa [dist_zero_right])
    rw [one_pow, one_mul, dist_zero_right] at h
    trop [hx', h, S.b_far hb x hx']
  · intro x hx
    trop [hx, (hm x).1, S.rate_local hd hr x]
  · rw [Glow.energy, max_eq_left (by positivity : 0 ≤ scalePowerNorm _ * _)]

omit [NearlyInternal.ColKernelTheory] in
/-- Moment production estimate at small energy. -/
theorem test (hv : Breezy s b f) (S : Snapshot b f) (G : Glow R)
    (hR : scalePowerNorm 0.001 < R) (hl : Beat s ℓ)
    (he : ‖G.energy b‖ ≤ scalePowerNorm (-0.86))
    {j} (hj : Regular j) {r : ℝ} (hr : 1 < r) (hr' : r ≤ scalePowerNorm 0.001)
    (hc : ∀ x, ‖x‖ ≤ r → cost j x ≤ scalePowerNorm 0.01) :
    ‖spaceIntegral (fun x => j x ⬝ᵥ f x)‖ ≤ scalePowerNorm (ℓ - 1.83) := by
  -- Clip the test field off within the energy cutoff, at no added cost.
  obtain ⟨k, hk, eq, tiny, out⟩ : ∃ k : AsymptoticVector3 → AsymptoticVector3, Regular k ∧
      (fun x => j x ⬝ᵥ f x) = (fun x => k x ⬝ᵥ f x) ∧
      (∀ x, cost k x ≤ scalePowerNorm 0.01) ∧ (∀ x, R ≤ ‖x‖ → k x = 0) := by
    obtain ⟨H⟩ := exists_glow hr
    refine ⟨_, H.clip_regular hj, ?_, ?_,
      fun x hx => H.clip_outer _ ((hr'.trans_lt hR).trans_le hx)⟩
    · funext x
      rcases le_or_gt ‖x‖ 1 with hx | hx
      · rw [H.clip_inner _ (hx.trans_lt hr)]
      · rw [S.force _ hx, dotProduct_zero, dotProduct_zero]
    · intro x
      rcases le_or_gt ‖x‖ r with hx | hx
      · exact (H.clip_cost_le (hj.regAt univ_mem)).trans (hc _ hx)
      rw [H.clip_cost_outer _ hx]
      exact (Real.exp_pos _).le

  obtain ⟨h, o, hg, hd, _, hm⟩ := hv.clip S hl
  rw [eq, ← G.sum_eq (fun x hx => by rw [out x hx, zero_dotProduct])]
  refine (G.sum_bound (hk.dot S.rf).ni ((flux_regular hk S.rb).add (mixFlux_regular hk S.rb hg))
    le_rfl ?_ (halfSq_regularOn S.rb).ni (fun _ => halfSq_nonneg _) (A := scalePowerNorm (ℓ - 0.98))
    (B := scalePowerNorm (ℓ - 1.83)) (Real.exp_pos _) (Real.exp_pos _).le o ?_).trans ?_
  · intro x hx
    simp [flux, mixFlux, out x hx]
  · -- Weighted Young inequality: either the energy wins with
    -- coefficient n^(ℓ - 0.98), or charge the incident energy.
    intro x hx
    have rate : scalePowerNorm 0.01 < scalePowerNorm (ℓ - 0.98) := by
      rcases hl with ⟨rfl, _⟩ | rfl <;> trop []
    rw [norm_halfSq] at hx
    trop [hx, tiny x, rate, (hm x).2, S.test_local hd hg hk x]
  · unfold Glow.energy at he
    rw [zero_div]
    trop [he]

end Breezy

/-! ## Initial energy -/

omit [NearlyInternal.ColKernelTheory]

/-- Small energy measured at all cutoff scales. -/
def Charged (b : AsymptoticVector3 → AsymptoticVector3) :=
  ∀ ⦃R⦄ (G : Glow R), ‖G.energy b‖ ≤ scalePowerNorm (-0.86)

/-- Small volume in the sense of an integral estimate for
nearly-internal functions supported on the film. -/
def HasSmallVolume (film : Set AsymptoticVector3) :=
  ∀ (f : AsymptoticVector3 → 𝓡), NearlyInternal f → (∀ x, x ∉ film → f x = 0) →
  ∀ M : ℝ, 0 ≤ M → (∀ x ∈ film, ‖f x‖ ≤ M) →
    ‖spaceIntegral f‖ ≤ scalePowerNorm (-2.90) * M

/-- Velocity limits with allowance for a small-volume film. -/
def Concentrated (b : AsymptoticVector3 → AsymptoticVector3) :=
  ∃ film : Set AsymptoticVector3, HasSmallVolume film ∧
    (∀ x ∈ film, ‖b x‖ ≤ scalePowerNorm 1.02) ∧ (∀ x ∉ film, ‖b x‖ ≤ scalePowerNorm (-0.99))

/-- Initial energy by the volume estimate. Split at a constant
threshold so that above-threshold excess is nearly internal and
supported on the small set. -/
theorem charged_of_volume {b : AsymptoticVector3 → AsymptoticVector3} (hr : Regular b)
    (h : Concentrated b) (ht : Decay b (scalePowerNorm (-0.99))) :
    Charged b := by
  obtain ⟨_, hv, hi, ho⟩ := h
  intro R G
  refine G.split_sum (halfSq_regularOn hr).ni (.const (ns (-1))) (fun _ => (cpowN_pos _).le) ?_ ?_
  · intro r hr hlo
    refine G.decay hr 0 fun x => ?_
    have hx := hlo x
    rw [norm_halfSq] at hx
    rw [sub_zero]
    rcases le_or_gt ‖x‖ 1 with h | h
    · trop [h, hx]
    · trop [h, hx, ht x h]
  · intro s hs hhi
    refine (hv _ (G.space_mul hs).ni (fun x hx => ?_) (scalePowerNorm 2.04)
      (Real.exp_pos _).le (fun x hx => ?_)).trans (by trop [])
    · apply mul_eq_zero_of_right
      by_contra hn
      have h := hhi x hn
      rw [norm_halfSq] at h
      trop [h, ho x hx]
    · by_cases hn : s x = 0
      · rw [hn, mul_zero, norm_zero]
        exact (Real.exp_pos _).le
      have h := hhi x hn
      rw [norm_halfSq] at h
      trop [h, G.mask.cost x, hi x hx]

end Spatial

/-! ## Time evolution -/

open Slot
open scoped FastVJet

abbrev Fields := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Run on open times, forcing behind the Leray-projected derivative. -/
structure Flow (I : Set 𝓡) (b f : Fields) : Prop where
  times : IsOpen I
  snap : ∀ s ∈ I, Snapshot (b s) (f s)
  rb : RegularOn (Function.uncurry b) (I ×ˢ univ)
  nf : NearlyInternalOn (Function.uncurry f) (I ×ˢ univ)
  nw : NearlyInternalOn (fun p : 𝓡 × AsymptoticVector3 => ccurl univ (b p.1) p.2) (I ×ˢ univ)
  eqn : ∀ s ∈ I, ∀ x, dirDerivWithin univ 1 (fun t => b t x) s = NearlyInternal.cLeray (f s) x

namespace Flow

variable {I : Set 𝓡} {b f : Fields} (F : Flow I b f) {s : 𝓡}
include F

/-- Some uniform control for the tails; can be arbitrarily expensive. -/
theorem tail_costs {u v} (h : uIcc u v ⊆ I) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ uIcc u v,
      (∀ x, ‖f s x‖ ≤ M) ∧ (∀ x, ‖ccurl univ (b s) x‖ ≤ M) := by
  obtain ⟨M, hM, hp⟩ := kSet_uIcc.tube_bound
    (f := fun s x => (f s x, ccurl univ (b s) x))
    ((F.nf.prod F.nw).mono (prod_mono h Subset.rfl)) 1
  refine ⟨M, hM, fun s hs => ?_⟩
  have S := F.snap s (h hs)
  have H (x) : max ‖f s x‖ ‖ccurl univ (b s) x‖ ≤ M := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact hp s hs x hx
    · rw [S.force x hx, S.curl x hx, norm_zero, max_self]
      exact hM
  exact ⟨fun x => (max_le_iff.mp (H x)).1, fun x => (max_le_iff.mp (H x)).2⟩

lemma far [NearlyInternal.ColKernelTheory] (hs : s ∈ I) : ∃ M, Decay (b s) M := by
  obtain ⟨_, _, hm⟩ := F.tail_costs (show uIcc s s ⊆ I from by simpa)
  exact ⟨_, (F.snap s hs).b_far (hm s left_mem_uIcc).2⟩

lemma slice (x : AsymptoticVector3) : RegularOn (fun t => b t x) I :=
  F.rb.holdRight (mem_univ x)

variable {R : ℝ} (G : Glow R)

private theorem differentiate_energy :
    RegularOn (fun s => G.energy (b s)) I ∧
    ∀ s ∈ I, dirDerivWithin univ 1 (fun t => G.energy (b t)) s =
      G.sumSpace (fun x => b s x ⬝ᵥ NearlyInternal.cLeray (f s) x) := by
  let k (s : 𝓡) x := G.χ x * halfSq (b s x)
  have hk : RegularOn (Function.uncurry k) (I ×ˢ univ) :=
    (G.mask.reg.after RegularOn.id.snd).mul (halfSq_regularOn F.rb)
  have hsupp : UniformSupportOn (Function.uncurry k) I :=
    ⟨R, fun s _ x hx => show G.χ x * _ = 0 from by rw [G.mask.vanishes hx, zero_mul]⟩
  refine ⟨RegOn.spaceIntegral_open hk (f := k) hsupp F.times, fun s hs => ?_⟩
  refine (RegOn.cds_spaceIntegral_open hk (f := k) hsupp F.times hs [1]).trans ?_
  refine congrArg spaceIntegral (funext fun x => ?_)
  have hr' := (F.slice x).regAt (F.times.mem_nhds hs)
  change dirDerivWithin univ 1 (fun t => G.χ x * halfSq (b t x)) s = _
  rw [(halfSq_regularAt hr').cdr.dirDerivWithin_const_mul, dirDerivWithin_halfSq hr', F.eqn s hs x]

open Filter Topology in
theorem charged_left (hs : s ∈ I) (h : ∀ᶠ t in 𝓝[<] s, Charged (b t)) : Charged (b s) := by
  intro R G
  have hc := (F.differentiate_energy G).1.diff.differentiableAt (F.times.mem_nhds hs)
  exact le_of_tendsto (hc.continuousAt.continuousWithinAt.tendsto.norm) (h.mono (fun _ h => h G))

variable [Params]

lemma emission [HarmFrame] (d) : RegularOn (fun t => exhale d (b t)) I :=
  exhale_reg d F.times (F.rb.mono (prod_mono_right (subset_univ _)))

/-- Readout tested in any regular mode. -/
theorem test [HarmMomentTheory] [HarmFrame] (hs : s ∈ I) {d : ℕ} (j : Col (VJet d)) :
    VJet.cform j (dirDerivWithin univ 1 (fun t => exhale d (b t)) s) =
      spaceIntegral (fun x => VJet.ceval j x ⬝ᵥ f s x) := by
  rw [exhale_dirDerivWithin d F.times (F.rb.mono (prod_mono_right (subset_univ _))) hs 1,
    funext (F.eqn s hs)]
  have S := F.snap s hs
  have hh : ∀ x, f s x ≠ 0 → ‖x - 0‖ < ‖readRad‖ := by
    intro x hx
    rw [sub_zero]
    exact (le_of_not_gt fun h => hx (S.force x h)).trans_lt one_lt_norm_readRad
  simpa only [exhale, sub_zero, zero_add, inv_one, one_pow, one_smul, one_mul] using
    VJet.cout_form S.rf readRad_pos one_pos hh j

variable [HarmCol] [HarmMomentTheory] [HarmFrame]

open Filter Topology

private theorem read_rate {ℓ} (hs : s ∈ I) (hl : Beat s ℓ)
    (hR : scalePowerNorm 0.001 < R)
    (hv : Breezy s (b s) (f s))
    (he : ‖G.energy (b s)‖ ≤ scalePowerNorm (-0.86)) (d : ℕ) :
    ‖dirDerivWithin univ 1 (fun t => exhale d (b t)) s‖ ≤ scalePowerNorm (ℓ - 1.83) := by
  refine VJet.norm_le_of_cform fun j => ?_
  rw [F.test hs]
  -- Cut the test off just beyond radius one, to
  -- keep cost uniformly small regardless of degree.
  have hsml : ∀ᶠ r in 𝓝 (1 : ℝ), r ^ d < scalePowerNorm 0.01 :=
    (continuousAt_id.pow d).eventually (gt_mem_nhds (by
      simp only [Pi.pow_apply, id_eq, one_pow]; trop []))
  have hsml' : ∀ᶠ r in 𝓝 (1 : ℝ), r < scalePowerNorm 0.001 := gt_mem_nhds (by trop [])
  obtain ⟨r, ⟨hd, hr'⟩, hr⟩ := (((hsml.and hsml').filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 1))).and self_mem_nhdsWithin).exists
  refine hv.test (F.snap s hs) G hR hl he (VJet.regular_ceval_at_jetNorm _) hr hr'.le (fun x hx => ?_)
  have hj := VJet.cjet_ceval_ball (norm_fixed_le j) hx hr.le
  rw [one_mul] at hj
  exact (max_le hj.norm
    (hj.jacobianWithin_of_asymptoticUnitVec_mem
      (fun i => mem_closedBall_zero_iff.mpr (norm_asymptoticUnitVec i).le)).norm).trans hd.le

variable [NearlyInternal.ColKernelTheory] [FarApart]

/-- Late change in singular emission (A17.2), before adding the
small stress derivative correction. Requires the incident costs
`Breezy` and the small starting energy `Charged`. -/
theorem late_read (hs : s ∈ collar) (hle : onset ≤ s)
    (hi : uIcc onset s ⊆ I)
    (hv : ∀ t ∈ uIcc onset s, Breezy t (b t) (f t))
    (hc : Charged (b onset)) (d : ℕ) :
    ‖exhale d (b s) - exhale d (b onset)‖ ≤ scalePowerNorm (-1.83) := by
  obtain ⟨M, hM, hm⟩ := F.tail_costs hi
  obtain ⟨r, hr⟩ := exists_gt (max (M ^ 2) (scalePowerNorm 0.001))
  obtain ⟨hrm, hr⟩ := max_lt_iff.mp hr
  obtain ⟨g⟩ := exists_glow (R := r) (by trop [hr])
  -- One leg, using its own clock.
  have forward {u v ℓ} (hu : ‖g.energy (b u)‖ ≤ scalePowerNorm (-0.86))
      (hI : uIcc u v ⊆ uIcc onset s)
      (hl : ∀ t ∈ uIcc u v, Beat t ℓ)
      (hlen : ‖v - u‖ ≤ scalePowerNorm (-ℓ)) :
      ‖g.energy (b v)‖ ≤ scalePowerNorm (-0.86) ∧
      ‖exhale d (b v) - exhale d (b u)‖ ≤ scalePowerNorm (-1.83) := by
    obtain ⟨regular, derivative⟩ := F.differentiate_energy g
    have nh {t} (ht : t ∈ uIcc u v) := F.times.mem_nhds (hi (hI ht))
    -- Prevent growth of energy: the incident exchange is
    -- a small relative rate, thanks to integration by parts.
    have he : ∀ t ∈ uIcc u v, ‖g.energy (b t)‖ ≤ scalePowerNorm (-0.86) := by
      refine (regular.ni.mono (hI.trans hi)).small_max
        (fun _ ht => (hasDerivAt_dirDerivWithin (regular.regAt (nh ht)).diff).hasDerivWithinAt)
        (fun t ht => ?_) hu
      have hs := hI ht
      have rate := (hv t hs).rate (F.snap t (hi hs)) g hr (hl t ht) (hm t hs).1 (hm t hs).2
      rw [derivative t (hi hs)]
      by_contra! hx
      rcases hl t ht with ⟨rfl, _⟩ | rfl <;> trop [rate, hlen, hx, hrm, hM]
    refine ⟨he _ right_mem_uIcc, ?_⟩

    -- Now pay energy for the multipole tests.
    have hreg := F.emission d
    refine ((hreg.ni.mono (hI.trans hi)).norm_sub_le' (A := scalePowerNorm (ℓ - 1.83))
      (fun _ ht => (hasDerivAt_dirDerivWithin (hreg.regAt (nh ht)).diff).hasDerivWithinAt) ?_).trans
        (by trop [hlen])
    intro t ht
    exact F.read_rate g (hi (hI ht)) (hl t ht) hr (hv t (hI ht)) (he t ht) d

  -- Advance, switching clocks at slot time one.
  have first {v} (hv : v ∈ uIcc onset s) (h : v ≤ 1) :=
    forward (hc g) (uIcc_subset_uIcc_left hv)
      (fun t ht => Or.inl ⟨rfl, ht.2.trans (max_le onset_lt_one.le h)⟩) (by
        rw [uIcc_of_le hle] at hv
        exact (norm_sub_onset (collar_lower hs hv.2) hv.1).trans (by trop [norm_t0_lt]))
  rcases le_total s 1 with ha | ha
  · exact (first right_mem_uIcc ha).2
  have mid : (1 : 𝓡) ∈ uIcc onset s := mem_uIcc_of_le onset_lt_one.le ha
  obtain ⟨he, hf⟩ := first mid le_rfl
  have hg := (forward he (uIcc_subset_uIcc_right mid) (fun _ _ => Or.inr rfl) (by
    have hp := norm_psi_le_one hs ha
    unfold psi at hp
    trop [hp])).2
  exact um_trans hg hf

end Flow

/-! ## From all exterior moments back to exterior-point bounds

Our energy estimate holds for each standard degree. Thus we can
pass to a pointwise bound even at distances very close to one.
-/

open Filter Topology

variable [Params]

private lemma between_read (B : ℝ) (h : 1 < B) :
    ∃ r : 𝓡, 0 < r ∧ 1 < ‖r‖ ∧ ‖r‖ < B ∧ r ≤ readRad := by
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min h one_lt_norm_readRad)
  let r := cpowN (Real.log a)
  have hr : ‖r‖ = a := norm_cpowN_log (one_pos.trans ha)
  refine ⟨r, cpowN_pos _, ha.trans_eq hr.symm, hr.trans_lt (lt_min_iff.mp ha').1, ?_⟩
  by_contra! he
  exact (hr.trans_lt (lt_min_iff.mp ha').2).not_ge (norm_mono readRad_pos.le he.le)

variable [HarmColOutgoing] [NearlyInternal.ColKernelTheory]

namespace Flow

variable {I : Set 𝓡} {b f : Fields} (F : Flow I b f)
include F

/-- Recover at every exterior point (norm greater than one),
not just beyond the read shell. The moments are radius-independent. -/
lemma expansion {s} (hs : s ∈ I) {x : AsymptoticVector3} (hx : 1 < ‖x‖) :
    Tendsto (fun d => VJet.couter (exhale d (b s)) x) atTop (𝓝 (b s x)) := by
  obtain ⟨r, hr, hlo, hhi, hread⟩ := between_read ‖x‖ hx
  have S := F.snap s hs
  have hy {y : AsymptoticVector3} (h : r ≤ clen y) : 1 < ‖y‖ :=
    hlo.trans_le ((norm_mono hr.le h).trans_eq (norm_clen y))
  have hv : VJet.Outgoing (b s) r := by
    rw [S.bs]
    exact VJet.outgoing_cBs (S.rb.ccurl uniqueDiffOn_univ)
      (fun y h => S.curl y (hy h.le))
      (funext fun _ => (S.rb.regAt univ_mem).cdiv_ccurl)
  obtain ⟨M, hm⟩ := F.far hs
  let t := ‖r‖ / ‖x‖
  have ht : t < 1 := (div_lt_one (one_pos.trans hx)).mpr hhi
  have ha : Tendsto (fun d : ℕ => M * t ^ (d + 4)) atTop (𝓝 0) := by
    simpa only [pow_add, zero_mul, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold t; positivity) ht).mul_const
        (t ^ 4)).const_mul M
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun d => ?_) ha)
  rw [norm_sub_rev, exhale, VJet.cout_indep d hr hv hread]
  exact (VJet.cout_tail d hr hv (fun y hl => hm.bound y (hlo.trans_eq hl.symm)) hhi).norm

variable [HarmCol]

/-- Control change by exterior moments uniformly through all degrees. -/
theorem from_moments {s t} (hs : s ∈ I) (ht : t ∈ I)
    {M} (h : ∀ d, ‖exhale d (b s) - exhale d (b t)‖ ≤ M)
    {x : AsymptoticVector3} (hx : 1 < ‖x‖) :
    ‖b s x - b t x‖ ≤ M / ‖x‖ ^ 3 := by
  refine le_of_tendsto ((F.expansion hs hx).sub (F.expansion ht hx)).norm
    (Eventually.of_forall fun d => ?_)
  rw [← VJet.couter_sub]
  refine (VJet.cjet_couter _ (norm_pos_iff.mp (one_pos.trans hx))).norm.trans ?_
  rw [max_eq_left (inv_le_one_of_one_le₀ hx.le), one_pow]
  trop [hx, h d]

end Flow
end HarmonicTransfer.Readout

end

end OAI.MathematicalPhysics.NavierStokes
