module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntRepresentation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover.SobRRecover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import Mathlib.Analysis.Complex.OperatorNorm

-- internal

/-!
# Lift domain fields to Fourier scales

First, if a distribution agrees with a field in the domain (in a
fundamental cube), its universal extension satisfies bounds in
terms of the intrinsic integer norms.

After scaling and choosing a cone cover this gives `hLift`, canonical lift
for a bounded Lipschitz domain, and its norm estimate `MemH.lift`.
Importantly `liftCost_bound`: the cost grows at most polynomially in geometry,
with degree at most linear in regularity index. Also provide `hUnpack`,
the inverse scaling with compact cutoff. On high regularity input it isn't
just an a.e.-class transfer; it gives a specific classically regular function
with bounds (`HScale.Bd.unpack_embed`). This is the scalar heart of both
the extension API in `Sob.Int.Embedding` and the approximation and
interpolation API in `Sob.Int.Approx`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

open Torus

variable {d n : ℕ} {s : Set (X d)} {u v : D d}

/-! ## Lift -/

namespace Torus

def domainCost (d n : ℕ) : ℝ := /-impl-/ ConeCover.recConst d n

lemma domainCost_nonneg (d n : ℕ) : 0 ≤ domainCost d n := /-impl-/
  zero_le_one.trans (ConeCover.one_le_recConst d n)

lemma RepIn.bd_extend {c : ConeCover d} {f : X d → ℂ}
    (h : RepIn u f s) (hs : interior s ⊆ cube d) (hc : c.Valid s)
    (hu : Slow u) (hf : MemH n f s) :
    (tor d).Bd n (c.extend s u) (domainCost d n * c.loss n ^ 2 * hNorm n f s) := /-impl-/ by
  apply hc.intrinsic_int hu
  intro w hw
  have hj := hf.lp_wpds hw
  have hb := bd_fcIn hj
  exact ⟨_, hb.mono (lpNorm_wpds_le _ _ hw),
    (repIn_fcIn hs hj).eqIn (h.dps hf hw)⟩

end Torus

variable {L : ℝ} {f g : X d → ℝ}

-- begin internal

private def scaled (L : ℝ) (f : X d → ℝ) : X d → ℂ := fun x => f (L • x)

-- end internal

/-- Lift at geometry scale `L`. Represents `f(Lx)` in the scaled domain. -/
def hLift (s : Set (X d)) (L : ℝ) (f : X d → ℝ) : D d := /-impl-/
  (hCover s L).extend (hScaled s L) (fcIn (hScaled s L) (scaled L f))

def liftExp (d : ℕ) : ℕ := /-impl-/ 1 + 2*(d+2) * (1000*(d+10)) * 2

-- begin internal

private theorem coverBound (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Set (X d)) (L : ℝ), 1 ≤ L →
      domainCost d n * (hCover s L).loss n ^ 2 * L ^ n ≤ C * L ^ (liftExp d * (n+1)) := by
  let m := 1000*(n+d+10)
  let a := 2*(d+2)
  obtain ⟨C, hC, h⟩ := hCover_cost d (n+d+10)
  have hd := domainCost_nonneg d n
  refine ⟨domainCost d n * (C^m)^2, by positivity, ?_⟩
  intro s L hL
  have h0 := zero_le_one.trans hL
  have hc := zero_le_one.trans ((hCover s L).one_le_cost (n+d+10))
  calc
    _ ≤ domainCost d n * ((C * L^a)^m)^2 * L^n := by
      unfold ConeCover.loss
      gcongr
      exact h s L hL
    _ = domainCost d n * (C^m)^2 * L^(a*m*2+n) := by
      rw [mul_pow _ _ m, mul_pow _ _ 2, pow_add, pow_mul _ (a*m), pow_mul _ a]
      simp only [mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_right₀ hL
      unfold m a liftExp
      ring_nf
      omega

-- end internal

def liftCost (d n : ℕ) (L : ℝ) : ℝ := /-impl-/
  (coverBound d n).choose * |L| ^ (liftExp d * (n+1))

lemma liftCost_nonneg (d n : ℕ) (L : ℝ) : 0 ≤ liftCost d n L := /-impl-/
  mul_nonneg (coverBound d n).choose_spec.1 (by positivity)

lemma liftCost_bound (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → liftCost d n L ≤ C * L ^ (liftExp d * (n+1)) := /-impl-/ by
  refine ⟨_, (coverBound d n).choose_spec.1, ?_⟩
  intro L hL
  rw [liftCost, abs_of_nonneg (zero_le_one.trans hL)]

-- begin internal

private lemma scaled_maps : MapsTo (fun x => L • x) (interior (hScaled s L)) s :=
  fun _ hx => mem_hScaled.mp (interior_subset hx)

private lemma scaled_cube (hs : HGeom s L) : hScaled s L ⊆ cube d :=
  fun x hx => mem_cube_of_lt ((hs.scaled_small x hx).trans_lt (by linarith only [Real.two_le_pi]))

private lemma scaled_mem (hf : MemH n f s) (hs : HGeom s L) :
    MemH n (scaled L f) (hScaled s L) :=
  (hf.dilate (hs.pos).ne' scaled_maps).clm Complex.ofRealCLM

private lemma scaled_slow (hf : MemH n f s) (hs : HGeom s L) :
    Slow (fcIn (hScaled s L) (scaled L f)) :=
  (bd_fcIn (scaled_mem hf hs).lp).has.slow

-- end internal

lemma MemH.lift (hf : MemH n f s) (hs : HGeom s L) :
    (tor d).Bd n (hLift s L f) (liftCost d n L * hNorm n f s) := /-impl-/ by
  have hm := scaled_mem hf hs
  have hL := hs.pos
  have hc := interior_subset.trans (scaled_cube hs)
  have b := (repIn_fcIn hc hm.lp).bd_extend hc hs.valid (scaled_slow hf hs) hm
  have hn : hNorm n (scaled L f) (hScaled s L) ≤ L^n * hNorm n f s := by
    apply ((hf.dilate hL.ne' scaled_maps).norm_clm Complex.ofRealCLM).trans
    rw [Complex.ofRealCLM_norm, one_mul]
    apply (hf.norm_dilate hL.ne' scaled_maps).trans
    rw [abs_of_pos hL, max_eq_right hs.one_le]
    apply mul_le_mul_of_nonneg_right _ (hNorm_nonneg ..)
    apply mul_le_of_le_one_left (by positivity)
    rw [Real.sqrt_le_one]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs.one_le)
  apply b.mono
  apply (mul_le_mul_of_nonneg_left hn (mul_nonneg (domainCost_nonneg ..) (sq_nonneg _))).trans
  rw [← mul_assoc, liftCost, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_right ((coverBound d n).choose_spec.2 _ _ hs.one_le) (hNorm_nonneg ..)

lemma MemH.ae_lift (hf : MemH n f s) (hs : HGeom s L) :
    ∀ᵐ x ∂volIn s, reprD (hLift s L f) (L⁻¹ • x) = f x := /-impl-/ by
  have hL := (hs.pos).ne'
  have hm := scaled_mem hf hs
  have hu := (hf.lift hs).has.lower (show (0 : ℝ) ≤ n by positivity)
  have h : RepIn (hLift s L f) (scaled L f) (hScaled s L) :=
    (hs.valid.eqIn_extend (scaled_slow hf hs)).repIn
      (repIn_fcIn (interior_subset.trans (scaled_cube hs)) hm.lp)
  have hb := (isBounded_cube d).subset (interior_subset.trans (scaled_cube hs))
  have he := (repIn_reprD hu).unique h ((per_reprD _).memLp_restrict (memLp_reprD _) hb) hm.lp
  have ha : MapsTo (fun x => L⁻¹ • x) (interior s) (hScaled s L) := by
    intro x hx
    rw [mem_hScaled, smul_inv_smul₀ hL]
    exact interior_subset hx
  filter_upwards [(hPull_dilate (inv_ne_zero hL) ha).ae he] with x hx
  rwa [scaled, smul_inv_smul₀ hL] at hx

lemma HOn.eq_lift (hf : HOn n f s) (hs : HGeom s L) (hn : d < 2*n) {x} (hx : x ∈ s) :
    reprD (hLift s L f) (L⁻¹ • x) = f x := /-impl-/ by
  have hsum := (hf.mem.lift hs).has.tor_summable (by
    have : (d : ℝ) < 2*n := by exact_mod_cast hn
    linarith only [this])
  have hc : Continuous (reprD (hLift s L f)) := by
    rw [reprD_eq_syn hsum]
    exact continuous_syn hsum
  refine eqOn_of_volIn (hc.comp ((continuous_const (y := L⁻¹)).smul continuous_id)).continuousOn
    (Complex.continuous_ofReal.comp_continuousOn hf.continuousOn) ?_ (hf.mem.ae_lift hs) hx
  rw [hs.lipDomain.closure_interior]
  exact subset_closure

lemma hLift_congr (hs : HGeom s L) (he : f =ᵐ[volIn s] g) :
    hLift s L f = hLift s L g := /-impl-/ by
  have he' : scaled L f =ᵐ[volIn (hScaled s L)] scaled L g :=
    ((hPull_dilate hs.pos.ne' scaled_maps).ae he).mono fun _ h => congrArg Complex.ofReal h
  rw [hLift, hLift, fcIn_congr he']

lemma MemH.lift_add (hf : MemH n f s) (hg : MemH n g s) (hs : HGeom s L) :
    hLift s L (f + g) = hLift s L f + hLift s L g := /-impl-/ by
  have e : scaled L (f+g) = scaled L f + scaled L g :=
    funext fun _ => Complex.ofReal_add _ _
  unfold hLift
  rw [e, fcIn_add (scaled_mem hf hs).lp (scaled_mem hg hs).lp]
  exact ConeCover.extend_add _ _ (scaled_slow hf hs) (scaled_slow hg hs)

lemma MemH.lift_sub (hf : MemH n f s) (hg : MemH n g s) (hs : HGeom s L) :
    hLift s L (f - g) = hLift s L f - hLift s L g := /-impl-/ by
  apply eq_sub_of_add_eq
  rw [← (hf.sub hg).lift_add hg hs, sub_add_cancel]

lemma MemH.lift_smul (hf : MemH n f s) (hs : HGeom s L) (a : ℝ) :
    hLift s L (a • f) = (a : ℂ) • hLift s L f := /-impl-/ by
  have e : scaled L (a • f) = (a : ℂ) • scaled L f :=
    funext fun _ => Complex.ofReal_mul _ _
  rw [hLift, hLift, e, fcIn_smul]
  exact ConeCover.extend_smul _ _ _ (scaled_slow hf hs)

lemma MemH.lift_conjD (hf : MemH n f s) (hs : HGeom s L) :
    conjD (hLift s L f) = hLift s L f := /-impl-/ by
  rw [hLift, ConeCover.conjD_extend _ _ (scaled_slow hf hs), conjD_fcIn]
  apply congrArg
  exact congrArg _ (funext fun x => Complex.conj_ofReal (f (L • x)))

/-! ## Unpack -/

-- begin internal

private abbrev ball₂ (d : ℕ) := Metric.ball (0 : X d) 2

private lemma cut_exists (d : ℕ) : ∃ χ, WTest (ball₂ d) χ ∧ ∀ x, ‖x‖ ≤ 1 → χ x = 1 := by
  have hs : Metric.closedBall 0 1 ⊆ interior (ball₂ d) := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨χ, hχ, h, _⟩ := exists_wtest_one (isCompact_closedBall _ _) hs
  exact ⟨χ, hχ, fun x hx => (h x (by simpa)).self_of_nhds⟩

private def cut₂ (d : ℕ) := (cut_exists d).choose

private lemma cutTest : WTest (ball₂ d) (cut₂ d) := (cut_exists d).choose_spec.1

private def payload (u : D d) (x) := cut₂ d x * (reprD u x).re

private lemma payload_supp (u : D d) : tsupport (payload u) ⊆ interior (ball₂ d) :=
  tsupport_mul_subset_left.trans cutTest.supp

-- end internal

/-- Reverse scaling and take real part, with compact cutoff at scale `L`. -/
def hUnpack (L : ℝ) (u : D d) : X d → ℝ := /-impl-/
  fun x => payload u (L⁻¹ • x)

-- begin internal

private lemma cutReg (d n : ℕ) : ContDiff ℝ n (cut₂ d) :=
  contDiff_iff_contDiffAt.mpr fun _ => cutTest.cAt

private lemma payloadH (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u r⦄, (tor d).Bd n u r →
      MemH n (payload u) univ ∧ hNorm n (payload u) univ ≤ C * r := by
  obtain ⟨_, hn, h⟩ := MemH.cutoff_bound ℝ (cutReg d n) cutTest.compact cutTest.supp
  refine ⟨_ * _, mul_nonneg hn (readCost_nonneg d n 2), ?_⟩
  intro u r hu
  have hm : MemH n (reprD u) (ball₂ d) := hu.has.memH_reprD Metric.isBounded_ball
  have hr := hm.clm Complex.reCLM
  refine ⟨(h hr).1, (h hr).2.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hm.norm_clm _).trans ?_) hn
  rw [Complex.reCLM_norm, one_mul]
  exact hu.hNorm_reprD Metric.ball_subset_closedBall

private lemma payloadC (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u r⦄, (tor d).Bd n u r →
      ∀ k, d + 2*k < 2*n → CBd k (payload u) (C * r) := by
  by_cases h : d < 2*n
  · let k := n - (d/2 + 1)
    have hk : (k : ℝ) + d / 2 < n := by
      have : (d : ℝ) + 2*k < 2*n := by exact_mod_cast (show d + 2*k < 2*n by unfold k; omega)
      linarith only [this]
    obtain ⟨b, hb, he⟩ := cBd_syn_of_bd d k hk
    obtain ⟨a, ha⟩ := CBd.exists_of_compact cutTest.compact (cutReg d k)
    refine ⟨2^k * a * b, mul_nonneg (mul_nonneg (by positivity) ha.nonneg) hb.le, ?_⟩
    intro u r hu j hj
    have es := he hu
    rw [← reprD_eq_syn (hu.has.tor_summable
      ((le_add_of_nonneg_left (Nat.cast_nonneg k)).trans_lt hk))] at es
    have h' := es.clm Complex.reCLM
    rw [Complex.reCLM_norm, one_mul] at h'
    rw [mul_assoc]
    exact (ha.mul h').lower (by unfold k; omega)
  · exact ⟨0, le_rfl, fun _ _ _ _ hk => by omega⟩

private lemma c_dilate {a r : ℝ} (ha : ‖a‖ ≤ 1) (hf : CBd n f r) :
    CBd n (fun x => f (a • x)) r := by
  let L : X d →L[ℝ] X d := a • ContinuousLinearMap.id ℝ _
  induction n generalizing f with
  | zero => exact CBd.zero_iff.mpr ⟨hf.continuous.comp L.continuous, fun x => hf.le _⟩
  | succ n ih =>
    obtain ⟨hc, _, hd⟩ := CBd.succ_iff.mp hf
    refine CBd.succ_iff.mpr ⟨hc.comp L.contDiff, fun x => hf.le _, fun i => ?_⟩
    have eq : pd i (fun x => f (a • x)) = fun x => a • pd i f (a • x) := by
      funext x
      rw [pd, fderiv_comp_smul]
      rfl
    rw [eq]
    exact ((ih (hd i)).const_smul a).mono (mul_le_of_le_one_left hf.nonneg ha)

-- end internal

def unpackCost (d n : ℕ) : ℝ := /-impl-/ max (payloadH d n).choose (payloadC d n).choose

lemma unpackCost_nonneg (d n : ℕ) : 0 ≤ unpackCost d n := /-impl-/
  (payloadH d n).choose_spec.1.trans (le_max_left _ _)

lemma hUnpack_apply (u : D d) (hL : 1 ≤ L) {x} (hx : ‖x‖ ≤ L) :
    hUnpack L u x = (reprD u (L⁻¹ • x)).re := /-impl-/ by
  have h0 := one_pos.trans_le hL
  have hx' : ‖L⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
    exact hx
  rw [hUnpack, payload, cut₂, (cut_exists d).choose_spec.2 _ hx', one_mul]

lemma hUnpack_support (u : D d) (hL : 1 ≤ L) :
    tsupport (hUnpack L u) ⊆ Metric.closedBall 0 (2 * L) := /-impl-/ by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have hs := interior_subset (payload_supp u (subset_tsupport (payload u)
    (show payload u (L⁻¹ • x) ≠ 0 from hx)))
  have h0 := one_pos.trans_le hL
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
    inv_mul_lt_iff₀ h0, mul_comm] at hs
  simpa using hs.le

lemma MemH.unpack_lift (hf : MemH n f s) (hs : HGeom s L) :
    hUnpack L (hLift s L f) =ᵐ[volIn s] f := /-impl-/ by
  filter_upwards [ae_volIn, hf.ae_lift hs] with x hx he
  rw [hUnpack_apply _ hs.one_le (hs.small _ hx), he, Complex.ofReal_re]

lemma HScale.Has.unpack (hu : (tor d).Has (n : ℝ) u) (hL : 1 ≤ L) :
    MemH n (hUnpack L u) univ := /-impl-/
  ((payloadH d n).choose_spec.2 hu.bd).1.dilate (inv_ne_zero (one_pos.trans_le hL).ne')
    (fun _ _ => mem_univ _)

lemma HScale.Bd.unpack_le {r : ℝ} (hu : (tor d).Bd (n : ℝ) u r) (hL : 1 ≤ L) :
    hNorm n (hUnpack L u) univ ≤ unpackCost d n * L ^ d * r := /-impl-/ by
  have h0 := one_pos.trans_le hL
  obtain ⟨hm, hn⟩ := (payloadH d n).choose_spec.2 hu
  apply (hm.norm_dilate (inv_ne_zero h0.ne') (fun _ _ => mem_univ _)).trans
  rw [abs_of_pos (inv_pos.mpr h0), inv_inv, max_eq_left (inv_le_one_of_one_le₀ hL),
    one_pow, mul_one, mul_comm _ (L^d), mul_assoc]
  refine mul_le_mul ?_ (hn.trans ?_) (hNorm_nonneg ..) (by positivity)
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity, le_self_pow₀ (one_le_pow₀ hL) (by decide)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left ..) hu.nonneg

lemma HScale.Bd.unpack_embed {k : ℕ} {r : ℝ} (hu : (tor d).Bd (n : ℝ) u r)
    (hL : 1 ≤ L) (hn : d + 2*k < 2*n) :
    CBd k (hUnpack L u) (unpackCost d n * r) := /-impl-/ by
  have h0 := one_pos.trans_le hL
  have ha : ‖L⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_of_nonneg h0.le]
    exact inv_le_one_of_one_le₀ hL
  exact (c_dilate ha ((payloadC d n).choose_spec.2 hu k hn)).mono
    (mul_le_mul_of_nonneg_right (le_max_right ..) hu.nonneg)

-- begin internal

private lemma repr_ae_scaled (hu : (tor d).Has 0 u) (hL : 1 ≤ L) {g : X d → ℂ}
    (hp : Per g) (hi : Integrable g (μ d)) (he : fc g = u) :
    ∀ᵐ x ∂volume, reprD u (L⁻¹ • x) = g (L⁻¹ • x) := by
  have h : reprD u =ᵐ[volIn univ] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet,
      ← eqIn_fc_per_iff (per_reprD _) (integrable_reprD _) hp hi,
      eqIn_univ, fc_reprD hu, he]
  simpa [volIn] using (hPull_dilate (s := univ) (inv_ne_zero (one_pos.trans_le hL).ne')
    (fun _ _ => mem_univ _)).ae h

-- end internal

lemma HScale.Has.unpack_add (hu : (tor d).Has 0 u) (hv : (tor d).Has 0 v) (hL : 1 ≤ L) :
    hUnpack L (u + v) =ᵐ[volume] hUnpack L u + hUnpack L v := /-impl-/ by
  have e := repr_ae_scaled (hu.add hv) hL ((per_reprD u).add (per_reprD v))
    ((integrable_reprD u).add (integrable_reprD v)) (by
      rw [fc_add (integrable_reprD _) (integrable_reprD _), fc_reprD hu, fc_reprD hv])
  filter_upwards [e] with x hx
  simp only [Pi.add_apply, hUnpack, payload, hx, Complex.add_re, mul_add]

lemma HScale.Has.unpack_sub (hu : (tor d).Has 0 u) (hv : (tor d).Has 0 v) (hL : 1 ≤ L) :
    hUnpack L (u - v) =ᵐ[volume] hUnpack L u - hUnpack L v := /-impl-/ by
  have he := (hu.sub hv).unpack_add hv hL
  rw [sub_add_cancel] at he
  filter_upwards [he] with x hx
  exact eq_sub_of_add_eq hx.symm

lemma HScale.Has.unpack_smul (hu : (tor d).Has 0 u) (hL : 1 ≤ L) (a : ℝ) :
    hUnpack L ((a : ℂ) • u) =ᵐ[volume] a • hUnpack L u := /-impl-/ by
  have e := repr_ae_scaled (hu.smul (a : ℂ)) hL ((per_reprD u).comp ((a : ℂ) • ·))
    ((integrable_reprD u).smul (a : ℂ)) (by rw [fc_smul, fc_reprD hu])
  filter_upwards [e] with x hx
  simp only [Pi.smul_apply, hUnpack, payload, hx, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_left_comm _ _ _

lemma hUnpack_fast (hu : Fast u) (_hL : 1 ≤ L) : -- geometry argument for uniformity
    ContDiff ℝ ∞ (hUnpack L u) := /-impl-/ by
  have hc : ContDiff ℝ ∞ (reprD u) := by
    rw [reprD_eq_syn ((hu.has (d+1)).tor_summable (by linarith))]
    exact hu.test.2
  exact (cutTest.smooth.mul (Complex.reCLM.contDiff.comp hc)).comp
    ((contDiff_const (c := L⁻¹)).smul contDiff_id)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
