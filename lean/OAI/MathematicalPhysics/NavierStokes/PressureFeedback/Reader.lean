module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
public import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Stock

/-!
# Realization in the inward reader

Normalization and ping given a cloak, lift, or calibrated mask. For mask,
use a positive chart and a physical stress supported on its image
and pulling back to the mask.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Repinning
open Analysis.AsymptoticField Set
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale]

open HarmonicTransfer Ports Slot Moments
variable [p : Params]

theorem inner_radius_lt : ‖radius / Nscl‖ < ‖rStar‖ := by
  rw [radius, div_right_comm, ← show rStar = Rc / Nscl from rfl, norm_div, norm_cpowN]
  exact div_lt_self (norm_pos_iff.mpr rStar_pos.ne') (Real.one_lt_exp_iff.mpr (p.S_pos _))

theorem inner_radius_pos : 0 < radius / Nscl :=
  div_pos (div_pos Rc_pos (cpowN_pos _)) Nscl_pos

variable [HarmCol]

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.sing_eq {n}
    (j : Col (VJet n)) (t x) :
    singFieldR t j x = VJet.couter (Nscl • j) (position t x) := by
  rw [VJet.couter_smul, position, rStar, inv_div]
  rfl

variable [HarmMomentTheory] {t : 𝓡} {m : AsymptoticVector3 → AsymptoticVector3}
  (hm : Regular m) (hb : BoundedSupport m)
  (hs : ∀ x, m x ≠ 0 → ‖rStar‖ ≤ ‖x - center t‖)
include hm hb hs

theorem inner_cform {d} (j : Col (VJet d)) :
    spaceIntegral (fun x => singFieldR t j x ⬝ᵥ m x) =
      rStar ^ 3 * (Nscl * VJet.cform j (VJet.cin d (radius / Nscl) rStar
        (fun x => NearlyInternal.cLeray m (center t + x)))) := by
  have h := VJet.cin_form hm hb inner_radius_pos rStar_pos
    (fun y hy => inner_radius_lt.trans_le (hs y hy)) (Nscl • j)
  rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ rStar_pos.ne'),
    map_smul, smul_apply, smul_eq_mul] at h
  simp_rw [sing_eq]
  exact h.symm

/-- Inward emission paired against any singular jet. -/
theorem ping_cform (j : Jet) :
    spaceIntegral (fun x => singFieldR t j x ⬝ᵥ m x) =
      Nscl ^ 2 * rStar ^ 3 * VJet.cform j (ping t m) := by
  rw [inner_cform hm hb hs, ping, receive, map_smul, smul_eq_mul]
  field_simp [Nscl_pos.ne']

end PressureFeedback.Repinning

namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale]

open Filter HarmonicTransfer Slot Ports Repinning
open scoped Topology

section Profiles

variable {B : ℝ} {I V : Set 𝓡} {w : 𝓡 → ℝ} {Γ : Profile} {D : Prop} {t : 𝓡}

theorem Priced.slice {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    {f : 𝓡 × X → Y} {A} (h : Priced B I w D f A) (ht : t ∈ I) :
    Regular (fun x => f (t, x)) :=
  h.reg.comp (f := fun x => (t, x)) (by fun_prop) fun _ _ => ⟨ht, trivial⟩

theorem Atlas.tube_bound (h : Atlas B I w D Γ) (hb : 1 < B) (ht : t ∈ I) {x : AsymptoticVector3}
    (hx : x ∈ tube B⁻¹ Γ t) : ‖x‖ ≤ B := by
  exact h.size ht hx (by trop [hb])

variable [Params]

theorem clear_iff {x : AsymptoticVector3} : 1 ≤ ‖position t x‖ ↔ ‖rStar‖ ≤ ‖x - center t‖ := by
  rw [position, norm_smul, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr rStar_pos.ne'), mul_one]

theorem ping_eq [HarmCol] [HarmMomentTheory]
    {m : AsymptoticVector3 → AsymptoticVector3} (hm : Regular m)
    (hb : BoundedSupport m) (hs : ∀ x, m x ≠ 0 → ‖rStar‖ ≤ ‖x - center t‖)
    {b : Jet} (hj : ∀ j, spaceIntegral (fun x => singFieldR t j x ⬝ᵥ m x) = target b j) :
    ping t m = b := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine VJet.norm_le_of_cform fun p => ?_
  rw [map_sub, norm_le_zero_iff, sub_eq_zero]
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ Nscl_pos.ne') (pow_ne_zero _ rStar_pos.ne'))
    ((ping_cform hm hb hs _).symm.trans (hj _))

variable {p : 𝓡 → AsymptoticVector3} {g : 𝓡 → 𝓡}

theorem Ramp.bounded (h : Ramp B I V w D Γ p g) (ht : t ∈ I)
    {m : AsymptoticVector3 → AsymptoticVector3}
    (hs : ∀ x, m x ≠ 0 → ‖x - p t‖ ≤ B⁻¹ ∨ t ∈ V ∧ x ∈ tube B⁻¹ Γ t) :
    BoundedSupport m := by
  refine ⟨B, fun x hx => by_contra fun hn => hx.not_ge ?_⟩
  rcases hs x hn with h1 | ⟨hv, h1⟩
  · trop [h.prices.gt, (h.paid_p t ht).jet.norm, h1]
  · exact h.stage.atlas.tube_bound h.prices.gt hv h1

variable [FarApart]

theorem Conditions.small (h : Conditions B I w) : B⁻¹ < ‖rStar‖ := by
  trop [h.lower]

theorem Conditions.near_clear (h : Conditions B I w)
    {x y : AsymptoticVector3} (hy : 1 ≤ ‖position t y‖)
    (hn : ‖x - y‖ ≤ B⁻¹) : ‖rStar‖ ≤ ‖x - center t‖ := by
  rw [show x - center t = x - y + (y - center t) by abel]
  trop [clear_iff.mp hy, hn.trans_lt h.small]

theorem Stage.clear_tube (h : Stage B I w D Γ) (ht : t ∈ I) {x : AsymptoticVector3}
    (hx : x ∈ tube B⁻¹ Γ t) : ‖rStar‖ ≤ ‖x - center t‖ := by
  obtain ⟨a, ha, hn⟩ := hx
  exact h.near_clear (h.clear t ht a ha) hn

theorem Ramp.clear_support (h : Ramp B I V w D Γ p g) (hv : t ∈ V) {x}
    (hs : ‖x - p t‖ ≤ B⁻¹ ∨ t ∈ V ∧ x ∈ tube B⁻¹ Γ t) :
    ‖rStar‖ ≤ ‖x - center t‖ :=
  hs.elim (h.stage.near_clear (h.clear t hv)) (fun ha => h.stage.clear_tube hv ha.2)

variable [HarmCol] [HarmMomentTheory]

theorem IsCloak.ping {C} (hc : IsCloak B I w D Γ C) (h : Stage B I w D Γ)
    (ht : t ∈ I) (b) : Repinning.ping t (fun x => C b (t, x)) = b :=
  ping_eq ((hc.priced b).slice ht)
    ⟨B, fun _ hx => not_ne_iff.mp fun hn =>
      hx.not_ge (h.atlas.tube_bound h.gt ht (hc.support b t ht hn))⟩
    (fun _ hn => h.clear_tube ht (hc.support b t ht hn))
    (hc.singular b t ht)

theorem IsLift.ping_zero {β P} (hp : IsLift B I V w D Γ p g β P)
    (h : Ramp B I V w D Γ p g) (ht : t ∈ I) (hg : 1 ≤ g t) (c) :
    ping t (fun x => P c (t, x)) = 0 := by
  have hv := h.guard t ht (zero_lt_one.trans_le hg)
  have hs := hp.support c t ht
  refine ping_eq ((hp.priced c).slice ht) (h.bounded ht hs)
    (fun x hx => h.clear_support hv (hs x hx)) fun j => ?_
  rw [(hp.singular c t ht hg).test, target, map_zero, mul_zero]

end Profiles

section Stress

/-- Negative row divergence of stress. -/
def negDiv (S : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => -cdiv univ (fun y => S y i) x

variable {f : AsymptoticVector3 → AsymptoticVector3} {S : AsymptoticVector3 → AsymptoticMatrix3}

theorem regular_negDiv (h : Regular S) : Regular (negDiv S) :=
  RegularOn.pi fun i => ((h.rowApply i).cdiv uniqueDiffOn_univ).neg

theorem boundedSupport_negDiv (h : BoundedSupport S) : BoundedSupport (negDiv S) :=
  .pi fun i => ((h.rowApply i).cdiv _).neg

theorem negDiv_clear {r : ℝ} {o : AsymptoticVector3} (hs : ∀ x, S x ≠ 0 → r ≤ ‖x - o‖) (x)
    (hx : negDiv S x ≠ 0) : r ≤ ‖x - o‖ := by
  by_contra! hx'
  apply hx
  ext i
  refine neg_eq_zero.mpr ((cdiv_congr ?_).trans (cdiv_const _ 0 x))
  exact ((continuous_id.sub continuous_const).norm.continuousAt.eventually
    (gt_mem_nhds hx')).mono fun y hy =>
      congrArg (fun M : AsymptoticMatrix3 => M i) (by_contra fun hn => (hs y hn).not_gt hy)

theorem regular_colon {A : AsymptoticVector3 → AsymptoticMatrix3} (ha : Regular A) (hs : Regular S) :
    Regular (fun x => colon (A x) (S x)) := (ha.matMul hs.transpose).trace

/-- Row divergence against a field. -/
theorem ibp (hf : Regular f) (h : Regular S) (hb : BoundedSupport S) :
    spaceIntegral (fun x => f x ⬝ᵥ negDiv S x) =
    spaceIntegral (fun x => colon (jacobianWithin univ f x) (S x)) := by
  symm
  rw [← sub_eq_zero, ← spaceIntegral_sub]
  · let v (i : Fin 3) (x : AsymptoticVector3) := f x i • S x i
    have hv i : Regular (v i) := (hf.apply i).smul (h.rowApply i)
    have vb i : BoundedSupport (v i) := (hb.rowApply i).smul_left _
    have e (x) : colon (jacobianWithin univ f x) (S x) - f x ⬝ᵥ negDiv S x =
        ∑ i, cdiv univ (v i) x := by
      rw [colon_apply, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold v negDiv
      have p : RegularAt f x := hf.regAt univ_mem
      rw [(p.apply i).cdiv_smul ((h.regAt univ_mem).rowApply i), mul_neg, sub_neg_eq_add,
        ← cgrad_dotProduct, dotProduct]
      simp only [cgrad, p.cdr.dirDerivWithin_apply]
      rfl
    simp_rw [e]
    rw [spaceIntegral_sum fun i _ => ⟨((hv i).cdiv uniqueDiffOn_univ).ni, (vb i).cdiv _⟩]
    exact Finset.sum_eq_zero fun i _ => NearlyInternal.spaceIntegral_cdiv_bounded (hv i) (vb i)
  · exact ⟨(regular_colon (hf.cjac uniqueDiffOn_univ) h).ni, hb.of_support fun _ e => by simp [e]⟩
  · exact ⟨(hf.dot (regular_negDiv h)).ni,
      (boundedSupport_negDiv hb).of_support fun _ e => by simp [e]⟩

end Stress

variable [Params] [HarmCol]

theorem fill_singular (t : 𝓡) {d} (j : Col (VJet d)) :
    ∃ f, Regular f ∧ ∀ x, ‖rStar‖ ≤ ‖x - center t‖ → f =ᶠ[𝓝 x] singFieldR t j := by
  apply fill_hole _ (norm_pos_iff.mpr rStar_pos.ne')
  unfold singFieldR
  refine (RegularOn.const _).smul (NearlyInternal.RegOn.couter (RegularOn.const j) (by fun_prop) ?_)
  exact fun _ hx =>
    smul_ne_zero (div_ne_zero Nscl_pos.ne' Rc_pos.ne') (sub_ne_zero.mpr hx)

variable {t : 𝓡} {S : AsymptoticVector3 → AsymptoticMatrix3}

theorem ibp_singular {d} (j : Col (VJet d)) (h : Regular S) (hb : BoundedSupport S)
    (hs : ∀ x, S x ≠ 0 → ‖rStar‖ ≤ ‖x - center t‖) :
    let g := fun x => colon (jacobianWithin univ (singFieldR t j) x) (S x)
    Regular g ∧ spaceIntegral (fun x => singFieldR t j x ⬝ᵥ negDiv S x) = spaceIntegral g := by
  obtain ⟨f, hf, he⟩ := fill_singular t j
  intro g
  have hg : g = fun x => colon (jacobianWithin univ f x) (S x) := by
    unfold g
    ext x
    by_cases hx : S x = 0
    · simp [hx]
    · rw [jacobianWithin_congr (he x (hs x hx))]
  rw [hg, ← ibp hf h hb]
  constructor
  · exact regular_colon (hf.cjac uniqueDiffOn_univ) h
  · congr 1
    ext x
    by_cases hx : negDiv S x = 0
    · simp [hx]
    · rw [(he x (negDiv_clear hs x hx)).self_of_nhds]

/-- Realize a calibration by the negative divergence of a physical
stress pulling back to the mask. Use `Calibrated.sum`, `.smul` first
for a superposition of masks. -/
theorem Calibrated.ping [HarmMomentTheory] {Y b U} (hu : Calibrated Y t b U)
    {Ω K : Set AsymptoticVector3} (hy : IsChange Ω (fun x => Y (t, x)))
    (ho : ∀ x ∈ Ω, 0 < density Y (t, x))
    (hU : Function.support U ⊆ Ω)
    (hk : KSet K) (hsub : K ⊆ Ω)
    (h : Regular S) (hsupp : Function.support S ⊆ (fun x => Y (t, x)) '' K)
    (hs : ∀ x, S x ≠ 0 → ‖rStar‖ ≤ ‖x - center t‖)
    (he : ∀ x ∈ Ω, S (Y (t, x)) = U x) : Repinning.ping t (negDiv S) = b := by
  have hb : BoundedSupport S := BoundedSupport.iff_isBounded.mpr
    ((hk.image (hy.reg.ni.mono hsub)).isBounded.subset hsupp)
  refine ping_eq (regular_negDiv h) (boundedSupport_negDiv hb) (negDiv_clear hs) fun j => ?_
  obtain ⟨hr, eq⟩ := ibp_singular j h hb hs
  rw [eq, ← hy.spaceIntegral_pullVol hk hsub hr.ni ?_, ← hu.test]
  · congr 1
    ext x
    rw [pullVol]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, he x hx]
      change |density Y (t, x)| • _ = _
      rw [abs_of_pos (ho x hx), smul_eq_mul]
    · have hn : U x = 0 := not_ne_iff.mp fun hh => hx (hU hh)
      rw [indicator_of_notMem hx, hn, map_zero, mul_zero]
  · intro x hx
    apply hsupp
    exact fun hn => hx (by simp [hn])

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
