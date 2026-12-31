module

public import OAI.Analysis.Harmonic.SolidHarmonic.Gauge
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds
import OAI.Analysis.VectorCalculus.LieDerivative

/-! # Infinitesimal action of frame changes on harmonic jets

The Lie bracket with a (Euclidean) infinitesimal similarity sends vacuum
velocities to vacuum velocities. On a single mode, the rotation/dilation
part of the generator preserves homogeneity and the translation part lowers
it by 1. Thus the bracket is still a finite jet (regular or purely exterior as
appropriate; in the exterior case allow one more mode). Here we construct
this bilinear action over ℝ, then descend.

Compare Paper IV CF.f ("The remaining rigid motion"), especially the
harmonic gradient identity, and CF.g. Working directly on velocities:
divergence by Lie bracket, curl by switching to the action on one-forms
(using transpose of rotation-dilation). Act separately on regular
and exterior jets — important not to mix them when recovering the two
components of the field.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.BeaconRegistration

open Filter Metric Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastNormed FastVector FastRealJet FastCol FastVJet
open VJet

namespace Generator

def lin (p : Frame3) : R3 →L[ℝ] R3 :=
  p.1 • .id ℝ R3 + crossCLM ℝ (WithLp.toLp 2 p.2.1)

def flow (p : Frame3) (x : R3) : R3 :=
  lin p x + WithLp.toLp 2 p.2.2

def act (p : Frame3) (v : R3 → R3) (x : R3) : R3 :=
  lin p (v x) - fderiv ℝ v x (flow p x)

/-! ### Potential flows -/

section

variable (p : Frame3)

theorem dflow (x : R3) : fderiv ℝ (flow p) x = lin p :=
  ((lin p).hasFDerivAt.add_const _).fderiv

theorem transpose (x : R3) : transp (lin p) x = (2 * p.1) • x - lin p x := by
  have skew (w y : R3) : dot x (cross w y) = -dot (cross w x) y := by
    rw [← dot_cross, cross_skew, dot_neg_right, dot_comm]
  ext i
  rw [← dot_unitVec_right, ← dot_unitVec_right, dot_transp]
  simp only [lin, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, crossCLM_apply, dot_add_right, dot_smul_right, skew,
    dot_sub_left, dot_smul_left, dot_add_left]
  ring

variable {v : R3 → R3} {x : R3}

theorem vacuum [HarmTheory] (h : IsPotentialAt v x) : IsPotentialAt (act p v) x := by
  have bracket : act p v = lieBracket v (flow p) := by
    funext y
    rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv, dflow, act]
  have one : act p v = fun y => (2 * p.1) • v y - lieOne (flow p) v y := by
    funext y
    rw [act, lieOne, advect_eq_fderiv, jacobian_eq_fderiv, dflow, transpose]
    abel
  have fl {n} (y : R3) : ContDiffAt ℝ n (flow p) y := by unfold flow; fun_prop
  constructor
  · rw [bracket]
    exact contDiffAt_trAdv (hu := (h.contDiffAt (n := ω))) lieBracket_op (fl x) le_top
  · rw [bracket]
    have ct : coordDivergence (flow p) = fun _ => ∑ i, lin p (unitVec i) i := by
      funext y; simp [coordDivergence, partialDeriv, dflow]
    filter_upwards [h.eventually] with y hy
    rw [coordDivergence_lieBracket hy.cd2 (fl y), advect_eq_fderiv, advect_eq_fderiv,
      (show coordDivergence v =ᶠ[𝓝 y] fun _ => 0 from hy.coordDivergence_eq).fderiv_eq, ct]
    simp
  · filter_upwards [h.eventually] with y hy
    have dh : DifferentiableAt ℝ (fun y => (2 * p.1) • v y) y :=
      (hy.cd2.differentiableAt (by decide)).const_smul (2 * p.1)
    rw [one, curl_op.sub dh
      ((contDiffAt_trAdv (hu := (fl y)) (k := 1) lieOne_op hy.cd2
        (by decide)).differentiableAt one_ne_zero),
      curl_lieOne (fl y) hy.cd2, lieTwo_op.congr .rfl (show curl v =ᶠ[𝓝 y] 0 from hy.curl_eq),
      curl_op.const_smul, hy.curl_zero, lieTwo_op.zero_right]
    simp

end

/-! ### Scaling algebra -/

/-- Linearity in the frame velocities: `velocity v x p` is `act p v x` by definition. -/
def velocity (v : R3 → R3) (x : R3) : Frame3 →ₗ[ℝ] R3 :=
  let rest := LinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ))
  let vec := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let rot := vec ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ rest
  let shift := vec ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ rest
  let atPoint (y) := (LinearMap.fst ℝ _ _).smulRight y +
    ((crossCLM ℝ).flip y).toLinearMap ∘ₗ rot
  atPoint (v x) - (fderiv ℝ v x).toLinearMap ∘ₗ (atPoint x + shift)

theorem base_smul (a : ℝ) (p : Frame3) (v : R3 → R3) (x : R3) :
    act (a • p) v x = a • act p v x :=
  (velocity v x).map_smul a p

/-- Infinitesimal action on a rescaled function. -/
theorem act_scale (l w T) (v : R3 → R3) (x : R3) (r : ℝ) :
    act (l, w, T) (fun y => v (r • y)) x = act (l, w, r • T) v (r • x) := by
  rw [act, fderiv_comp_smul, smul_apply, ← map_smul, flow, smul_add, ← map_smul, act, flow]
  rfl

theorem act_smul (p : Frame3) (a : ℝ) (v : R3 → R3) (x) :
    act p (a • v) x = a • act p v x := by
  simp [act, fderiv_const_smul_field, smul_sub]

variable {v : R3 → R3} {r a : ℝ}

theorem act_same (h : ∀ x, v (r • x) = a • v x) (l w x) :
    act (l, w, 0) v (r • x) = a • act (l, w, 0) v x := by
  simpa only [smul_zero] using
    (act_scale l w 0 v x r).symm.trans (by rw [funext h]; exact act_smul ..)

theorem act_lower (hr : r ≠ 0) (h : ∀ x, v (r • x) = a • v x) (T x) :
    act (0, 0, T) v (r • x) = (a * r⁻¹) • act (0, 0, T) v x := by
  rw [← inv_smul_smul₀ hr (act _ _ (r • x)), ← base_smul r,
    show r • ((0, 0, T) : Frame3) = (0, 0, r • T) by simp, ← act_scale,
    show (fun y => v (r • y)) = a • v from funext h, act_smul,
    smul_smul, mul_comm]

/-! ### Bilinear lift

It suffices to realize the action on individual homogeneous modes and
on pure generators (linear/constant) separately. Use the linear map from
jets into functions, and lift algebraically (then finite-dimensional).
-/

variable {d e : ℕ}

def imageOf (E : R3 → VJet e →L[ℝ] R3) (s : Set R3) (f : R3 → R3) : Prop :=
  ∃ k, EqOn f (fun x => E x k) s

/-- Construct the bilinear action on jets, given the realization on single modes. -/
theorem liftAction (D : R3 → VJet d →L[ℝ] R3) (E : R3 → VJet e →L[ℝ] R3) (s : Set R3)
    (hv : ∀ j, IsPotentialOn (fun y => D y j) s)
    (single : ∀ (i : Fin (d + 1)) m, let f := fun y => D y (Pi.single i m)
      (∀ l w, imageOf E s (act (l, w, 0) f)) ∧ (∀ T, imageOf E s (act (0, 0, T) f))) :
    ∃ B, Generates s (fun j y => D y j) (fun j y => E y j) B := by
  let F : Frame3 →ₗ[ℝ] VJet d →ₗ[ℝ] (s → R3) := LinearMap.mk₂ ℝ
    (fun p j x => act p (fun y => D y j) x)
    (fun p q j => funext fun x => (velocity (fun y => D y j) x).map_add p q)
    (fun a p j => funext fun x => base_smul ..)
    (fun p j k => funext fun x => by
      simp only [Pi.add_apply, act, map_add]
      rw [fderiv_fun_add ((hv j x x.2).cd2.differentiableAt (by simp))
        ((hv k x x.2).cd2.differentiableAt (by simp)), add_apply]
      abel)
    (fun a p j => funext fun x => by
      simp only [map_smul, Pi.smul_apply]
      exact act_smul ..)
  let G : VJet e →ₗ[ℝ] (s → R3) := LinearMap.pi fun x => (E x).toLinearMap
  have range (p : Frame3) (j : VJet d) : F p j ∈ G.range := by
    rw [← Finset.univ_sum_single j, map_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨l, w, T⟩ := p
    rw [show ((l, w, T) : Frame3) = (l, w, 0) + ((0, 0, T) : Frame3) by simp,
      map_add, LinearMap.add_apply]
    apply Submodule.add_mem
    · obtain ⟨k, h⟩ := (single i (j i)).1 l w
      exact ⟨k, funext fun x => (h x.2).symm⟩
    obtain ⟨k, h⟩ := (single i (j i)).2 T
    exact ⟨k, funext fun x => (h x.2).symm⟩
  -- Post-compose F by a partial inverse to G.
  obtain ⟨i, hi⟩ := G.rangeRestrict.exists_rightInverse_of_surjective G.range_rangeRestrict
  obtain ⟨i, rfl⟩ := i.exists_extend
  refine ⟨bilToCLM (F.compr₂ i), fun l w t j x hx => ?_⟩
  exact congrFun (congrArg Subtype.val
    (LinearMap.congr_fun hi ⟨_, range (l, w.ofLp, t.ofLp) j⟩)) ⟨x, hx⟩

/-! ### Regular jet -/

variable [HarmTheory]

/-- A smooth vacuum velocity growing polynomially under dilation,
with scaling character, is read exactly. -/
theorem regular (hv : IsPotentialOn v univ) (d : ℕ)
    (h : ∀ r : ℝ, 1 ≤ r → ∃ a : ℝ, ‖a‖ ≤ r ^ d ∧ ∀ x, v (r • x) = a • v x) :
    imageOf (evalL (d := d)) univ v := by
  have dl : HarmProof.Dilation d v := by
    refine ⟨contDiff_iff_contDiffAt.mpr (fun x => (hv x trivial).contDiffAt), fun r hr => ?_⟩
    obtain ⟨a, ha, he⟩ := h r hr
    exact ⟨a • .id ℝ _, by simpa [norm_smul] using ha, he⟩
  refine ⟨taylor d v 0, fun x _ => ?_⟩
  symm
  exact (eval_taylor_of_high d hv (dl.high (by omega)) 0 x).trans (by simp)

theorem generates (d : ℕ) : Generates univ eval eval (gen (d := d)) := by
  apply Classical.epsilon_spec
  apply liftAction evalL evalL _ (fun j x _ => pot_eval j x)
  intro i m
  rw [show (fun y => evalL (d := d) y (Pi.single i m)) = _ from eval_single i m]
  constructor
  · intro l w
    apply regular (fun x _ => vacuum _ (m.pot_grad x))
    intro r hr
    refine ⟨_, ?_, act_same (m.grad_smul r) _ _⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ hr (by omega)
  · intro T
    apply regular (fun x _ => vacuum _ (m.pot_grad x))
    intro r hr
    refine ⟨_, ?_, act_lower (one_pos.trans_le hr).ne' (m.grad_smul r) _⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hr)).trans
      (pow_le_pow_right₀ hr (by omega))

theorem scale_gen (r l w T) (j : VJet d) :
    scale r (gen (l, w, r • T) j) = gen (l, w, T) (scale r j) := by
  have h (l w T) (k : VJet d) (x) :
      eval (gen (l, w, T) k) x = act (l, w, T) k.eval x :=
    generates d l (WithLp.toLp 2 w) (WithLp.toLp 2 T) _ _ trivial
  apply eval_injective
  funext x
  rw [eval_scale, h, h, funext (eval_scale j r), act_scale]

/-! ### Exterior jet -/

theorem exterior_generator [HarmShift] (d : ℕ) :
    Generates {0}ᶜ VJet.outer VJet.outer (genOut (d := d)) := by
  apply Classical.epsilon_spec
  apply liftAction outerL outerL _ (fun j _ hx => pot_outer j hx)
  intro i m
  rw [show (fun y => outerL (d := d) y (Pi.single i m)) = _ from outer_single i m]
  constructor
  · intro l w
    exact outer_homogeneous (fun _ hx => vacuum _ (m.pot_outerGrad hx))
      (k := i.1) (by omega) fun _ hr => act_same (m.outerGrad_smul hr) _ _
  · intro T
    refine outer_homogeneous (fun _ hx => vacuum _ (m.pot_outerGrad hx))
      (k := i.1 + 1) (by omega) fun r hr x => ?_
    rw [act_lower hr.ne' (m.outerGrad_smul hr) T x, ← pow_succ, Nat.add_right_comm]

end Generator

/-! ### Transfer -/

open Generator Analysis.AsymptoticField

theorem represents_rhs [Scale] {l : 𝓡} {w T x y : AsymptoticVector3} {A : AsymptoticMatrix3}
    {l' w' T' x'} {v' : ℕ → R3 → R3}
    (hl : Represents l' l) (hw : VRep w' w) (hT : VRep T' T) (hx : VRep x' x)
    (hy : VRep (fun i => v' i (x' i)) y)
    (hA : Represents (fun i => Matrix.of fun j k => partialDeriv k (v' i) (x' i) j) A) :
    VRep (fun i => l' i • v' i (x' i) + cross (w' i) (v' i (x' i)) -
      fderiv ℝ (v' i) (x' i) (l' i • x' i + cross (w' i) (x' i) + T' i))
      (l • y + crossProduct w y - A *ᵥ (l • x + crossProduct w x + T)) := by
  have hm : MRep (fun i => fderiv ℝ (v' i) (x' i)) A := by
    intro j k
    simp only [matEquiv_symm_apply]
    exact hA j k
  exact ((hy.smul hl).add (hw.cross hy)).sub
    (hm.apply (((hx.smul hl).add (hw.cross hx)).add hT))

public theorem gauge [HarmTheory] [HarmCol] [HarmShift] [HarmColShift] :
    HarmGauge where
  generates_gen d _ _ _ _ _ := generates d _ _ _ _ _ trivial
  ceval_cgen {_} {d} l w T j x := by
    obtain ⟨w', hw⟩ := VRep.exists_rep w
    obtain ⟨T', hT⟩ := VRep.exists_rep T
    obtain ⟨x', hx⟩ := VRep.exists_rep x
    have hl := represents_reprSeq l
    have hj := represents_reprSeq j
    exact (represents_ceval (represents_cgen _ (hl.prod (Represents.prod hw hT)) hj) hx).eq_of_eq
      (represents_rhs hl hw hT hx (represents_ceval hj hx) (represents_jacobianWithin_ceval hj hx))
      (.of_forall fun _ => generates d _ _ _ _ _ trivial)
  cscale_cgen {_} {_} r l w T j := by
    have hr := represents_reprSeq r
    have hl := represents_reprSeq l
    have hw := represents_reprSeq w
    have hT := represents_reprSeq T
    have hj := represents_reprSeq j
    exact (represents_cscale hr (represents_cgen _ (hl.prod (hw.prod (hr.smul hT))) hj)).eq_of_eq
      (represents_cgen _ (hl.prod (hw.prod hT)) (represents_cscale hr hj))
        (.of_forall fun _ => scale_gen ..)
  couter_cgenOut {_} {d} l w T j x hn := by
    obtain ⟨w', hw⟩ := VRep.exists_rep w
    obtain ⟨T', hT⟩ := VRep.exists_rep T
    obtain ⟨x', hx⟩ := VRep.exists_rep x
    have hl := represents_reprSeq l
    have hj := represents_reprSeq j
    refine (represents_couter
      ((cgenOut_desc d).rep (hl.prod (Represents.prod hw hT)) hj) hx hn).eq_of_eq
      (represents_rhs hl hw hT hx (represents_couter hj hx hn)
        (represents_jacobianWithin_couter hj hx hn)) ?_
    filter_upwards [Represents.zero.lt (Represents.cmag hx) (cmag_pos.mpr hn)] with i hi
    refine exterior_generator d _ _ _ _ _ ?_
    intro e
    exact (norm_pos_iff.mp hi) (congrArg WithLp.ofLp e)

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
