module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Contact identity ⇒ immersion and quadratic supports

Local computation underlying the lens interface, independent of global Lorentz geometry.
Near a successful ray, the map from initial phase to time, angle, slope and weight on the
target null hypersurface preserves a tautological 1-form. Thus at normal launch, (angle,
level of initial surface, slope, weight) are coordinates by symplecticity. Keeping the level
and varying just the angle produces a smooth family of arrivals, with an exact first-order
variation formula. This gives a quadratic upper support wherever the base ray minimizes.

This shortcut avoids needing the stronger assertion, established in the manuscript by
second variation, about smooth costs as functions of *source position* and target angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

abbrev Phase := V 3 × V 3

/-- Local ray tracing with the tautological-form identity. -/
structure ContactAt
    (X : Phase → V 2) (T : Phase → ℝ) (P : Phase → V 2) (W : Phase → ℝ) (z : Phase)
    : Prop where
  angle : ContDiffAt ℝ 2 X z
  time : ContDiffAt ℝ 2 T z
  slope : ContDiffAt ℝ 2 P z
  weight : ContDiffAt ℝ 2 W z
  positive : 0 < W z
  identity : ∀ᶠ y in 𝓝 z, ∀ v : Phase,
    W y * (fderiv ℝ T y v - P y ⬝ᵥ fderiv ℝ X y v) = y.2 ⬝ᵥ v.1

namespace ContactAt
open scoped SmoothBranching.TangentTactic

variable {X : Phase → V 2} {T : Phase → ℝ} {P : Phase → V 2} {W : Phase → ℝ} {z : Phase}

private theorem skew (h : ContactAt X T P W z) (v w : Phase)
    (hv : z.2 ⬝ᵥ v.1 = 0) (hx : fderiv ℝ X z v = 0) (hp : fderiv ℝ P z v = 0) :
    v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1 =
      fderiv ℝ W z v * (fderiv ℝ T z w - P z ⬝ᵥ fderiv ℝ X z w) := by
  have aux (a b : Phase) :
      fderiv ℝ (fun y : Phase => y.2 ⬝ᵥ b.1) z a =
      fderiv ℝ (fun y => W y * (fderiv ℝ T y b - P y ⬝ᵥ fderiv ℝ X y b)) z a := by
    rw [Filter.EventuallyEq.fderiv_eq (h.identity.mono (fun _ e => e b))]
  tangent_deriv at aux
  · simp only [map_zero, dotProduct_zero, add_zero] at aux
    have h0 := (mul_eq_zero.mp ((h.identity.self_of_nhds v).trans hv)).resolve_left h.positive.ne'
    rw [aux, aux, h.time.isSymmSndFDerivAt (by simp) v w,
      h.angle.isSymmSndFDerivAt (by simp) v w,
      h0, hx, hp, dotProduct_zero, zero_dotProduct, mul_zero, zero_add, zero_add,
      add_sub_cancel_right]
  · exact h.weight.differentiableAt (by decide)
  · exact (h.time.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  · exact h.slope.differentiableAt (by decide)
  · exact (h.angle.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

/-- Immersion test: on the contact plane, stationary angle and slope imply
stationary launch position. -/
theorem immersion (h : ContactAt X T P W z) (v : Phase)
    (hv : z.2 ⬝ᵥ v.1 = 0) (hx : fderiv ℝ X z v = 0) (hp : fderiv ℝ P z v = 0) :
    v.1 = 0 := by
  have hw := h.identity.self_of_nhds (0, v.1)
  rw [dotProduct_zero] at hw
  have he := h.skew v (0, v.1) hv hx hp
  rw [(mul_eq_zero.mp hw).resolve_left h.positive.ne', mul_zero, dotProduct_zero,
    zero_sub, neg_eq_zero] at he
  exact dotProduct_self_eq_zero.mp he

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem local_inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hi : ∀ u, fderiv ℝ g x u = 0 → u = 0) :
    ∃ h : F → E, ContDiffAt ℝ 2 h (g x) ∧
      (∀ᶠ a in 𝓝 x, h (g a) = a) ∧ (∀ᶠ b in 𝓝 (g x), g (h b) = b) := by
  let M := fderiv ℝ g x
  have hs : Function.Injective M.toLinearMap := (injective_iff_map_eq_zero _).2 hi
  let e := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hs)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hs))
  have ht : HasFDerivAt g (e : E →L[ℝ] F) x := (hg.differentiableAt (by decide)).hasFDerivAt
  have ht' := hg.hasStrictFDerivAt' ht (by decide)
  exact ⟨_, hg.to_localInverse ht (by decide), ht'.eventually_left_inverse, ht'.eventually_right_inverse⟩

variable {S : Phase → ℝ}

private theorem shift (h : ContactAt X T P W z)
    (hs : ContDiffAt ℝ 2 S z) (hn : ∀ v, fderiv ℝ S z v = z.2 ⬝ᵥ v.1) :
    ∃ k : Phase × V 2 → Phase, ContDiffAt ℝ 2 k (z,0) ∧
      (∀ᶠ y in 𝓝 z, k (y,0) = y) ∧
      (∀ᶠ a in 𝓝 (z,0), S (k a) = S a.1 ∧ X (k a) = X a.1 + a.2) := by
  let G y := (S y, X y, P y, W y)
  have hg : ContDiffAt ℝ 2 G z :=
    hs.prodMk (h.angle.prodMk (h.slope.prodMk h.weight))
  have gi : ∀ v, fderiv ℝ G z v = 0 → v = 0 := by
    intro v hv
    dsimp only [G] at hv
    tangent_deriv at hv
    · rw [hn, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at hv
      obtain ⟨hs', hx, hp, hw⟩ := hv
      refine Prod.ext (h.immersion _ hs' hx hp) ?_
      have he := h.skew v (v.2, 0) hs' hx hp
      change fderiv ℝ W z v = 0 at hw
      rw [hw, zero_mul, zero_dotProduct, sub_zero] at he
      exact dotProduct_self_eq_zero.mp he
    · exact hs.differentiableAt (by decide)
    · exact h.angle.differentiableAt (by decide)
    · exact h.slope.differentiableAt (by decide)
    · exact h.weight.differentiableAt (by decide)
  obtain ⟨K, hK, kl, kr⟩ := local_inverse hg (by simp [Phase, V]) gi
  let R (a : Phase × V 2) := (S a.1, X a.1 + a.2, P a.1, W a.1)
  have hz (y : Phase) : R (y,0) = G y := by dsimp [R, G]; rw [add_zero]
  rw [← hz] at hK kr
  have hR : ContDiffAt ℝ 2 R (z,0) :=
    (hs.comp _ contDiffAt_fst).prodMk <|
      ((h.angle.comp _ contDiffAt_fst).add contDiffAt_snd).prodMk <|
        (h.slope.comp _ contDiffAt_fst).prodMk (h.weight.comp _ contDiffAt_fst)
  refine ⟨fun a => K (R a), hK.comp _ hR, kl.mono fun y hy => ?_, ?_⟩
  · exact (congrArg K (hz y)).trans hy
  · exact (hR.continuousAt.eventually kr).mono fun _ he =>
      ⟨congrArg Prod.fst he, congrArg Prod.fst (congrArg Prod.snd he)⟩

private theorem quadratic {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 (x,x),
      f a.2 ≤ f a.1 + fderiv ℝ f a.1 (a.2 - a.1) + C * ‖a.2 - a.1‖ ^ 2 := by
  obtain ⟨C, s, hs, hc⟩ := (h.fderiv_right (m := 1) (by decide)).exists_lipschitzOnWith
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (show {z | ContDiffAt ℝ 2 f z} ∈ 𝓝 x from h.eventually (by decide)))
  have hb := Metric.ball_mem_nhds x hr
  refine ⟨C, ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hb hb] with a ha
  have hh := (convex_ball x r).segment_subset ha.1 ha.2
  rw [sq, ← mul_assoc, add_comm (_ + _), ← sub_le_iff_le_add, sub_add_eq_sub_sub]
  refine (le_abs_self _).trans <| Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (show ContDiffAt ℝ 2 f z from (hr' (hh hz)).2).differentiableAt (by decide)) ?_
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
  intro z hz
  rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_comm a.2]
  exact (hc.dist_le_mul _ (hr' (hh hz)).1 _ (hr' ha.1).1).trans
    (mul_le_mul_of_nonneg_left (segment_subset_closedBall_left _ _ hz) C.prop)

/-- Uniform quadratic support near a normal launch. For all nearby normal launches
and all small angle increments, there is a ray, still launched from the same level,
realizing that increment and satisfying the upper time bound.

`S` is a level function on the initial surface (pulled back to phase space);
`hn` normalizes the momentum using this function. -/
theorem support (h : ContactAt X T P W z)
    (hs : ContDiffAt ℝ 2 S z) (hn : ∀ v, fderiv ℝ S z v = z.2 ⬝ᵥ v.1)
    {d : Phase → Prop} (hd : ∀ᶠ y in 𝓝 z, d y) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 (z, (0 : V 2)),
      (∀ v, fderiv ℝ S a.1 v = a.1.2 ⬝ᵥ v.1) →
      ∃ y, d y ∧ S y = S a.1 ∧ X y = X a.1 + a.2 ∧
        T y ≤ T a.1 + P a.1 ⬝ᵥ a.2 + C * ‖a.2‖ ^ 2 := by
  obtain ⟨k, hk, k0, kspec⟩ := h.shift hs hn
  let g (a : Phase × V 2) := T (k a)
  have hk0 := k0.self_of_nhds
  obtain ⟨C, hc⟩ := quadratic (f := g)
    (ContDiffAt.comp _ (by rw [hk0]; exact h.time) hk)
  have j := (@continuousAt_fst Phase (V 2) _ _ (z,0)).prodMk
    (continuousAt_const (y := (0 : V 2)))
  have kd : ∀ᶠ y in 𝓝 z, (∀ v, fderiv ℝ S y v = y.2 ⬝ᵥ v.1) →
      ∀ v, fderiv ℝ g (y,0) (0,v) = P y ⬝ᵥ v := by
    have i : Tendsto (fun y => (y, (0 : V 2))) (𝓝 z) (𝓝 (z,0)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [k0, h.identity, h.weight.continuousAt.eventually (lt_mem_nhds h.positive),
      hs.eventually (by decide), h.time.eventually (by decide), h.angle.eventually (by decide),
      i.eventually (hk.eventually (by decide)), i.eventually kspec.eventually_nhds]
      with y e hId hw hS hT hX hK sp hn' v
    let a := (y, (0 : V 2))
    let w := ((0 : Phase), v)
    let q := fderiv ℝ k a w
    have chain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : Phase → F} (hf : ContDiffAt ℝ 2 f y) :
        fderiv ℝ (fun x => f (k x)) a w = fderiv ℝ f y q := by
      rw [fderiv_fun_comp a (by rw [show k a = y from e]; exact hf.differentiableAt (by decide))
        (hK.differentiableAt (by decide)), show k a = y from e]
      rfl
    have dS : fderiv ℝ S y q = 0 := by
      rw [← chain hS, Filter.EventuallyEq.fderiv_eq (sp.mono fun _ h' => h'.1)]
      tangent_deriv
      · exact map_zero _
      · exact hS.differentiableAt (by decide)
    have dX : fderiv ℝ X y q = v := by
      rw [← chain hX, Filter.EventuallyEq.fderiv_eq (sp.mono fun _ h' => h'.2)]
      tangent_deriv
      · simp [w]
      · exact hX.differentiableAt (by decide)
    refine (chain hT).trans ?_
    have he := hId q
    rw [← hn', dS, dX] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw.ne')
  refine ⟨C, ?_⟩
  have tk := hk.continuousAt.tendsto
  rw [hk0] at tk
  filter_upwards [tk.eventually hd, kspec, (j.prodMk (continuousAt_id' _)).eventually hc,
    continuousAt_fst.eventually (k0.and kd)] with a ha hspec he hk' hn'
  refine ⟨_, ha, hspec.1, hspec.2, ?_⟩
  rw [show a - (a.1, (0 : V 2)) = (0, a.2) by exact Prod.ext (sub_self _) (sub_zero _),
      hk'.2 hn', show g (a.1,0) = T a.1 from congrArg T hk'.1,
      Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at he
  exact he

end ContactAt
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge
