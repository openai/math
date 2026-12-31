module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene.MicroClassicalSurvey
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import Mathlib.MeasureTheory.Group.Integral

/-!
# Recovering the mixed detector

Internal file for `Crossing`.

Translate the kernel by μ, then differentiate in both offset
and receiver variables, as in the definition of `detect`. Compute
the leading moment of the resulting distribution from the kernel
moment asymptotics. Only the term with both receiver derivatives
landing on the translation phase contributes in the limit.

The resulting shape, as a function of frequency direction (homogeneous
of degree two), is not smooth at zero. Otherwise it would be quadratic,
a multiple of the product of coordinates. This would make the remaining
two linear factors multiply to a multiple of an elliptic quadratic,
impossible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est PD

open Filter Topology MeasureTheory
open scoped Classical ContDiff Accelerate FastAdditive

open Real

variable {ι : Type} [Fintype ι] (S : Scene ι)

def translated : 𝒲 (Plane × Plane → ℝ) :=
  fun z => S.kernel (z.1, z.2 - S.μ z.1)

def emitter : 𝒲 (Plane × Plane → ℝ) :=
  fun z => pd 0 (pd 1 (fun u => S.translated (z.1, u))) z.2

/-- Distributional version of the detector, compactly supported.
We will use that off zero it represents exactly the desired function. -/
def mixed : 𝒲 (Plane → ℝ) := cut S.emitter [0, 1] 0

variable {S}

lemma Good.translate (h : S.Good) :
    ∃ U, 0 ∈ U ∧ Pack U S.translated (fun v u _ => u - S.μ v = 0) := by
  obtain ⟨r, r0, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.Vopen.mem_nhds h.V0)
  refine ⟨Metric.ball 0 r, Metric.mem_ball_self r0, ?_⟩
  have s := Metric.ball_subset_closedBall.trans sub
  apply (h.kernelPack.mono Metric.isOpen_ball s).pull (fun z => z.2 - S.μ z.1)
  · intro z hz
    exact contDiffAt_snd.sub ((h.μ _ (s hz.1)).comp z contDiffAt_fst)
  · intro K c
    have m := (isCompact_closedBall _ _).image_of_continuousOn (h.μ.continuousOn.mono sub)
    refine ⟨_, (c.prod m).image (continuous_fst.add continuous_snd), ?_⟩
    intro v hv u hu
    exact ⟨(_, S.μ v), ⟨hu, v, Metric.ball_subset_closedBall hv, rfl⟩, sub_add_cancel _ _⟩
  · intro v hv u ξ hξ e η he
    dsimp at he
    rw [fderiv_sub_const, fderiv_fun_id, Axes.tr_id] at he
    exact ⟨he ▸ hξ, e⟩

lemma Good.mixedWC (h : S.Good) : WC S.mixed := by
  obtain ⟨U, u, p⟩ := h.translate
  exact ((p.pdRight 1).pdRight 0).cutWC u _

lemma Good.mixed_off (h : S.Good) : WEqOn S.mixed S.detect {0}ᶜ := by
  intro x hx
  obtain ⟨U, u, p⟩ := h.translate
  have e : x - S.μ 0 ≠ 0 := by rw [h.μ0, sub_zero]; exact hx
  -- pointwise read of translated is precisely reading
  exact (((p.read u (x := x) (fun _ => e)).pd_snd 1).pd_snd 0).cut () [0, 1]

lemma double_tone (ξ : Plane) :
    pd 1 (pd 0 (tone ξ 0)) = fun u => -(ξ 0 * ξ 1) * tone ξ 0 u := by
  ext
  unfold tone
  simp only [Axes.dot_pi]
  pdiff
  simp only [add_zero, zero_dotProduct, axis_pi, dotProduct_single, Pi.zero_apply]
  ring

variable (S) in
/-- Cosine moment of the translated kernel, before any differentiations. -/
def carrier (ξ : Plane) (v : Plane) := pair (fun u => S.translated (v, u)) (tone ξ 0)

lemma Good.mixed_pair (h : S.Good) (ξ) :
    pair S.mixed (tone ξ 0) = -(ξ 0 * ξ 1) * pd 0 (pd 1 (S.carrier ξ)) 0 := by
  obtain ⟨U, u, p⟩ := h.translate
  have q := p.pdRight 1
  have a := smooth_tone ξ 0
  have b : ContDiff ℝ ∞ (pd 0 (tone ξ 0)) :=
    contDiff_iff_contDiffAt.mpr fun _ => CAt.pd a.contDiffAt 0 le_top
  have c : ContDiff ℝ ∞ (pd 1 (pd 0 (tone ξ 0))) :=
    contDiff_iff_contDiffAt.mpr fun _ => CAt.pd b.contDiffAt 1 le_top
  refine ((q.pdRight 0).pds_pair u a [0, 1]).symm.trans ?_
  -- integrate by parts in both emitters and pull the resulting constant out
  refine (pds_congr [0, 1] ?_).trans ((p.pds_pair u c [0, 1]).trans ?_)
  · filter_upwards [p.op.eventually_mem u] with v hv
    rw [(q.slice hv).ibp 0 a, (p.slice hv).ibp 1 b, neg_neg]
  · rw [double_tone, (p.cutWC u _).mul a, ← p.pds_pair u a]
    rfl

variable (S) in
def delay (ξ v : Plane) := Axes.dot ξ (S.μ v)

lemma Good.carrier (h : S.Good) (k : ℝ) (ξ : Plane) :
    S.carrier (k • ξ) =ᶠ[𝓝 0] fun v =>
      cos (k * S.delay ξ v) * S.sample (k • ξ) 0 v +
      sin (k * S.delay ξ v) * S.sample (k • ξ) (π / 2) v := by
  filter_upwards [h.Vopen.eventually_mem h.V0] with v hv
  have w := h.kernelPack.slice hv
  have a := smooth_tone (k • ξ) 0
  have b := smooth_tone (k • ξ) (π / 2)
  unfold sample Scene.carrier
  rw [← w.mul a, ← w.mul b, ← w.add (contDiff_const.mul a) (contDiff_const.mul b)]
  apply congrArg wlim
  funext
  unfold probe
  rw [← integral_add_right_eq_self _ (S.μ v)]
  congr 1
  funext
  simp only [tone, Axes.dot_add, Axes.smul_dot, add_zero, cos_add, translated, add_sub_cancel_right,
    smul_eq_mul, delay, cos_pi_div_two, sin_pi_div_two]
  ring

lemma mixed_pd {f g d : Plane → ℝ} (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0)
    (hd : CAt ⊤ d 0) (d0 : d 0 = 0) (k : ℝ) :
    pd 0 (pd 1 (fun v => cos (k * d v) * f v + sin (k * d v) * g v)) 0 =
      -(pd 0 d 0 * pd 1 d 0) * (k ^ 2 * f 0) + pd 0 (pd 1 f) 0 +
      (pd 0 (pd 1 d) 0 * (k * g 0) +
        pd 1 d 0 * (k * pd 0 g 0) + pd 0 d 0 * (k * pd 1 g 0)) := by
  pdiff
  simp only [d0, mul_zero, cos_zero, sin_zero]
  ring

variable {ξ : Plane}

private lemma subleading {f : ℝ → ℝ} {x} (h : Tendsto (fun k => k * f k) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 0) := by
  apply (h.div_atTop tendsto_id).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact mul_div_cancel_left₀ _ hk.ne'

lemma Good.lower_order (h : S.Good) (hξ : ξ ≠ 0) (t l) :
    Tendsto (fun k : ℝ => k * pds l (S.sample (k • ξ) t) 0) atTop (𝓝 0) :=
  subleading (by simpa only [← mul_assoc, ← sq] using h.tendsto_sample hξ t l)

variable (S) in
def arm (i : Fin 2) (ξ : Plane) := ξ ⬝ᵥ pd i S.μ 0

/-- Both receiver derivatives must hit the phase to give a leading term. -/
lemma Good.tendsto_carrier (h : S.Good) (hξ : ξ ≠ 0) :
    Tendsto (fun k : ℝ => pd 0 (pd 1 (S.carrier (k • ξ))) 0) atTop
      (𝓝 ((S.arm 0 ξ * S.arm 1 ξ) * (S.sent / S.principal ξ))) := by
  have μ := h.μ _ h.V0
  have a : CAt ⊤ (S.delay ξ) 0 := by
    unfold delay
    simp only [Axes.dot_pi]
    est
  have b (i) : pd i (S.delay ξ) 0 = S.arm i ξ := by
    unfold delay arm
    simp only [Axes.dot_pi]
    pdiff
    simp
  have d : S.delay ξ 0 = 0 := by simp [delay, h.μ0]
  have e (k) := (pd_congr 0 (pd_congr_ev 1 (h.carrier k ξ))).trans
    (mixed_pd (h.sample_smooth _ _) (h.sample_smooth _ _) a d k)
  simp_rw [e, b]
  have m := subleading (h.lower_order hξ 0 [0, 1])
  have l := h.lower_order hξ (π / 2)
  have j := h.tendsto_sample hξ 0 []
  rw [h.asymp_zero hξ] at j
  have t := ((j.const_mul (-(S.arm 0 ξ * S.arm 1 ξ))).add m).add
    ((((l []).const_mul (pd 0 (pd 1 (S.delay ξ)) 0)).add
      ((l [0]).const_mul (S.arm 1 ξ))).add ((l [1]).const_mul (S.arm 0 ξ)))
  simpa only [mul_zero, neg_mul_neg, add_zero, pds_cons, pds_nil] using t

variable (S) in
def shape (ξ : Plane) := -(ξ 0 * ξ 1) * ((S.arm 0 ξ * S.arm 1 ξ) * (S.sent / S.principal ξ))

/-- Leading profile for the cosine moment of the detector distribution. -/
lemma Good.moment (h : S.Good) (ξ) :
    Tendsto (fun k : ℝ => pair S.mixed (tone (k • ξ) 0) / k ^ 2) atTop (𝓝 (S.shape ξ)) := by
  simp_rw [h.mixed_pair, shape]
  by_cases e : ξ = 0
  · subst ξ; simp
  apply ((h.tendsto_carrier e).const_mul (-(ξ 0 * ξ 1))).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [eq_div_iff (pow_ne_zero _ hk.ne')]; ring

lemma principal_smooth : ContDiff ℝ ∞ S.principal := by
  unfold principal poly freq
  fun_prop

lemma Good.principal_ne (h : S.Good) (hξ : ξ ≠ 0) : S.principal ξ ≠ 0 :=
  h.elliptic (0, 0) ⟨h.V0, h.D0⟩ (freq ξ 0) (freq_ne hξ 0) rfl rfl

lemma Good.shape_off (h : S.Good) (hξ : ξ ≠ 0) : CAt ⊤ S.shape ξ := by
  have : CAt ⊤ S.principal ξ := principal_smooth.contDiffAt
  unfold shape arm
  est
  exact h.principal_ne hξ

lemma principal_scale (r : ℝ) :
    S.principal (r • ξ) = r ^ 2 * S.principal ξ := by
  have e : freq (r • ξ) 0 = r • freq ξ 0 := by rw [smul_freq, mul_zero]
  unfold principal poly
  simp only [e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma shape_scale (r : ℝ) : S.shape (r • ξ) = r ^ 2 * S.shape ξ := by
  by_cases e : r = 0
  · simp [e, shape]
  simp only [shape, arm, smul_dotProduct, Pi.smul_apply, smul_eq_mul, principal_scale]
  rw [mul_comm (r ^ 2) (S.principal _), div_mul_eq_div_div,
    ← mul_div_assoc, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ e)]
  ring

lemma shape_smooth {S : Scene ι} (h : CAt ⊤ S.shape 0) :
    ∃ c : ℝ, ∀ ξ, S.shape ξ = ξ 0 * ξ 1 * c := by
  let b i j := pd j (pd i S.shape) 0
  have q (x : Plane) :
      x 0 * (x 0 * b 0 0 + x 1 * b 0 1) + x 1 * (x 0 * b 1 0 + x 1 * b 1 1) = 2 * S.shape x := by
    have h' : CAt ⊤ S.shape ((0 : ℝ) • x) := by rwa [zero_smul]
    have e : S.shape ∘ (fun r : ℝ => r • x) = fun r => r ^ 2 * S.shape x :=
      funext fun r => shape_scale r
    have a := congrArg (fun f => pd () (pd () f) 0) e
    pdiff at a
    simpa [Fin.sum_univ_two, b] using a
  have e0 : b 0 0 = 0 := by simpa [axis_pi, shape] using q (axis Plane 0)
  have e1 : b 1 1 = 0 := by simpa [axis_pi, shape] using q (axis Plane 1)
  refine ⟨(b 0 1 + b 1 0) / 2, fun x => ?_⟩
  specialize q x
  rw [e0, e1] at q
  linarith only [q]

lemma Good.reach (h : S.Good) (y : Plane) : ∃ ξ, ∀ i, S.arm i ξ = y i := by
  let A := fderiv ℝ S.μ 0
  let E := (LinearEquiv.ofBijective A.toLinearMap h.rank).toContinuousLinearEquiv
  let B := E.symm.toContinuousLinearMap
  have e : B.comp A = .id ℝ _ := ContinuousLinearMap.ext fun x => E.symm_apply_apply x
  refine ⟨Axes.tr B y, fun i => ?_⟩
  change Axes.tr B y ⬝ᵥ A (axis Plane i) = _
  rw [← Axes.dot_pi, ← Axes.coord_tr, ← Axes.tr_comp, e, Axes.tr_id]
  rfl

lemma Good.shape_singular (h : S.Good) : ¬ CAt ⊤ S.shape 0 := by
  intro g
  obtain ⟨c, q⟩ := shape_smooth g
  have dense : Dense (Set.univ.pi (fun _ : Fin 2 => {(0 : ℝ)}ᶜ)) :=
    dense_pi _ (fun _ _ => dense_compl_singleton _)
  have e (ξ) : c * S.principal ξ = - (S.arm 0 ξ * S.arm 1 ξ * S.sent) := by
    -- cancel ξ₀ ξ₁ on a dense set
    refine closure_minimal (t := {x | c * S.principal x = -(S.arm 0 x * S.arm 1 x * S.sent)})
      ?_ ?_ (dense ξ)
    · intro x hx
      change c * S.principal x = _
      have a : x 0 ≠ 0 := hx 0 trivial
      have b : x 1 ≠ 0 := hx 1 trivial
      have p := h.principal_ne (ξ := x) (fun e => a (congrFun e 0))
      rw [← eq_div_iff p, neg_div, mul_div_assoc]
      apply mul_left_cancel₀ (mul_ne_zero a b)
      rw [← q, shape, mul_neg, neg_mul]
    · apply isClosed_eq (continuous_const.mul principal_smooth.continuous)
      unfold arm
      fun_prop
  have z : c = 0 := by
    obtain ⟨x, a⟩ := h.reach (axis Plane 0)
    have n : x ≠ 0 := by
      rintro rfl
      simpa [arm, axis_pi] using a 0
    exact (mul_eq_zero.mp (show c * S.principal x = 0 by simp [e, a])).resolve_right
      (h.principal_ne n)
  obtain ⟨x, a⟩ := h.reach (fun _ => 1)
  apply h.signal
  simpa [a, z, sent] using (e x).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene
