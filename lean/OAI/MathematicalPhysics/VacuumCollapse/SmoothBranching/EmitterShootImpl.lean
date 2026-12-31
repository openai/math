module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.ShootAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable.Stable

/-!
# Shooting the singular geodesics (Ih1.3, Gd1.2)

We take the slope return in the contracting chamber. At the limiting
station, mark the distinguished source state ("red"). The return there
expands on the null cone, contracting in a transverse direction.

The manuscript shoots the red null emitter by backward contraction,
then shoots a timelike emitter shadowing it, again by backward matching.
Here these two steps can be done at once by the same stable-orbit lemma:
use slope variables throughout. We still shoot backward in expanding
directions, but one dimension (transverse to the cone) can be shot
forward. Vary the starting point in that dimension to find both timelike
and null rays tracking the source. We then control affine lengths by
return multiplier convergence.

This gives asymptotic tracking on a tail as needed for the singularity
theorem. We don't claim uniqueness or a quantitative tracking rate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open Extensions

open Set _root_.Filter Topology

/-!
## Shooting at an asymptotically hyperbolic fixed point

At a point with 1-dimensional contracting subspace, consider also a marker vanishing
at that point with derivative the projection to that subspace. In the non-autonomous
iteration we can find convergent trajectories starting on either the zero set or the
positive side of the marker. We use this for timelike and null geodesics (marker:
squared proper speed).
-/

section
namespace Emitter

open Metric

private lemma marker_transversality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {m : ℝ × E → ℝ} {v : ℝ → ℝ × E}
    (hv : ∀ t : ℝ, ‖t‖ ≤ δ → (v t).1 = t ∧ ‖v t‖ ≤ δ)
    (cv : ContinuousOn v (closedBall 0 δ))
    (cm : ContinuousOn m (closedBall 0 δ))
    (hm : ∀ x : ℝ × E, ‖x‖ ≤ δ → |m x - x.1| < δ)
    (massive : Bool) :
    ∃ t, ‖t‖ ≤ δ ∧ if massive then 0 < m (v t) else m (v t) = 0 := by
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at cv
  have hv' : ∀ t ∈ Icc (-δ) δ, ‖t‖ ≤ δ :=
    fun t ht => abs_le.mpr ht
  have H := cm.comp cv (fun t ht => mem_closedBall_zero_iff.mpr (hv t (hv' _ ht)).2)
  have hδ' := neg_le_self hδ.le
  have hvδ := hv δ (hv' _ (right_mem_Icc.mpr hδ'))
  have hp : 0 < m (v δ) := by
    linarith only [(abs_lt.mp (hm _ hvδ.2)).1, hvδ.1]
  cases massive
  · have hvm := hv (-δ) (hv' _ (left_mem_Icc.mpr hδ'))
    have hm' : m (v (-δ)) ≤ 0 := by
      linarith only [(abs_lt.mp (hm _ hvm.2)).2, hvm.1]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hδ' H ⟨hm', hp.le⟩
    exact ⟨t, hv' _ ht, he⟩
  · exact ⟨δ, hv' _ (right_mem_Icc.mpr hδ'), hp⟩

variable {E F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ E] in
private lemma small_ball {P : ℕ × E → Prop}
    (h : ∀ᶠ v : ℕ × E in atTop ×ˢ 𝓝 0, P v) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 δ, P (n, x) := by
  obtain ⟨_, ha, _, hb, hab⟩ := eventually_prod_iff.mp h
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp hb
  filter_upwards [Ioc_mem_nhdsGT hr] with δ hδ
  filter_upwards [ha] with n hn
  intro x hx
  exact hab hn (h (closedBall_subset_closedBall hδ.2 hx))

private lemma small {f : ℕ → E → F} {f₀ : E → F} {L : E →L[ℝ] F}
    (hf : TendsCAt 1 atTop f f₀ 0) (h₀ : f₀ 0 = 0) (hL : fderiv ℝ f₀ 0 = L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ContinuousOn (f n) (closedBall 0 δ) ∧
      ‖f n 0‖ ≤ ε * δ ∧
      ∀ x : E, ‖x‖ ≤ δ → ∀ y : E, ‖y‖ ≤ δ →
        ‖f n y - f n x - L (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨R, hR, herr⟩ := hf.approximatesLinear hε
  rw [hL] at herr
  filter_upwards [Ioc_mem_nhdsGT hR,
    small_ball (hf.eventually_contDiffAt le_rfl (by simp))] with δ hδ hd
  have hz := hf.tendsto_apply tendsto_const_nhds
  rw [h₀] at hz
  filter_upwards [hd, herr, hz (closedBall_mem_nhds 0 (mul_pos hε hδ.1))] with n hn he hn₀
  exact ⟨fun x hx => (hn x hx).continuousAt.continuousWithinAt,
    mem_closedBall_zero_iff.mp hn₀, fun x hx y hy =>
      he x (mem_closedBall_zero_iff.mpr (hx.trans hδ.2))
        y (mem_closedBall_zero_iff.mpr (hy.trans hδ.2))⟩

variable [CompleteSpace E]

private lemma shot_block
    {f : ℕ → ℝ × E → ℝ × E} {f₀ : ℝ × E → ℝ × E}
    {m : ℕ → ℝ × E → ℝ} {m₀ : ℝ × E → ℝ} {P : ℕ → ℝ × E → Prop}
    (hf : TendsCAt 1 atTop f f₀ 0) (hm : TendsCAt 1 atTop m m₀ 0)
    (hf₀ : f₀ 0 = 0) (hm₀ : m₀ 0 = 0)
    (hp : ∀ᶠ nx : ℕ × (ℝ × E) in atTop ×ˢ 𝓝 0, P nx.1 nx.2)
    {A : ℝ →L[ℝ] ℝ} {B : E ≃L[ℝ] E}
    (hA : ‖A‖ < 1) (hB : ‖B.symm.toContinuousLinearMap‖ < 1)
    (hf' : fderiv ℝ f₀ 0 = A.prodMap B.toContinuousLinearMap)
    (hm' : fderiv ℝ m₀ 0 = ContinuousLinearMap.fst ℝ ℝ E)
    (massive : Bool) :
    ∀ᶠ N in atTop, ∃ v : ℕ → ℝ × E,
      Tendsto v atTop (𝓝 0) ∧
      (∀ n, f (n + N) (v n) = v (n + 1)) ∧
      (∀ n, P (n + N) (v n)) ∧
      if massive then 0 < m N (v 0) else m N (v 0) = 0 := by
  obtain ⟨ε, hε, H⟩ := Crease.Stable.bounded_orbits A B hA hB
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hfd, hmd, hpd⟩ :=
    (hpos.and <| (small hf hf₀ hf' hε).and <|
      (small hm hm₀ hm' (show 0 < 1 / 4 by norm_num)).and (small_ball hp)).exists
  filter_upwards [eventually_forall_ge_atTop.2 hfd, hmd,
    eventually_forall_ge_atTop.2 hpd] with N hfn hmn hpn
  have hz := hf.tendsto_apply tendsto_const_nhds
  rw [hf₀] at hz
  obtain ⟨v, hv, cv⟩ := H δ hδ (fun n => f (n + N))
    (fun n => (hfn (n + N) (Nat.le_add_left _ _)).2.2)
    (fun n => (hfn (n + N) (Nat.le_add_left _ _)).2.1)
    (hz.comp (tendsto_add_atTop_nat N))
  have herr (x) (hx : ‖x‖ ≤ δ) : |m N x - x.1| < δ := by
    have hx' := hmn.2.2 0 (by simpa only [norm_zero] using hδ.le) x hx
    rw [sub_zero, sub_right_comm] at hx'
    have hlt := (norm_sub_norm_le (m N x - x.1) (m N 0)).trans hx'
    change ‖m N x - x.1‖ < _
    linarith only [hlt, hmn.2.1, hx, hδ]
  obtain ⟨t, ht, hz'⟩ := marker_transversality hδ
    (fun t ht => ⟨(hv t ht).1, (hv t ht).2.1 0⟩) cv hmn.1 herr massive
  obtain ⟨_, hvd, hvf, hvt⟩ := hv t ht
  exact ⟨v t, hvt, fun n => (hvf n).symm, fun n =>
    hpn (n + N) (Nat.le_add_left _ _) _ (mem_closedBall_zero_iff.mpr (hvd n)), hz'⟩

/-- Through a repeller in slope variables we shoot not just the singular null geodesic,
but a neighboring timelike one tracking it on all fixed windows. Here `massive` selects
which point; `m` is a signed square-speed marker and `P` codes admissibility, e.g. staying
in the chamber for a whole period. -/
public theorem shot
    {f : ℕ → X → X} {f₀ : X → X} {x : X}
    {m : ℕ → X → ℝ} {m₀ : X → ℝ} {P : ℕ → X → Prop}
    (hf : TendsCAt 1 atTop f f₀ x) (hm : TendsCAt 1 atTop m m₀ x)
    (hf₀ : f₀ x = x) (hm₀ : m₀ x = 0)
    (hp : ∀ᶠ ny : ℕ × X in atTop ×ˢ 𝓝 x, P ny.1 ny.2)
    (e : (ℝ × E) ≃L[ℝ] X) {A : ℝ →L[ℝ] ℝ} {B : E ≃L[ℝ] E}
    (hA : ‖A‖ < 1) (hB : ‖B.symm.toContinuousLinearMap‖ < 1)
    (hf' : ∀ v, fderiv ℝ f₀ x (e v) = e (A v.1, B v.2))
    (hm' : ∀ v, fderiv ℝ m₀ x (e v) = v.1)
    (massive : Bool) :
    ∀ᶠ N in atTop, ∃ v : ℕ → X,
      Tendsto v atTop (𝓝 x) ∧
      (∀ n ≥ N, f n (v n) = v (n + 1)) ∧
      (∀ n ≥ N, P n (v n)) ∧
      if massive then 0 < m N (v N) else m N (v N) = 0 := by
  -- Center, conjugate the return and pull back the marker.
  let i (v) := x + e v
  let j (y : X) := e.symm y - e.symm x
  have hi₀ : i 0 = x := by simp only [i, map_zero, add_zero]
  have hi : TendsCAt 1 (atTop (α := ℕ)) (fun _ => i) i 0 :=
    (contDiffAt_const.add e.contDiff.contDiffAt).tendsCAt
  have hi' : HasFDerivAt i (e : _ →L[ℝ] X) 0 :=
    e.hasFDerivAt.const_add x
  have hj : ∀ y, TendsCAt 1 (atTop (α := ℕ)) (fun _ => j) j y :=
    fun _ => (e.symm.contDiff.contDiffAt.sub contDiffAt_const).tendsCAt
  have hj' (y) : HasFDerivAt j (e.symm : X →L[ℝ] _) y :=
    e.symm.hasFDerivAt.sub_const _
  have hij (y) : i (j y) = y := by
    simp only [i, j, map_sub, e.apply_symm_apply, add_sub_cancel]
  have hFi : TendsCAt 1 atTop f f₀ (i 0) := hi₀.symm ▸ hf
  have hMi : TendsCAt 1 atTop m m₀ (i 0) := hi₀.symm ▸ hm
  have hF := (hi.andThen hFi).andThen (hj _)
  have hM := hi.andThen hMi
  have ht : Tendsto i (𝓝 0) (𝓝 x) := by simpa only [hi₀] using hi'.continuousAt.tendsto
  have hP : ∀ᶠ nv : ℕ × (ℝ × E) in atTop ×ˢ 𝓝 0, P nv.1 (i nv.2) := by
    exact (tendsto_id.prodMap ht).eventually hp
  have hF₀ : j (f₀ (i 0)) = 0 := by rw [hi₀, hf₀]; exact sub_self _
  have hM₀ : m₀ (i 0) = 0 := by rw [hi₀, hm₀]
  have hF' : fderiv ℝ (fun v => j (f₀ (i v))) 0 = A.prodMap B.toContinuousLinearMap := by
    have hd := (hFi.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    refine ((hj' _).comp 0 (hd.comp 0 hi')).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change e.symm (fderiv ℝ f₀ (i 0) (e v)) = _
    rw [hi₀, hf', e.symm_apply_apply]
    rfl
  have hM' : fderiv ℝ (fun v => m₀ (i v)) 0 = ContinuousLinearMap.fst ℝ ℝ E := by
    have hd := (hMi.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    refine (hd.comp 0 hi').fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ m₀ (i 0) (e v) = v.1
    rw [hi₀, hm']
  have H := shot_block hF hM hF₀ hM₀ (P := fun n v => P n (i v)) hP hA hB hF' hM' massive
  filter_upwards [H] with N hN
  obtain ⟨v, hvt, hvf, hvp, hvm⟩ := hN
  refine ⟨fun n => i (v (n - N)), ht.comp (hvt.comp (tendsto_sub_atTop_nat N)), ?_, ?_, ?_⟩
  · intro n hn
    have he := congrArg i (hvf (n - N))
    rw [hij, Nat.sub_add_cancel hn] at he
    simpa only [Nat.succ_sub hn] using he
  · intro n hn
    simpa only [Nat.sub_add_cancel hn] using hvp (n - N)
  · simpa only [Nat.sub_self] using hvm

end Emitter
end

/-! ## Affine normalization -/

section
namespace Slope

namespace AffProof

open MeasureTheory intervalIntegral

variable [API] {g : V 4 → Mat 4 4} {s t u : ℝ} {z : Z}

lemma primitive {f : ℝ → ℝ} (hf : ContinuousOn f ((evol g).life s z))
    (ht : Lives g s z t) :
    HasDerivAt (fun v => ∫ r in s..v, f r) (f t) t := by
  have ho := (evol_good g).isOpen_life s z
  exact integral_hasDerivAt_right (hf.mono ((evol_good g).uIcc_life ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter ho t ht) (hf.continuousAt (ho.mem_nhds ht))

lemma primitive_add {f k : ℝ → ℝ} (hf : ContinuousOn f ((evol g).life s z))
    (ht : Lives g s z t) (hu : Lives g s z u) (heq : ∀ v, Lives g s z v → f v = k v) :
    ∫ v in s..u, f v = (∫ v in s..t, f v) + ∫ v in t..u, k v := by
  have sub : uIcc t u ⊆ (evol g).life s z :=
    ((evol_good g).isPreconnected_life s z).ordConnected.uIcc_subset ht hu
  have he : EqOn f k (uIcc t u) := fun _ hv => heq _ (sub hv)
  rw [← integral_congr he]
  exact (integral_add_adjacent_intervals
    (hf.mono ((evol_good g).uIcc_life ht)).intervalIntegrable (hf.mono sub).intervalIntegrable).symm

lemma qc : ContinuousOn (fun v => q g v (flow g s z v)) ((evol g).life s z) :=
  fun _ h => ((contDiffAt_q (k := 1) (Lives.finish h)).continuousAt.comp
    (f := fun v => (v, flow g s z v))
    (continuousAt_id.prodMk (Lives.deriv h).continuousAt)).continuousWithinAt

lemma theta_deriv (h : Lives g s z t) :
    HasDerivAt (theta g s z) (theta g s z t * q g t (flow g s z t)) t :=
  (primitive qc h).exp

lemma theta_cont : ContinuousOn (theta g s z) ((evol g).life s z) :=
  fun _ h => (theta_deriv h).continuousAt.continuousWithinAt

lemma aff_deriv (h : Lives g s z t) : HasDerivAt (aff g s z) (theta g s z t) t :=
  primitive theta_cont h

lemma theta_comp (ht : Lives g s z t) (hu : Lives g s z u) :
    theta g s z u = theta g s z t * theta g t (flow g s z t) u := by
  rw [theta, theta, theta, ← Real.exp_add]
  exact congrArg _ (primitive_add qc ht hu fun v hv =>
    congrArg _ ((evol_good g).flow_flow ht hv).symm)

lemma aff_comp (ht : Lives g s z t) (hu : Lives g s z u) :
    aff g s z u = aff g s z t + theta g s z t * aff g t (flow g s z t) u := by
  rw [aff, aff, aff, ← intervalIntegral.integral_const_mul]
  exact primitive_add theta_cont ht hu fun _ hv => theta_comp ht hv

lemma aff_pos (h : Lives g s z t) (hst : s < t) : 0 < aff g s z t := by
  refine integral_pos hst (theta_cont.mono ?_) (fun _ _ => (theta_pos ..).le)
    ⟨s, ⟨le_rfl, hst.le⟩, theta_pos ..⟩
  simpa only [uIcc_of_le hst.le] using (evol_good g).uIcc_life h

lemma b_flow (h : Lives g s z t) :
    b g t (flow g s z t) = b g s z * theta g s z t ^ 2 := by
  let f (v : ℝ) := b g v (flow g s z v) / theta g s z v ^ 2
  have hpos (v : ℝ) : theta g s z v ^ 2 ≠ 0 := pow_ne_zero _ (theta_pos ..).ne'
  have hd (v) (hv : v ∈ uIcc s t) : HasDerivAt f ((fun _ : ℝ => (0 : ℝ)) v) v := by
    have hl := (evol_good g).uIcc_life h hv
    refine ((API.deriv_b hl).div ((theta_deriv hl).pow 2) (hpos v)).congr_deriv ?_
    rw [Pi.pow_apply]
    ring
  have he := integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  have hs : f s = b g s z := by
    simp only [f, flow, theta_refl, Evolution.flow_self, one_pow, div_one]
  exact (div_eq_iff (hpos t)).mp ((sub_eq_zero.mp he.symm).trans hs)

variable {a L : ℝ}

lemma theta_window (hL : L ≠ 0) :
    theta (Coord.window g a L) s z t = theta g (a + s) z (a + t) := by
  rw [theta, theta, ← integral_comp_add_left]
  apply congrArg
  apply integral_congr
  intro v _
  dsimp only
  rw [q_window hL, flow_window hL]

lemma aff_window (hL : L ≠ 0) :
    aff (Coord.window g a L) s z t = aff g (a + s) z (a + t) := by
  rw [aff, aff, ← integral_comp_add_left]
  exact integral_congr (fun _ _ => theta_window hL)

-- The integral defining affine time preserves C¹ convergence on rays.

omit [API] in
private lemma integrated {ι : Type} {l : Filter ι}
    {p : ι → ℝ → Z → ℝ → ℝ} {p₀ : ℝ → Z → ℝ → ℝ}
    (hp : ∀ v ∈ uIcc s t,
      TendsCAt 1 l (fun i x => p i x.1 x.2.1 x.2.2) (fun x => p₀ x.1 x.2.1 x.2.2) (s, z, v)) :
    TendsCAt 1 l (fun i x => ∫ v in x.1..x.2.2, p i x.1 x.2.1 v)
      (fun x => ∫ v in x.1..x.2.2, p₀ x.1 x.2.1 v) (s, z, t) := by
  refine TendsCAt.integral (n := 1)
    (r := fun i x => p i x.1.1 x.1.2.1 x.2)
    (r₀ := fun x => p₀ x.1.1 x.1.2.1 x.2)
    contDiffAt_fst.tendsCAt contDiffAt_snd.snd.tendsCAt ?_ (by simp)
  intro v hv
  exact (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)).tendsCAt.andThen
    (x := ((s, z, t), v)) (hp v hv)

lemma tendsCAt_theta {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4}
    (h : Lives g s z t) (ha : Along 2 l f g s z t) :
    TendsCAt 1 l (fun i x => theta (f i) x.1 x.2.1 x.2.2)
      (fun x => theta g x.1 x.2.1 x.2.2) (s, z, t) := by
  refine (integrated (p := fun i s z v => q (f i) v (flow (f i) s z v))
    (p₀ := fun s z v => q g v (flow g s z v)) ?_).andThen
      Real.contDiff_exp.contDiffAt.tendsCAt
  intro v hv
  have H := (h.sub hv).tendsCAt (ha.sub hv)
  exact (contDiffAt_snd.snd.tendsCAt.prodMk H).andThen (tendsCAt_q (k := 1) (ha v hv))

public theorem makeAffAPI : AffAPI where
  theta_deriv := theta_deriv
  aff_deriv := aff_deriv
  theta_comp := theta_comp
  aff_comp := aff_comp
  b_flow := b_flow
  aff_pos := aff_pos
  theta_window := theta_window
  aff_window := aff_window
  tendsCAt_theta := tendsCAt_theta
  tendsCAt_aff h ha := integrated
    (p := fun _ => theta _) (p₀ := theta _)
    (fun _ hv => tendsCAt_theta (h.sub hv) (ha.sub hv))

end AffProof

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Slope.AffProof.makeAffAPI

end Slope
end

/-! ## Shooting through infinitely many windows -/

namespace Emitter
open Slope

public lemma concat_windows [Slope.API] {g : V 4 → Mat 4 4}
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {N : ℕ} {D : Set (V 3)} {v : ℕ → Z}
    (hf : ∀ n ≥ N, flow g (a n) (v n) (a (n + 1)) = v (n + 1))
    (hs : ∀ n ≥ N, Stays g (a n) (v n) (a (n + 1)) D) :
    (∀ t ≥ a N, Stays g (a N) (v N) t D) ∧
      (∀ n ≥ N, flow g (a N) (v N) (a n) = v n) := by
  have hall (n) (hn : N ≤ n) :
      Stays g (a N) (v N) (a n) D ∧ flow g (a N) (v N) (a n) = v n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨(hs N le_rfl).sub left_mem_uIcc, flow_self ..⟩
    | succ n hn ih =>
      have h' := ih.1.trans (ih.2.symm ▸ hs n hn)
      exact ⟨h', by rw [← ih.1.lives.flow_flow h'.lives, ih.2, hf n hn]⟩
  refine ⟨fun t ht => ?_, fun n hn => (hall n hn).2⟩
  obtain ⟨n, hn, hnt⟩ :=
    ((eventually_ge_atTop N).and (ha.eventually (eventually_ge_atTop t))).exists
  exact (hall n hn).1.sub (mem_uIcc_of_le ht hnt)

private lemma final_shift {a : ℕ → ℝ} {r s : ℝ} {l : ℝ → ℝ}
    (ha : Tendsto a atTop atTop) (hl : MonotoneOn l (Ici s))
    (h : Ratio (fun n => l (a (n + 1)) - l (a n)) r) (hr : r < 1) :
    ∃ c, Ratio (fun n => -(l (a n) - c)) r ∧
      (∀ t ∈ Ici s, l t - c < 0) ∧
      Tendsto (fun t => l t - c) atTop (𝓝[<] 0) := by
  obtain ⟨c, hc⟩ := Ratio.exists_ratio_of_diff (f := fun n => l (a n)) h hr
  have hneg : ∀ t ∈ Ici s, l t - c < 0 := by
    intro t ht
    obtain ⟨n, hn, hp⟩ := ((ha.eventually (eventually_ge_atTop t)).and hc.pos).exists
    exact sub_neg.mpr ((hl ht (mem_Ici.mpr (le_trans ht hn)) hn).trans_lt (sub_pos.mp hp))
  refine ⟨c, by simpa only [neg_sub] using hc, hneg, ?_⟩
  have hev : ∀ᶠ t in atTop, l t - c < 0 :=
    (eventually_ge_atTop s).mono hneg
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, fun b hb =>
    hev.mono fun t ht => ht.trans hb⟩, hev⟩
  intro b hb
  obtain ⟨n, hn, hn'⟩ := ((ha.eventually (eventually_ge_atTop s)).and
    ((hc.tendsto_zero hr).eventually (gt_mem_nhds (neg_pos.mpr hb)))).exists
  filter_upwards [eventually_ge_atTop (a n)] with t ht
  linarith only [hn', hl hn (hn.trans ht) ht]

-- Window limits suffice to control the entire affine parametrization.

private lemma speed_estimates {a : ℕ → ℝ} {P s : ℝ} {w l θ φ : ℝ → ℝ}
    (ha : Tendsto a atTop atTop) (hP : ∀ n, a (n + 1) = a n + P)
    (hl : MonotoneOn l (Ici s)) (hw : ∀ t, 0 < w t)
    (hθ : ∀ t, 0 < θ t) (hθP : θ P < 1) (hφP : 0 < φ P)
    (hlim : ∀ t ∈ uIcc 0 P,
      Tendsto (fun p : ℕ × ℝ => w (a p.1 + p.2) / w (a p.1)) (atTop ×ˢ 𝓝 t) (𝓝 (θ t)) ∧
      Tendsto (fun p : ℕ × ℝ => (l (a p.1 + p.2) - l (a p.1)) / w (a p.1))
        (atTop ×ˢ 𝓝 t) (𝓝 (φ t))) :
    Ratio (fun n => w (a n)) (θ P) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t ∈ uIcc 0 P, w (a n) ≤ C * w (a n + t)) ∧
    ∃ c, Ratio (fun n => -(l (a n) - c)) (θ P) ∧
      (∀ t ∈ Ici s, l t - c < 0) ∧
      Tendsto (fun t => l t - c) atTop (𝓝[<] 0) := by
  have hconstant : Tendsto (fun n : ℕ => (n, P)) atTop (atTop ×ˢ 𝓝 P) :=
    tendsto_id.prodMk tendsto_const_nhds
  obtain ⟨hwP, hlP⟩ := hlim P right_mem_uIcc
  have hr : Ratio (fun n => w (a n)) (θ P) := by
    refine ⟨Eventually.of_forall (fun n => hw _), hθ P, ?_⟩
    simp only [hP]
    exact (hwP.comp hconstant :)
  refine ⟨hr, ?_, final_shift ha hl ?_ hθP⟩
  · have hb : ∃ b, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝ˢ (uIcc 0 P),
        (w (a p.1 + p.2) / w (a p.1))⁻¹ ≤ b := by
      refine isCompact_uIcc.exists_uniform_le (fun t ht => ?_)
      exact ⟨_, ((hlim t ht).1.inv₀ (hθ t).ne').eventually
        (ge_mem_nhds (lt_add_one _))⟩
    obtain ⟨b, hb⟩ := hb
    simp_rw [inv_div] at hb
    refine ⟨max b 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
    filter_upwards [hb.all_of_nhdsSet] with n hn
    intro t ht
    exact (div_le_iff₀ (hw _)).mp ((hn t ht).trans (le_max_left ..))
  · simpa only [Function.comp_def, hP, div_mul_cancel₀ _ (hw _).ne', one_mul] using
      (Ratio.of_tendsto hφP (hlP.comp hconstant)).mul hr

variable [Slope.API] {p : Profile} {s : Station p} {g : MatField} {ρ : ℝ} (hg : GoodBasic p s g ρ)
include hg

public lemma window_limits [AffAPI] {r c : ℝ} {z : Z} (hc : 0 < c)
    (hl : ∀ t ≥ r, Lives g r z t)
    (hseam : Tendsto (fun n => flow g r z (p.a n)) atTop (𝓝 s.z)) :
    let w t := c * theta g r z t
    let l t := c * aff g r z t
    ∀ u ∈ uIcc 0 p.P,
      Tendsto (fun x : ℕ × ℝ => flow g r z (p.a x.1 + x.2)) (atTop ×ˢ 𝓝 u) (𝓝 (s.red u)) ∧
      Tendsto (fun x : ℕ × ℝ => w (p.a x.1 + x.2) / w (p.a x.1))
        (atTop ×ˢ 𝓝 u) (𝓝 (theta s.g 0 s.z u)) ∧
      Tendsto (fun x : ℕ × ℝ => (l (p.a x.1 + x.2) - l (p.a x.1)) / w (p.a x.1))
        (atTop ×ˢ 𝓝 u) (𝓝 (aff s.g 0 s.z u)) := by
  intro w l u hu
  let m := (atTop (α := ℕ)) ×ˢ 𝓝 u
  have hn : Tendsto Prod.fst m atTop := tendsto_fst
  have ht : Tendsto Prod.snd m (𝓝 u) := tendsto_snd
  have ha := hg.a_tendsto.comp hn
  have hev : ∀ᶠ x in m, Lives g r z (p.a x.1) ∧ Lives g r z (p.a x.1 + x.2) :=
    (ha.eventually (eventually_atTop.2 ⟨r, hl⟩)).and
      ((ha.atTop_add ht).eventually (eventually_atTop.2 ⟨r, hl⟩))
  have hred := hg.stays.lives.sub hu
  have hal := ((hg.stays.along hg.conv).sub hu).reindex hn
  have hz : Tendsto (fun x => flow g r z (p.a x.1)) m (𝓝 s.z) := hseam.comp hn
  have hf := hred.tendsto_flow hal tendsto_const_nhds hz ht
  have hw := hred.tendsto_theta hal tendsto_const_nhds hz ht
  have hl := hred.tendsto_aff hal tendsto_const_nhds hz ht
  refine ⟨hf.congr' ?_, hw.congr' ?_, hl.congr' ?_⟩ <;>
    filter_upwards [hev] with x hx
  · rw [hg.flow_window, hx.1.flow_flow hx.2]
  · rw [Station.window, theta_window (hg.scale _).ne', add_zero]
    dsimp only [w]
    rw [hx.1.theta_comp hx.2, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_pos hc (theta_pos ..)).ne']
  · rw [Station.window, aff_window (hg.scale _).ne', add_zero]
    dsimp only [l, w]
    rw [hx.1.aff_comp hx.2, mul_add, add_sub_cancel_left, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_pos hc (theta_pos ..)).ne']

private lemma seed (massive : Bool) (r₀ : ℝ) :
    ∃ r ≥ r₀, ∃ z : Z, ∃ c : ℝ, 0 < c ∧
      b g r z = (if massive then c ^ 2 else 0) ∧
      (∀ t ≥ r, Stays g r z t p.D) ∧
      Tendsto (fun n => flow g r z (p.a n)) atTop (𝓝 s.z) := by
  have hf : TendsCAt 1 atTop (p.step g) s.step s.z :=
    hg.tends_step hg.stays
  have hm : TendsCAt 1 atTop (fun n => b (s.window g n) 0) (b s.g 0) s.z := by
    have h := (hg.stays.along hg.conv) 0 left_mem_uIcc
    rw [flow_self] at h
    exact (contDiffAt_const.prodMk contDiffAt_id).tendsCAt.andThen
      ((tendsCAt_b h).of_le (by decide))
  have hp : ∀ᶠ x : ℕ × Z in atTop ×ˢ 𝓝 s.z,
      Stays g (p.a x.1) x.2 (p.a (x.1 + 1)) p.D := by
    have h := hg.stay.eventually_stays isOpen_interior (hg.stays.along hg.conv)
    have ht : Tendsto (fun x : ℕ × Z => (x.1, 0, x.2, p.P))
        (atTop ×ˢ 𝓝 s.z) (atTop ×ˢ 𝓝 ((0 : ℝ), s.z, p.P)) :=
      tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds
        (tendsto_snd.prodMk_nhds tendsto_const_nhds))
    filter_upwards [ht.eventually h] with x hx
    exact (hg.stays_window ..).mp (hx.mono interior_subset)
  obtain ⟨e, A, B, hA, hB, hf', hm'⟩ := hg.hyperbolic
  have hshot := shot hf hm hg.fixed hg.null
    (P := fun n z => Stays g (p.a n) z (p.a (n + 1)) p.D) hp e hA hB hf' hm' massive
  obtain ⟨N, hN, v, hv, hvf, hvp, hvm⟩ :=
    ((hg.a_tendsto.eventually (eventually_ge_atTop r₀)).and hshot).exists
  rw [Station.window, b_window, add_zero] at hvm
  have hpos := inv_pos.mpr (pow_pos (hg.scale N) 2)
  obtain ⟨c, hc, hb⟩ : ∃ c, 0 < c ∧ b g (p.a N) (v N) = if massive then c ^ 2 else 0 := by
    cases massive
    · exact ⟨1, zero_lt_one, (mul_eq_zero.mp hvm).resolve_left hpos.ne'⟩
    · have hb := pos_of_mul_pos_right hvm hpos.le
      exact ⟨_, Real.sqrt_pos.mpr hb, (Real.sq_sqrt hb.le).symm⟩
  obtain ⟨hstay, hflow⟩ := concat_windows hg.a_tendsto hvf hvp
  exact ⟨p.a N, hN, v N, c, hc, hb, hstay,
    hv.congr' ((eventually_ge_atTop N).mono fun n hn => (hflow n hn).symm)⟩

/-- Any tracking seed gives the full track after clock adjustment. -/
public theorem track_of_seed [AffAPI] [GeoAPI] {massive : Bool} {r c : ℝ} {z : Z}
    (hc : 0 < c) (hb : b g r z = (if massive then c ^ 2 else 0))
    (hstay : ∀ t ≥ r, Stays g r z t p.D)
    (hseam : Tendsto (fun n => flow g r z (p.a n)) atTop (𝓝 s.z)) :
    ∃ d : ℝ, Tracks p s g massive
      ⟨r, flow g r z, fun t => c * aff g r z t - d, fun t => c * theta g r z t⟩ := by
  have hl : ∀ t ≥ r, Lives g r z t := fun t ht => (hstay t ht).lives
  have hlim := window_limits hg hc hl hseam
  let w t := c * theta g r z t
  let l t := c * aff g r z t
  have hw : ∀ t, 0 < w t := fun _ => mul_pos hc (theta_pos ..)
  have hm : MonotoneOn l (Ici r) := by
    intro t ht u hu htu
    rcases htu.eq_or_lt with rfl | hlt
    · exact le_rfl
    unfold l
    rw [(hl t ht).aff_comp (hl u hu)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_pos (theta_pos ..) (((hl t ht).move (hl u hu)).aff_pos hlt)).le) hc.le
  obtain ⟨hwr, hwC, d, hdr, hdneg, hdlim⟩ :=
    speed_estimates hg.a_tendsto p.a_succ hm hw (theta_pos s.g 0 s.z)
      hg.theta_lt (hg.stays.lives.aff_pos hg.period) (fun u hu => (hlim u hu).2)
  have hd : ∀ t ≥ r, HasDerivAt (fun t => l t - d) (w t) t :=
    fun t ht => ((hl t ht).aff_deriv.const_mul c).sub_const d
  refine ⟨d, {
    lives a ha t ht := (hl a ha).move (hl t ht)
    flow_eq a ha t ht := (hl a ha).flow_flow (hl t ht)
    mem t ht := (hstay t ht).finish
    deriv := hd
    speed_pos t _ := hw t
    norm := ?_
    param_neg := hdneg
    limit := hdlim
    geo := ?_
    track t ht := (hlim t ht).1
    track_seam := hseam
    remaining_ratio := hdr
    speed_ratio := hwr
    speed_track := hwC }⟩
  · intro t ht
    change b g t (flow g r z t) = if massive then w t ^ 2 else 0
    rw [(hl t ht).b_flow, hb]
    split
    · exact (mul_pow ..).symm
    · exact zero_mul _
  · exact toGeo isPreconnected_Ici hl (fun t ht => (hd t ht).hasDerivWithinAt) hc

omit hg in
public theorem makeShootAPI [AffAPI] [GeoAPI] : ShootAPI where
  exists_tracks hg massive r₀ := by
    obtain ⟨r, hr, z, c, hc, hb, hstay, hseam⟩ := seed hg massive r₀
    obtain ⟨d, hd⟩ := track_of_seed hg hc hb hstay hseam
    exact ⟨_, hd, hr⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.makeShootAPI

end Emitter

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
