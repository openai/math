module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI

import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Interior
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.Harmonic.SolidHarmonic.Kelvin
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cylinder test frames (Paper III RI.h)

Two lists are shown unisolvent on the (whole) infinite cylinder.
Then we sample finite square frames, giving unit-cost matrices in Col.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped Analysis.NormEstimates.FastNormed FastVector FastRealJet

/-!
## The cylinder test for joint rank

III RI.h.1. A harmonic gradient vanishing along the cylinder
has Jacobian zero there by symmetry and trace. Repeating,
all derivatives vanish there; use analytic continuation.
Finally separate regular from singular by decay.
-/

namespace PressureFeedback.Moments.Cylinder
open Filter Bornology Set
open scoped Topology ContDiff

def point (θ z : ℝ) : R3 :=
  Real.cos θ • unitVec 0 + Real.sin θ • unitVec 1 + z • unitVec 2

theorem point_ne (θ z : ℝ) : point θ z ≠ 0 := by
  intro h
  have a := congrArg (fun v : R3 => v 0) h
  have b := congrArg (fun v : R3 => v 1) h
  simp [point, unitVec_apply] at a b
  simpa [a, b] using Real.sin_sq_add_cos_sq θ

variable {u : R3 → R3}

theorem symmetric {x : R3} (p : IsPotentialAt u x) (i j : Fin 3) :
    partialDeriv i u x j = partialDeriv j u x i := by
  nth_rw 1 [← jacobian_unitVec, ← curl_eq_zero_iff.mp p.curl_zero]
  rw [transp_apply, dot_unitVec_left, jacobian_unitVec]

private theorem plane {a b c s : ℝ} (h : s ^ 2 + c ^ 2 = 1)
    (h₁ : -s * a + c * b = 0) (h₂ : -s * b + c * (-a) = 0) : a = 0 ∧ b = 0 := by
  constructor
  · linear_combination -a * h - s * h₁ - c * h₂
  · linear_combination -b * h + c * h₁ - s * h₂

private theorem normal (h : IsPotentialOn u {0}ᶜ) (hz : ∀ θ z, u (point θ z) = 0)
    (i : Fin 3) (θ z : ℝ) : partialDeriv i u (point θ z) = 0 := by
  let x := point θ z
  have p : IsPotentialAt u x := h x (point_ne θ z)
  have d := (p.cd2.differentiableAt (by simp)).hasFDerivAt
  have ax : partialDeriv 2 u x = 0 := by
    have dz : HasDerivAt (point θ) (unitVec 2) z := hasDerivAt_add_smul ..
    have := d.comp_hasDerivAt z dz
    rw [show u ∘ point θ = fun _ => 0 from funext (hz θ)] at this
    exact this.unique (hasDerivAt_const ..)
  have cir : -Real.sin θ • partialDeriv 0 u x + Real.cos θ • partialDeriv 1 u x = 0 := by
    have dc : HasDerivAt (point · z) (-Real.sin θ • unitVec 0 + Real.cos θ • unitVec 1) θ :=
      (((Real.hasDerivAt_cos θ).smul_const (unitVec 0 : R3)).add
        ((Real.hasDerivAt_sin θ).smul_const (unitVec 1 : R3))).add_const _
    have := d.comp_hasDerivAt θ dc
    rw [show u ∘ (point · z) = fun _ => 0 from funext fun _ => hz _ _, map_add,
      map_smul, map_smul] at this
    exact this.unique (hasDerivAt_const ..)
  have tr : partialDeriv 1 u x 1 = -partialDeriv 0 u x 0 := by
    have := p.coordDivergence_zero
    rw [coordDivergence, Fin.sum_univ_three, ax] at this
    exact eq_neg_of_add_eq_zero_right (by simpa using this)
  have hcir (j) : -Real.sin θ * partialDeriv 0 u x j + Real.cos θ * partialDeriv 1 u x j = 0 := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] using
      congrArg (fun v : R3 => v j) cir
  obtain ⟨a, b⟩ := plane (Real.sin_sq_add_cos_sq θ) (hcir 0)
    (by rw [symmetric p 1 0, ← tr]; exact hcir 1)
  change partialDeriv i u x = 0
  have zax (j) : partialDeriv j u x 2 = 0 := by rw [symmetric p, ax]; rfl
  have b' : partialDeriv 0 u x 1 = 0 := (symmetric p ..).trans b
  ext j
  fin_cases i <;> fin_cases j <;> simp [tr, a, b, b', zax, ax]

private theorem near {x : R3} (h : AnalyticAt ℝ u x)
    (hz : ∀ n, iteratedFDeriv ℝ n u x = 0) : u =ᶠ[𝓝 x] 0 := by
  obtain ⟨p, r, hp⟩ := h
  have ht : Tendsto (· - x) (𝓝 x) (𝓝 0) := by rw [← sub_self x]; exact tendsto_id.sub_const x
  filter_upwards [ht.eventually (Metric.eball_mem_nhds _ hp.r_pos)] with y hy
  have hs := hp.hasSum_iteratedFDeriv hy
  rw [add_sub_cancel] at hs
  exact hs.unique (by simp [hz])

theorem connected : IsPreconnected ({0}ᶜ : Set R3) := by
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected
  rw [← Module.finrank_eq_rank]
  norm_num [R3, V]

variable [HarmTheory]

private theorem pot_pd {x : R3} (p : IsPotentialAt u x) (i : Fin 3) :
    IsPotentialAt (partialDeriv i u) x where
  cd2 := (p.harm.partialDeriv_harm i).cd2
  curl_eq := by
    filter_upwards [p.eventually] with y hy
    have hz : curl u =ᶠ[𝓝 y] 0 := hy.curl_eq
    rw [← curl_op.partialDeriv_comm i hy.cd2, partialDeriv_eq_of_eventuallyEq hz]; simp
  coordDivergence_eq := by
    filter_upwards [p.eventually] with y hy
    have hz : coordDivergence u =ᶠ[𝓝 y] 0 := hy.coordDivergence_eq
    rw [← coordDivergence_op.partialDeriv_comm i hy.cd2, partialDeriv_eq_of_eventuallyEq hz]; simp

theorem continuation (h : IsPotentialOn u {0}ᶜ) (hz : ∀ θ z, u (point θ z) = 0) :
    EqOn u 0 {0}ᶜ := by
  have hp (l : List (Fin 3)) :
      IsPotentialOn (iteratedPartialDeriv l u)
        {0}ᶜ ∧ ∀ θ z, iteratedPartialDeriv l u (point θ z) = 0 := by
    induction l with
    | nil => exact ⟨h, hz⟩
    | cons i l ih => exact ⟨fun _ hy => pot_pd (ih.1 _ hy) i, normal ih.1 ih.2 i⟩
  have a : point 0 0 ∈ ({0}ᶜ : Set R3) := point_ne 0 0
  have ha := (h _ a).harm
  refine h.harm.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected a
    (near ha.analytic fun n => ?_)
  have := norm_iteratedFDeriv_le_sum_iteratedPartialDeriv n ha.contDiffAt
  rw [Finset.sum_eq_zero (fun l _ => by rw [(hp l).2, norm_zero])] at this
  exact norm_le_zero_iff.mp this

variable {m n : ℕ}

omit [HarmTheory] in
theorem outer_decay [HarmShift] (j : VJet n) : Tendsto j.outer (cobounded R3) (𝓝 0) := by
  apply (j.decays_outer.decay).trans_tendsto
  simpa using (tendsto_norm_cobounded_atTop (E := R3)).inv_tendsto_atTop.pow 3

omit [HarmTheory] in
theorem exterior [HarmFrame] (j : VJet n) (h : EqOn j.outer 0 {0}ᶜ) : j = 0 := by
  have e : EqOn j.outer 0 VJet.shell :=
    fun _ hx => h (norm_pos_iff.mp (zero_lt_one.trans_le hx.1))
  simpa [VJet.readOut_outer] using VJet.readOut_congr n e

theorem joint [HarmFrame] [HarmShift] (g : VJet m) (j : VJet n)
    (hz : ∀ θ z, g.eval (point θ z) + j.outer (point θ z) = 0) : g = 0 ∧ j = 0 := by
  have h := continuation (u := fun x => g.eval x + j.outer x)
    (fun x hx => (g.pot_eval _).add (j.pot_outer hx)) hz
  have hd : Tendsto g.eval (cobounded R3) (𝓝 0) := by
    have t := (outer_decay j).neg
    rw [neg_zero] at t
    apply t.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with x hx
    exact (eq_neg_of_add_eq_zero_left (h (norm_pos_iff.mp hx))).symm
  have he := IsHarmonicOn.zero_of_decay (fun x _ => (g.pot_eval x).harm) hd
  refine ⟨VJet.eval_injective _ (funext fun x => (congrFun he x).trans (map_zero _).symm),
    exterior _ ?_⟩
  intro x hx
  simpa only [he, Pi.zero_apply, zero_add] using h hx

end PressureFeedback.Moments.Cylinder

/-!
## Cylinder test for the mixed Hessian

Paper III RI.h.2. Use all real test points on the cylinder.
Like the paper, exploit uniqueness for exterior Neumann data; we
use the maximum principle with a quadratic barrier on a truncation
instead of the energy method. Apply to the axial velocity component.
-/

namespace PressureFeedback.Moments.Cylinder
open Filter Bornology Set
open scoped Topology RealInnerProductSpace

private def R (x : R3) : ℝ := x 0 ^ 2 + x 1 ^ 2

private theorem cont : Continuous R := by unfold R; fun_prop

private theorem coe_ne {x} (hx : 1 ≤ R x) : x ≠ 0 := by
  rintro rfl; norm_num [R] at hx

private theorem as_point {x} (hx : R x = 1) : ∃ θ z, x = point θ z := by
  let c : ℂ := ⟨x 0, x 1⟩
  have hn : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, show x _ ^ 2 + x _ ^ 2 = _ from hx,
      Real.sqrt_one]
  have ha : Real.cos c.arg = x 0 := by simpa [hn] using Complex.norm_mul_cos_arg c
  have hb : Real.sin c.arg = x 1 := by simpa [hn] using Complex.norm_mul_sin_arg c
  refine ⟨c.arg, x 2, ?_⟩
  rw [point, ha, hb]
  exact (by simpa only [Fin.sum_univ_three] using (sum_unitVec x).symm)

private theorem out (θ z t : ℝ) (ht : 0 < t) : 1 ≤ R (point θ z + t • point θ 0) := by
  calc
    _ ≤ (1 + t) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right ht.le)
    _ = _ := by
      simp [R, point, unitVec_apply]
      linear_combination -(1 + t) ^ 2 * Real.sin_sq_add_cos_sq θ

private theorem dot_normal (θ z : ℝ) : ⟪point θ z, point θ 0⟫ = 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, point, unitVec_apply, ← sq]

variable {f : R3 → ℝ}

private theorem boundary (h : IsHarmonicOn f {0}ᶜ)
    (hz : ∀ θ z, fderiv ℝ f (point θ z) (point θ 0) = 0)
    {δ : ℝ} (hδ : 0 < δ) {x : R3} (hx : R x = 1)
    (hm : ∀ᶠ y in 𝓝 x, 1 ≤ R y → f y + δ * ‖y‖ ^ 2 ≤ f x + δ * ‖x‖ ^ 2) : False := by
  obtain ⟨θ, z, rfl⟩ := as_point hx
  let S := {y | 1 ≤ R y}
  have hm : IsLocalMaxOn (fun y => f y + δ * ‖y‖ ^ 2) S (point θ z) :=
    eventually_nhdsWithin_iff.mpr hm
  have d := (h _ (point_ne θ z)).cd2.differentiableAt (by simp)
  have v : point θ 0 ∈ posTangentConeAt S (point θ z) :=
    mem_posTangentConeAt_of_frequently_mem
      (Eventually.frequently (eventually_mem_nhdsWithin.mono fun _ ht => out θ z _ ht))
  have e := hm.hasFDerivWithinAt_nonpos (d.hasFDerivAt.add
    ((hasStrictFDerivAt_norm_sq _).hasFDerivAt.const_mul δ)).hasFDerivWithinAt v
  simp [hz, dot_normal] at e
  linarith only [hδ, e]

open Metric

private theorem maximum (h : IsHarmonicOn f {0}ᶜ)
    (hz : ∀ θ z, fderiv ℝ f (point θ z) (point θ 0) = 0)
    (hd : Tendsto f (cobounded R3) (𝓝 0)) {x} (hx : 1 ≤ R x) : f x ≤ 0 := by
  by_contra! ha
  have he := hd.eventually (gt_mem_nhds (half_pos ha))
  rw [← comap_norm_atTop, eventually_comap] at he
  obtain ⟨r, hfar, hr⟩ := (he.and (eventually_gt_atTop ‖x‖)).exists
  let K := closedBall (0 : R3) r ∩ {y | 1 ≤ R y}
  have hk : IsCompact K :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const cont)
  have hx' : x ∈ K := ⟨mem_closedBall_zero_iff.mpr hr.le, hx⟩
  have hj : IsHarmonicOn f K := fun y hy => h y (coe_ne hy.2)
  refine (half_lt_self ha).not_ge (HarmProof.maximum_with hk
    (fun y hy => (hj y hy).cd2.continuousAt.continuousWithinAt)
    (fun y hy => hj y (interior_subset hy)) ?_ x hx')
  intro y hy δ hδ hm
  obtain ⟨hyb, hy'⟩ := hk.isClosed.closure_subset hy.1
  rcases (mem_closedBall_zero_iff.mp hyb).eq_or_lt with e | e
  · exact le_of_lt (hfar y e)
  have ball : ∀ᶠ z in 𝓝 y, z ∈ closedBall 0 r :=
    closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr e)
  rcases (show 1 ≤ R y from hy').eq_or_lt with eq | lt
  · exact False.elim (boundary h hz hδ eq.symm (ball.mono fun z zb hzr => hm ⟨zb, hzr⟩))
  · exact False.elim (hy.2 (mem_interior_iff_mem_nhds.mpr
      (ball.and (cont.continuousAt.eventually (le_mem_nhds lt)))))

variable {u : R3 → R3} [HarmTheory]

private theorem apply_max (h : IsPotentialOn u {0}ᶜ)
    (hd : Tendsto u (cobounded R3) (𝓝 0))
    (L : R3 →L[ℝ] ℝ) (hz : ∀ θ z, L (fderiv ℝ u (point θ z) (point θ 0)) = 0)
    {x} (hx : 1 ≤ R x) : L (u x) ≤ 0 := by
  refine maximum (f := L ∘ u) (fun y hy => (h y hy).harm.map L) ?_ ?_ hx
  · intro θ z
    have dh := (h _ (point_ne θ z)).cd2.differentiableAt (by simp)
    rw [(L.hasFDerivAt.comp _ dh.hasFDerivAt).fderiv]
    exact hz ..
  · simpa using (L.continuous.tendsto 0).comp hd

private theorem vanish (h : IsPotentialOn u {0}ᶜ)
    (hd : Tendsto u (cobounded R3) (𝓝 0))
    (hz : ∀ θ z, fderiv ℝ u (point θ z) (point θ 0) 2 = 0)
    {x} (hx : 1 < R x) : u x = 0 := by
  let L : R3 →L[ℝ] ℝ := PiLp.proj _ _ 2
  have hu {y} (hy : 1 ≤ R y) : L (u y) = 0 := by
    refine le_antisymm (apply_max h hd L hz hy) (neg_nonpos.mp (apply_max h hd (-L) ?_ hy))
    intro θ z
    exact neg_eq_zero.mpr (hz θ z)
  have hp {y} (hy : 1 < R y) : partialDeriv 2 u y = 0 := by
    have he : (fun z => L (u z)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [cont.continuousAt.eventually (le_mem_nhds hy)] with _ hz
      exact hu hz
    have p := h y (coe_ne hy.le)
    ext i
    rw [symmetric p]
    change L (partialDeriv i u y) = 0
    rw [← partialDeriv_clm i L (p.cd2.differentiableAt (by simp)), partialDeriv_eq_of_eventuallyEq he]
    simp
  let l := fun t : ℝ => x + t • unitVec 2
  have hder (t) : HasDerivAt (u ∘ l) 0 t := by
    have hy : 1 < R (l t) := by simpa [R, l, unitVec_apply]
    have hl : HasDerivAt l (unitVec 2) t := hasDerivAt_add_smul ..
    have p := h _ (coe_ne hy.le)
    rw [← hp hy]
    exact (p.cd2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
  have hi : Isometry l := isometry_iff_dist_eq.mpr fun a b => by
    simp [dist_eq_norm_sub, l, ← sub_smul, norm_smul]
  have ht := hi.antilipschitzWith.tendsto_cobounded
  have he := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
    (fun t => (hder t).deriv) 0
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hd.comp ht)
  exact Eventually.of_forall (by simpa [l] using he)

theorem mixed [HarmFrame] [HarmShift] {n : ℕ} (j : VJet n)
    (hz : ∀ θ z, fderiv ℝ j.outer (point θ z) (point θ 0) 2 = 0) : j = 0 := by
  have h : IsPotentialOn j.outer {0}ᶜ := fun x hx => j.pot_outer hx
  have hx : 1 < R ((2 : ℝ) • unitVec 0) := by norm_num [R, unitVec_apply]
  refine exterior j (h.harm.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    connected (coe_ne hx.le) ?_)
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact vanish h (outer_decay j) hz hy

end PressureFeedback.Moments.Cylinder

/-!
## Square calibration frames
-/

namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale]

open Module ColCoords

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [Scale] in
private theorem square (b : Basis ι ℝ E) (L : α → Dual ℝ E)
    (h : ∀ x, (∀ a, L a x = 0) → x = 0) :
    ∃ s : ι → α, (Matrix.of fun i j => L (s j) (b i)).det ≠ 0 := by
  let W := Submodule.span ℝ (range L)
  have hz : W.dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    rw [Submodule.mem_dualCoannihilator] at hx
    exact h x (fun a => hx _ (Submodule.subset_span ⟨_, rfl⟩))
  have hw : ⊤ ≤ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hz,
      Submodule.dualAnnihilator_bot]
  let c := Basis.ofSpan hw
  let d := c.reindex (c.indexEquiv b.dualBasis)
  have hr (j : ι) : d j ∈ range L := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hw ⟨_, rfl⟩
  choose s hs using hr
  refine ⟨s, ?_⟩
  have e : (Matrix.of fun i j => L (s j) (b i)) = b.dualBasis.toMatrix d := by
    ext i j
    rw [Matrix.of_apply, hs, Basis.toMatrix_apply, Basis.dualBasis_repr]
  rw [e]
  exact (b.dualBasis.isUnit_det d).ne_zero

structure Sound (M : Matrix ι ι 𝓡) : Prop where
  norm_le : ‖M‖ ≤ 1
  norm_det : ‖M.det‖ = 1

private theorem square_col (b : Basis ι ℝ E) (L : α → Dual ℝ E) (f : ι → α → 𝓡)
    (h : ∀ x, (∀ a, L a x = 0) → x = 0)
    (he : ∀ i a, Represents (fun _ => L a (b i)) (f i a)) :
    ∃ s : ι → α, Sound (Matrix.of fun i j => f i (s j)) := by
  obtain ⟨s, hs⟩ := square b L h
  let M := Matrix.of fun i j => L (s j) (b i)
  refine ⟨s, ?_⟩
  have hm : (Matrix.of fun i j => f i (s j)) = fixedHom.mapMatrix M := by
    ext i j; exact (he i (s j)).eq (represents_fixed _)
  rw [hm]
  refine ⟨(Matrix.norm_le_iff zero_le_one).mpr (fun i j => norm_fixed_le (M i j)), ?_⟩
  rw [← fixedHom.map_det]
  exact norm_fixed hs

abbrev Cyl := ℝ × ℝ
abbrev Cell := Cyl × Fin 3

def Cyl.point (a : Cyl) : AsymptoticVector3 := sample a.1 a.2
def Cyl.radial (a : Cyl) : AsymptoticVector3 := sample a.1 0

open Cylinder

private theorem point_coord (θ z : ℝ) (i : Fin 3) :
    sample θ z i = fixed (point θ z i) := by
  fin_cases i <;> simp [sample, point, unitVec_apply]

@[simp] theorem Cyl.norm_point (a : Cyl) : ‖a.point‖ = 1 := norm_sample ..
@[simp] theorem Cyl.norm_radial (a : Cyl) : ‖a.radial‖ = 1 := norm_sample ..

theorem Cyl.point_ne (a : Cyl) : a.point ≠ 0 :=
  norm_pos_iff.mp (by simp)

private theorem point_represents (θ z : ℝ) :
    Represents (fun _ => (point θ z).ofLp) (sample θ z) := by
  intro i
  rw [point_coord]
  exact represents_fixed _

abbrev CJ (n : ℕ) := Col (VJet n)
abbrev Key (n : ℕ) := Idx (VJet n)
abbrev PairKey (m n : ℕ) := Idx (VJet m × VJet n)
abbrev PairJet (m n : ℕ) := CJ m × CJ n

variable {m n : ℕ}

def pairUnit (i : PairKey m n) : PairJet m n :=
  (fixed (key i).1, fixed (key i).2)

theorem norm_pairUnit (i : PairKey m n) : ‖pairUnit i‖ ≤ 1 :=
  max_le (norm_fixed_le _) (norm_fixed_le _)

theorem pair_span (j : PairJet m n) : ∃ c : PairKey m n → 𝓡, ∑ i, c i • pairUnit i = j := by
  -- Identify product of Col spaces with Col of product; use the latter's fixed basis.
  obtain ⟨e, he⟩ := ModelNorm.equiv
    (self := (inferInstance : ModelNorm (PairJet m n) (fun _ => VJet m × VJet n)))
  have h (i : PairKey m n) : e (pairUnit i) = unit i := by
    refine Represents.eq ?_ (represents_fixed _)
    exact (he _ _).mp ⟨represents_fixed _, represents_fixed _⟩
  refine ⟨fun i => coord i (e j), e.injective ?_⟩
  simp only [map_sum, map_smul, h, sum_coord]

def jointField (j : PairJet m n) (x : AsymptoticVector3) :=
  VJet.ceval j.1 x + VJet.couter j.2 x

variable [HarmTheory] [HarmFrame] [HarmShift] [HarmCol]

theorem frame_joint (m n : ℕ) :
    ∃ s : PairKey m n → Cell,
      Sound (Matrix.of (fun i j => jointField (pairUnit i) (s j).1.point (s j).2)) := by
  let b := finBasis ℝ (VJet m × VJet n)
  let L (a : Cell) : Dual ℝ (VJet m × VJet n) :=
    let z := point a.1.1 a.1.2
    ((PiLp.proj _ _ a.2).comp ((VJet.evalL z).coprod (VJet.outerL z))).toLinearMap
  apply square_col b L (fun i a => jointField (pairUnit i) a.1.point a.2)
  · intro x hz
    obtain ⟨ha, hb⟩ := joint x.1 x.2 (fun θ z => by ext k; exact hz ((θ, z), k))
    exact Prod.ext ha hb
  · intro i a
    exact ((VJet.represents_ceval (represents_fixed _) (point_represents a.1.1 a.1.2)).add
      (VJet.represents_couter (represents_fixed _) (point_represents _ _) a.1.point_ne)) a.2

def mixedField (a : Cyl) (j : CJ n) :=
  (jacobianWithin univ (VJet.couter j) a.point *ᵥ a.radial) 2

theorem frame_mixed (n : ℕ) :
    ∃ s : Key n → Cyl, Sound (Matrix.of fun i j => mixedField (s j) (unit i)) := by
  let b := finBasis ℝ (VJet n)
  have hd (a : Cyl) (p : VJet n) :=
    (p.pot_outer (point_ne a.1 a.2)).cd2.differentiableAt (by simp)
  let L (a : Cyl) : Dual ℝ (VJet n) := {
    toFun := fun p => fderiv ℝ p.outer (point a.1 a.2) (point a.1 0) 2
    map_add' := by
      intro p q
      have h : VJet.outer (p + q) = p.outer + q.outer := funext fun _ => map_add _ _ _
      rw [h, fderiv_add (hd a p) (hd a q)]
      rfl
    map_smul' := by
      intro c p
      have h : VJet.outer (c • p) = c • p.outer := funext fun _ => map_smul _ _ _
      rw [h, fderiv_const_smul (hd a p)]
      rfl
  }
  apply square_col b L (fun i a => mixedField a (unit i))
  · intro p hz
    exact mixed p (fun θ z => hz (θ, z))
  · intro i a
    have h := (VJet.represents_jacobianWithin_couter (represents_fixed (b i))
      (point_represents a.1 a.2) a.point_ne).mulVec
      (point_represents a.1 0) 2
    change Represents (fun _ => fderiv ℝ (b i).outer (point a.1 a.2) (point a.1 0) 2) _
    simp_rw [fderiv_eq_sum_partialDeriv]
    refine h.congr (Filter.Eventually.of_forall fun _ => ?_)
    simp [Matrix.mulVec, dotProduct, mul_comm]

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
