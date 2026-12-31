module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PCover
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Plane as quotient of punctured torus; descending the modified cat map

Here we prove `projects` and `descend`, providing the quotient part
of the Plykin construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Plane

section ProjectionProof
/-!
## Sphere projection via the Weierstrass function

We realize the plane as a quotient of a punctured torus, with precise
local control at the puncture and the remaining corners.
-/

namespace WP
open PeriodPair

/-!
We use the Weierstrass function to present the torus modulo central
symmetry as a sphere. Here are facts ensuring there are no extra
identifications or critical points. Equal values of ℘ give equal
derivatives after possibly negating the argument, by its cubic relation.
Now compare germs by uniqueness for the differentiated ODE, then compare
poles by meromorphic continuation.
-/

variable (L : PeriodPair) {z w : ℂ}

lemma escape (hz : z ∈ L.lattice) : Tendsto (fun u ↦ ‖℘[L] u‖) (𝓝[≠] z) atTop := by
  apply tendsto_norm_atTop_iff_cobounded.mpr
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [L.order_weierstrassP _ hz]
  change ((-2 : ℤ) : WithTop ℤ) < (0 : WithTop ℤ)
  exact WithTop.coe_lt_coe.mpr (by decide)

lemma pole {g : ℂ → ℂ} (hg : Meromorphic g) (hc : ContinuousAt g 0) :
    ¬ ℘[L] =ᶠ[𝓝 z] g := by
  intro h
  have hm : MeromorphicOn (℘[L] - g) univ := fun u _ ↦ (L.meromorphic_weierstrassP u).sub (hg u)
  have ho : meromorphicOrderAt (℘[L] - g) 0 = ⊤ := by
    by_contra ho
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 0) (mem_univ z) ho (meromorphicOrderAt_eq_top_iff.mpr
        ((h.filter_mono nhdsWithin_le_nhds).mono (fun _ hu ↦ sub_eq_zero.mpr hu)))
  have h₀ : g =ᶠ[𝓝[≠] 0] ℘[L] :=
    (meromorphicOrderAt_eq_top_iff.mp ho).mono fun _ hu ↦ (sub_eq_zero.mp hu).symm
  exact not_tendsto_atTop_of_tendsto_nhds
    (hc.continuousWithinAt.tendsto.congr' h₀).norm (escape L L.lattice.zero_mem)

lemma nonconst (z : ℂ) : ¬ ℘[L] =ᶠ[𝓝 z] fun _ ↦ ℘[L] z :=
  pole L (fun _ ↦ analyticAt_const.meromorphicAt) continuousAt_const

lemma map_nhds (hz : z ∉ L.lattice) : map ℘[L] (𝓝 z) = 𝓝 (℘[L] z) :=
  let ha := L.analyticOnNhd_weierstrassP z hz
  le_antisymm ha.continuousAt
    (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left (nonconst L z))

/-- Uniqueness for the germ system f'=g, g'=fh by comparing analytic orders. -/
lemma zero {f g h : ℂ → ℂ} (fa : AnalyticAt ℂ f z) (ga : AnalyticAt ℂ g z)
    (ha : AnalyticAt ℂ h z) (fv : f z = 0) (gv : g z = 0) (fd : deriv f =ᶠ[𝓝 z] g)
    (gd : deriv g =ᶠ[𝓝 z] f * h) : ∀ᶠ u in 𝓝 z, f u = 0 := by
  have of₁ := fa.analyticOrderAt_deriv_add_one
  simp only [analyticOrderAt_congr fd, fv, sub_zero] at of₁
  have og := ga.analyticOrderAt_deriv_add_one
  simp only [analyticOrderAt_congr gd, analyticOrderAt_mul fa ha, gv, sub_zero] at og
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  apply ((ENat.lt_add_one_iff hn).mpr le_rfl).not_ge
  exact (add_le_add_left ((le_self_add.trans le_self_add).trans_eq og) _).trans_eq of₁

lemma punctured (hz : z ∉ L.lattice) : ∀ᶠ u in 𝓝[≠] z, ℘'[L] u ≠ 0 := by
  rw [← L.deriv_weierstrassP]
  have ha := L.analyticOnNhd_weierstrassP z hz
  refine ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he ↦ ?_
  have ho := ha.analyticOrderAt_deriv_add_one
  rw [analyticOrderAt_eq_top.mpr he, top_add] at ho
  exact nonconst L z ((analyticOrderAt_eq_top.mp ho.symm).mono fun _ hu ↦ sub_eq_zero.mp hu)

lemma der₁ (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

lemma second (hz : z ∉ L.lattice) (hn : ℘'[L] z ≠ 0) :
    deriv ℘'[L] z = 6 * (℘[L] z)^2 - L.g₂ / 2 := by
  have h₁ := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt.pow 2
  have hd := der₁ L hz
  have h₂ := (((hd.pow 3).const_mul 4).sub (hd.const_mul L.g₂)).sub_const L.g₃
  have h := h₁.unique (h₂.congr_of_eventuallyEq
    (eventually_of_mem (L.isClosed_lattice.isOpen_compl.mem_nhds hz) L.derivWeierstrassP_sq))
  apply mul_left_cancel₀ hn
  linear_combination h / 2

lemma der₂ (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * (℘[L] z)^2 - L.g₂ / 2) z := by
  have ha := L.analyticOnNhd_derivWeierstrassP z hz
  have h₁ := ha.deriv.continuousAt
  have h₂ : ContinuousAt (fun u ↦ 6 * (℘[L] u)^2 - L.g₂ / 2) z :=
    (continuousAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).continuousAt.pow _)).sub
      continuousAt_const
  have he : deriv ℘'[L] =ᶠ[𝓝[≠] z] (fun u ↦ 6 * (℘[L] u)^2 - L.g₂ / 2) := by
    have ev : ∀ᶠ u in 𝓝 z, u ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    exact ((ev.filter_mono nhdsWithin_le_nhds).and (punctured L hz)).mono fun _ h ↦
      second L h.1 h.2
  rw [← tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)]
  exact ha.differentiableAt.hasDerivAt

lemma translate {a : ℂ} (hz : z ∉ L.lattice) (hw : z + a ∉ L.lattice)
    (hv : ℘[L] z = ℘[L] (z + a)) (hd : ℘'[L] z = ℘'[L] (z + a)) : a ∈ L.lattice := by
  let T (u : ℂ) := u + a
  have t (u : ℂ) : AnalyticAt ℂ T u := analyticAt_id.add analyticAt_const
  by_contra ha
  apply pole L (z := z) (g := ℘[L] ∘ T)
    (fun u ↦ (L.meromorphic_weierstrassP _).comp_analyticAt (t u))
    (((L.analyticOnNhd_weierstrassP (T 0) (by simpa [T])).comp (t 0)).continuousAt)
  have az := L.analyticOnNhd_weierstrassP z hz
  have aw := (L.analyticOnNhd_weierstrassP (T z) hw).comp (t z)
  have bz := L.analyticOnNhd_derivWeierstrassP z hz
  have bw := (L.analyticOnNhd_derivWeierstrassP (T z) hw).comp (t z)
  have ev : ∀ᶠ u in 𝓝 z, u ∉ L.lattice ∧ T u ∉ L.lattice :=
    let ho := L.isClosed_lattice.isOpen_compl
    (show ∀ᶠ u in 𝓝 z, u ∉ L.lattice from ho.mem_nhds hz).and
      ((t z).continuousAt.tendsto (ho.mem_nhds hw))
  refine (zero (h := fun u ↦ 6 * (℘[L] u + ℘[L] (T u))) (az.sub aw) (bz.sub bw)
    (analyticAt_const.mul (az.add aw)) (sub_eq_zero.mpr hv) (sub_eq_zero.mpr hd) ?_ ?_).mono
    (fun _ hu ↦ sub_eq_zero.mp hu)
  · exact ev.mono fun u h ↦
      ((der₁ L h.1).sub ((der₁ L h.2).comp_add_const u a)).deriv
  · refine ev.mono fun u h ↦
      ((der₂ L h.1).sub ((der₂ L h.2).comp_add_const u a)).deriv.trans ?_
    change _ = (℘[L] u - ℘[L] (T u)) * _
    ring

lemma compare (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hv : ℘[L] z = ℘[L] w)
    (hd : ℘'[L] z = ℘'[L] w) : w - z ∈ L.lattice :=
  have h : z + (w - z) = w := add_sub_cancel ..
  translate L hz (h.symm ▸ hw) (by rw [h]; exact hv) (by rw [h]; exact hd)

lemma opposite (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hv : ℘[L] z = ℘[L] w)
    (hd : ℘'[L] z = -℘'[L] w) : w + z ∈ L.lattice := by
  rw [← sub_neg_eq_add]
  apply compare L (by simpa) hw ((L.weierstrassP_neg _).trans hv)
  rw [L.derivWeierstrassP_neg, hd, neg_neg]

lemma fiber (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hv : ℘[L] z = ℘[L] w) :
    w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  apply Or.imp (compare L hz hw hv) (opposite L hz hw hv)
  rw [← sq_eq_sq_iff_eq_or_eq_neg, L.derivWeierstrassP_sq z hz,
    L.derivWeierstrassP_sq w hw, hv]

lemma regular (hz : z + z ∉ L.lattice) : deriv ℘[L] z ≠ 0 := by
  rw [L.deriv_weierstrassP]
  intro h
  have h' : z ∉ L.lattice := fun h ↦ hz (L.lattice.add_mem h h)
  exact hz (opposite L h' h' rfl (by rw [h, neg_zero]))

/-- Factor giving the exact reciprocal-square normal form at the pole. -/
lemma factor : ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = 1 ∧ (∀ z, R (-z) = R z) ∧
    ∀ z, ℘[L] z = ((z * R z)^2)⁻¹ := by
  let f (z : ℂ) := L.weierstrassPExcept 0 z * z^2 + 1
  have f₀ : f 0 = 1 := by simp [f]
  have hf : AnalyticAt ℂ f 0 :=
    ((L.analyticAt_weierstrassPExcept 0).mul (analyticAt_id.pow _)).add analyticAt_const
  refine ⟨fun z ↦ f z ^ (-1/2 : ℂ), hf.cpow analyticAt_const
    (f₀.symm ▸ Complex.one_mem_slitPlane), by simp only [f₀, Complex.one_cpow], ?_, ?_⟩
  · intro z
    simp only [f, L.weierstrassPExcept_neg, neg_zero, neg_sq]
  · intro z
    by_cases hz : z = 0
    · simp [hz]
    have hw := L.weierstrassPExcept_add 0 z
    rw [ZeroMemClass.coe_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), div_zero, sub_zero] at hw
    simp only [f]
    rw [mul_pow, ← Complex.cpow_mul_nat, show (-1/2:ℂ) * (2:ℕ) = -1 by norm_num,
      Complex.cpow_neg_one, mul_inv_rev, inv_inv, ← hw, add_mul, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one, div_eq_mul_inv]

end WP

section Straighten

/-!
Realize a local change of variable at the pole by an equivariant
diffeomorphism. It will straighten the projection to the exact
reciprocal-square normal form there.

The germ is tangent to the identity. In coordinates rescaled at a
small radius t, we cut off the correction on a unit ball. Its small
derivative bound then follows just by continuity at t = 0.
-/

def bumpError (R : ℂ → ℂ) (t : ℝ) (u : Pt) : Pt :=
  mask u • cx.symm (cx u * (R (t • cx u) - 1))

variable {R : ℂ → ℂ} {ε : ℝ}

lemma joint (ha : AnalyticAt ℂ R 0) (u : Pt) :
    ∀ᶠ x : ℝ × Pt in 𝓝 (0, u), ContDiffAt ℝ ∞ (Function.uncurry (bumpError R)) x := by
  have hz : ContDiff ℝ ∞ (fun x : ℝ × Pt ↦ cx x.2) := cx.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun x : ℝ × Pt ↦ x.1 • cx x.2) := contDiff_fst.smul hz
  have ht : Tendsto (fun x : ℝ × Pt ↦ x.1 • cx x.2) (𝓝 (0, u)) (𝓝 0) := by
    simpa only [zero_smul] using hs.continuous.continuousAt (x := (0, u)) |>.tendsto
  refine (ht.eventually ha.eventually_analyticAt).mono fun x h ↦ ?_
  exact (mask_sm.comp contDiff_snd).contDiffAt.smul
    (cx.symm.contDiff.contDiffAt.comp x (hz.contDiffAt.mul
      (((h.contDiffAt.restrict_scalars ℝ).comp x hs.contDiffAt).sub contDiffAt_const)))

lemma small_bump (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1) (hε : 0 < ε) (u : Pt) :
    ∀ᶠ x : ℝ × Pt in 𝓝 (0, u),
      ContDiffAt ℝ ∞ (bumpError R x.1) x.2 ∧ ‖fderiv ℝ (bumpError R x.1) x.2‖ ≤ ε := by
  have h := joint ha u
  have hd : ContDiffAt ℝ 0 (fun x : ℝ × Pt ↦ fderiv ℝ (bumpError R x.1) x.2) (0, u) :=
    ContDiffAt.fderiv (f := fun x : ℝ × Pt ↦ bumpError R x.1)
      (h.self_of_nhds.comp (f := fun p : (ℝ × Pt) × Pt ↦ (p.1.1, p.2)) ((0, u), u)
        (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd))
      contDiffAt_id.snd (by simp)
  have he : bumpError R 0 = fun _ ↦ 0 := by
    funext v
    rw [bumpError, zero_smul, h₀, sub_self, mul_zero, map_zero, smul_zero]
  refine (h.and (hd.continuousAt.norm.eventually_lt_const ?_)).mono fun x ⟨hx, hdx⟩ ↦
    ⟨hx.comp x.2 (contDiffAt_const.prodMk contDiffAt_id), hdx.le⟩
  change ‖fderiv ℝ (bumpError R 0) u‖ < _
  rwa [he, fderiv_const_apply, norm_zero]

lemma global_small (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, ContDiffAt ℝ ∞ (bumpError R t) u ∧
      ‖fderiv ℝ (bumpError R t) u‖ ≤ ε := by
  refine (tube (isCompact_closedBall (0:Pt) 1)
    (P := fun t u ↦ ContDiffAt ℝ ∞ (bumpError R t) u ∧ ‖fderiv ℝ (bumpError R t) u‖ ≤ ε)
    (fun u _ ↦ small_bump ha h₀ hε u)).mono fun t ht u ↦ ?_
  rcases le_or_gt ‖u‖ 1 with h|h
  · exact ht u (by rwa [Metric.mem_closedBall, dist_zero_right])
  · have he : bumpError R t =ᶠ[𝓝 u] fun _ ↦ 0 :=
      (continuous_norm.continuousAt.eventually_const_lt h).mono fun v hv ↦ by
        rw [bumpError, mask_zero hv.le, zero_smul]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he, by
      rw [he.fderiv_eq, fderiv_const_apply, norm_zero]; exact hε.le⟩

lemma patch (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1)
    (he : ∀ z, R (-z) = R z) (hε : 0 < ε) :
    ∃ d : Pt → Pt, ContDiff ℝ ∞ d ∧ (∀ p, d (-p) = -d p) ∧ (∀ p, 1/16 ≤ ‖p‖ → d p = 0) ∧
      (∀ p, ‖fderiv ℝ d p‖ ≤ ε) ∧ ∀ᶠ p in 𝓝 (0:Pt), cx (p + d p) = cx p * R (cx p) := by
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1/16 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ⟨ht, hsmall⟩, h⟩ :=
    (hi.and ((global_small ha h₀ hε).filter_mono nhdsWithin_le_nhds)).exists
  have sm := contDiff_iff_contDiffAt.mpr (fun u ↦ (h u).1)
  refine ⟨fun p ↦ t • bumpError R t (t⁻¹ • p),
    (contDiff_const (c := t)).smul
      (sm.comp ((contDiff_const (c := t⁻¹)).smul contDiff_id)), ?_, ?_, ?_, ?_⟩
  · intro p
    dsimp only
    rw [smul_neg, bumpError, mask_neg, map_neg, smul_neg, he, neg_mul, map_neg,
      smul_neg, smul_neg, bumpError]
  · intro p hp
    have hlarge : 1 ≤ ‖t⁻¹ • p‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, le_inv_mul_iff₀ ht, mul_one]
      exact hsmall.le.trans hp
    dsimp only
    rw [bumpError, mask_zero hlarge, zero_smul, smul_zero]
  · intro p
    have hd := (sm.contDiffAt (x := t⁻¹ • p)).differentiableAt (by simp)
    set L := fderiv ℝ (bumpError R t) (t⁻¹ • p)
    have hd' := (hd.hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul t⁻¹)).const_smul t
    have heq : t • L.comp (t⁻¹ • ContinuousLinearMap.id ℝ Pt) = L := by
      apply ContinuousLinearMap.ext
      intro v
      change t • L (t⁻¹ • v) = _
      rw [map_smul, smul_inv_smul₀ ht.ne']
    exact (congrArg norm (hd'.fderiv.trans heq)).trans_le (h _).2
  · have hc : ContinuousAt (fun p : Pt ↦ ‖t⁻¹ • p‖) 0 :=
      (continuousAt_id.const_smul (t⁻¹)).norm
    refine (hc.eventually_lt_const (show ‖t⁻¹ • (0:Pt)‖ < 1/2 by simp)).mono fun p hp ↦ ?_
    dsimp only
    rw [bumpError, mask_one hp.le, one_smul, map_add, map_smul, cx.apply_symm_apply,
      map_smul, smul_inv_smul₀ ht.ne', ← smul_mul_assoc, smul_inv_smul₀ ht.ne',
      mul_sub, mul_one, add_sub_cancel]

lemma straighten (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1)
    (he : ∀ z, R (-z) = R z) :
    ∃ k : Pt → Pt, Good k ∧
      (∀ p, k (-p) = -k p) ∧ (∀ p, ∀ l ∈ grid, k (p+l) = k p + l) ∧
      (∀ c ∈ half, c ∉ grid → k =ᶠ[𝓝 c] id) ∧
      ∀ᶠ p in 𝓝 (0:Pt), cx (k p) = cx p * R (cx p) := by
  obtain ⟨e, hpos, hgood⟩ := good_small Pt
  obtain ⟨d, hs, ho, hz, hb, hg⟩ := patch ha h₀ he hpos
  obtain ⟨D, h⟩ := replicate le_half hs ho hz
  refine ⟨fun p ↦ p + D p, hgood D h.smooth (fun p ↦ ?_), ?_, ?_, ?_, ?_⟩
  · rcases h.jet p with hf|⟨_, _, _, _, hn⟩
    · rw [hf.2, norm_zero]; exact hpos.le
    · rw [hn]; exact hb _
  · intro p; dsimp only; rw [h.odd, neg_add]
  · intro p l hl; dsimp only; rw [h.periodic p l hl, add_right_comm]
  · intro c hc hng
    have hf := h.far (p := c) (fun l hl hcl ↦ hng
      ((half_sep hc (le_half hl) (hcl.trans (by norm_num))).symm ▸ hl))
    exact hf.mono fun p hp ↦ (congrArg (p + ·) hp).trans (add_zero _)
  · have ev : ∀ᶠ p in 𝓝 (0:Pt), dist p 0 < 1/8 := Metric.ball_mem_nhds _ (by norm_num)
    exact (ev.and hg).mono fun p ⟨hp, hp'⟩ ↦ by
      change cx (p + D p) = _
      rw [h.near grid.zero_mem hp, sub_zero]; exact hp'

end Straighten

open PeriodPair

/-!
Construct the projection by straightening the Weierstrass function.
-/

def periods : PeriodPair where
  ω₁ := cx f
  ω₂ := cx e
  indep := by
    rw [linearIndependent_fin2]
    change cx e ≠ 0 ∧ ∀ a : ℝ, a • cx e ≠ cx f
    constructor
    · rw [Ne, ← map_zero cx, cx.injective.eq_iff]
      exact fun h ↦ one_ne_zero (congrArg Prod.fst h)
    · intro a
      rw [← map_smul, Ne, cx.injective.eq_iff]
      intro h
      have h₁ : a * 1 = (beta-1)/2 := congrArg Prod.fst h
      have h₂ : a * 1 = (r-1)/2 := congrArg Prod.snd h
      linarith only [h₁, h₂, beta_gt, r_lt]

lemma mem_grid (p : Pt) : cx p ∈ periods.lattice ↔ p ∈ grid := by
  have h (m n : ℤ) :
      m * periods.ω₁ + n * periods.ω₂ = cx p ↔ shift n m = p := by
    rw [← cx.injective.eq_iff (a := shift n m), shift, map_add, map_smul, map_smul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      zsmul_eq_mul, zsmul_eq_mul, add_comm]
    rfl
  rw [mem_lattice]
  exact ⟨fun ⟨m, n, he⟩ ↦ ⟨n, m, (h m n).mp he⟩, fun ⟨n, m, he⟩ ↦ ⟨m, n, (h m n).mpr he⟩⟩

def raw (p : Pt) := ℘[periods] (cx p)

lemma raw_map {p : Pt} (hp : p ∉ grid) : map raw (𝓝 p) = 𝓝 (raw p) := by
  change map (℘[periods] ∘ cx) _ = _
  rw [← map_map, ((Good.cle cx).regular p).map_nhds]
  exact WP.map_nhds periods ((mem_grid p).not.mpr hp)

lemma raw_shift (p : Pt) (l : Pt) (hl : l ∈ grid) : raw (p+l) = raw p := by
  rw [raw, map_add]
  exact periods.weierstrassP_add_coe (cx p) ⟨cx l, (mem_grid l).mpr hl⟩

lemma raw_surj (z : ℂ) : ∃ p, p ∉ grid ∧ raw p = z := by
  let S := {w | ∃ p, p ∉ grid ∧ raw p = w}
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    rw [← raw_map hp]
    exact mem_map.mpr (mem_of_superset (closed_grid.isOpen_compl.mem_nhds hp)
      (fun u hu ↦ ⟨u, hu, rfl⟩))
  have hne : S.Nonempty := by
    obtain ⟨p, hp⟩ := cx.surjective (periods.ω₁ / 2)
    have h : p ∉ grid := (mem_grid p).not.mp
      (hp.symm ▸ periods.ω₁_div_two_notMem_lattice)
    exact ⟨_, p, h, rfl⟩
  suffices hcl : IsClosed S by
    have h := IsClopen.eq_univ (s := S) ⟨hcl, hop⟩ hne
    exact show z ∈ S from h.symm ▸ mem_univ z
  apply IsSeqClosed.isClosed
  intro w a hw ha
  have reps (n : ℕ) : ∃ p, p ∈ cell ∧ p ∉ grid ∧ raw p = w n := by
    obtain ⟨q, hq, he⟩ := hw n
    obtain ⟨p, hp, l, hl, rfl⟩ := reduce q
    exact ⟨p, hp, (grid.add_mem_cancel_right hl).not.mp hq, (raw_shift p l hl).symm.trans he⟩
  choose p pc pn pe using reps
  obtain ⟨u, _, φ, hφ, t⟩ := compact_cell.tendsto_subseq pc
  have ht : Tendsto (raw ∘ (p ∘ φ)) atTop (𝓝 a) :=
    (ha.comp hφ.tendsto_atTop).congr (fun n ↦ (pe (φ n)).symm)
  have hu : u ∉ grid := by
    intro hu
    have hn : Tendsto (cx ∘ p ∘ φ) atTop (𝓝[≠] (cx u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(cx.continuous.continuousAt.tendsto.comp t),
        Eventually.of_forall fun n he ↦
          have he' : p (φ n) = u := cx.injective he
          pn (φ n) (he'.symm ▸ hu)⟩
    exact not_tendsto_atTop_of_tendsto_nhds ht.norm
      ((WP.escape periods ((mem_grid u).mpr hu)).comp hn)
  have tc : Tendsto raw (𝓝 u) (𝓝 (raw u)) := (raw_map hu).le
  exact ⟨u, hu, tendsto_nhds_unique (tc.comp t) ht⟩

public lemma projects : ∃ q, Projects q := by
  obtain ⟨R, ha, hR, he, hf⟩ := WP.factor periods
  obtain ⟨k, hk, ko, ks, kc, kg⟩ := straighten ha hR he
  let q := raw ∘ Function.invFun k
  have qk (p) : q (k p) = raw p := congrArg raw (hk.left p)
  have kz : k 0 = 0 := by
    apply cx.injective
    rw [kg.self_of_nhds, map_zero, zero_mul]
  have kl (l) (hl : l ∈ grid) : k l = l := by simpa only [kz, zero_add] using ks 0 l hl
  have kh (c) (hc : c ∈ half) : k c = c := by
    by_cases h : c ∈ grid
    · exact kl c h
    · exact (kc c hc h).eq_of_nhds
  have off {p} (hp : k p ∉ grid) : p ∉ grid := fun h ↦ hp (by rw [kl p h]; exact h)

  refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨p, rfl⟩ := hk.surj p
    rw [← ko, qk, qk, raw, raw, map_neg, periods.weierstrassP_neg]
  · intro p l hl
    obtain ⟨p, rfl⟩ := hk.surj p
    rw [← ks p l hl, qk, qk, raw_shift p l hl]
  · intro z
    obtain ⟨p, hp, hpz⟩ := raw_surj z
    refine ⟨k p, fun h ↦ ?_, (qk p).trans hpz⟩
    exact hp ((hk.inj (kl _ h)) ▸ h)
  · intro p v
    obtain ⟨p, rfl⟩ := hk.surj p
    obtain ⟨v, rfl⟩ := hk.surj v
    intro hp hv h
    rw [qk, qk] at h
    have tr {x : Pt} (hd : cx v - cx x ∈ periods.lattice) : k v - k x ∈ grid := by
      rw [← map_sub, mem_grid] at hd
      have he' := ks x _ hd
      rw [add_sub_cancel] at he'
      rw [he', add_sub_cancel_left]
      exact hd
    rcases WP.fiber periods ((mem_grid p).not.mpr (off hp))
        ((mem_grid v).not.mpr (off hv)) h with hm|hm
    · exact .inl (tr hm)
    · right
      rw [← sub_neg_eq_add, ← ko]
      exact tr (by rw [map_neg, sub_neg_eq_add]; exact hm)
  · intro p
    obtain ⟨p, rfl⟩ := hk.surj p
    intro hp
    rw [← (hk.regular p).map_nhds, map_map, qk, show q ∘ k = raw from funext qk]
    exact raw_map (off hp)
  · intro p
    obtain ⟨p, rfl⟩ := hk.surj p
    intro hp
    have hn : p ∉ half := fun h ↦ hp (by rw [kh p h]; exact h)
    apply (hk.regular p).cancel
    rw [show q ∘ k = raw from funext qk]
    have hreg := regular_of_analytic
      (periods.analyticOnNhd_weierstrassP (cx p) ((mem_grid p).not.mpr fun h ↦ hn (le_half h)))
      (WP.regular periods (by rw [← map_add, mem_grid]; exact hn))
    exact hreg.comp ((Good.cle cx).regular p)
  · intro p hp hn
    apply (periods.analyticOnNhd_weierstrassP _ ((mem_grid p).not.mpr hn)).congr
    have ht : Tendsto cx.symm (𝓝 (cx p)) (𝓝 p) := by
      simpa only [cx.symm_apply_apply] using
        cx.symm.continuous.continuousAt (x := cx p) |>.tendsto
    refine (ht.eventually (kc p hp hn)).mono fun z hz ↦ ?_
    have hx : k (cx.symm z) = cx.symm z := hz
    change _ = q (cx.symm z)
    rw [← hx, qk, raw, cx.apply_symm_apply]
  · have ht := (hk.regular 0).map_nhds
    rw [kz] at ht
    rw [← ht, eventually_map]
    exact kg.mono fun p hp ↦ by rw [qk, hp, raw, hf]

end ProjectionProof

section Descend
/-!
## Descending to the sphere quotient

The descended map is smooth even at the corners: there the cover dynamics
is scalar expansion in complex coordinates. Away from the center of such
a neighborhood we obtain holomorphicity by local inversion. At the center
itself the derivative is read off from the leading power of the projection.

We work on the plane (sphere minus one point); at the outer end the map
is exactly a scalar contraction.
-/

section Corner
variable {f g : ℂ → ℂ}

lemma cancel_diff {z : ℂ} (ha : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0)
    (hg : DifferentiableAt ℂ (g ∘ f) z) : DifferentiableAt ℂ g (f z) := by
  have hs := ha.hasStrictDerivAt
  exact ((DifferentiableAt.comp (f z) (g := g ∘ f)
    (by rw [(hs.eventually_left_inverse hd).self_of_nhds]; exact hg)
    (hs.to_localInverse hd).hasDerivAt.differentiableAt)).congr_of_eventuallyEq
    ((hs.eventually_right_inverse hd).mono fun _ h ↦ congrArg g h.symm)

lemma no_flat (hm : map f (𝓝 0) = 𝓝 (f 0)) : ¬ ∀ᶠ z in 𝓝 0, f z - f 0 = 0 := by
  intro h
  have he : ∀ᶠ w in 𝓝 (f 0), w - f 0 = 0 := by rwa [← hm, eventually_map]
  obtain ⟨w, hw, hn⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ w in 𝓝[≠] (f 0), w ≠ f 0 from self_mem_nhdsWithin)).exists
  exact hn (sub_eq_zero.mp hw)

lemma corner_der {b : ℂ} (hm : map f (𝓝 0) = 𝓝 (f 0))
    (ha : AnalyticAt ℂ f 0) (he : ∀ᶠ z in 𝓝 0, g (f z) = f (b*z)) :
    ∃ n : ℕ, n ≠ 0 ∧ HasDerivAt g (b^n) (f 0) := by
  obtain ⟨n, R, hR, hR₀, hpow⟩ :=
    (ha.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (no_flat hm)
  simp only [Pi.sub_apply, sub_zero, smul_eq_mul] at hpow
  have hn : n ≠ 0 := by
    rintro rfl
    have H := hpow.self_of_nhds
    rw [sub_self, pow_zero, one_mul] at H
    exact hR₀ H.symm
  have hfix : g (f 0) = f 0 := he.self_of_nhds.trans (congrArg f (mul_zero b))

  have bt : Tendsto (fun z ↦ b*z) (𝓝 0) (𝓝 0) := by
    have ti : Tendsto (fun z ↦ z) (𝓝 (0:ℂ)) (𝓝 0) := tendsto_id
    simpa only [mul_zero] using (tendsto_const_nhds (x := b)).mul ti
  have rt := hR.continuousAt.tendsto
  have lim : Tendsto (fun z ↦ b^n * R (b*z) / R z) (𝓝 0) (𝓝 (b^n)) := by
    have t := ((tendsto_const_nhds (x := b^n)).mul (rt.comp bt)).div rt hR₀
    rw [mul_div_cancel_right₀ _ hR₀] at t
    exact t
  refine ⟨n, hn, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  intro s hs
  change ∀ᶠ w in 𝓝[≠] (f 0), slope g (f 0) w ∈ s
  rw [eventually_nhdsWithin_iff, ← hm, eventually_map]
  have hb := bt.eventually hpow
  have hl : ∀ᶠ z in 𝓝 0, b^n * R (b*z) / R z ∈ s := lim hs
  filter_upwards [hl, he, hpow, hb] with z hz he₁ hp hp' hn
  have hz₀ : z ≠ 0 := fun h ↦ hn (congrArg f h)
  rw [slope_def_field, he₁, hfix, hp', hp, mul_pow, mul_comm (b^n), mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero n hz₀)]
  exact hz

lemma corner_analytic (hm : map f (𝓝 0) = 𝓝 (f 0)) (ha : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ (g ∘ f) 0) (hd : DifferentiableAt ℂ g (f 0)) :
    AnalyticAt ℂ g (f 0) := by
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv f z ≠ 0 := by
    refine ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h ↦ ?_
    have o := ha.analyticOrderAt_deriv_add_one
    rw [analyticOrderAt_eq_top.mpr h, top_add] at o
    exact no_flat hm (analyticOrderAt_eq_top.mp o.symm)
  have ev : ∀ᶠ w in 𝓝 (f 0), DifferentiableAt ℂ g w := by
    rw [← hm, eventually_map]
    filter_upwards [eventually_nhdsWithin_iff.mp hn, ha.eventually_analyticAt,
      hg.eventually_analyticAt] with z hn' ha' hg'
    by_cases h : z = 0
    · exact h.symm ▸ hd
    · exact cancel_diff ha' (hn' h) hg'.differentiableAt
  exact DifferentiableOn.analyticAt
    (s := {w | DifferentiableAt ℂ g w})
    (fun _ h ↦ DifferentiableAt.differentiableWithinAt h) ev

lemma through_corner (hm : map f (𝓝 0) = 𝓝 (f 0)) (ha : AnalyticAt ℂ f 0)
    (he : ∀ᶠ z in 𝓝 0, g (f z) = f ((beta:ℂ)*z)) :
    Regular ∞ g (f 0) ∧ Expands g (f 0) := by
  obtain ⟨n, hn, d⟩ := corner_der hm ha he
  rw [← Complex.ofReal_pow] at d

  have hcomp : AnalyticAt ℂ (g ∘ f) 0 := by
    have hu : AnalyticAt ℂ (fun z ↦ (beta:ℂ)*z) 0 := analyticAt_const.mul analyticAt_id
    exact ((show AnalyticAt ℂ f ((beta:ℂ)*0) by rwa [mul_zero]).comp hu).congr
      (he.mono fun _ h ↦ h.symm)
  have nz : deriv g (f 0) ≠ 0 := by
    rw [d.deriv]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero n beta_pos.ne')
  refine ⟨regular_of_analytic (corner_analytic hm ha hcomp d.differentiableAt) nz,
    he.self_of_nhds.trans (congrArg f (mul_zero _)), beta^n, ?_, ?_⟩
  · have hb : 4 ≤ beta := le_trans (by norm_num) beta_gt.le
    exact hb.trans ((pow_one beta).symm.trans_le
      (pow_le_pow_right₀ (le_trans (by norm_num) hb) (Nat.one_le_iff_ne_zero.mpr hn)))
  · apply (d.hasFDerivAt.restrictScalars ℝ).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change v * _ = beta^n • v
    rw [Complex.real_smul, mul_comm]

end Corner

variable {S : Set Pt} {F : Pt → Pt} {q : Pt → ℂ}

lemma Cat.sub_iff (h : Cat S F) (p v : Pt) :
    F v - F p ∈ grid ↔ v - p ∈ grid := by
  constructor
  · intro hm
    obtain ⟨l, hl, he⟩ := A_grid_surj hm
    have eqn : p+l = v := h.good.inj (by rw [h.translate p l hl, he, add_sub_cancel])
    rw [← eqn, add_sub_cancel_left]; exact hl
  · intro hm
    have eqn := h.translate p _ hm
    rw [add_sub_cancel] at eqn
    rw [eqn, add_sub_cancel_left]; exact A_mem hm

lemma Cat.plus_iff (h : Cat S F) (p v : Pt) :
    F v + F p ∈ grid ↔ v+p ∈ grid := by
  have hh := h.sub_iff (-p) v
  rw [h.odd, sub_neg_eq_add, sub_neg_eq_add] at hh
  exact hh

lemma Cat.zero (h : Cat S F) : F 0 = 0 := by
  simpa only [add_zero, map_zero, smul_zero] using (h.source 0 half.zero_mem).self_of_nhds

lemma Cat.off (h : Cat S F) {p : Pt} : F p ∉ grid ↔ p ∉ grid := by
  simpa only [h.zero, sub_zero] using (h.sub_iff 0 p).not

lemma Projects.fiber_iff (hq : Projects q) {p v : Pt} (hp : p ∉ grid) (hv : v ∉ grid) :
    q p = q v ↔ v-p ∈ grid ∨ v+p ∈ grid := by
  refine ⟨hq.fiber hp hv, ?_⟩
  have hr {u : Pt} (hm : v-u ∈ grid) : q u = q v := by
    simpa only [add_sub_cancel] using (hq.shift u _ hm).symm
  rintro (hm|hm)
  · exact hr hm
  · exact (hq.even p).symm.trans (hr (by rwa [sub_neg_eq_add]))

structure Descent (S : Set Pt) (F : Pt → Pt) (q : Pt → ℂ) (G : ℂ → ℂ) : Prop where
  cat : Cat S F
  proj : Projects q
  bij : Function.Bijective G
  comm : ∀ {p}, p ∉ grid → G (q p) = q (F p)

lemma exists_descent (h : Cat S F) (hq : Projects q) : ∃ G, Descent S F q G := by
  have iff {p v : Pt} (hp : p ∉ grid) (hv : v ∉ grid) : q p = q v ↔ q (F p) = q (F v) := by
    rw [hq.fiber_iff hp hv, hq.fiber_iff (h.off.mpr hp) (h.off.mpr hv),
      h.sub_iff, h.plus_iff]
  choose rep off eqn using hq.surj
  let G := q ∘ F ∘ rep
  have comm {p : Pt} (hp : p ∉ grid) : G (q p) = q (F p) :=
    (iff (off _) hp).mp (eqn _)
  refine ⟨G, h, hq, ⟨?_, ?_⟩, comm⟩
  · intro z w he
    exact (eqn z).symm.trans (((iff (off z) (off w)).mpr he).trans (eqn w))
  · intro z
    obtain ⟨p, hp, rfl⟩ := hq.surj z
    obtain ⟨v, rfl⟩ := h.good.surj p
    exact ⟨_, comm (h.off.mp hp)⟩

namespace Descent

variable {G : ℂ → ℂ} (d : Descent S F q G)

include d

lemma corner {c : Pt} (hc : c ∈ half) (hn : c ∉ grid) :
    Regular ∞ G (q c) ∧ Expands G (q c) := by
  let T (z : ℂ) := c + cx.symm z
  have tz : T 0 = c := by simp [T]
  have tm : map T (𝓝 0) = 𝓝 c := by
    have tg : Good T := by
      rw [show T = (· + c) ∘ cx.symm from funext fun _ ↦ add_comm ..]
      exact (Good.shift c).comp (Good.cle _)
    exact ((tg.regular _).map_nhds).trans (congrArg nhds tz)
  rw [← tz]
  apply through_corner (f := q ∘ T)
  · rw [← map_map, tm, d.proj.map_nhds hn, Function.comp_apply, tz]
  · have he : q ∘ T = (q ∘ cx.symm) ∘ (cx c + ·) := by
      funext z
      change q (c + _) = q (cx.symm _)
      rw [map_add, cx.symm_apply_apply]
    rw [he]
    exact (show AnalyticAt ℂ (q ∘ cx.symm) (cx c + 0) by
      rw [add_zero]; exact d.proj.corner hc hn).comp (analyticAt_const.add analyticAt_id)
  · have off : ∀ᶠ z in 𝓝 0, T z ∉ grid :=
      (show Tendsto T _ _ from tm.le) (closed_grid.isOpen_compl.mem_nhds hn)
    have ct : Tendsto cx.symm (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using cx.symm.continuous.continuousAt (x := 0) |>.tendsto
    filter_upwards [off, ct.eventually (d.cat.source c hc)] with z hz he
    change G (q (c + cx.symm z)) = q (c + cx.symm _)
    rw [d.comm (show c + cx.symm z ∉ grid from hz), he, ← Complex.real_smul, map_smul]
    have hs := d.proj.shift (c + beta • cx.symm z) _ (A_sub_mem hc)
    rw [add_right_comm c, add_sub_cancel] at hs
    exact hs

lemma regular (z : ℂ) : Regular ∞ G z := by
  obtain ⟨p, hn, rfl⟩ := d.proj.surj z
  by_cases hc : p ∈ half
  · exact (d.corner hc hn).1
  have hm : F p ∉ half := (d.cat.plus_iff p p).not.mpr hc
  exact (d.proj.regular hc).cancel (((d.proj.regular hm).comp (d.cat.good.regular p)).congr
    (eventually_of_mem (closed_grid.isOpen_compl.mem_nhds hn) (fun _ ↦ d.comm)))

lemma survives {p : Pt} (hp : p ∉ grid) (hb : q p ∈ nonentrants G (q '' S)) : p ∈ half := by
  apply d.cat.outside
  have it (n : ℕ) : F^[n] p ∉ grid ∧ G^[n] (q p) = q (F^[n] p) := by
    induction n with
    | zero => exact ⟨hp, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
      exact ⟨d.cat.off.mpr ih.1, d.comm ih.1⟩
  exact fun n hn ↦ hb n ⟨_, hn, (it n).2.symm⟩

lemma clean {p : Pt} (hp : p ∈ closure S) : p ∉ grid := fun h ↦ d.cat.avoids p hp (le_half h)

lemma seed : Seed S F q G where
  toPlant := d.cat.toPlant
  repeated := d.proj.shift
  regularQ p hp := d.proj.regular (d.cat.avoids p hp)
  distinct p hp v hv he := by
    have hh := d.proj.fiber
      (d.clean (subset_closure (d.cat.marker₁ hp)))
      (d.clean (subset_closure (d.cat.marker₂ hv))) he
    exact hh.elim (marker_separate hp hv).1 (marker_separate hp hv).2
  goodG := ⟨d.regular, d.bij⟩
  semiconj _ hp := d.comm (d.clean hp)
  finite := by
    refine (finite_half.image q).subset ?_
    intro z hz
    obtain ⟨p, hp, rfl⟩ := d.proj.surj z
    have hc := d.survives hp hz
    obtain ⟨v, hv, l, hl, rfl⟩ := reduce p
    exact ⟨v, ⟨hv, (half.add_mem_cancel_right (le_half hl)).mp hc⟩,
      (d.proj.shift v l hl).symm⟩
  expands z hz := by
    obtain ⟨p, hp, rfl⟩ := d.proj.surj z
    exact (d.corner (d.survives hp hz) hp).2

lemma exterior : ∃ R, 0 < R ∧ ∀ z, R < ‖z‖ → G z = shrink • z := by
  have rb : r = beta⁻¹ := (inv_eq_of_mul_eq_one_right beta_mul_r).symm
  have near : ∀ᶠ p in 𝓝 (0:Pt), cx p ≠ 0 → G ((cx p)^2)⁻¹ = shrink • ((cx p)^2)⁻¹ := by
    have ct : Tendsto F (𝓝 0) (𝓝 0) := by
      simpa only [d.cat.zero] using (d.cat.good.regular 0).cont.tendsto
    have small : ∀ᶠ p in 𝓝 (0:Pt), dist p 0 < 1/2 := Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [d.cat.source 0 half.zero_mem, d.proj.pole, ct.eventually d.proj.pole,
      small] with p he hq hq' hd hn
    have ho : p ∉ grid := by
      intro h
      exact hn (by rw [half_sep (le_half h) half.zero_mem hd, map_zero])
    rw [zero_add, map_zero, zero_add] at he
    calc
      _ = q (F p) := (congrArg G hq.symm).trans (d.comm ho)
      _ = _ := by
        rw [hq', he, map_smul, Complex.real_smul, mul_pow, mul_inv, Complex.real_smul,
          shrink, rb, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow]
  have ce : Tendsto cx.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using cx.symm.continuous.continuousAt (x := 0) |>.tendsto
  have he : ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → G (w^2)⁻¹ = shrink • (w^2)⁻¹ := by
    simpa only [cx.apply_symm_apply] using ce.eventually near

  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp he
  have hp : 0 < (ε^2)⁻¹ := inv_pos.mpr (pow_pos hε _)
  refine ⟨_, hp, fun z hz ↦ ?_⟩
  let w := z⁻¹ ^ (1/2 : ℂ)
  have hw : w^2 = z⁻¹ := by
    unfold w; rw [← Complex.cpow_mul_nat]; norm_num
  have hw₀ : w ≠ 0 := fun h ↦ (inv_ne_zero (norm_pos_iff.mp (hp.trans hz)))
    (by rw [← hw, h]; exact zero_pow (by decide))
  have hwε : w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg w) hε.le,
      ← norm_pow, hw, norm_inv]
    exact (inv_lt_comm₀ (hp.trans hz) (pow_pos hε _)).mpr hz
  simpa only [hw, inv_inv] using hb hwε hw₀

end Descent

public lemma descend (h : Cat S F) (hq : Projects q) :
    ∃ G, Seed S F q G ∧ ∃ R, 0 < R ∧ ∀ z, R < ‖z‖ → G z = shrink • z :=
  let ⟨G, d⟩ := exists_descent h hq
  ⟨G, d.seed, d.exterior⟩

end Descend

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin
