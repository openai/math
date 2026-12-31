module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoReshape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reparametrizing null geodesics

Provider of `ReshapeAPI`. Use the conformal Christoffel formula in preferred
coordinates to obtain a parallel rescaling for the new metric. Change the
parameter accordingly by elementaries of real analysis; changing back
confirms surjectivity (so the entire maximal intervals correspond).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix

section

private lemma change_time {I : Set ℝ} {q : ℝ → ℝ}
    (hI : IsOpen I) (hc : I.OrdConnected) (h0 : 0 ∈ I)
    (hq : ContinuousOn q I) (hp : ∀ t ∈ I, 0 < q t) :
    ∃ s r : ℝ → ℝ, s 0 = 0 ∧ StrictMonoOn s I ∧
      (∀ t ∈ I, HasDerivAt s (q t) t) ∧
      (s '' I).OrdConnected ∧ LeftInvOn r s I ∧
      ∀ u ∈ s '' I, HasDerivAt r (q (r u))⁻¹ u := by
  let s (t : ℝ) := ∫ x in (0 : ℝ)..t, q x
  have hd (t) (ht : t ∈ I) : HasStrictDerivAt s (q t) t :=
    intervalIntegral.integral_hasStrictDerivAt_right
      (hq.mono (hc.uIcc_subset h0 ht)).intervalIntegrable
      (hq.stronglyMeasurableAtFilter hI _ ht) (hq.continuousAt (hI.mem_nhds ht))
  have hds := fun t ht => (hd t ht).hasDerivAt
  have cs : ContinuousOn s I := fun t ht => (hds t ht).continuousAt.continuousWithinAt
  have ms : StrictMonoOn s I :=
    strictMonoOn_of_deriv_pos hc.convex cs fun t ht =>
      (hds _ (interior_subset ht)).deriv.symm ▸ hp t (interior_subset ht)
  let r := Function.invFunOn s I
  have hr : LeftInvOn r s I := ms.injOn.leftInvOn_invFunOn
  refine ⟨s, r, intervalIntegral.integral_same, ms, hds,
    (hc.isPreconnected.image _ cs).ordConnected, hr, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have he := (hd t ht).map_nhds_eq (hp t ht).ne'
  have hi : r (s t) ∈ I := (hr ht).symm ▸ ht
  apply (hds _ hi).of_local_left_inverse _ (hp _ hi).ne'
  · rw [← he, eventually_map]
    exact eventually_of_mem (hI.mem_nhds ht) fun _ hx => congrArg s (hr hx)
  · rw [ContinuousAt, hr ht, ← he, tendsto_map'_iff]
    exact tendsto_id.congr' (eventually_of_mem (hI.mem_nhds ht) fun _ hx => (hr hx).symm)

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {N : Mfd 4} {g h : Lor N} {U : Set N} {Ω : N → ℝ}

private structure Pair {N : Mfd 4} (g h : Lor N) (U : Set N) (Ω : N → ℝ) : Prop where
  reg_g : g.Regular 2 U
  reg_h : h.Regular 2 U
  cd : ∀ x ∈ U, CdAt N line 1 Ω x
  pos : ∀ x ∈ U, 0 < Ω x
  mat : ∀ x ∈ U, h.mat x = Ω x ^ 2 • g.mat x

namespace Pair

private lemma flip (e : Pair g h U Ω) : Pair h g U (fun x => (Ω x)⁻¹) :=
  ⟨e.reg_h, e.reg_g, fun x hx => (e.cd x hx).inv (e.pos x hx).ne',
    fun x hx => inv_pos.mpr (e.pos x hx), by
    intro x hx
    rw [e.mat _ hx, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (e.pos _ hx).ne')]⟩

private lemma null (e : Pair g h U Ω) {x : N} (hx : x ∈ U)
    {v : V 4} (hn : bil (g.mat x) v v = 0) : bil (h.mat x) v v = 0 := by
  rw [e.mat _ hx, smul_bil, hn, mul_zero]

private def dΩ (Ω : N → ℝ) (x : N) (v : V 4) : ℝ :=
  fderiv ℝ (Ω ∘ (N.chart x).symm) (N.chart x x) v

private lemma cd_chart (e : Pair g h U Ω) {x : N} (hx : x ∈ U) :
    ContDiffAt ℝ 1 (Ω ∘ (N.chart x).symm) (N.chart x x) :=
  (e.cd _ hx).linear_target _ (N.mem x)

private lemma deriv (e : Pair g h U Ω) {c : ℝ → N} {t : ℝ} {v : V 4}
    (hc : HasVelAt N c v t) (hx : c t ∈ U) :
    HasDerivAt (Ω ∘ c) (dΩ Ω (c t) v) t := by
  obtain ⟨hc', hd⟩ := hasVelAt_iff_chart.mp hc
  refine (((e.cd_chart hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hc'.eventually ((N.chart _).open_source.mem_nhds (N.mem (c t)))]
    with r hr using congrArg Ω ((N.chart _).left_inv hr).symm

variable [ConformalAPI]

private lemma christ (e : Pair g h U Ω) {x : N} (hx : x ∈ U)
    {v : V 4} (hn : bil (g.mat x) v v = 0) :
    N.pchrist h.mat x v v - N.pchrist g.mat x v v = (2 * dΩ Ω x v / Ω x) • v := by
  have nz := (e.pos _ hx).ne'
  have u : (Ω ∘ (N.chart x).symm) (N.chart x x) = Ω x :=
    congrArg Ω ((N.chart x).left_inv (N.mem x))
  have he : ∀ᶠ y in 𝓝 (N.chart x x),
      N.inChart h.mat (N.chart x) y =
        (Ω ∘ (N.chart x).symm) y ^ 2 • N.inChart g.mat (N.chart x) y := by
    filter_upwards [((N.chart x).tendsto_symm (N.mem x)).eventually
      (e.reg_g.isOpen.mem_nhds hx)] with y hy
    unfold Mfd.inChart Mfd.pullback pull
    rw [e.mat _ hy, Matrix.mul_smul, Matrix.smul_mul, Function.comp_apply]
  have a := ((e.reg_h.isMetricAt hx).coord.of_le (by decide)).conformal_christApply
    ((e.reg_g.isMetricAt hx).coord.of_le (by decide)) (e.cd_chart hx) (u.trans_ne nz) he v v
  rw [u, Mfd.inChart_center, e.null hx hn, zero_smul, sub_zero, ← add_smul, ← two_mul] at a
  apply smul_right_inj nz |>.mp
  rw [smul_smul, mul_div_cancel₀ _ nz]
  exact a

variable [ConnectAPI]

/-- For a null geodesic, a rescaled velocity is parallel (new metric,
parameter not yet changed). -/
private lemma parallel (e : Pair g h U Ω) {c : ℝ → N} {t : ℝ} {v : ℝ → V 4}
    (hc : N.HasCovAt g.mat c v (v t) 0 t) (hx : c t ∈ U)
    (hn : bil (g.mat (c t)) (v t) (v t) = 0) (K : ℝ) :
    N.HasCovAt h.mat c (fun r => (Ω (c r) ^ 2 / K)⁻¹ • v r) (v t) 0 t := by
  let L := 2 * dΩ Ω (c t) (v t) / Ω (c t)
  have hcv : N.HasCovAt h.mat c v (v t) (L • v t) t := by
    refine ⟨hc.hasVel, ?_⟩
    rw [← e.christ hx hn, sub_right_comm, sub_self]
    exact hc.hasDeriv
  let a r := K / Ω (c r) ^ 2
  have ha : HasDerivAt a (-(a t * L)) t := by
    have nz := (e.pos _ hx).ne'
    have hd : HasDerivAt (fun r => Ω (c r)) (dΩ Ω (c t) (v t)) t :=
      e.deriv hc.hasVel hx
    have he := (hasDerivAt_const t K).div (hd.fun_pow 2) (pow_ne_zero _ nz)
    apply he.congr_deriv
    dsimp only [a, L]
    norm_num
    field_simp
  have hs := hcv.smul ha.hasDerivWithinAt
  rw [neg_smul, smul_smul, neg_add_cancel] at hs
  simp only [inv_div]
  exact hs

variable [GeoAPI]

private lemma half (e : Pair g h U Ω) {p : Tangent N} (hp : p.base ∈ U) (hn : g.normSq p = 0) :
    ∃ s : ℝ → ℝ, s 0 = 0 ∧ StrictMonoOn s (g.life U p) ∧
      s '' g.life U p ⊆ h.life U p ∧
      ∀ t ∈ g.life U p,
        HasDerivAt s (Ω (g.pos U p t) ^ 2 / Ω p.base ^ 2) t ∧
        g.flow U p t = (Ω (g.pos U p t) ^ 2 / Ω p.base ^ 2) • h.flow U p (s t) := by
  let I := g.life U p
  have h0 : (0 : ℝ) ∈ I := e.reg_g.lives_zero hp
  have ho : IsOpen I := e.reg_g.isOpen_life p
  let K := Ω p.base ^ 2
  have hk : 0 < K := pow_pos (e.pos _ hp) _
  let q t := Ω (g.pos U p t) ^ 2 / K
  have hq : ContinuousOn q I := fun _ ht =>
    ((((e.cd _ (mapsTo_pos ht)).continuousAt.comp
      (Lives.continuousAt_path ht e.reg_g)).pow _).div_const _).continuousWithinAt
  have hpos t (ht : t ∈ I) : 0 < q t := div_pos (pow_pos (e.pos _ (mapsTo_pos ht)) _) hk
  obtain ⟨s, r, hs, ms, ds, hj, hr, dr⟩ :=
    change_time ho (g.life_ordConnected _ _) h0 hq hpos
  let J := s '' I
  have rj : MapsTo r J I := by
    rintro _ ⟨_, ht, rfl⟩
    rw [hr ht]
    exact ht
  let γ u := (q (r u))⁻¹ • g.flow U p (r u)
  have geo : h.GeoOn γ J := by
    intro u hu
    have ht : g.Lives U p (r u) := rj hu
    have hc := (e.reg_g.geoOn_flow p _ ht).hasCovAt (ho.mem_nhds ht)
    have hp' := e.parallel hc ht.pos_mem ((ht.normSq_flow e.reg_g).trans hn) K
    have d := hp'.comp ((dr u hu).hasDerivWithinAt (s := J)) (mapsTo_univ _ _)
    rw [smul_zero] at d
    exact d
  have maps : MapsTo (fun u => (γ u).base) J U := fun _ hu => mapsTo_pos (rj hu)
  have start : γ 0 = p := by
    dsimp only [γ, q]
    have r0 : r 0 = 0 := (congrArg r hs.symm).trans (hr h0)
    rw [r0, flow_zero, pos_zero, div_self hk.ne', inv_one, one_smul]
  have j0 : (0 : ℝ) ∈ J := ⟨_, h0, hs⟩
  refine ⟨s, hs, ms, ?_, fun t ht => ⟨ds t ht, ?_⟩⟩
  · intro u hu
    exact lives_iff.mpr ⟨γ, geo.mono (hj.uIcc_subset j0 hu),
      maps.mono_left (hj.uIcc_subset j0 hu), start⟩
  · rw [geo.flow_eq e.reg_h maps (hj.uIcc_subset j0 ⟨_, ht, rfl⟩) start]
    dsimp only [γ]
    rw [hr ht]
    exact (smul_inv_smul₀ (hpos t ht).ne' _).symm

end Pair

public theorem reshapeProvider [GeoAPI] [ConnectAPI] [ConformalAPI] : ReshapeAPI where
  conformal_null {N g h U} hg hh Ω cd pos he {p} hp hn := by
    let e : Pair g h U Ω := ⟨hg, hh, cd, pos, he⟩
    obtain ⟨s, s0, ms, hs, ds⟩ := e.half hp hn
    refine ⟨s, s0, ms, Subset.antisymm hs ?_, ds⟩
    -- Apply the result in reverse. Composing the parameters gives
    -- a map of derivative one, hence the identity.
    obtain ⟨r, r0, _, hr, dr⟩ := e.flip.half hp (e.null hp hn)
    have m : MapsTo r (h.life U p) (g.life U p) := mapsTo_iff_image_subset.mpr hr
    have hd t (ht : t ∈ h.life U p) : HasDerivAt (s ∘ r) 1 t := by
      apply ((ds _ (m ht)).1.comp _ (dr _ ht).1).congr_deriv
      have eqn : h.pos U p t = g.pos U p (r t) := by
        have := congrArg Tangent.base (dr _ ht).2
        exact this
      rw [← eqn, inv_pow, inv_pow, ← inv_div',
        mul_inv_cancel₀ (div_pos (pow_pos (pos _ (mapsTo_pos ht)) _) (pow_pos (pos _ hp) _)).ne']
    have hid : EqOn (s ∘ r) id (h.life U p) :=
      (hh.isOpen_life p).eqOn_of_deriv_eq (h.life_ordConnected _ _).isPreconnected
        (fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt)
        differentiableOn_id
        (fun t ht => (hd _ ht).deriv.trans (deriv_id t).symm)
        (hh.lives_zero hp)
        ((congrArg s r0).trans s0)
    exact fun _ ht => ⟨_, m ht, hid ht⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.reshapeProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
