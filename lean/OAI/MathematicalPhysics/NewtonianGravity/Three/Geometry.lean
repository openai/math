module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.VForm
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.PassComposition
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Pass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian

/-!
# Processor geometry

Proves the contract `Geometry`. Three main parts:

* volume and preservation of flux in virtual coordinates;
* composing bounded-cost passages (see `PassComposition`);
* pulling back along passage relations.
-/

/-!
## Processor flux

Identifies processor flux with the ordinary or fiber measure weighted by
the symplectic density. Hence shows flux preservation by symplectic
angular-momentum-preserving section maps, also conditioned on **any**
angular momentum (regular part). This uses the change of variables
library for regular fibers.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Symp Filter Set MeasureTheory
open scoped Topology ENNReal FastNormed

section

open scoped FastBox FastVolume

variable {E B : Type} [FastBox E] [FastVolume E] [FastBox B] [FastVolume B]
  {J : E → B} {s : Set E} {F : E → E}

-- Change of variables on regular fibers with merely local preservation.
private theorem carries_jac
    (hs : MeasurableSet s) (hi : InjOn F s)
    (hd : ∀ x ∈ s, ContDiffAt ℝ 1 F x)
    (hj : ∀ x ∈ s, 0 < jac (fderiv ℝ F x))
    (h : ∀ x ∈ s, J ∘ F =ᶠ[𝓝 x] J) (b : B) :
    Carries ((fiberVol J b).withDensity (jacDensity F)) (fiberVol J b) F s := by
  have hid : 0 < jac (ContinuousLinearMap.id ℝ B) := by rw [jac_id]; exact one_pos
  have reg x (hx : x ∈ s) : F x ∈ regFiber J b ↔ x ∈ regFiber J b :=
    mem_regFiber_iff (hd x hx) (hj x hx) hid
      ((h x hx).mono fun _ e => congrArg (· - b) e)
  refine (piecewiseCarries_fiberVol le_rfl hs hd reg (fun x hx => ⟨_, hid, ?_, ?_⟩)).carries hi
  · rw [← fderiv_comp x (((reg x hx.1).mpr hx.2).1.1.differentiableAt one_ne_zero)
      ((hd x hx.1).differentiableAt one_ne_zero), (h x hx.1).fderiv_eq]
    rfl
  · rw [jac_id, div_one]

-- With the density given by the symplectic form.
private theorem carries_density {Ω : E → Bil E}
    (hs : MeasurableSet s) (hi : InjOn F s)
    (hd : ∀ x ∈ s, ContDiffAt ℝ 1 F x)
    (hΩ : ∀ x ∈ s, IsSymp (Ω x))
    (hp : ∀ x ∈ s, Preserves (Ω x) (Ω (F x)) (fderiv ℝ F x))
    (h : ∀ x ∈ s, J ∘ F =ᶠ[𝓝 x] J) (j : Option B) :
    let μ := (j.elim volume (fiberVol J)).withDensity fun x => ENNReal.ofReal (density (Ω x))
    Carries μ μ F s := by
  have hj x (hx : x ∈ s) : 0 < jac (fderiv ℝ F x) :=
    jac_pos.mpr ((hp x hx).isInvertible (hΩ x hx)).bijective
  have hc : Carries ((j.elim volume (fiberVol J)).withDensity (jacDensity F))
      (j.elim volume (fiberVol J)) F s := by
    cases j with
    | some b => exact carries_jac hs hi hd hj h b
    | none =>
      simpa only [fiberVol_zeroDim, Option.elim] using carries_jac (J := fun _ => (0 : Fin 0 → ℝ))
        hs hi hd hj (fun _ _ => EventuallyEq.refl ..) 0
  exact hc.withDensity_mul ((measurable_jacDensity F).comp measurable_subtype_coe)
    (fun _ _ => ENNReal.ofReal_lt_top)
    (fun x hx => by
      rw [(hp x hx).density_eq rfl, mul_comm (density (Ω (F x))),
        ENNReal.ofReal_mul (hj x hx).le])

end

-- Put a density in the first variable, where continuous; no global
-- measurability needed.
private theorem prod_density {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℝ≥0∞} {s : Set (X × Y)} (hf : ∀ x ∈ s, ContinuousAt f x.1) :
    ((μ.withDensity f).prod ν).restrict s =
      ((μ.prod ν).withDensity (fun x => f x.1)).restrict s := by
  let t := {x | ContinuousAt f x}
  have ht : MeasurableSet t := by
    let := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
    exact measurableSet_of_continuousAt f
  have hm : AEMeasurable f (μ.restrict t) :=
    (continuousOn_of_forall_continuousAt (show ∀ x ∈ t, ContinuousAt f x from
      fun _ h => h)).aemeasurable ht
  have h : s ⊆ t ×ˢ univ := fun x hx => ⟨hf x hx, trivial⟩
  rw [← Measure.restrict_restrict_of_subset h, ← Measure.restrict_prod_eq_prod_univ,
    restrict_withDensity ht, prod_withDensity_left₀ hm,
    Measure.restrict_prod_eq_prod_univ, ← restrict_withDensity (ht.prod MeasurableSet.univ),
    Measure.restrict_restrict_of_subset h]

public section

namespace Dim

open scoped FastBox FastVolume

variable (D : Dim)

theorem sFinite_baseFlux (lam) (j) : SFinite (D.baseFlux lam j) := by
  cases j <;> simp only [baseFlux, Option.elim] <;> infer_instance

private theorem ref_prod (lam) (j : Option (Biv D.d)) :
    (j.elim volume (fiberVol (D.J lam))).prod volume =
      j.elim volume (fiberVol (fun x : D.Box => D.J lam x.1)) := by
  cases j with
  | none => rfl
  | some j => exact (fiberVol_comp_fst (D.J lam) j).symm

variable {lam : ℝ} {S : D.Base → ℝ} {s : Set D.Box}

/-- Processor flux equals ordinary or fiber volume weighted by symplectic density,
on any measurable patch with positive differentiable scale. -/
theorem restrict_flux (hl : 0 < lam) (hs : MeasurableSet s)
    (hp : ∀ x ∈ s, 0 < S x.1) (hd : ∀ x ∈ s, DifferentiableAt ℝ S x.1)
    (j : Option (Biv D.d)) :
    (D.flux lam S j).restrict s =
      ((j.elim volume (fiberVol (fun x : D.Box => D.J lam x.1))).withDensity
        (fun x => ENNReal.ofReal (density (D.vform lam S x)))).restrict s := by
  let := D.sFinite_baseFlux lam j
  have hc x (hx : x ∈ s) : ContinuousAt (fun b => ENNReal.ofReal (S b ^ D.d)) x.1 :=
    ENNReal.continuous_ofReal.continuousAt.comp ((hd x hx).continuousAt.pow _)
  rw [flux, prod_density _ _ hc, baseFlux, Measure.prod_smul_left, D.ref_prod,
    ← withDensity_const]
  refine restrict_withDensity_mul _ hs measurable_const (fun _ _ => ENNReal.ofReal_lt_top)
    (fun x hx => ?_)
  rw [D.density_vform hl (hp x hx) (hd x hx),
    ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hl).le _)]

/-- Flux preservation by locally symplectic section maps. -/
theorem carries_flux {F : D.Box → D.Box} (hl : 0 < lam) (hs : MeasurableSet s)
    (hi : InjOn F s) (h : ∀ x ∈ s, IsSectionAt lam S F x) (j) :
    Carries (D.flux lam S j) (D.flux lam S j) F s := by
  have di x (hx : x ∈ s) := (h x hx).diff_in.differentiableAt one_ne_zero
  have pi x (hx : x ∈ s) := (h x hx).pos_in
  have c := carries_density (J := fun x : D.Box => D.J lam x.1)
    (Ω := D.vform lam S) hs hi (fun x hx => (h x hx).diff)
    (fun x hx => D.isSymp_vform hl.ne' (pi x hx) (di x hx))
    (fun x hx => (h x hx).preserves) (fun x hx => (h x hx).angular) j
  exact c.congr_measure (D.restrict_flux hl hs pi di j).symm
    (D.restrict_flux hl c.measurableSet_image
      (forall_mem_image.mpr fun x hx => (h x hx).pos_out)
      (forall_mem_image.mpr fun x hx => (h x hx).diff_out.differentiableAt one_ne_zero)
      j).symm

end Dim

end

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Pulling back along passage relations

A family of passages at fixed energy, with two smoothly parametrized ordinary
end states, has the same pullback form at the two ends even if **nothing** is
assumed on the passage times. The result with smooth times is available for
the regularized flow. We reach this case on a dense set by a Baire argument,
using a scalar implicit function of the endpoint error.

This completes the chart geometry contract (`geometryTheorem`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Set Filter Symp
open scoped Topology

private theorem exists_meagre_support {X Y : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y]
    (f : X → Y) {s : Set X} (h : ¬ IsMeagre (f '' s)) :
    ∃ x ∈ s, ∀ U ∈ 𝓝 x, ¬ IsMeagre (f '' (U ∩ s)) := by
  by_contra! he
  choose U hU hm using fun x : s => he x x.2
  obtain ⟨t, ht, heq⟩ := countable_cover_nhds (fun x : s =>
    show Subtype.val ⁻¹' U x ∈ 𝓝 x from continuous_subtype_val.tendsto x (hU x))
  refine h ((isMeagre_biUnion ht (fun x _ => hm x)).mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hu⟩ := mem_iUnion₂.mp (heq.symm ▸ mem_univ (⟨x, hx⟩ : s))
  exact mem_iUnion₂.mpr ⟨y, hy, x, ⟨hu, hx⟩, rfl⟩

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Locally, for zeros with nonzero time derivative, time can be given by
a smooth function of the remaining variables (defined also off the locus). -/
public theorem exists_implicit_time {F : E × ℝ → Z} {x : E} {t : ℝ} {n}
    (hf : ContDiffAt ℝ n F (x, t)) (hn : n ≠ 0) (hz : F (x, t) = 0)
    {v} (hv : HasDerivAt (fun u => F (x, u)) v t) (hne : v ≠ 0) :
    ∃ T : E → ℝ, T x = t ∧ ContDiffAt ℝ n T x ∧
      ∀ᶠ p in 𝓝 (x, t), F p = 0 → T p.1 = p.2 := by
  obtain ⟨g, -, he⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hne)
  have h : ContDiffAt ℝ n (g ∘ F) (x, t) := g.contDiff.contDiffAt.comp _ hf
  have h' : HasDerivAt (fun u => (g ∘ F) (x, u)) (g v) t := g.hasFDerivAt.comp_hasDerivAt t hv
  have h0 : g (F (x, t)) = 0 := by rw [hz, map_zero]
  obtain ⟨T, ht, hd, -, hu⟩ := exists_implicit h hn h0 (fderiv_isInvertible_real (by
    rw [h'.deriv, he]; exact norm_ne_zero_iff.mpr hne))
  exact ⟨T, ht, hd, hu.mono (fun p h e => h.mp (by rw [Function.comp_apply, e, map_zero]))⟩

-- If the local solution relation has nonmeagre projection on the base,
-- then somewhere it admits a smooth local section.
private theorem exists_lift (R : Set (E × ℝ)) (F : E × ℝ → Z)
    (hm : ¬ IsMeagre (Prod.fst '' R))
    (h : ∀ x t, (x, t) ∈ R →
      ContDiffAt ℝ 1 F (x, t) ∧
      (∀ᶠ p in 𝓝 (x, t), p ∈ R ↔ F p = 0) ∧
      ∃ v, HasDerivAt (fun u => F (x, u)) v t ∧ v ≠ 0) :
    ∃ y : E, ∃ T : E → ℝ, ContDiffAt ℝ 1 T y ∧ ∀ᶠ z in 𝓝 y, (z, T z) ∈ R := by
  obtain ⟨⟨x, t⟩, hx, hm'⟩ := exists_meagre_support _ hm
  obtain ⟨hd, hr, v, hv, hne⟩ := h x t hx
  obtain ⟨T, rfl, hT, hu⟩ :=
    exists_implicit_time hd one_ne_zero (hr.self_of_nhds.mp hx) hv hne
  let G := fun z => F (z, T z)
  have hc : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 G z :=
    (hd.comp x (contDiffAt_id.prodMk hT)).eventually (by decide)
  have e := (hc.and (hT.eventually (by decide))).and
    ((continuousAt_id.prodMk_nhds hT.continuousAt).eventually hr)
  obtain ⟨V, hvx, hvc, hV⟩ := exists_mem_nhds_isClosed_subset e
  let W := V ∩ G ⁻¹' {0}
  have cw : IsClosed W := ContinuousOn.preimage_isClosed_of_isClosed
    (fun _ hz => (hV hz).1.1.continuousAt.continuousWithinAt) hvc isClosed_singleton
  have nw : (interior W).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro emp
    have hw := (cw.isNowhereDense_iff.mpr emp).isMeagre
    apply hm' _ ((hr.and hu).and (continuous_fst.continuousAt.eventually hvx))
    refine hw.mono ?_
    rintro _ ⟨⟨z, u⟩, ⟨⟨⟨eqn, usol⟩, hz⟩, hy⟩, rfl⟩
    have he : T z = u := usol (eqn.mp hy)
    subst u
    exact ⟨hz, eqn.mp hy⟩
  obtain ⟨y, hy⟩ := nw
  exact ⟨y, T, (hV (interior_subset hy).1).1.2,
    eventually_of_mem (mem_interior_iff_mem_nhds.mp hy)
      fun z hz => (hV hz.1).2.mpr hz.2⟩

private theorem pull_reg [FiniteDimensional ℝ Z]
    {ι : Type} [Fintype ι] {d : ℕ} {R : RegSys ι d Z} (hr : R.Valid)
    (hn : ∀ {z w t}, R.PassOrd z w t → R.vec w ≠ 0)
    {Ω : Bil Z} (hΩ : R.Compatible Ω)
    {x : E} {f g : E → Z} {e : ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : ∀ᶠ y in 𝓝 x, R.H (f y) = e)
    (hp : ∀ᶠ y in 𝓝 x, ∃ t, R.PassOrd (f y) (g y) t) :
    pull Ω (fderiv ℝ g x) = pull Ω (fderiv ℝ f x) := by
  have c {u : E → Z} (hu : ContDiffAt ℝ 1 u x) :
      ContinuousAt (fun y => pull Ω (fderiv ℝ u y)) x :=
    (contDiffAt_pull2 (m := 0) (σ := fun _ => Ω) contDiffAt_const hu
      (by rw [zero_add])).continuousAt
  by_contra ne
  have hne := ((c hg).ne_iff_eventually_ne (c hf)).mp ne
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hp.and
    ((hf.eventually (by decide)).and ((hg.eventually (by decide)).and
      ((eventually_eventually_nhds.mpr he).and hne))))

  -- On U, find a differentiable lift, and use passage symplecticity.
  let S := {p : E × ℝ | p.1 ∈ U ∧ R.PassOrd (f p.1) (g p.1) p.2}
  have hm : ¬ IsMeagre (Prod.fst '' S) := by
    refine fun hm => not_isMeagre_of_isOpen ho ⟨x, hx⟩ (hm.mono (fun y hy => ?_))
    obtain ⟨t, ht⟩ := (hU hy).1
    exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
  let F := fun p : E × ℝ => R.flowOrd p.2 (f p.1) - g p.1
  refine (exists_lift S F hm ?_).elim ?_
  · intro y t h
    have hp' := h.2
    obtain ⟨-, hf', hg', -⟩ := hU h.1
    have hf'' := contDiffAt_snd.prodMk (hf'.comp (y, t) contDiffAt_fst)
    refine ⟨(((hr.analyticAt_flowOrd hp').contDiffAt).comp
        (f := fun p : E × ℝ => (p.2, f p.1)) (y, t) hf'').sub
      (hg'.comp (f := Prod.fst) (y, t) contDiffAt_fst), ?_, _,
      (hr.hasDerivAt_flowOrd hp').sub_const (g y), hn hp'⟩
    have ht := hf''.continuousAt.eventually (hr.eventually_passOrd hp')
    have hu : ∀ᶠ p in 𝓝 (y, t), p.1 ∈ U := continuous_fst.continuousAt (ho.mem_nhds h.1)
    refine (hu.and ht).mono fun p hc => ⟨fun h' => sub_eq_zero.mpr (h'.2.flowOrd hr),
      fun e => ⟨hc.1, ?_⟩⟩
    rw [← (sub_eq_zero.mp e)]
    exact hc.2
  · rintro y ⟨T, hT, he⟩
    obtain ⟨-, hf', hg', he', ne'⟩ := hU he.self_of_nhds.1
    have hz : fderiv ℝ (fun y => R.H (f y)) y = 0 :=
      ((hasFDerivAt_const e y).congr_of_eventuallyEq he').fderiv
    have e := hr.pull_passOrd hΩ (hf'.differentiableAt one_ne_zero)
      (hg'.differentiableAt one_ne_zero) (hT.differentiableAt one_ne_zero)
      (he.mono fun _ h => h.2)
    rw [hz, wedge1_zero_right] at e
    exact ne' (e.trans (add_zero (pull Ω (fderiv ℝ f y))))

open Dim

local instance (D : Dim) : Nontrivial D.Body := by
  unfold Body
  rw [D.size]; infer_instance

variable {D : Dim} {m : Mass D.Body} {e lam : ℝ}

private theorem pull_pass
    {f g : E → D.State} {x : E}
    (hm : m.Pos) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : ∀ᶠ z in 𝓝 x, m.H (f z) = e)
    (hp : ∀ᶠ z in 𝓝 x, ∃ t, m.Pass t (f z) (g z)) :
    pull (ofPairing m.pairing) (fderiv ℝ g x) =
      pull (ofPairing m.pairing) (fderiv ℝ f x) := by
  rw [← hm.reg_H] at he
  refine pull_reg (hm.reg_valid D.d) ?_ (hm.reg_compatible _) hf hg he hp
  intro z w t h
  have hw := Mass.Pass.right_mem (m := m) h hm
  rw [hm.reg_vec hw]
  exact hm.vec_ne_zero hw

variable {S : D.Base → ℝ} {f g : D.Box → D.State} {x : D.Box}

private theorem section_pass
    {F : D.Box → D.Box}
    (hin : ChartAt lam m e S f x) (hout : ChartAt lam m e S g (F x))
    (hd : ContDiffAt ℝ 1 F x)
    {i a fwd} (hp : ∀ᶠ z in 𝓝 x, D.Pass i m lam a fwd (f z) (g (F z))) :
    IsSectionAt lam S F x := by
  obtain ⟨_, p⟩ := hp.self_of_nhds
  have hm := p.pos
  have join : ∀ᶠ z in 𝓝 x, ∃ t, m.Pass t (f z) (g (F z)) := by
    refine hp.mono (fun z hz => ?_)
    obtain ⟨_, h⟩ := hz
    exact ⟨_, h.pass⟩
  refine ⟨hd, hin.pos, hout.pos, hin.analytic_S.contDiffAt,
    hout.analytic_S.contDiffAt, ?_, ?_⟩
  · filter_upwards [join, hin.angular, hd.continuousAt.eventually hout.angular]
      with z hz hin' hout'
    obtain ⟨_, h⟩ := hz
    exact hout'.symm.trans ((h.angular hm).trans hin')
  · have eqn := pull_pass hm hin.analytic.contDiffAt
      (hout.analytic.contDiffAt.comp x hd) hin.energy join
    rw [fderiv_comp x hout.analytic.differentiableAt (hd.differentiableAt one_ne_zero),
      pull_comp, hout.preserves.pull_eq, hin.preserves.pull_eq] at eqn
    exact preserves_iff.mpr eqn

omit [FiniteDimensional ℝ E] in
/-- Nondegenerate pullback + constant energy give transversality to flow. -/
public theorem transverse_of_isSymp {f : E → D.State} {x : E}
    (hm : m.Pos) (ho : f x ∈ ordinary)
    (he : ∀ᶠ z in 𝓝 x, m.H (f z) = e)
    (hd : DifferentiableAt ℝ f x)
    (hs : IsSymp (pull (ofPairing m.pairing) (fderiv ℝ f x))) :
    Function.Injective (fderiv ℝ f x) ∧ (m.vf D.d).vec (f x) ∉ range (fderiv ℝ f x) := by
  refine ⟨(preserves_pull _ _).injective hs, ?_⟩
  rintro ⟨v, hv⟩
  -- The flow direction is symplectic-orthogonal by constant energy.
  have deng := (m.hasFDerivAt_H ho).comp x hd.hasFDerivAt
  have eqn := deng.unique ((hasFDerivAt_const e x).congr_of_eventuallyEq he)
  have hz : v = 0 := by
    refine hs.eq_zero (fun w => ?_)
    rw [← preserves_pull, hv]
    exact DFunLike.congr_fun eqn w
  exact hm.vec_ne_zero ho (hv.symm.trans (by rw [hz, ContinuousLinearMap.map_zero]))

private theorem chart_transverse (hr : lam ≠ 0) (hm : m.Pos) (h : ChartAt lam m e S f x) :
    Function.Injective (fderiv ℝ f x) ∧ (m.vf D.d).vec (f x) ∉ range (fderiv ℝ f x) := by
  apply transverse_of_isSymp hm h.ordinary h.energy h.analytic.differentiableAt
  rw [h.preserves.pull_eq]
  exact D.isSymp_vform hr h.pos h.analytic_S.differentiableAt

/-- Geometric properties of the encounter charts, passes and flux. -/
public theorem geometryTheorem : Geometry where
  compose := Pass.composable
  isSymp := isSymp_vform _
  chart := chart_transverse
  dim := finrank_box
  pull := pull_pass
  isSectionAt hin hout hd hp := section_pass hin hout hd hp
  carries_flux := Dim.carries_flux _

end OAI.MathematicalPhysics.NewtonianGravity.Three
