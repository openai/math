module

import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoProvider
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Connector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Jacobi conventions

A complement to the emitter modules. We prove the equivalence alluded to in
`Emitter.Headline`: on an interval in a sufficiently regular region, variational
Jacobi fields are exactly solutions of the Jacobi equation (`IsJacPair` from the
Jacobi transfer norm). We concern ourselves here with ordinary Jacobi fields, not
screen projection or descent.

See `Lor.GeoOn.isJacobiOn_iff`.

Outline: the differential of the geodesic flow in an initial-phase direction
produces a Jacobi field in both senses (commutator identity for the resulting
variation). C¹ variation fields are all of this form, using compact subintervals.
ODE solutions are all of this form too, by matching initial data and using
uniqueness (we test against solutions via the Wronskian).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Matrix Topology

open scoped Assembly.Main

variable {M : Mfd 4} {g : Lor M} {U : Set M}
  {γ : ℝ → Tangent M} {I : Set ℝ} {a t : ℝ}

/-! ## The commutator proof for C² variations -/

private lemma cov₁_eq {P : ℝ × ℝ → M} {X Y : ℝ × ℝ → V 4}
    (e : X =ᶠ[𝓝 (0, t)] Y) :
    M.cov₁ g.mat P X (0, t) = M.cov₁ g.mat P Y (0, t) := by
  dsimp [Mfd.cov₁, Mfd.covAlong]
  rw [e.eq_of_nhds]
  congr 1
  apply EventuallyEq.deriv_eq
  have h : Tendsto (fun s => (s, t)) (𝓝 (0 : ℝ)) (𝓝 (0, t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually e] with s hs
  rw [hs]

private lemma pair {P : ℝ × ℝ → M} {V : ℝ × ℝ → V 4}
    {D : Set (ℝ × ℝ)} {hr : Reg M 2}
    (op : IsOpen D) (mem : ∀ t ∈ I, (0, t) ∈ D)
    (ctr : ∀ t ∈ I, Tangent.mk (P (0, t)) (V (0, t)) = γ t)
    (geo : ∀ s, g.GeoOn (fun t => ⟨P (s, t), V (s, t)⟩) {t | (s, t) ∈ D})
    (cd : ∀ t ∈ I, CdAt (line ×ᵐ line) (M.TM hr) 2 (fun q => ⟨P q, V q⟩) (0, t))
    (met : ∀ p ∈ D, M.IsMetricAt 2 g.mat (P p)) :
    g.IsJacPair γ I (fun t => (M.vel₁ P (0, t), M.cov₁ g.mat P V (0, t))) := by
  have cov {p} (hp : p ∈ D) : M.vel₂ P p = V p ∧ M.cov₂ g.mat P V p = 0 := by
    rcases p with ⟨s, t⟩
    have h := (geo s t hp).hasCovAt
      ((op.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp)
    exact ⟨HasVelAt.vel h.hasVel, h.eq_covAlong⟩
  intro t ht
  have hc : EqOn (fun r => (γ r).base) (fun r => P (0, r)) I :=
    fun _ h => congrArg Tangent.base (ctr _ h).symm
  rw [← ctr _ ht]
  have hp := mem t ht
  have me := met _ hp
  have c := cd _ ht
  have c₁ := c.of_le (show 1 ≤ _ by decide)
  have hD := eventually_mem_set.mpr (op.mem_nhds hp)
  constructor
  · have e : M.vel₂ P =ᶠ[𝓝 (0, t)] V := hD.mono fun _ h => (cov h).1
    have h := (c₁.congr_of_eventuallyEq
      (f' := fun q => Tangent.mk (P q) (M.vel₂ P q)) (by
        filter_upwards [e] with q h; rw [h])).torsion_c1 (me.of_le (by decide))
    rw [cov₁_eq e, e.eq_of_nhds] at h
    exact h.within.congr hc (fun _ _ => rfl) ht
  · have hm := hD.mono met
    have zero : M.cov₁ g.mat P (M.cov₂ g.mat P V) (0, t) = 0 := by
      rw [cov₁_eq (Y := fun _ => 0) (hD.mono fun _ h => (cov h).2)]
      apply ConnectAPI.eq_covAlong
      apply Mfd.hasCov_zero
      have left : CdAt line (line ×ᵐ line) 1 (fun s => (s, t)) 0 :=
        (cdAt_iff_contDiffAt line (line ×ᵐ line)).mpr (contDiffAt_id.prodMk contDiffAt_const)
      exact ((c₁.comp _ left).tangentBase.hasVelAt le_rfl)
    have eq : M.cov₂ g.mat P (M.cov₁ g.mat P V) (0, t) =
        M.riemannOp g.mat (P (0, t)) (V (0, t)) (V (0, t)) (M.vel₁ P (0, t)) := by
      have comm := c.cov_comm hm
      rw [zero, zero_sub, (cov hp).1] at comm
      rw [neg_eq_iff_eq_neg.mp comm]
      refine ext_bil_right me.det_ne fun u => ?_
      rw [bil_neg_right, Mfd.bil_riemannOp, Mfd.bil_riemannOp,
        me.riemannApply_skew_right, neg_neg]
    have right : CdAt line (line ×ᵐ line) 1 (fun s => (0, s)) t :=
      (cdAt_iff_contDiffAt line (line ×ᵐ line)).mpr (contDiffAt_const.prodMk contDiffAt_id)
    have der : M.HasCovAt g.mat (fun r => P (0, r)) (fun r => M.cov₁ g.mat P V (0, r))
        (M.vel₂ P (0, t)) (M.cov₂ g.mat P (M.cov₁ g.mat P V) (0, t)) t := by
      apply ConnectAPI.hasCovAt _ g.mat (hr := hr)
      exact (c.cd_cov₁ (k := 1) hm).comp _ right
    rw [(cov hp).1, eq] at der
    exact der.within.congr hc (fun _ _ => rfl) ht

/-! ## Flow differential -/

private def differential (hg : g.Regular 2 U)
    (p : Tangent M) (v : V (4 + 4)) (r : ℝ) : V 4 :=
  jac (M.TM hg.reg₂) M (fun q => g.pos U q r) p *ᵥ v

private lemma differential_vel (hg : g.Regular 2 U)
    {p : Tangent M} {β : ℝ → Tangent M} (hβ : β 0 = p)
    {v : V (4 + 4)} (hv : HasVelAt (M.TM hg.reg₂) β v 0)
    {r : ℝ} (life : g.Lives U p r) :
    HasVelAt M (fun s => g.pos U (β s) r) (differential hg p v r) 0 := by
  subst p
  have h : CdAt (M.TM hg.reg₂) M 1 (fun q => g.pos U q r) (β 0) :=
    (life.cdAt_pos_one hg).comp _ (((M.TM hg.reg₂).reg_one (β 0)).prodMk cdAt_const)
  exact (h.hasJacAt le_rfl).comp_hasVelAt _ hv

private lemma in_charts {hr : Reg M 2} {F : ℝ × ℝ → Tangent M} {p : ℝ × ℝ}
    (hf : CdAt (line ×ᵐ line) (M.TM hr) 1 F p)
    {e : OpenPartialHomeomorph M (V 4)} (he : IsChart M 2 e)
    (mem : (F p).base ∈ e.source) :
    ContDiffAt ℝ 1 (fun q => (e (F q).base, jac M (flat 4) e (F q).base *ᵥ (F q).vec)) p := by
  have he₁ : IsChart M 1 e := he.of_le (by decide)
  have c := ((he₁.isChart_lift (k := 1) hr he).cdAt (x := F p) mem).comp _ hf
  rw [cdAt_iff_contDiffAt] at c
  simpa only [Function.comp_def, he₁.lift_apply, tangentCoords,
    ContinuousLinearEquiv.symm_apply_apply] using
      (vprod 4 4).symm.contDiff.contDiffAt.comp p c

/-- Given any Cauchy data, we can realize their solution in both senses via the flow.
The variation will be C² at the center (flow any C² curve of phases for these data),
so we can use `pair`. -/
private lemma both (geo : g.GeoOn γ I) (ord : I.OrdConnected)
    (hg : g.Regular 3 U) (maps : MapsTo (fun t => (γ t).base) I U)
    (ha : a ∈ I) (z : V 4 × V 4) :
    ∃ w, g.IsJacPair γ I w ∧ w a = z ∧
      (∀ t ∈ I, (w t).1 = differential (hg.of_le (by decide)) (γ a)
        (M.liftConn g.mat (γ a) z.1 z.2) (t - a)) ∧
      ∀ J, EqOn J (fun t => (w t).1) I → g.IsJacobiOn γ J I := by
  have reg : g.Regular 2 U := hg.of_le (by decide)
  let TM := M.TM hg.reg₂
  have locale : CdAt TM TM 2 id (γ a) :=
    (reg.regAt (maps ha)).id_TM hg.reg₂
  obtain ⟨β, β0, v, cβ⟩ := exists_curve_hasVelAt (M := TM) 0 (γ a)
    (M.liftConn g.mat (γ a) z.1 z.2) locale
  let R := line ×ᵐ line
  let F : ℝ × ℝ → Tangent M := fun q => g.flow U (β q.1) (q.2 - a)
  let P := fun q => (F q).base
  let X := fun q => (F q).vec
  let f : ℝ × ℝ → Tangent M × ℝ := fun q => (β q.1, q.2 - a)
  have smooth (t : ℝ) : CdAt R (TM ×ᵐ line) 2 f (0, t) :=
    (cβ.comp _ ((cdAt_iff_contDiffAt R line).mpr contDiffAt_fst)).prodMk
      ((cdAt_iff_contDiffAt R line).mpr (contDiffAt_snd.sub contDiffAt_const))
  have life {t} (ht : t ∈ I) := geo.lives maps (ord.uIcc_subset ha ht)
  have lives {t} (ht : t ∈ I) : g.Lives U (β 0) (t - a) := β0.symm ▸ life ht
  have cd : ∀ t ∈ I, CdAt R TM 2 F (0, t) := fun t ht =>
    ((lives ht).cdAt_flow (k := 2) hg (by decide) (by decide)).comp _ (smooth t)
  let D := interior {q | CdAt R TM 1 F q ∧ g.Lives U (β q.1) (q.2 - a)}
  have mem : ∀ t ∈ I, (0, t) ∈ D := by
    intro t ht
    rw [show D = interior _ from rfl, mem_interior_iff_mem_nhds]
    exact (((cd t ht).of_le (by decide)).eventually R.reg_one TM.reg_one (by decide)).and
      ((smooth t).continuousAt.eventually ((lives ht).eventually reg))
  have d₁ {q} (h : q ∈ D) := (interior_subset h).1
  have ctr : ∀ t ∈ I, F (0, t) = γ t := by
    intro t ht; simp only [F, β0, geo.flow_sub reg maps (ord.uIcc_subset ha ht)]
  have rays : ∀ s, g.GeoOn (fun t => F (s, t)) {t | (s, t) ∈ D} := by
    intro s
    have m : MapsTo (fun t => -a + t) {t | (s, t) ∈ D} (g.life U (β s)) := by
      intro t ht; dsimp; rw [add_comm, ← sub_eq_add_neg]; exact (interior_subset ht).2
    simpa only [add_comm (-a), ← sub_eq_add_neg] using
      (reg.geoOn_flow _).shift _ m
  have dv {t} (ht : t ∈ I) := differential_vel reg β0 v (life ht)
  refine ⟨_, pair (P := P) (V := X) isOpen_interior mem ctr rays cd
    (fun _ h => reg.isMetricAt (interior_subset h).2.pos_mem),
    ?_, fun _ ht => (dv ht).vel, ?_⟩
  · have h : M.HasCovAt g.mat (fun s => P (s, a)) (fun s => X (s, a)) z.1 z.2 0 := by
      apply (Mfd.hasCov_iff_hasVel hg.reg₂).mpr
      change HasVelAt TM (fun s => F (s, a)) (M.liftConn g.mat (F (0, a)) _ _) _
      simpa only [F, sub_self, flow_zero, β0] using v
    exact Prod.ext (HasVelAt.vel h.hasVel) h.eq_covAlong
  · intro J he
    refine ⟨D, F, isOpen_interior, fun t h => ⟨mem t h, ctr t h⟩,
      fun _ h => (d₁ h).tangentBase.continuousAt.continuousWithinAt,
      rays, fun e c => ⟨fun _ h => in_charts (d₁ h) c, ?_⟩⟩
    intro t ht
    rw [← ctr t ht, he ht]
    have v' : HasVelAt M (fun s => P (s, t)) (M.vel₁ P (0, t)) 0 := by
      simpa only [← (dv ht).vel] using! dv ht
    exact v'.chart (c.of_le (by decide))

/-- Any C¹ variation field comes from the flow differential. -/
private lemma via_flow (geo : g.GeoOn γ I) (ord : I.OrdConnected)
    (hg : g.Regular 2 U) (maps : MapsTo (fun t => (γ t).base) I U)
    (ha : a ∈ I) {J : ℝ → V 4} (h : g.IsJacobiOn γ J I) :
    ∃ v, ∀ t ∈ I, J t = differential hg (γ a) v (t - a) := by
  obtain ⟨D, F, op, ctr, cont, rays, field⟩ := h
  let β := fun s => F (s, a)
  have init : ∃ v, HasVelAt (M.TM hg.reg₂) β v 0 := by
    let x := (β 0).base
    have m := (ctr _ ha).1
    have c := ((field _ (hg.reg₂.isChart x)).1 _ m (M.mem x)).comp (0 : ℝ)
      (contDiffAt_id.prodMk contDiffAt_const)
    have c' := (vprod 4 4).contDiff.contDiffAt.comp _ c
    refine ⟨_, hasVelAt_iff_chart.mpr
      ⟨(Tangent.tendsto_iff x (M.mem x)).mpr ⟨?_, c.snd.continuousAt⟩,
        (c'.differentiableAt (by simp)).hasDerivAt⟩⟩
    exact (cont.continuousAt (op.mem_nhds m)).tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  obtain ⟨v, hv⟩ := init
  refine ⟨v, fun t ht => ?_⟩
  have dv := differential_vel hg (ctr _ ha).2 hv (geo.lives maps (ord.uIcc_subset ha ht))
  have e : (fun s => (F (s, t)).base) =ᶠ[𝓝 0] (fun s => g.pos U (β s) (t - a)) := by
    have sub : {0} ×ˢ uIcc a t ⊆ D ∩ (fun p => (F p).base) ⁻¹' U := by
      rintro ⟨_, r⟩ ⟨rfl : _ = 0, hr⟩
      have hr' := ord.uIcc_subset ha ht hr
      exact ⟨(ctr _ hr').1, show (F (0, r)).base ∈ U from (ctr _ hr').2.symm ▸ maps hr'⟩
    obtain ⟨A, B, o, -, i, j, s⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_uIcc (cont.isOpen_inter_preimage op hg.isOpen) sub
    filter_upwards [o.mem_nhds (i rfl)] with u hu
    have m {r} (hr : r ∈ uIcc a t) := s (show (u, r) ∈ _ from ⟨hu, j hr⟩)
    exact congrArg Tangent.base (((rays u).mono fun _ h => (m h).1).flow_sub hg
      (fun _ h => (m h).2) (Subset.refl (uIcc a t))).symm
  have dv' := (hasVelAt_iff_chart.mp (dv.congr_of_eventuallyEq e)).2
  rw [(ctr _ ht).2] at dv'
  have d := (field _ (hg.reg₂.isChart _)).2 _ ht (M.mem _)
  rw [jac_chart, Matrix.one_mulVec] at d
  exact d.unique dv'

/-! ## Uniqueness via Wronskian -/

private def W (g : Mat 4 4) (x y : V 4 × V 4) :=
  bil g x.1 y.2 - bil g x.2 y.1

private lemma wronskian (ord : I.OrdConnected)
    (hg : g.Regular 2 U) (maps : MapsTo (fun t => (γ t).base) I U)
    {x y : ℝ → V 4 × V 4} (hx : g.IsJacPair γ I x) (hy : g.IsJacPair γ I y)
    (ha : a ∈ I) (ht : t ∈ I) :
    W (g.mat (γ t).base) (x t) (y t) = W (g.mat (γ a).base) (x a) (y a) := by
  have d : ∀ s ∈ I, HasDerivWithinAt (fun r => W (g.mat (γ r).base) (x r) (y r)) 0 I s := by
    intro s hs
    have m := hg.isMetricAt (maps hs)
    have m₁ := m.of_le (show 1 ≤ _ by decide)
    have h := ((hx s hs).1.hasDeriv_bil (hy s hs).2 m₁).sub
      ((hx s hs).2.hasDeriv_bil (hy s hs).1 m₁)
    rw [bil_comm m.isSymm (M.riemannOp _ _ _ _ _), Mfd.bil_riemannOp, Mfd.bil_riemannOp,
      m.riemannApply_swap, m.riemannApply_skew_left, m.riemannApply_skew_right,
      neg_neg, add_comm, sub_self] at h
    exact h
  simpa [sub_eq_zero] using ord.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) d (fun _ _ => norm_zero.le) ha ht

/-- The variational Jacobi fields are exactly solutions of the Jacobi equation,
on any interval, along a geodesic staying in an open set of regularity 3. -/
public theorem GeoOn.isJacobiOn_iff (geo : g.GeoOn γ I) (ord : I.OrdConnected)
    (hg : g.Regular 3 U) (maps : MapsTo (fun t => (γ t).base) I U)
    {J : ℝ → V 4} :
    g.IsJacobiOn γ J I ↔ ∃ K : ℝ → V 4, g.IsJacPair γ I (fun t => (J t, K t)) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact iff_of_true
      ⟨∅, fun p => γ p.2, isOpen_empty, by simp, continuousOn_empty _,
        fun _ => geo, fun _ _ => by simp⟩
      ⟨J, fun _ h => h.elim⟩
  have reg : g.Regular 2 U := hg.of_le (by decide)
  constructor
  · intro h
    obtain ⟨v, hv⟩ := via_flow geo ord reg maps ha h
    obtain ⟨w, hw, -, dw, -⟩ := both geo ord hg maps ha
      (((vprod 4 4).symm v).1, M.connect g.mat (γ a) v)
    have e : EqOn J (fun t => (w t).1) I := by
      intro t ht; dsimp
      rw [dw _ ht, hv _ ht, M.liftConn_connect]
    refine ⟨fun t => (w t).2, fun t ht => ⟨(hw t ht).1.congr (fun _ _ => rfl) e ht, ?_⟩⟩
    dsimp
    rw [e ht]
    exact (hw t ht).2
  · rintro ⟨K, h⟩
    obtain ⟨x, hx, xa, -, variation⟩ := both geo ord hg maps ha (J a, K a)
    refine variation J fun t ht => ext_bil_left (hg.isMetricAt (maps ht)).det_ne fun u => ?_
    obtain ⟨y, hy, yt, -⟩ := both geo ord hg maps ht (0, u)
    have e : W (g.mat (γ t).base) (J t, K t) (y t) = W (g.mat (γ t).base) (x t) (y t) := by
      rw [wronskian ord reg maps h hy ha ht, wronskian ord reg maps hx hy ha ht, xa]
    simpa only [yt, W, bil_zero_right, sub_zero] using e

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
