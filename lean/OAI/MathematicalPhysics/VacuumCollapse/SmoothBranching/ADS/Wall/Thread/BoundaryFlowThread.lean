module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryExtension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEModePath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Vertical threads in marked spacetimes

In a Dirichlet region (possibly with no wall in sight), we can choose
a smooth timelike field moving vertically along the wall. Its flow
preserves the region (locally, and hence globally on its lifetime),
tracks constant marking angle and has strictly increasing marking
time on wall. If the field is normalized using a temporal function,
of course that function measures elapsed parameter.

The main output `Plate.cloth` takes a suitably causal compact set with a
cross section and temporal function, and produces adapted coordinates.
It works for any cross section. Also a version (`Plate.hem`) that tracks
the spatial disk, and a variant (`at_slice`) for representing initial
data in a neighborhood of the slice.

This is an ingredient in the coordinate constructions for the reflecting
problem, ADf3 through ADm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Thread

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {k : ℕ∞ω} {M : Mfd 4} {W : Wall M} {U O K : Set M} {x : M}
  {D : Set cyl} {f : cyl → M} {q : cyl}

/-! ## The wall vector -/

private lemma vertical_prod : vprod 1 2 (1, 0) = (Pi.single 0 1 : V 3) := by
  ext i; fin_cases i <;> rfl

lemma vel_vertical (t : ℝ) (θ : sph 2) :
    HasVelAt cyl (fun r => (r, θ)) (Pi.single 0 1) t := by
  rw [← vertical_prod]
  exact (hasVelAt_line_iff.mpr (hasDerivAt_id' _)).prodMk hasVelAt_const

lemma jac_cyl_chart_vertical {p : cyl} (hq : q ∈ (cyl.chart p).source) :
    jac cyl (flat 3) (cyl.chart p) q *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  apply ((vel_vertical q.1 q.2).chart (cyl.isChart p) hq).unique
  have h : HasDerivAt (fun r : ℝ => ((fun _ => r : V 1),
      (sph 2).chart p.2 q.2)) ((1 : V 1), 0) q.1 :=
    (hasDerivAt_pi.mpr (fun _ => hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
  rw [← vertical_prod]
  exact (vprod 1 2).hasFDerivAt.comp_hasDerivAt _ h

lemma cd_vertical : Cd cyl (cyl.TM reg_cyl) k (fun q => ⟨q, Pi.single 0 1⟩) := by
  intro q
  refine (cdAt_tangent_iff_of_reg (reg_cyl _) (cyl.mem q)).2
    ⟨reg_cyl _, (cdAt_const (y := (Pi.single 0 1 : V 3))).congr_of_eventuallyEq ?_⟩
  filter_upwards [(cyl.chart q).open_source.mem_nhds (cyl.mem q)] with y hy using
    jac_cyl_chart_vertical hy

private def AtFace (W : Wall M) (k : ℕ∞ω) (U : Set M) (x : M) (v : V 4) : Prop :=
  ∀ ⦃D f⦄, W.IsParam (k+1) U D f → ∀ ⦃q⦄, q ∈ D → f q = x →
    v = jac cyl M f q *ᵥ Pi.single 0 1

private lemma local_face (h : W.Dirichlet (k+1) U) (hx : x ∈ W.face U) :
    ∃ v : M → Tangent M, ∀ᶠ y in 𝓝 x,
      CdAt M (M.TM h.reg₂) k v y ∧
      (y ∈ W.face U → (v y).base = y ∧ W.h.time y (v y).vec ∧
        AtFace W k U y (v y).vec) := by
  obtain ⟨D, f, p, q, hq, rfl⟩ := h.param_exists x hx
  obtain ⟨r, hr⟩ := p.retraction h.toBasic hq
  refine ⟨tangentMap cyl M f ∘ fun y => ⟨r y, Pi.single 0 1⟩, ?_⟩
  filter_upwards [hr] with y hy
  refine ⟨?_, fun he => ?_⟩
  · exact ((p.cdAt hy.2.1).tangentMap reg_cyl h.reg₂).comp _
      ((cd_vertical _).comp _ (hy.1.of_le le_self_add))
  · have he' := hy.2.2 he.2
    have ht := p.time _ hy.2.1
    rw [he'] at ht
    refine ⟨he', ht, ?_⟩
    intro D' f' p' q' hq' he''
    obtain rfl : q' = r y := (p'.mark_eq hq' he'').symm.trans (p.mark_eq hy.2.1 he')
    rw [jac_congr (p'.unique h.toBasic p hq' hy.2.1 (he''.trans he'.symm))]
    rfl

/-! ## Constructing the field -/

structure Env (W : Wall M) (k : ℕ∞ω) (U O : Set M) : Prop where
  low : 1 ≤ k
  wall : W.Dirichlet (k+1) U
  reg : W.h.Regular k O
  side : ∀ x ∈ O, 0 ≤ W.Ω x ↔ x ∈ U
  cont : ∀ x ∈ O, ContinuousAt W.Ω x

lemma exists_env (lo : 1 ≤ k) (h : W.Dirichlet (k+1) U) :
    ∃ O, U ⊆ O ∧ Env W k U O := by
  obtain ⟨P, hs, hr⟩ := h.regularNear
  obtain ⟨Q, ho, hs', hc⟩ := h.cdNear
  obtain ⟨R, hR, he⟩ := h.isOpen.exists_open
  refine ⟨P ∩ (Q ∩ R), subset_inter hs (subset_inter hs' ?_),
    lo, h, (hr.of_le le_self_add).mono (hr.isOpen.inter (ho.inter hR)) inter_subset_left,
    ?_, fun x hx => (hc.cdAt (ho.mem_nhds hx.2.1)).continuousAt⟩
  · rw [he]; exact inter_subset_right
  · intro x hx
    rw [he]; exact (and_iff_left hx.2.2).symm

lemma Env.mono (h : Env W k U O) {P : Set M} (ho : IsOpen P) (hs : P ⊆ O) :
    Env W k U P :=
  ⟨h.low, h.wall, h.reg.mono ho hs, fun _ hx => h.side _ (hs hx),
    fun _ hx => h.cont _ (hs hx)⟩

private def Env.Step (e : Env W k U O) (x : M) (v : M → V 4) : Prop :=
  CdAt M (M.TM e.wall.reg₂) k (fun y => ⟨y, v y⟩) x ∧ W.h.time x (v x) ∧ AtFace W k U x (v x)

private lemma Env.step_local_aux (e : Env W k U O) (hx : x ∈ O) :
    ∃ v : M → Tangent M, (v x).base = x ∧ W.h.time x (v x).vec ∧
      ∀ᶠ y in 𝓝 x, CdAt M (M.TM e.wall.reg₂) k v y ∧
        (y ∈ W.face U → (v y).base = y ∧ AtFace W k U y (v y).vec) := by
  by_cases he : W.Ω x = 0
  · have hx' : x ∈ W.face U := ⟨(e.side _ hx).mp he.ge, he⟩
    obtain ⟨v, hv⟩ := local_face e.wall hx'
    obtain ⟨h, h', -⟩ := hv.self_of_nhds.2 hx'
    exact ⟨v, h, h', hv.mono fun _ hy => ⟨hy.1, fun h => ⟨(hy.2 h).1, (hy.2 h).2.2⟩⟩⟩
  · obtain ⟨w, hw⟩ := (e.reg.good _ hx).exists_time
    exact ⟨fun _ => ⟨x, w⟩, rfl, hw,
      ((e.cont _ hx).eventually_ne he).mono fun _ hy => ⟨cdAt_const, fun h => (hy h.2).elim⟩⟩

private lemma Env.step_local (e : Env W k U O) (hx : x ∈ O) :
    ∃ v, ∀ᶠ y in 𝓝 x, e.Step y v := by
  obtain ⟨u, hu, ht, hd⟩ := e.step_local_aux hx
  let a := M.chart x
  let c := Tangent.coord M a ∘ u
  let v y := jac (flat 4) M a.symm (a y) *ᵥ c y
  have ha := a.open_source.eventually_mem (M.mem x)
  have hc : ∀ᶠ y in 𝓝 x, CdAt M (M.TM e.wall.reg₂) k (fun y => ⟨y, v y⟩) y := by
    filter_upwards [ha, hd, e.reg.isOpen.mem_nhds hx,
      hd.self_of_nhds.1.tangentBase.continuousAt.eventually (a.open_source.eventually_mem
        (by rw [Function.comp_apply, hu]; exact M.mem x))] with y hay hy hyo hs
    refine (cdAt_tangent_iff_of_reg (e.reg.regAt hyo) hay).2
      ⟨(e.reg.regAt hyo).of_le le_self_add, (hy.1.tangentCoord hs).congr_of_eventuallyEq ?_⟩
    filter_upwards [a.open_source.mem_nhds hay] with z hz
    change jac M (flat 4) a z *ᵥ v z = c z
    unfold v
    rw [Matrix.mulVec_mulVec, (M.isChart x).jac_right_inv hz, Matrix.one_mulVec]
  have he y (hy : y ∈ a.source) (h : (u y).base = y) : v y = (u y).vec := by
    unfold v c Tangent.coord
    rw [Function.comp_apply, h, Matrix.mulVec_mulVec, (M.isChart x).jac_left_inv hy,
      Matrix.one_mulVec]
  rw [← he _ (M.mem x) hu] at ht
  refine ⟨v, ?_⟩
  filter_upwards [hc, hd, ha, hc.self_of_nhds.continuousAt
    ((e.reg.isOpen_time e.reg.isOpen).mem_nhds ⟨hx, ht⟩)] with y hy hdy hay ht
  refine ⟨hy, ht.2, ?_⟩
  intro D f p q hq eqn
  obtain ⟨h, hf⟩ := hdy.2 (eqn ▸ p.maps hq)
  rw [he y hay h]
  exact hf p hq eqn

lemma Env.high (e : Env W k U O) : k ≤ ∞ :=
  le_trans le_self_add e.wall.high

private lemma Env.exists_step (e : Env W k U O) :
    ∃ v, ∀ x ∈ O, e.Step x v := by
  refine patch_germs e.Step ?_ ?_ ?_
  · intro x _ f g hf he
    refine ⟨hf.1.congr_of_eventuallyEq ?_, he.self_of_nhds.symm ▸ hf.2⟩
    filter_upwards [he] with y hy
    rw [hy]
  · intro x hx
    obtain ⟨v, hv⟩ := e.step_local hx
    exact ⟨v, hv.filter_mono nhdsWithin_le_nhds⟩
  · intro _ _
    refine ⟨fun r v w => r • v + (1 - r) • w, by simp, by simp, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx b hb hr v w hv hw
    have hc := hb.cdAt ((e.reg.regAt hx).of_le le_self_add) e.high
    have he := add_sub_cancel (b x) 1
    refine ⟨CdAt.tangentAdd (hc.tangentSMul hv.1) ((cdAt_const.sub hc).tangentSMul hw.1),
      (e.reg.good _ hx).convex_time hv.2.1 hw.2.1 (hr x).1 (sub_nonneg.mpr (hr x).2) he,
      ?_⟩
    intro D f p q hq he'
    dsimp only
    rw [hv.2.2 p hq he', hw.2.2 p hq he', ← add_smul, he, one_smul]

/-- An ambient field with wall speed. -/
structure Loom (M : Mfd 4) where
  O : Set M
  v : M → V 4
  a : M → ℝ

structure March (W : Wall M) (k : ℕ∞ω) (U : Set M) (L : Loom M) : Prop
    extends Env W k U L.O where
  cd : ∀ x ∈ L.O, CdAt M (M.TM wall.reg₂) k (fun y => ⟨y, L.v y⟩) x
  time : ∀ x ∈ L.O, W.h.time x (L.v x)
  speedCd : ∀ x ∈ L.O, CdAt M line k L.a x
  pos : ∀ x ∈ L.O, 0 < L.a x
  vertical : ∀ ⦃D f⦄, W.IsParam (k+1) U D f → ∀ ⦃q⦄, q ∈ D → f q ∈ L.O →
    L.v (f q) = L.a (f q) • (jac cyl M f q *ᵥ Pi.single 0 1)

variable {L : Loom M} {τ : M → ℝ}

lemma exists_march (lo : 1 ≤ k) (h : W.Dirichlet (k+1) U) :
    ∃ L, March W k U L ∧ U ⊆ L.O ∧ L.a = 1 := by
  obtain ⟨O, hs, e⟩ := exists_env lo h
  obtain ⟨v, hv⟩ := e.exists_step
  refine ⟨⟨O, v, 1⟩, ⟨e, fun x hx => (hv x hx).1, fun x hx => (hv x hx).2.1,
    fun _ _ => cdAt_const, fun _ _ => zero_lt_one, ?_⟩, hs, rfl⟩
  intro D f p q hq hx
  simpa using (hv _ hx).2.2 p hq rfl

structure Pace (W : Wall M) (k : ℕ∞ω) (U : Set M) (L : Loom M) (τ : M → ℝ) : Prop
    extends March W k U L where
  temporal : W.h.TemporalOn τ L.O
  unit : ∀ x ∈ L.O, (jac M line τ x *ᵥ L.v x) 0 = 1

lemma Env.exists_pace (e : Env W k U O) (ht : W.h.TemporalOn τ O)
    (hc : ∀ x ∈ O, CdAt M line (k+1) τ x) : ∃ L, Pace W k U L τ ∧ L.O = O := by
  obtain ⟨v, hv⟩ := e.exists_step
  let d x := (jac M line τ x *ᵥ v x) 0
  have hp x (hx : x ∈ O) : 0 < d x :=
    (ht x hx).pos _ ((e.reg.good x hx).causal_of_time (hv x hx).2.1)
      ((e.reg.good x hx).ne_zero (hv x hx).2.1)
  let a x := (d x)⁻¹
  have ha x (hx : x ∈ O) : 0 < a x := inv_pos.mpr (hp x hx)
  have hd x (hx : x ∈ O) : CdAt M line k a x := by
    have h : CdAt M (line.TM reg_line) k
        (tangentMap M line τ ∘ fun y => ⟨y, v y⟩) x :=
      ((hc x hx).tangentMap e.wall.reg₂ reg_line).comp x (hv x hx).1
    have hi : CdAt M (flat 1) k (fun y => jac M line τ y *ᵥ v y) x :=
      (h.tangentCoord (line.mem _)).congr_of_eventuallyEq
        (Eventually.of_forall fun y =>
          (Tangent.coord_self (tangentMap M line τ ⟨y, v y⟩)).symm)
    exact (((cdAt_iff_contDiffAt (flat 1) line).mpr (contDiffAt_apply _ _ 0 _)).comp _ hi).inv
      (hp x hx).ne'
  refine ⟨⟨O, fun x => a x • v x, a⟩, ⟨⟨e, fun x hx => (hd x hx).tangentSMul (hv x hx).1,
    fun x hx => (e.reg.good x hx).time_smul (ha x hx) (hv x hx).2.1,
    hd, ha, ?_⟩, ht, ?_⟩, rfl⟩
  · intro D f p q hq hx
    change a (f q) • v (f q) = _
    rw [(hv _ hx).2.2 p hq rfl]
  · intro x hx
    change (jac M line τ x *ᵥ (a x • v x)) 0 = _
    rw [Matrix.mulVec_smul]
    exact inv_mul_cancel₀ (hp x hx).ne'

lemma exists_pace [Lor.PathTheory] (lo : 1 ≤ k) (h : W.Dirichlet (k+1) U) (hs : K ⊆ U)
    (ht : W.h.TemporalOn τ K) (hc : CdNear M line (k+1) τ K) :
    ∃ L, Pace W k U L τ ∧ K ⊆ L.O := by
  obtain ⟨O, hO, e⟩ := exists_env lo h
  let P := {x ∈ O | W.h.TemporalAt τ x ∧ CdAt M line (k+1) τ x}
  obtain ⟨L, hl, he⟩ := (e.mono (P := interior P) isOpen_interior
    (fun _ hx => (interior_subset hx).1)).exists_pace
      (fun _ hx => (interior_subset hx).2.1) (fun _ hx => (interior_subset hx).2.2)
  refine ⟨L, hl, he.symm ▸ fun x hx => mem_interior_iff_mem_nhds.mpr ?_⟩
  have hy := hO (hs hx)
  have he := (ht x hx).eventually e.reg.toGoodOn hy
  rw [e.reg.isOpen.nhdsWithin_eq hy] at he
  exact (e.reg.isOpen.eventually_mem hy).and (he.and (hc.eventually hx))

/-! ## Flow -/

abbrev Loom.ev (L : Loom M) := mode M (Prod.snd ⁻¹' L.O) (fun p => L.v p.2)

variable {r s t : ℝ}

namespace March

variable (m : March W k U L)
include m

private lemma rhs (hx : x ∈ L.O) {y : M} (hy : x ∈ (M.chart y).source) (t : ℝ) :
    ContDiffAt ℝ k (modeField M (fun p => L.v p.2) (M.chart y)) (t, M.chart y x) := by
  let f := Tangent.coord M (M.chart y) ∘ fun x => ⟨x, L.v x⟩
  have hc : CdAt M (flat 4) k f ((M.chart y).symm (M.chart y x)) := by
    rw [(M.chart y).left_inv hy]; exact (m.cd x hx).tangentCoord hy
  have hd := hc.comp _ (cdAt_chart_symm ((m.reg.regAt hx).of_le le_self_add) hy)
  exact ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mp hd).comp (t, M.chart y x) contDiffAt_snd

lemma good : L.ev.Good :=
  mode_good_of_contDiffAt (m.reg.isOpen.preimage continuous_snd)
    (fun p hp => (m.rhs (x := p.2) hp (M.mem p.2) p.1).of_le m.low)

lemma start (h : L.ev.Lives s x t) : x ∈ L.O := m.good.start h

lemma finish (h : L.ev.Lives s x t) : L.ev.flow s x t ∈ L.O := m.good.finish h

lemma lives (hx : x ∈ L.O) : L.ev.Lives s x s := m.good.lives_refl hx

lemma cd_flow (h : L.ev.Lives s x t) :
    CdAt (line ×ᵐ M ×ᵐ line) M k L.ev.flowMap (s, x, t) :=
  m.good.cdAt_flowMap h m.low ((lt_of_le_of_lt m.high (by decide)).ne)
    (fun _ hu _ hy => m.rhs (m.finish (m.good.uIcc_life h hu)) hy _)
    (fun _ hu => (m.reg.regAt (m.finish (m.good.uIcc_life h hu))).of_le le_self_add)

lemma vel (h : L.ev.Lives s x t) :
    HasVelAt M (L.ev.flow s x) (L.v (L.ev.flow s x t)) t :=
  m.good.hasVelAt h

/-! ## Wall tracking -/

private lemma track (hx : x ∈ L.O) (he : W.Ω x = 0) (s : ℝ) :
    (∀ᶠ t in 𝓝 s, W.Ω (L.ev.flow s x t) = 0 ∧
      (W.mark (L.ev.flow s x t)).2 = (W.mark x).2) ∧
    HasDerivAt (fun t => (W.mark (L.ev.flow s x t)).1) (L.a x) s := by
  obtain ⟨D, f, p, q, hq, rfl⟩ := m.wall.param_exists x ⟨(m.side x hx).mp he.ge, he⟩
  rw [p.mark _ hq]
  -- Solve the scalar ODE on this vertical.
  let b (t : ℝ) : cyl := (t, q.2)
  let A := {t | b t ∈ D ∧ f (b t) ∈ L.O}
  let E := ode (Prod.snd ⁻¹' A) (fun z => L.a (f (b z.2)))
  have hb t : CdAt line cyl 1 b t := (reg_line t).prodMk cdAt_const
  have ho : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => (hb t).continuousAt
      (inter_mem (p.isOpen.mem_nhds ht.1)
        ((p.cdAt ht.1).continuousAt (m.reg.isOpen.mem_nhds ht.2)))
  have hd : E.Good := by
    refine ode_good (ho.preimage continuous_snd) fun z hz => OdeAt.of_contDiffAt ?_
    have hc := ((m.speedCd _ hz.2).of_le m.low).comp (M := line) (f := f ∘ b) z.2
      (((p.cdAt hz.1).of_le m.wall.one_le).comp (M := line) (f := b) z.2 (hb z.2))
    exact ((cdAt_iff_contDiffAt line line).mp hc).comp z contDiffAt_snd
  have hs : E.Lives s q.1 s := hd.lives_refl ⟨hq, hx⟩
  let r := E.flow s q.1
  have hr t (ht : E.Lives s q.1 t) : HasDerivAt r (L.a (f (b (r t)))) t :=
    hd.hasDerivAt ht
  have eqn : b (r s) = q := congrArg b (E.flow_self _ _)
  have sol : L.ev.Sol (f ∘ b ∘ r) (E.life s q.1) := by
    intro t ht
    have ha : r t ∈ A := hd.finish ht
    have v : HasVelAt M (f ∘ b) (jac cyl M f (b (r t)) *ᵥ Pi.single 0 1) (r t) :=
      ((p.cdAt ha.1).hasJacAt m.wall.one_le).comp_hasVelAt _ (vel_vertical _ _)
    refine ⟨ha.2, HasVelAt.hasVelWithinAt ?_⟩
    change HasVelAt M _ (L.v (f (b (r t)))) t
    rw [m.vertical p ha.1 ha.2]
    exact v.scomp t (hr t ht)
  have ev : ∀ᶠ t in 𝓝 s, W.Ω (L.ev.flow s (f q) t) = 0 ∧
      W.mark (L.ev.flow s (f q) t) = b (r t) := by
    filter_upwards [(hd.isOpen_life _ _).mem_nhds hs] with t ht
    have he' := m.good.eq_of_sol (hd.isPreconnected_life _ _) sol hs ht
    simp only [Function.comp_apply, eqn] at he'
    rw [he']
    exact ⟨(p.maps (hd.finish ht).1).2, p.mark _ (hd.finish ht).1⟩
  have h := hr s hs
  rw [eqn] at h
  exact ⟨ev.mono fun _ ht => ⟨ht.1, by rw [ht.2]⟩,
    h.congr_of_eventuallyEq (ev.mono fun _ ht => congrArg Prod.fst ht.2)⟩

private lemma recenter (h : L.ev.Lives s x t) :
    L.ev.flow s x =ᶠ[𝓝 t] L.ev.flow t (L.ev.flow s x t) :=
  ((m.good.isOpen_life s x).eventually_mem h).mono fun _ hu => (m.good.flow_flow h hu).symm

private lemma const_flow {Y : Type*} (f : M → Y) (h : L.ev.Lives s x t)
    (hf : ∀ y ∈ L.O, ∀ r : ℝ, L.ev.Lives s x r → y = L.ev.flow s x r →
      ∀ᶠ u in 𝓝 r, f (L.ev.flow r y u) = f y) :
    f (L.ev.flow s x t) = f x := by
  have hh := (m.good.isPreconnected_life s x).induction₂
    (fun u v => f (L.ev.flow s x u) = f (L.ev.flow s x v)) (fun u hu => by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hf _ (m.finish hu) u hu rfl, m.recenter hu] with v he he'
      rw [he', he]) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
        h (m.lives (m.start h))
  rwa [L.ev.flow_self] at hh

private lemma track_sign (h : L.ev.Lives s x t) :
    SignType.sign (W.Ω (L.ev.flow s x t)) = SignType.sign (W.Ω x) := by
  refine m.const_flow (fun y => SignType.sign (W.Ω y)) h (fun y hy r _ _ => ?_)
  have hc := (m.cont _ (m.finish (m.lives (s := r) hy))).comp
    (m.vel (m.lives (s := r) hy)).continuousAt
  unfold ContinuousAt at hc
  rw [Function.comp_apply, Evolution.flow_self] at hc
  rcases lt_trichotomy (W.Ω y) 0 with hz|hz|hz
  · rw [sign_eq_neg_one_iff.mpr hz]
    exact (hc.eventually (gt_mem_nhds hz)).mono fun _ => sign_eq_neg_one_iff.mpr
  · filter_upwards [(m.track hy hz r).1] with _ he
    rw [he.1, hz]
  · rw [sign_eq_one_iff.mpr hz]
    exact (hc.eventually (lt_mem_nhds hz)).mono fun _ => sign_eq_one_iff.mpr

lemma zero_iff (h : L.ev.Lives s x t) :
    W.Ω (L.ev.flow s x t) = 0 ↔ W.Ω x = 0 := by
  rw [← sign_eq_zero_iff, m.track_sign h, sign_eq_zero_iff]

lemma mem_iff (h : L.ev.Lives s x t) :
    L.ev.flow s x t ∈ U ↔ x ∈ U := by
  rw [← m.side _ (m.finish h), ← sign_nonneg_iff, m.track_sign h, sign_nonneg_iff,
    m.side _ (m.start h)]

lemma angle (h : L.ev.Lives s x t) (hx : W.Ω x = 0) :
    (W.mark (L.ev.flow s x t)).2 = (W.mark x).2 := by
  refine m.const_flow (fun y => (W.mark y).2) h (fun y hy r hr he => ?_)
  subst y
  exact (m.track hy ((m.zero_iff hr).mpr hx) r).1.mono fun _ => And.right

lemma wall_deriv (h : L.ev.Lives s x t) (hx : W.Ω x = 0) :
    HasDerivAt (fun u => (W.mark (L.ev.flow s x u)).1) (L.a (L.ev.flow s x t)) t :=
  (m.track (m.finish h) ((m.zero_iff h).mpr hx) t).2.congr_of_eventuallyEq
    ((m.recenter h).mono fun _ => congrArg (fun y => (W.mark y).1))

lemma wall_mono (hx : W.Ω x = 0) :
    StrictMonoOn (fun u => (W.mark (L.ev.flow s x u)).1) (L.ev.life s x) := by
  refine strictMonoOn_of_deriv_pos (m.good.isPreconnected_life s x).convex
    (fun _ ht => (m.wall_deriv ht hx).continuousAt.continuousWithinAt) ?_
  intro t ht
  have h := interior_subset ht
  rw [(m.wall_deriv h hx).deriv]
  exact m.pos _ (m.finish h)

lemma elapsed {f : M → ℝ} (h : L.ev.Lives s x t)
    (hd : ∀ u, L.ev.Lives s x u → HasDerivAt (f ∘ L.ev.flow s x) 1 u) :
    f (L.ev.flow s x t) = f x - s + t := by
  have h' u (hu : L.ev.Lives s x u) : HasDerivAt (f ∘ L.ev.flow s x - id) 0 u := by
    simpa only [sub_self] using (hd u hu).sub (hasDerivAt_id u)
  have he := (m.good.isOpen_life s x).is_const_of_deriv_eq_zero
    (m.good.isPreconnected_life s x) (fun u hu => (h' u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (h' u hu).deriv) h (m.lives (m.start h))
  simpa only [Pi.sub_apply, Function.comp_apply, Evolution.flow_self, id_eq]
    using (sub_eq_iff_eq_add.mp he)

lemma wall_elapsed (h : L.ev.Lives s x t) (hx : W.Ω x = 0) (ha : L.a = 1) :
    (W.mark (L.ev.flow s x t)).1 = (W.mark x).1 - s + t :=
  m.elapsed (f := fun y => (W.mark y).1) h fun _ hu => by
    simpa only [Function.comp_def, ha, Pi.one_apply] using m.wall_deriv hu hx

end March

lemma Pace.time_eq (p : Pace W k U L τ) (h : L.ev.Lives s x t) :
    τ (L.ev.flow s x t) = τ x - s + t :=
  p.elapsed h fun _ hu => by
    have hx := p.finish hu
    simpa only [p.unit _ hx] using hasVelAt_line_iff.mp
      (((p.temporal _ hx).cdAt.hasJacAt le_rfl).comp_hasVelAt _ (p.vel hu))

/-! ## Shooting -/

namespace March

variable (m : March W k U L)
include m

lemma cd_step (h : L.ev.Lives s x t) :
    CdAt M M k (fun y => L.ev.flow s y t) x :=
  (m.cd_flow h).comp (N := line ×ᵐ M ×ᵐ line) (f := fun y => (s, y, t)) x
    (cdAt_const.prodMk (((m.reg.regAt (m.start h)).of_le le_self_add).prodMk cdAt_const))

lemma jac_step (h : L.ev.Lives s x t) :
    jac M M (fun y => L.ev.flow s y t) x *ᵥ L.v x = L.v (L.ev.flow s x t) := by
  have he : (fun r => L.ev.flow s (L.ev.flow s x r) t) =ᶠ[𝓝 s]
      L.ev.flow s x ∘ (fun r => t + (r - s)) := by
    filter_upwards [(m.good.isOpen_life s x).mem_nhds (m.lives (m.start h)),
      (continuousAt_const (y := t) |>.add (continuousAt_id.sub_const s)).eventually
        ((m.good.isOpen_life s x).eventually_mem (by simpa [Evolution.mem_life] using h))]
      with r hr ht
    let a u := u + (r - s)
    have hs : a s = r := by dsimp [a]; abel
    have ha : Monotone a := fun _ _ h => by unfold a; gcongr
    have sol : L.ev.Sol (L.ev.flow s x ∘ a) (uIcc s t) := by
      intro u hu
      have hl := (m.good.isPreconnected_life s x).ordConnected.uIcc_subset
        (hs.symm ▸ hr) ht (ha.mapsTo_uIcc hu)
      refine ⟨m.finish hl, ?_⟩
      simpa using ((m.vel hl).scomp u ((hasDerivAt_id' u).add_const _)).hasVelWithinAt
    exact (m.good.follows sol (congrArg (L.ev.flow s x) hs)).2
  have hv : HasVelAt M (L.ev.flow s x) (L.v (L.ev.flow s x t)) (t + (s - s)) := by
    simpa using m.vel h
  have hv' := hv.scomp s ((hasDerivAt_id' s).sub_const s |>.const_add t)
  rw [one_smul] at hv'
  refine HasVelAt.unique ?_ (hv'.congr_of_eventuallyEq he)
  have hc := (m.cd_step (show L.ev.Lives s (L.ev.flow s x s) t from
    (L.ev.flow_self s x).symm ▸ h)).hasJacAt m.low
  have he' := hc.comp_hasVelAt s (m.vel (m.lives (m.start h)))
  rw [Evolution.flow_self] at he'
  exact he'

end March

variable {σ : V 3 → M} {p : V 4} {z : V 3}

def Loom.shoot (L : Loom M) (σ : V 3 → M) (p : V 4) : M :=
  L.ev.flow 0 (σ (sp p)) (p 0)

abbrev Loom.Lives (L : Loom M) (σ : V 3 → M) (p : V 4) : Prop :=
  L.ev.Lives 0 (σ (sp p)) (p 0)

lemma lives_tx : L.Lives σ (tx t z) ↔ L.ev.Lives 0 (σ z) t := by rw [Loom.Lives, sp_tx, tx_zero]

lemma shoot_tx : L.shoot σ (tx t z) = L.ev.flow 0 (σ z) t := by rw [Loom.shoot, sp_tx, tx_zero]

lemma shoot_zero : L.shoot σ (tx 0 z) = σ z := by rw [shoot_tx, Evolution.flow_self]

namespace March

variable (m : March W k U L)
include m

lemma eventually_lives (h : L.Lives σ p) (hc : ContinuousAt σ (sp p)) :
    ∀ᶠ q in 𝓝 p, L.Lives σ q :=
  (continuousAt_const.prodMk ((hc.comp continuous_sp.continuousAt).prodMk
    (continuous_apply 0).continuousAt)) (m.good.isOpen_flowSet.mem_nhds h)

lemma cd_shoot (h : L.Lives σ p) (hc : CdAt (flat 3) M k σ (sp p)) :
    CdAt (flat 4) M k (L.shoot σ) p :=
  (m.cd_flow h).comp (N := line ×ᵐ M ×ᵐ line) (M := flat 4)
    (f := fun q => (0, σ (sp q), q 0)) p
      (cdAt_const.prodMk ((hc.comp p cd_sp.cdAt).prodMk (cd_eval 0 p)))

lemma column (h : L.Lives σ p) (hd : CdAt (flat 4) M 1 (L.shoot σ) p) :
    jac (flat 4) M (L.shoot σ) p *ᵥ tx 1 0 = L.v (L.shoot σ p) := by
  let b t := tx t (sp p)
  have hv : HasVelAt (flat 4) b (tx 1 0) (p 0) :=
    hasVelAt_flat_iff.mpr ((hasDerivAt_id' _).tx (hasDerivAt_const _ _))
  have hc : CdAt (flat 4) M 1 (L.shoot σ) (b (p 0)) := by rwa [show b _ = p from tx_sp p]
  have he := (hc.hasJacAt le_rfl).comp_hasVelAt _ hv
  rw [show b _ = p from tx_sp p] at he
  exact he.unique ((m.vel h).congr_of_eventuallyEq (Eventually.of_forall fun _ => shoot_tx))

lemma shoot_time (h : L.Lives σ p) (hd : CdAt (flat 4) M 1 (L.shoot σ) p) :
    W.h.time (L.shoot σ p) (jac (flat 4) M (L.shoot σ) p *ᵥ tx 1 0) := by
  rw [m.column h hd]
  exact m.time _ (m.finish h)

lemma det (h : L.Lives σ p) (hc : CdAt (flat 3) M k σ (sp p))
    (hs : (W.h.first (flat 3) σ (sp p)).PosDef) :
    (jac (flat 4) M (L.shoot σ) p).det ≠ 0 := by
  let t := p 0
  let z := sp p
  let f y := L.ev.flow t y 0
  have he : (f ∘ L.shoot σ) ∘ tx t =ᶠ[𝓝 z] σ := by
    filter_upwards [hc.continuousAt (m.good.isOpen_states _ _ |>.mem_nhds h)] with y hy
    rw [Function.comp_apply, Function.comp_apply, shoot_tx]
    exact m.good.flow_back hy
  have hd := (m.cd_shoot h hc).of_le m.low
  have hl : L.ev.Lives t (L.shoot σ p) 0 := h.symm
  have hf : CdAt M M 1 f (L.shoot σ p) := (m.cd_step hl).of_le m.low
  have hj := jac_comp (M := flat 4) p hf hd
  have hp : tx t z = p := tx_sp p
  have hcol : jac (flat 4) M (f ∘ L.shoot σ) p *ᵥ tx 1 0 = L.v (σ z) := by
    rw [hj, ← Matrix.mulVec_mulVec, m.column h hd]
    exact (m.jac_step hl).trans (congrArg _ (m.good.flow_back h))
  have ch : CdAt (flat 4) M 1 (f ∘ L.shoot σ) (tx t z) := hp.symm ▸
    hf.comp (M := flat 4) p hd
  have H := (m.reg.good _ (m.start h)).prepend_det_ne hs (m.time _ (m.start h))
  change (prependCol (L.v (σ z)) (jac (flat 3) M σ z)).det ≠ 0 at H
  rw [← hcol, ← jac_congr (M := flat 3) he, jac_comp (M := flat 3) z ch (cd_tx t z),
    jac_tx, hp, tx_single_zero, Matrix.mulVec_single_one, prependCol_mul_sliceIncl_self,
    hj, Matrix.det_mul] at H
  exact right_ne_zero_of_mul H

end March

lemma map_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {C : Set X} {f : X → Y} (hc : IsCompact C) (hf : ContinuousOn f C) (hi : InjOn f C)
    (x : X) (hx : x ∈ C) : map f (𝓝[C] x) = 𝓝[f '' C] (f x) := by
  have := isCompact_iff_compactSpace.mp hc
  have he := (hf.domRestrict.isClosedEmbedding hi.injective).isEmbedding.map_nhds_eq ⟨x, hx⟩
  rw [← show map Subtype.val (𝓝 (⟨x, hx⟩ : C)) = 𝓝[C] x from map_nhds_subtype_val _,
    map_map, ← range_domRestrict]
  exact he

variable {B : Set (V 3)} {C : Set (V 4)}

/-- A chart in shooting coordinates; time orientation, wall behavior,
etc. then derive from the field. -/
structure Texture (W : Wall M) (k : ℕ∞ω) (U : Set M) (L : Loom M)
    (σ : V 3 → M) (e : OpenPartialHomeomorph M (V 4)) : Prop extends March W k U L where
  chart : IsChart M k e
  eq : ⇑e.symm = L.shoot σ
  live : ∀ p ∈ e.target, L.Lives σ p

lemma March.texture (m : March W k U L) (hc : IsCompact C) (hb : MapsTo sp C B)
    (hd : CdNear (flat 3) M k σ B)
    (hs : ∀ z ∈ B, (W.h.first (flat 3) σ z).PosDef)
    (hl : ∀ p ∈ C, L.Lives σ p) (hi : InjOn (L.shoot σ) C)
    {P : V 3 → Prop} (hp : ∀ z ∈ B, ∀ᶠ y in 𝓝 z, P y) :
    ∃ e, Texture W k U L σ e ∧ C ⊆ e.target ∧ ∀ p ∈ e.target, P (sp p) := by
  have hv p (hx : p ∈ C) := m.eventually_lives (hl p hx) (hd.cdAt (hb hx)).continuousAt
  have h : CdNear (flat 4) M k (L.shoot σ) C := by
    refine cdNear_iff.mpr fun p hx => ?_
    filter_upwards [hv p hx, continuous_sp.continuousAt.eventually (hd.eventually (hb hx))]
      with q hq using m.cd_shoot hq
  obtain ⟨e, he, hc', ch, ch'⟩ := h.exists_oph m.low
    (fun p hx => m.det (hl p hx) (hd.cdAt (hb hx)) (hs _ (hb hx))) hi
      (map_compact hc h.continuousOn hi)
  let R := {p | L.Lives σ p ∧ P (sp p)}
  refine ⟨(e.restr R).symm, ⟨m,
    ⟨ch'.mono inter_subset_left, ch.mono inter_subset_left⟩, he,
    fun _ hx => (interior_subset hx.2).1⟩, ?_, fun _ hx => (interior_subset hx.2).2⟩
  exact fun p hx => ⟨hc' hx, mem_interior_iff_mem_nhds.mpr ((hv p hx).and
    (continuous_sp.continuousAt.eventually (hp _ (hb hx))))⟩

variable {e : OpenPartialHomeomorph M (V 4)}

namespace Texture

variable (g : Texture W k U L σ e)
include g

lemma at_zero : e.symm (tx 0 z) = σ z := by rw [g.eq, shoot_zero]

lemma base (hz : tx 0 z ∈ e.target) : σ z ∈ e.source ∧ e (σ z) = tx 0 z := by
  rw [← g.at_zero]
  exact ⟨e.map_target hz, e.right_inv hz⟩

lemma source : e.source ⊆ L.O := by
  intro x hx
  rw [← e.left_inv hx, g.eq]
  exact g.finish (g.live _ (e.map_source hx))

lemma vertical_time (hp : p ∈ e.target) :
    W.h.time (e.symm p) (jac (flat 4) M e.symm p *ᵥ tx 1 0) := by
  rw [g.eq]
  exact g.shoot_time (g.live p hp) (g.eq ▸ (g.chart.of_le g.low).symm_cdAt hp)

lemma mem (hp : p ∈ e.target) : e.symm p ∈ U ↔ σ (sp p) ∈ U := by
  rw [g.eq]
  exact g.mem_iff (g.live p hp)

lemma zero (hp : p ∈ e.target) : W.Ω (e.symm p) = 0 ↔ W.Ω (σ (sp p)) = 0 := by
  rw [g.eq]
  exact g.zero_iff (g.live p hp)

lemma marking (hp : p ∈ e.target) (hz : W.Ω (e.symm p) = 0) :
    (W.mark (e.symm p)).2 = (W.mark (σ (sp p))).2 := by
  rw [g.eq]
  exact g.angle (g.live p hp) ((g.zero hp).mp hz)

lemma mark_inj {D : Set (V 4)} (hd : D ⊆ e.target)
    (hi : InjOn (fun z => (W.mark (σ z)).2) {z ∈ sp '' D | W.Ω (σ z) = 0}) :
    InjOn W.mark (W.face (e.symm '' D)) := by
  rintro _ ⟨⟨p, hp, rfl⟩, hz⟩ _ ⟨⟨p', hp', rfl⟩, hz'⟩ he
  have h := (g.zero (hd hp)).mp hz
  have hsp : sp p = sp p' := hi ⟨mem_image_of_mem _ hp, h⟩
    ⟨mem_image_of_mem _ hp', (g.zero (hd hp')).mp hz'⟩
    ((g.marking (hd hp) hz).symm.trans ((congrArg Prod.snd he).trans (g.marking (hd hp') hz')))
  have hl' : L.ev.Lives 0 (σ (sp p)) (p' 0) := hsp.symm ▸ g.live p' (hd hp')
  have ht : p 0 = p' 0 := by
    refine (g.wall_mono h).injOn (g.live p (hd hp)) hl' ?_
    rw [g.eq, Loom.shoot, Loom.shoot, ← hsp] at he
    exact congrArg Prod.fst he
  congr 1
  rw [← tx_sp p, ht, hsp, tx_sp]

end Texture

/-! ## Plate to chart

A compact core with a compact parametrized cross section, temporal
function zero exactly there, and closure under short predecessors on
the upper side (short successors on lower). With suitable regularity
we can thread this by a single chart. The proof does not assume
causal convexity or global hyperbolicity.
-/

structure Plate (W : Wall M) (k : ℕ∞ω) (U K : Set M)
    (B : Set (V 3)) (σ : V 3 → M) (τ : M → ℝ) : Prop where
  low : 1 ≤ k
  wall : W.Dirichlet (k+1) U
  compact : IsCompact K
  sub : K ⊆ U
  base : IsCompact B
  cd : CdNear (flat 3) M k σ B
  space : ∀ z ∈ B, (W.h.first (flat 3) σ z).PosDef
  inj : InjOn σ B
  maps : MapsTo σ B K
  clock : CdNear M line (k+1) τ K
  temporal : W.h.TemporalOn τ K
  zero : ∀ z ∈ B, ∀ᶠ y in 𝓝 z, τ (σ y) = 0
  cross : ∀ x ∈ K, τ x = 0 → x ∈ σ '' B
  down : ∀ x ∈ K, 0 < τ x → W.Down K x
  up : ∀ x ∈ K, τ x < 0 → W.reverse.Down K x

namespace March

variable (m : March W k U L)
include m

lemma closed_life (hc : IsCompact K) (hs : K ⊆ L.O) (s : ℝ) (x : M) :
    IsClosed {t | L.ev.Lives s x t ∧ L.ev.flow s x t ∈ K} := by
  set A := {t | L.ev.Lives s x t ∧ L.ev.flow s x t ∈ K}
  refine isClosed_of_closure_subset (fun t ht => ?_)
  have := mem_closure_iff_nhdsWithin_neBot.mp ht
  have h : ∀ᶠ u in 𝓝[A] t, L.ev.Lives s x u ∧ L.ev.flow s x u ∈ K :=
    self_mem_nhdsWithin
  obtain ⟨h1, h2⟩ := eventually_and.mp h
  have hl : L.ev.Lives s x t := m.good.lives_of_frequently_isCompact h1
    continuousWithinAt_id hc (fun _ hy => hs hy) h2.frequently
  exact ⟨hl, hc.isClosed.mem_of_tendsto (m.vel hl).continuousAt.continuousWithinAt h2⟩

variable [Lor.PathCalc]

lemma causal : W.h.CausalOn (L.ev.flow s x) (L.ev.life s x) :=
  .of_hasVelWithinAt fun _ ht => ⟨_, (m.vel ht).hasVelWithinAt,
    (m.reg.good _ (m.finish ht)).causal_of_time (m.time _ (m.finish ht))⟩

lemma causal_near (hx : x ∈ U) (h : L.ev.Lives s x t)
    {V : Set M} (hv : V ∈ 𝓝[{y | 0 ≤ W.Ω y}] (L.ev.flow s x t)) :
    ∀ᶠ u in 𝓝 t, L.ev.Lives s x u ∧
      (u ≤ t → W.h.Causal V (L.ev.flow s x u) (L.ev.flow s x t)) ∧
      (t ≤ u → W.h.Causal V (L.ev.flow s x t) (L.ev.flow s x u)) := by
  have hh : ∀ᶠ u in 𝓝 t, u ∈ L.ev.life s x ∧ L.ev.flow s x u ∈ V := by
    filter_upwards [(m.good.isOpen_life _ _).mem_nhds h,
      (m.vel h).continuousAt (eventually_nhdsWithin_iff.mp hv)]
      with u hu hv using ⟨hu, hv (m.wall.nonneg ((m.mem_iff hu).mpr hx))⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  have he {u v} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (hle : u ≤ v) :
      W.h.Causal V (L.ev.flow s x u) (L.ev.flow s x v) :=
    (m.causal.mono (fun _ hw => (hi (ordConnected_Ioo.out hu hv hw)).1)).causal hle
      (fun _ hw => (hi (ordConnected_Ioo.out hu hv hw)).2)
  filter_upwards [Ioo_mem_nhds ha hb] with u hu using ⟨(hi hu).1, he hu ⟨ha, hb⟩, he ⟨ha, hb⟩ hu⟩

end March

namespace Plate

variable [Lor.PathCalc] (d : Plate W k U K B σ τ)
include d

lemma lives (g : Pace W k U L τ) (hs : K ⊆ L.O)
    (hx : x ∈ K) (ht : t ∈ uIcc 0 (τ x)) :
    L.ev.Lives (τ x) x t ∧ L.ev.flow (τ x) x t ∈ K := by
  let A := {t | L.ev.Lives (τ x) x t ∧ L.ev.flow (τ x) x t ∈ K}
  have ha : IsClosed A := g.closed_life d.compact hs _ _
  have hb : τ x ∈ A := ⟨g.lives (hs hx), (L.ev.flow_self ..).symm ▸ hx⟩
  rcases mem_uIcc.mp ht with h | h
  · refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (α := ℝᵒᵈ)
      (b := (0 : ℝ)) (s := A) ?_ hb ?_ ⟨h.2, h.1⟩
    · exact IsClosed.inter ha isClosed_Icc
    · rintro (u : ℝ) ⟨⟨hl, hu⟩, -, hpos : 0 < u⟩
      obtain ⟨V, hv, hd⟩ := d.down _ hu (by simpa [g.time_eq hl] using hpos)
      change A ∈ 𝓝[<] u
      filter_upwards [nhdsWithin_le_nhds (g.causal_near (d.sub hx) hl hv),
        self_mem_nhdsWithin] with v hc (hv' : v < u)
      exact ⟨hc.1, hd _ (hc.2.1 hv'.le)⟩
  · refine (ha.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hb ?_ h
    rintro u ⟨⟨hl, hu⟩, -, hneg⟩
    obtain ⟨V, hv, hd⟩ := d.up _ hu (by simpa [g.time_eq hl] using hneg)
    filter_upwards [nhdsWithin_le_nhds (g.causal_near (d.sub hx) hl hv),
      self_mem_nhdsWithin] with v hc (hv' : u < v)
    exact ⟨hc.1, hd _ (hc.2.2 hv'.le).reverse⟩

private lemma core (g : Pace W k U L τ) (hs : K ⊆ L.O) :
    ∃ C, IsCompact C ∧ BijOn (L.shoot σ) C K ∧
      MapsTo sp C B ∧ (∀ p ∈ C, L.Lives σ p) ∧ MapsTo (tx 0) B C ∧
      ∀ p ∈ C, ∀ t ∈ uIcc 0 (p 0), tx t (sp p) ∈ C := by
  have hl x (hx : x ∈ K) := d.lives g hs hx left_mem_uIcc
  let back x := L.ev.flow (τ x) x 0
  let R := {p ∈ K ×ˢ B | σ p.2 = back p.1}
  let c (p : M × V 3) := tx (τ p.1) p.2
  let C := c '' R
  have hc : IsCompact C := by
    have hb : ContinuousOn back K :=
      fun x hx => (g.good.continuousAt_flowMap (hl x hx).1).comp_continuousWithinAt
        ((d.clock.continuousOn x hx).prodMk
          (continuousWithinAt_id.prodMk continuousWithinAt_const))
    have h := d.compact.prod d.base
    have hR : IsCompact R := h.of_isClosed_subset (h.isClosed.isClosed_eq
      (d.cd.continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx.2))
      (hb.comp continuous_fst.continuousOn (fun _ hx => hx.1))) (fun _ hx => hx.1)
    exact hR.image_of_continuousOn
      ((d.clock.continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1.1)).tx
        continuous_snd.continuousOn)
  have step p (hp : p ∈ R) : L.Lives σ (c p) ∧ L.shoot σ (c p) = p.1 := by
    unfold c
    rw [lives_tx, shoot_tx, hp.2]
    exact ⟨(hl _ hp.1.1).1.symm, g.good.flow_back (hl _ hp.1.1).1⟩
  refine ⟨C, hc, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [(step p hp).2]
    exact hp.1.1
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    rw [(step p hp).2, (step q hq).2] at he
    exact congrArg c (Prod.ext he (d.inj hp.1.2 hq.1.2 (by rw [hp.2, hq.2, he])))
  · intro x hx
    obtain ⟨z, hz, h⟩ := d.cross _ (hl x hx).2 (by simp [g.time_eq (hl x hx).1])
    have hp : (x, z) ∈ R := ⟨⟨hx, hz⟩, h⟩
    exact ⟨_, mem_image_of_mem c hp, (step _ hp).2⟩
  · rintro _ ⟨p, hp, rfl⟩
    unfold c; rw [sp_tx]; exact hp.1.2
  · rintro _ ⟨p, hp, rfl⟩
    exact (step p hp).1
  · intro z hz
    have he := (d.zero z hz).self_of_nhds
    exact ⟨(σ z, z), ⟨⟨d.maps hz, hz⟩, by simp [back, he, Evolution.flow_self]⟩, by simp [c, he]⟩
  · rintro _ ⟨p, hp, rfl⟩ t ht
    obtain ⟨hl', hy⟩ := d.lives g hs hp.1.1 ht
    let y := L.ev.flow (τ p.1) p.1 t
    have he : τ y = t := by simp [y, g.time_eq hl']
    have hb : back y = back p.1 := by
      unfold back
      rw [he]
      exact g.good.flow_flow hl' (hl _ hp.1.1).1
    exact ⟨(y, p.2), ⟨⟨hy, hp.1.2⟩, hp.2.trans hb.symm⟩, by simp [c, he]⟩

end Plate

structure Cloth (W : Wall M) (k : ℕ∞ω) (U K : Set M)
    (B : Set (V 3)) (σ : V 3 → M) (τ : M → ℝ) (L : Loom M)
    (e : OpenPartialHomeomorph M (V 4)) : Prop extends Texture W k U L σ e where
  sub : K ⊆ e.source
  foot : MapsTo (tx 0) B (e '' K)
  project : MapsTo sp (e '' K) B
  spine : ∀ p ∈ e '' K, ∀ t ∈ uIcc 0 (p 0), tx t (sp p) ∈ e '' K
  time_eq : ∀ x ∈ e.source, e x 0 = τ x
  temporal : W.h.TemporalOn (fun x => e x 0) e.source

lemma temporal_congr {g : Lor M} {u : M → ℝ}
    (h : g.TemporalAt τ x) (he : u =ᶠ[𝓝 x] τ) : g.TemporalAt u x :=
  ⟨h.cdAt.congr_of_eventuallyEq he, by rw [jac_congr he]; exact h.pos⟩

theorem Plate.cloth [Lor.PathTheory] (d : Plate W k U K B σ τ)
    {P : V 3 → Prop} (hp : ∀ z ∈ B, ∀ᶠ y in 𝓝 z, P y) :
    ∃ L e, Cloth W k U K B σ τ L e ∧ ∀ p ∈ e.target, P (sp p) := by
  obtain ⟨L, g, hs⟩ := exists_pace d.low d.wall d.sub d.temporal d.clock
  obtain ⟨C, hc, hi, hb, hl, hf, hsp⟩ := d.core g hs
  obtain ⟨e, h, hc', hp⟩ := g.texture hc hb d.cd d.space hl hi.injOn
    (fun z hz => (d.zero z hz).and (hp z hz))
  have he : e.symm '' C = K := h.eq.symm ▸ hi.image_eq
  have he' : e '' K = C := by
    rw [← he]
    exact LeftInvOn.image_image (fun _ hx => e.right_inv (hc' hx))
  have ht x (hx : x ∈ e.source) : e x 0 = τ x := by
    have hq := e.map_source hx
    have hs' : τ (e.symm (e x)) = τ (σ (sp (e x))) - 0 + e x 0 :=
      h.eq.symm ▸ g.time_eq (h.live _ hq)
    simpa [e.left_inv hx, (hp _ hq).1] using hs'.symm
  subst C
  refine ⟨_, _, ⟨h, ?_, hf, hb, hsp, ht, ?_⟩, fun p hq => (hp p hq).2⟩
  · rw [← he]
    exact image_subset_iff.mpr (fun _ hx => e.map_target (hc' hx))
  · exact fun x hx => temporal_congr (g.temporal x (h.source hx))
      ((e.open_source.eventually_mem hx).mono (fun y => ht y))

namespace Cloth

variable (h : Cloth W k U K B σ τ L e)
include h

lemma image_subset : e '' K ⊆ e.target :=
  image_subset_iff.mpr fun _ hx => e.map_source (h.sub hx)

lemma base_eq : EqOn (e ∘ σ) (tx 0) B :=
  fun _ hz => (h.base (h.image_subset (h.foot hz))).2

lemma pull_temporal [Lor.PathCalc] :
    (W.pullback (flat 4) e.symm).h.TemporalOn (fun p => p 0) e.target := by
  intro p hp
  have c := h.chart.of_le h.low
  have hd := c.det_jac_symm_ne hp
  refine temporal_congr ((h.temporal _ (e.map_target hp)).pull
    (c.symm_cdAt hp) (fun _ hv hne => ⟨(Cone.pull_causal _ hd).mp hv,
      mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hd) hne⟩)) ?_
  filter_upwards [e.open_target.mem_nhds hp] with q hq
  rw [Function.comp_apply, e.right_inv hq]

end Cloth

/-! ## Wall-adapted chart -/

structure Hem (W : Wall M) (k : ℕ∞ω) (U : Set M) (σ : V 3 → M) (L : Loom M)
    (e : OpenPartialHomeomorph M (V 4)) : Prop extends Texture W k U L σ e where
  align : ∀ p ∈ e.target, 0 ≤ W.Ω (σ (sp p)) ↔ sp p ∈ disk

abbrev region (e : OpenPartialHomeomorph M (V 4)) := e.target ∩ tube
abbrev pulled (W : Wall M) (e : OpenPartialHomeomorph M (V 4)) :=
  W.pullback (flat 4) e.symm

lemma region_open (e : OpenPartialHomeomorph M (V 4)) :
    RelOpen (region e) tube := .open_inter e.open_target (.refl _)

namespace Hem

variable (h : Hem W k U σ L e)
include h

lemma on_side (hp : p ∈ e.target) : e.symm p ∈ U ↔ p ∈ tube :=
  (h.mem hp).trans ((h.side _ (h.start (h.live p hp))).symm.trans (h.align p hp))

lemma image : e.symm '' region e = e.source ∩ U := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun _ hp => ⟨e.map_target hp.1, (h.on_side hp.1).mpr hp.2⟩
  · rintro x ⟨hx, hu⟩
    have hp := e.map_source hx
    exact ⟨_, ⟨hp, (h.on_side hp).mp (by rwa [e.left_inv hx])⟩, e.left_inv hx⟩

lemma maps_back : MapsTo e (e.source ∩ U) (region e) :=
  fun _ hx => ⟨e.map_source hx.1, (h.on_side (e.map_source hx.1)).mp
    ((e.left_inv hx.1).symm ▸ hx.2)⟩

lemma open_preimage : RelOpen (region e) (e.symm ⁻¹' U) := by
  rw [show region e = e.target ∩ e.symm ⁻¹' U from Set.ext fun _ =>
    and_congr_right fun hp => (h.on_side hp).symm]
  exact .open_inter e.open_target (.refl _)

lemma interior_iff (hp : p ∈ e.target) : e.symm p ∈ interior U ↔ p ∈ interior tube := by
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds, ← e.symm.map_nhds_eq hp, mem_map]
  exact eventually_congr ((e.open_target.eventually_mem hp).mono fun _ => h.on_side)

lemma edge (hp : p ∈ e.target) (hz : W.Ω (e.symm p) = 0) :
    ∃ θ : sph 2, θ.val = sp p := by
  have hu := (h.side _ (h.source (e.map_target hp))).mp hz.ge
  refine (disk_cases ((h.on_side hp).mp hu)).resolve_left (fun hi => ?_)
  exact (h.wall.pos ((h.interior_iff hp).mpr (mem_interior_tube.mpr hi))).ne' hz

lemma mark_injOn (hang : Function.Injective (fun θ : sph 2 => (W.rim σ θ).2)) :
    InjOn W.mark (W.face (e.source ∩ U)) := by
  rw [← h.image]
  refine h.mark_inj inter_subset_left ?_
  rintro _ ⟨⟨p, hp, rfl⟩, hz⟩ _ ⟨⟨q, hq, rfl⟩, hz'⟩ he
  obtain ⟨θ, hθ⟩ := h.edge hp.1 ((h.zero hp.1).mpr hz)
  obtain ⟨θ', hθ'⟩ := h.edge hq.1 ((h.zero hq.1).mpr hz')
  rw [← hθ, ← hθ'] at he ⊢
  exact congrArg _ (hang he)

variable {l : ℕ∞ω}

lemma cd_near (le : l + 1 ≤ k) : CdNear (flat 4) M (l+1) e.symm (region e) :=
  ⟨_, e.open_target, inter_subset_left, (h.chart.of_le le).symm_cdOn⟩

lemma det_symm (p) (hp : p ∈ region e) : (jac (flat 4) M e.symm p).det ≠ 0 :=
  (h.chart.of_le h.low).det_jac_symm_ne hp.1

lemma pulled_local [CurvatureAPI] (hw : W.Local l U) (le : l + 1 ≤ k) :
    (pulled W e).Local l (region e) :=
  hw.pullback reg_flat h.open_preimage (h.cd_near le) h.det_symm

lemma emb (hw : W.Basic l U) (le : l + 1 ≤ k) :
    (pulled W e).Emb W l (region e) U e.symm :=
  ⟨hw.pullback_imm reg_flat h.open_preimage (h.cd_near le) h.det_symm,
    e.symm.injOn.mono inter_subset_left⟩

lemma inverse (hw : W.Basic l U) (le : l + 1 ≤ k) :
    W.Emb (pulled W e) l (e.source ∩ U) (region e) e := by
  rw [← h.image]
  exact (h.emb hw le).inverse (hw.pullback reg_flat h.open_preimage (h.cd_near le) h.det_symm) hw
    (e.rightInvOn.mono inter_subset_left)
      ⟨_, e.open_source, by rw [h.image]; exact inter_subset_left, (h.chart.of_le le).cdOn⟩

lemma pulled_good [CurvatureAPI] (hw : W.Local l U) (le : l + 1 ≤ k)
    (hang : Function.Injective (fun θ : sph 2 => (W.rim σ θ).2)) :
    (pulled W e).Good l (region e) := by
  have hm := h.mark_injOn hang
  rw [← h.image] at hm
  refine ⟨h.pulled_local hw le, fun p hp q hq he => e.symm.injOn hp.1.1 hq.1.1 ?_⟩
  exact hm ⟨mem_image_of_mem _ hp.1, hp.2⟩ ⟨mem_image_of_mem _ hq.1, hq.2⟩ he

end Hem

theorem Plate.hem [Lor.PathTheory] (d : Plate W k U K B σ τ)
    (ha : ∀ z ∈ B, ∀ᶠ y in 𝓝 z, 0 ≤ W.Ω (σ y) ↔ y ∈ disk) :
    ∃ L e, Cloth W k U K B σ τ L e ∧ Hem W k U σ L e := by
  obtain ⟨L, e, h, hp⟩ := d.cloth ha
  exact ⟨L, e, h, h.toTexture, hp⟩

lemma align_of_width (s : W.Section k B σ) (sub : B ⊆ disk)
    (width : ∀ θ : sph 2, B ∈ 𝓝[disk] θ.val)
    (face : ∀ z ∈ B, W.Ω (σ z) = 0 ↔ z ∉ interior disk)
    (z) (hz : z ∈ B) :
    ∀ᶠ y in 𝓝 z, 0 ≤ W.Ω (σ y) ↔ y ∈ disk := by
  rcases disk_cases (sub hz) with hi | ⟨θ, rfl⟩
  · obtain ⟨U, h, hs⟩ := s.around
    have hc := (h.cdNear.cdAt (hs (mem_image_of_mem σ hz))).continuousAt.comp
      (s.cd.cdAt hz).continuousAt
    have hp : 0 < (W.Ω ∘ σ) z :=
      (s.nonneg hz).lt_of_ne' (fun he => (face z hz).mp he hi)
    filter_upwards [mem_interior_iff_mem_nhds.mp hi, hc.eventually (lt_mem_nhds hp)]
      with y hy h using iff_of_true h.le hy
  · apply s.align (sub hz) (width θ)
    intro p hp
    rw [face _ hp, mem_interior_disk]
    simp [rad, p.property]

/-- Tiny, not paced: the variant needed to represent jets. -/
theorem at_slice (hw : W.Local ∞ U) (s : W.Slice U σ) :
    ∃ L e, Hem W ∞ U σ L e ∧ sheet ⊆ region e ∧
      EqOn (pulled W e).mark (Function.invFun cylMap) ((pulled W e).face (region e)) := by
  obtain ⟨L, m, hs, ha⟩ := exists_march (k := ∞) (by decide) hw.toDirichlet
  have ht : MapsTo sp sheet disk := sheet_subset_tube
  have hl : ∀ p ∈ sheet, L.Lives σ p := by
    rintro _ ⟨z, hz, rfl⟩
    exact lives_tx.mpr (m.lives (hs (s.maps hz)))
  have hi : InjOn (L.shoot σ) sheet := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [shoot_zero, shoot_zero] at he
    rw [s.injOn hz hw he]
  obtain ⟨e, h, hc, hp⟩ := m.texture isCompact_sheet ht s.cdNear s.spacelike hl hi
    (fun _ => (s.span hw).align_disk)
  have hem : Hem W ∞ U σ L e := ⟨h, hp⟩
  refine ⟨L, e, hem, subset_inter hc sheet_subset_tube, ?_⟩
  rintro p ⟨⟨hp, -⟩, hz : W.Ω (e.symm p) = 0⟩
  obtain ⟨θ, hθ⟩ := hem.edge hp hz
  have hm := s.mark θ
  rw [hθ] at hm
  have hb : (W.mark (e.symm p)).2 = θ := (h.marking hp hz).trans (by rw [hm])
  have hf : (W.mark (e.symm p)).1 = p 0 := by
    rw [h.eq, Loom.shoot, m.wall_elapsed (h.live p hp) ((h.zero hp).mp hz) ha, hm]
    simp
  have he : cylMap (W.mark (e.symm p)) = p := by rw [cylMap, hf, hb, hθ, tx_sp]
  exact ((congrArg (Function.invFun cylMap) he).symm.trans
    (Function.leftInverse_invFun injective_cylMap _)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Thread
