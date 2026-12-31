module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp.Temporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalClassical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEModePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManImplicit
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Recutting and splitting

From the temporal extension lemma to the results on recutting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
section
namespace Joint.Split.Temp
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Lor
open scoped _root_.ContDiff _root_.Matrix Topology

variable {M : Mfd 4} {g : Lor M} {U S : Set M} {x : M}

/-!
## Temporal splitting by normalized gradient flow

The marking yields a piece: the local temporal germ comes from the conormal and
local smooth left inverse. The temporal function constructed in the previous file
gives future timelike threads parameterized by time itself; compact bounds for
reachable points ensure these run forever. This produces a global chart.
-/

section

variable {m : ℕ∞ω}

open Topology

variable {σ : V 3 → M}

/-! ## Temporal germ of a spacelike embedding -/

section
attribute [-instance] Mfd.top
attribute [local instance 1] Mfd.top

lemma realize (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (hx : x ∈ U)
    {n : ℕ} (N : Mfd n) [NormedAddCommGroup N] [NormedSpace ℝ N]
    [LinearCharts (M := N)] (A : Mat n 4) :
    ∃ f : M → N, (∀ᶠ y in 𝓝 x, CdAt M N m f y) ∧ jac M N f x = A := by
  let L := linCL (flat 4) N A
  have l : Cd (flat 4) N m L := (cd_iff_contDiff (flat 4) N).mpr L.contDiff
  have c : ∀ᶠ y in 𝓝 x, CdAt M (flat 4) m (M.chart x) y := by
    filter_upwards [h.isOpen.mem_nhds hx, (M.chart x).open_source.mem_nhds (M.mem x)]
      with y hy using cdAt_chart ((h.regAt hy).of_le (hm.2.trans (by simp)))
  refine ⟨_, c.mono fun y cy => (l _).comp y cy, ?_⟩
  rw [jac_comp x ((l _).of_le hm.1) (c.self_of_nhds.of_le hm.1), jac_chart, Matrix.mul_one]
  exact ((hasJacAt_iff_hasFDerivAt (flat 4) N).mpr L.hasFDerivAt).jac

end

lemma retract (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (cd : Cd (flat 3) M m σ)
    (a) (mem : σ a ∈ U) (hp : (g.first (flat 3) σ a).PosDef) :
    ∃ r : M → V 3, (∀ᶠ y in 𝓝 (σ a), CdAt M (flat 3) m r y) ∧
      r ∘ σ =ᶠ[𝓝 a] id := by
  obtain ⟨f, fc, fj⟩ := realize hm h mem (flat 3)
    ((jac (flat 3) M σ a)ᵀ * g.mat (σ a))
  have c : ∀ᶠ b in 𝓝 a, CdAt (flat 3) (flat 3) m (f ∘ σ) b :=
    ((cd a).continuousAt.eventually fc).mono fun _ cf => cf.comp _ (cd _)
  have d : (jac (flat 3) (flat 3) (f ∘ σ) a).det ≠ 0 := by
    rw [jac_comp (M := flat 3) (f := σ) a (fc.self_of_nhds.of_le hm.1) ((cd a).of_le hm.1), fj]
    exact hp.det_ne
  have k := hm.1
  obtain ⟨e, he, eq, _⟩ := c.self_of_nhds.local_inverse' k d
  rw [eq] at c d
  refine ⟨e.symm ∘ f, ?_, ?_⟩
  · have ce : ∀ᶠ z in 𝓝 (f (σ a)), CdAt (flat 3) (flat 3) m e.symm z := by
      rw [← Function.comp_apply (f := f) (g := σ), eq, ← e.map_nhds_eq he, eventually_map]
      filter_upwards [c, c.self_of_nhds.eventually_det_ne k d, e.open_source.mem_nhds he]
        with z cz dz ez using cz.symm k ez dz
    filter_upwards [fc, fc.self_of_nhds.continuousAt.eventually ce] with y cy ey using ey.comp y cy
  · rw [Function.comp_assoc, eq]
    exact e.eventually_left_inverse he

lemma surface_germ (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (cd : Cd (flat 3) M m σ)
    (emb : IsEmbedding σ) (a) (mem : σ a ∈ U) (hp : (g.first (flat 3) σ a).PosDef) :
    ∃ t, g.TemporalAt t (σ a) ∧ ∀ᶠ y in 𝓝 (σ a),
      CdAt M line m t y ∧ (y ∈ range σ → t y = 0) := by
  obtain ⟨r, rc, rs⟩ := retract hm h cd a mem hp
  have ra : r (σ a) = a := rs.eq_of_nhds
  let J := jac (flat 3) M σ a
  let c := g.cone (σ a)
  have cg : c.Good := h.good _ mem
  have pos : (pull c.g J).PosDef := hp
  let p := -(c.g *ᵥ c.normal J)
  let P : Mat 1 4 := Matrix.of fun _ => p
  have tm : c.temporal p := cg.temporal_lower.mpr (cg.normal_time pos)
  have perp (v) : (P *ᵥ (J *ᵥ v)) 0 = 0 := by
    change (-(c.g *ᵥ _)) ⬝ᵥ _ = 0
    rw [neg_dotProduct, dotProduct_comm]
    exact neg_eq_zero.mpr (cg.normal_perp' pos v)
  obtain ⟨f, fc, fj⟩ := realize hm h mem line P
  -- f has prescribed conormal; subtract f at the retracted point to annihilate
  -- surface values exactly, without changing this differential.
  let F := f ∘ σ
  have Fc : ∀ᶠ b in 𝓝 a, CdAt (flat 3) line m F b :=
    ((cd a).continuousAt.eventually fc).mono fun _ cf => cf.comp _ (cd _)
  rw [← ra] at Fc
  have cc : ∀ᶠ y in 𝓝 (σ a), CdAt M line m (F ∘ r) y := by
    filter_upwards [rc, rc.self_of_nhds.continuousAt.eventually Fc] with y cy cf using cf.comp _ cy
  have k := hm.1
  refine ⟨fun y => f y - (F ∘ r) y, ⟨(fc.self_of_nhds.sub cc.self_of_nhds).of_le k, ?_⟩, ?_⟩
  · intro v hv vn
    have j : jac (flat 3) line F (r (σ a)) = P * J := by
      rw [ra]
      exact (jac_comp (M := flat 3) (f := σ) a (fc.self_of_nhds.of_le k) ((cd a).of_le k)).trans
        (congrArg (· * J) fj)
    rw [((fc.self_of_nhds.hasJacAt k).sub (cc.self_of_nhds.hasJacAt k)).jac, fj,
      jac_comp _ (Fc.self_of_nhds.of_le k) (rc.self_of_nhds.of_le k), j,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Pi.sub_apply, perp, sub_zero]
    exact tm v hv vn
  · have e : ∀ᶠ b in 𝓝 a, r (σ b) = b := rs
    rw [emb.isInducing.nhds_eq_comap, eventually_comap] at e
    filter_upwards [fc, cc, e] with y cf cr ey
    refine ⟨cf.sub cr, ?_⟩
    rintro ⟨b, rfl⟩
    rw [Function.comp_apply, ey b rfl]
    exact sub_self _

lemma piece_dev [PathTheory] [LimitAPI] (d : g.Dev U σ) :
    Piece g U (range σ) := by
  refine ⟨d.cauchy.subset, ?_, d.cauchy.acausal,
    d.cauchy.isCompact_future_inter d.toGoodOn d.isOpen,
    d.cauchy.isCompact_past_inter d.toGoodOn d.isOpen, ?_⟩
  · have e := d.cauchy.relClosed d.toGoodOn d.isOpen
    rw [show U \ range σ = U \ closure (range σ) from
      Subset.antisymm (fun _ z => ⟨z.1, fun x => z.2 (e ⟨z.1, x⟩)⟩)
        (fun _ z => ⟨z.1, fun x => z.2 (subset_closure x)⟩)]
    exact d.isOpen.sdiff isClosed_closure
  · rintro _ ⟨a, rfl⟩
    exact surface_germ (by simp) d.toRegular (fun _ => d.cd _ trivial) d.embedding a (d.mem a) (d.spacelike a)

/-! ## Normalized gradient -/

namespace Clock

open scoped Matrix.Norms.Elementwise

def rise (G : Mat 4 4) (p : V 4) := -(G⁻¹ *ᵥ p)

def field (G : Mat 4 4) (p : V 4) :=
  (p ⬝ᵥ rise G p)⁻¹ • rise G p

variable (c : Clock ∞ g U) (h : g.Regular ∞ U)

abbrev cov (c : Clock m g U) (x : M) := jac M line c.t x 0
def vec (x : M) := field (g.mat x) (c.cov x)
abbrev dyn := mode M {z | z.2 ∈ U} (c.vec ∘ Prod.snd)

include h

lemma vec_spec (hx : x ∈ U) :
    0 < c.cov x ⬝ᵥ rise (g.mat x) (c.cov x) ∧
    g.time x (c.vec x) ∧ c.cov x ⬝ᵥ c.vec x = 1 := by
  have a := h.good _ hx
  have p : (g.cone x).temporal (c.cov x) := (c.temporal _ hx).pos
  have t := a.temporal_iff.mp p
  have r : 0 < _ ⬝ᵥ rise (g.mat x) (c.cov x) := a.temporal_dot_pos p t
  exact ⟨r, a.time_smul (inv_pos.mpr r) t, by
    rw [vec, field, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ r.ne']⟩

lemma vec_cd (s : ℝ) (hx : x ∈ U) (a : M) (xa : x ∈ (M.chart a).source) :
    ContDiffAt ℝ ∞ (modeField M (c.vec ∘ Prod.snd) (M.chart a)) (s, M.chart a x) := by
  let e := M.chart a
  let G := (g.inChart e).mat
  let P z := jac (flat 4) line (c.t ∘ e.symm) z 0
  let R z := rise (G z) (P z)
  let F z := field (G z) (P z)
  have ch := M.isChart a
  have eqn (y) (hy : y ∈ U) (ya : y ∈ e.source) :
      (G (e y)).det ≠ 0 ∧ 0 < P (e y) ⬝ᵥ R (e y) ∧
        F (e y) = jac M (flat 4) e y *ᵥ c.vec y := by
    let A := jac (flat 4) M e.symm (e y)
    have tad : A.det ≠ 0 := ch.det_jac_symm_ne (e.map_source ya)
    have m : G (e y) = pull (g.mat y) A := by
      change pull (g.mat (e.symm (e y))) A = _
      rw [e.left_inv ya]
    have p : P (e y) = Aᵀ *ᵥ c.cov y := by
      dsimp only [P]
      rw [jac_comp _ _ (ch.symm_cdAt (e.map_source ya)), e.left_inv ya]
      · ext i; exact dotProduct_comm _ _
      · rw [e.left_inv ya]
        exact (c.cd _ hy).of_le (by simp)
    have r : A *ᵥ R (e y) = rise (g.mat y) (c.cov y) := by
      dsimp only [R, rise]
      rw [m, p, Matrix.mulVec_neg, raise_pull _ tad]
    have d : P (e y) ⬝ᵥ R (e y) = c.cov y ⬝ᵥ rise (g.mat y) (c.cov y) := by
      rw [p, transpose_mulVec_dot, r]
    refine ⟨by rw [m]; exact pull_det_ne (h.good _ hy).det_ne tad,
      d.symm ▸ (c.vec_spec h hy).1, ?_⟩
    change (P (e y) ⬝ᵥ R (e y))⁻¹ • R (e y) = _
    rw [d, vec, field, Matrix.mulVec_smul]
    congr 1
    rw [← r, Matrix.mulVec_mulVec, ch.jac_right_inv ya, Matrix.one_mulVec]
  have jcd : ContDiffAt ℝ ∞ (jac (flat 4) line (c.t ∘ e.symm)) (e x) := by
    simp_rw [show jac (flat 4) line (c.t ∘ e.symm) = _ from funext fun _ => jac_eq_fderiv _ _]
    exact (linCL (flat 4) line).symm.contDiff.contDiffAt.comp _
      (((c.cd _ hx).linear_target a xa).fderiv_right (by simp))
  have pcd : ContDiffAt ℝ ∞ P (e x) := contDiffAt_pi.mp jcd 0
  have rcd : ContDiffAt ℝ ∞ R (e x) :=
    (((h.smooth x hx a xa).matrix_inv (eqn x hx xa).1).matrix_mulVec pcd).neg
  have fcd : ContDiffAt ℝ ∞ F (e x) :=
    ((pcd.dotProduct rcd).inv (eqn x hx xa).2.1.ne').smul rcd
  refine (fcd.comp (s, e x) contDiffAt_snd).congr_of_eventuallyEq ?_
  have ev : Tendsto (e.symm ∘ Prod.snd) (𝓝 (s, e x)) (𝓝 x) :=
    (e.tendsto_symm xa).comp continuousAt_snd
  filter_upwards [continuousAt_snd.eventually
    (e.open_target.eventually_mem (e.map_source xa)), ev.eventually (h.isOpen.eventually_mem hx)]
    with ⟨u, z⟩ zt zu
  exact ((e.right_inv zt) ▸ (eqn _ zu (e.map_target zt)).2.2).symm

lemma good : c.dyn.Good :=
  mode_good_of_contDiffAt (h.isOpen.preimage continuous_snd)
    (fun p hp => (c.vec_cd h _ hp _ (M.mem _)).of_le (by simp))

variable {s u : ℝ}

lemma velocity (l : c.dyn.Lives s x u) :
    HasVelAt M (c.dyn.flow s x) (c.vec (c.dyn.flow s x u)) u :=
  ((c.good h).sol_flow s x u l).2.hasVelAt (((c.good h).isOpen_life s x).mem_nhds l)

lemma reads (l : c.dyn.Lives s x u) : c.t (c.dyn.flow s x u) - c.t x = u - s := by
  have d := c.good h
  have der v (hv : v ∈ c.dyn.life s x) :
      HasDerivAt (fun a => c.t (c.dyn.flow s x a) - a) 0 v := by
    have vu : c.dyn.flow s x v ∈ U := d.finish hv
    have dv := hasVelAt_line_iff.mp
      (((c.cd _ vu).hasJacAt (by simp)).comp_hasVelAt v (c.velocity h hv))
    have e : (jac M line c.t _ *ᵥ c.vec _) 0 = 1 := (c.vec_spec h vu).2.2
    rw [e] at dv
    simpa only [sub_self] using! dv.sub (hasDerivAt_id' v)
  have e := (d.isOpen_life s x).is_const_of_deriv_eq_zero (d.isPreconnected_life s x)
    (fun v hv => (der v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (der v hv).deriv) l (d.lives_refl (d.start l))
  rw [c.dyn.flow_self] at e
  linarith only [e]

variable [PathTheory]

lemma lives (s : ℝ) (hx : x ∈ U) (u : ℝ) : c.dyn.Lives s x u := by
  have d := c.good h
  obtain ⟨K, cp, sub, bound⟩ := c.bounded x |u - s|
  refine d.subset_life_of_isCompact (I := uIcc s u)
    isPreconnected_uIcc left_mem_uIcc hx cp (fun _ p => sub p.2) ?_ right_mem_uIcc
  intro v hv l
  have m : MapsTo (c.dyn.flow s x) (uIcc s v) U := fun _ a => d.finish (d.uIcc_life l a)
  have cg : g.CausalOn (c.dyn.flow s x) (uIcc s v) :=
    .of_hasVelWithinAt fun _ a =>
      ⟨_, (d.sol_segment l _ a).2, (h.good _ (m a)).causal_of_time (c.vec_spec h (m a)).2.1⟩
  apply bound
  · rcases le_total s v with e|e
    · rw [uIcc_of_le e] at cg m
      exact .inl (by simpa only [c.dyn.flow_self] using cg.causal e m)
    · rw [uIcc_of_ge e] at cg m
      exact .inr (by simpa only [c.dyn.flow_self] using cg.causal e m)
  · rw [c.reads h l]
    rcases mem_uIcc.mp hv with ⟨a,b⟩|⟨a,b⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr a)]
      exact (sub_le_sub_right b _).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr b)]
      exact (neg_le_neg (sub_le_sub_right a _)).trans (neg_le_abs _)

lemma flow_cd (s u : ℝ) (hx : x ∈ U) :
    CdAt (line ×ᵐ M ×ᵐ line) M ∞ c.dyn.flowMap (s, x, u) := by
  have mem (v) : c.dyn.flow s x v ∈ U := (c.good h).finish (c.lives h s hx v)
  exact (c.good h).cdAt_flowMap (c.lives h s hx u) (by simp) (by decide)
    (fun v _ => c.vec_cd h v (mem v))
    (fun v _ => (h.regAt (mem v)).of_le (by simp))

end Clock

lemma lift_surface (d : g.Dev U σ) {π : M → M} (r : ∀ x ∈ U, π x ∈ range σ)
    (hx : x ∈ U) (cd : CdAt M M ∞ π x) :
    CdAt M (flat 3) ∞ (Function.invFun σ ∘ π) x := by
  obtain ⟨a, e⟩ := r x hx
  obtain ⟨R, rc, rs⟩ := retract (m := ∞) (by simp) d.toRegular (fun _ => d.cd _ trivial) a (d.mem a) (d.spacelike a)
  have nr : ∀ᶠ b in 𝓝 a, R (σ b) = b := rs
  rw [d.embedding.isInducing.nhds_eq_comap, eventually_comap, e] at nr
  rw [e] at rc
  refine (rc.self_of_nhds.comp x cd).congr_of_eventuallyEq ?_
  filter_upwards [d.isOpen.mem_nhds hx, cd.continuousAt.eventually nr] with y hy ry
  dsimp only [Function.comp_apply]
  have e' := Function.invFun_eq (r y hy)
  exact ((congrArg R e'.symm).trans (ry _ e')).symm

variable [PathTheory] [LimitAPI]

lemma of_clock (d : g.Dev U σ) (c : Clock ∞ g U) (zero : ∀ x, c.t (σ x) = 0) :
    Nonempty (Split g U σ) := by
  have h := d.toRegular
  have gh := d.cauchy.gh d.toGoodOn d.isOpen
  have good := c.good h
  let π x := c.dyn.flow (c.t x) x 0
  let F (q : V 4) := c.dyn.flow 0 (σ (sp q)) (q 0)
  let B x := tx (c.t x) (Function.invFun σ (π x))
  have proj (x) (hx : x ∈ U) : π x ∈ range σ := by
    -- π x lies on the zero level; any line through it also hits the mark there.
    have l := c.lives h (c.t x) hx 0
    have px : π x ∈ U := good.finish l
    have tz : c.t (π x) = 0 := sub_left_inj.mp (c.reads h l)
    obtain ⟨p, hp, ep⟩ := h.toGoodOn.exists_line h.isOpen px
    obtain ⟨u, a, ea⟩ := d.cauchy.meets hp
    have ac := (c.cauchy h gh 0).acausal
    refine ⟨a, ?_⟩
    rcases le_total u 0 with e|e
    · exact ac.eq ⟨d.mem _, zero _⟩ ⟨px, tz⟩ (by rw [ea, ← ep]; exact hp.causal e)
    · exact (ac.eq ⟨px, tz⟩ ⟨d.mem _, zero _⟩ (by rw [ea, ← ep]; exact hp.causal e)).symm
  have l (q : V 4) := c.lives h 0 (d.mem (sp q)) (q 0)
  have mem (q) : F q ∈ U := good.finish (l q)
  have read (q) : c.t (F q) = q 0 := by
    simpa only [zero, sub_zero] using c.reads h (l q)
  have left (q) : B (F q) = q := by
    dsimp only [B, π]
    rw [read]
    dsimp only [F]
    rw [good.flow_back (l q), Function.leftInverse_invFun d.embedding.injective _, tx_sp]
  have right (x) (hx : x ∈ U) : F (B x) = x := by
    dsimp only [F, B]
    rw [tx_zero, sp_tx, Function.invFun_eq (proj x hx)]
    exact good.flow_back (c.lives h _ hx _)
  have cd (q) : CdAt (flat 4) M ∞ F q := by
    have t : Cd (flat 4) line ∞ (fun z => z 0) :=
      (cd_iff_contDiff (flat 4) line).mpr (contDiff_apply ℝ ℝ 0)
    have s : Cd (flat 4) (flat 3) ∞ sp :=
      (cd_iff_contDiff (flat 4) (flat 3)).mpr contDiff_sp
    have cs := (show CdAt (flat 3) M ∞ σ _ from d.cd _ trivial).comp q (s q)
    exact (c.flow_cd h 0 _ (d.mem _)).comp q (cdAt_const.prodMk (cs.prodMk (t q)))
  have cb (x) (hx : x ∈ U) : CdAt M (flat 4) ∞ B x := by
    have t := c.cd _ hx
    have u := lift_surface d proj hx ((c.flow_cd h _ 0 hx).comp x
      (t.prodMk (((h.regAt hx).of_le (by simp)).prodMk cdAt_const)))
    exact (cdAt_iff_contDiffAt_chart (flat 4)).mpr fun a ha =>
      (t.linear_target a ha).tx (u.linear_target a ha)
  let e : OpenPartialHomeomorph (V 4) M :=
    { toFun := F
      invFun := B
      source := univ
      target := U
      map_source' := fun q _ => mem q
      map_target' := fun _ _ => trivial
      left_inv' := fun q _ => left q
      right_inv' := right
      open_source := isOpen_univ
      open_target := h.isOpen
      continuousOn_toFun := fun _ _ => (cd _).continuousAt.continuousWithinAt
      continuousOn_invFun := fun x hx => (cb x hx).continuousAt.continuousWithinAt }
  refine ⟨e, rfl, rfl, ⟨fun x hx => (cb x hx).cdWithinAt, fun _ _ => (cd _).cdWithinAt⟩,
    ?_, c.temporal, ?_, ?_⟩
  · intro a
    change F _ = _
    simp only [F, tx_zero, sp_tx, Evolution.flow_self]
  · intro u
    have eq : range (e ∘ tx u) = {x | x ∈ U ∧ c.t x = u} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨a, rfl⟩
        exact ⟨mem _, read _⟩
      · rintro x ⟨hx, rfl⟩
        exact ⟨Function.invFun σ (π x), right x hx⟩
    rw [eq]; exact c.cauchy h gh _
  · intro q
    change g.time (F q) (jac (flat 4) M F q *ᵥ _)
    rw [← tx_sp q]
    let line (u : ℝ) := tx u (sp q)
    have v : HasVelAt (flat 4) line (Pi.single 0 1) (q 0) :=
      hasVelAt_flat_iff.mpr (hasDerivAt_tx_left' _ _)
    have hp := ((cd _).hasJacAt (by simp)).comp_hasVelAt _ v
    have ee : F ∘ line = c.dyn.flow 0 (σ (sp q)) := by
      funext u; simp only [Function.comp_apply, F, line, sp_tx, tx_zero]
    rw [ee] at hp
    rw [hp.unique (c.velocity h (l q)), tx_sp]
    exact (c.vec_spec h (mem q)).2.1

theorem split_dev [NormalAPI] [GeoAPI] (d : g.Dev U σ) : Nonempty (Split g U σ) := by
  obtain ⟨c, z⟩ := clock (by simp) d.toRegular (d.cauchy.gh d.toGoodOn d.isOpen) (piece_dev d)
  exact of_clock d c fun a => z _ (mem_range_self a)

end

/-!
## Completing through pieces

Read a zero level as a graph in a fixed splitting. To prescribe a patch of the
graph and zero at large radius, make one piece from the compact patch together
with the tail, using Cauchy shadow compactness to keep it acausal.
-/

section

variable {m : ℕ∞ω} (hm : m ∈ Icc 1 ∞)

open Topology

variable {σ : V 3 → M} (p : Split g U σ)

include p in
public lemma openU : IsOpen U := p.target ▸ p.e.open_target

/-- Foot in a fixed splitting. -/
@[expose] public def foot (x : M) := sp (p.e.symm x)

public lemma cd_sym (hx : x ∈ U) : CdAt M (flat 4) ∞ p.e.symm x :=
  p.cd_symm.cdAt ((openU p).mem_nhds hx)

public lemma foot_cd (hx : x ∈ U) : CdAt M (flat 3) ∞ (foot p) x :=
  ((cd_iff_contDiff (flat 4) (flat 3)).mpr contDiff_sp _).comp x (cd_sym p hx)

variable {F : V 3 → ℝ}

public lemma foot_graph (a) : foot p (p.graph F a) = a := by
  rw [foot, graph, p.left, sp_tx]

public lemma foot_mark (a) : foot p (σ a) = a := by rw [← p.mark, foot, p.left, sp_tx]

include hm in
lemma graph_cd (hc : ContDiff ℝ m F) : Cd (flat 3) M m (p.graph F) :=
  fun a => ((p.cd _).of_le hm.2).comp a
    ((cd_iff_contDiff (flat 3) (flat 4)).mpr (hc.tx contDiff_id) a)

include hm in
lemma graph_emb (hc : ContDiff ℝ m F) : IsEmbedding (p.graph F) := by
  have ct := (graph_cd hm p hc).continuous
  refine ⟨isInducing_iff_nhds.mpr fun a => le_antisymm
    (map_le_iff_le_comap.mp ct.continuousAt) ?_, (Function.LeftInverse.injective (foot_graph p))⟩
  have t : Tendsto (foot p ∘ p.graph F) (comap (p.graph F) (𝓝 (p.graph F a)))
      (𝓝 (foot p (p.graph F a))) :=
    (foot_cd p (p.mem _)).continuousAt.tendsto.comp tendsto_comap
  apply tendsto_id'.mp
  simpa [Function.comp_def, foot_graph] using! t

def post (a : V 3) (u : ℝ) := p.e (tx u a)

lemma post_vel (a u) :
    ∃ v, HasVelAt M (post p a) v u ∧ g.time (post p a u) v :=
  ⟨_, ((p.cd _).hasJacAt (by simp)).comp_hasVelAt u
    (hasVelAt_flat_iff.mpr (hasDerivAt_tx_left' u a)), p.timelike _⟩

variable [PathTheory]

lemma post_line (h : g.Regular ∞ U) (a) : g.Line U (post p a) := by
  have no (l : Filter ℝ) (hl : ∀ t, ¬ Tendsto id l (𝓝 t)) (x) (hx : x ∈ U)
      (t : Tendsto (post p a) l (𝓝 x)) : False := by
    apply hl (p.e.symm x 0)
    have t' := (p.temporal x hx).cdAt.continuousAt.tendsto.comp t
    simpa [Function.comp_def, post, p.left] using! t'
  refine ⟨.of_hasVelWithinAt ?_, fun u => p.mem _, no _ ?_, no _ ?_⟩
  · intro u _
    obtain ⟨v, hv, tv⟩ := post_vel p a u
    exact ⟨v, hv, (h.good _ (p.mem _)).causal_of_time tv⟩
  · exact fun t ht => not_tendsto_atTop_of_tendsto_nhds ht tendsto_id
  · exact fun t ht => not_tendsto_atBot_of_tendsto_nhds ht tendsto_id

omit [PathTheory] in
include hm in
lemma root_smooth (h : g.Regular ∞ U) (c : Clock m g U)
    (eqn : ∀ a u, c.t (post p a u) = 0 ↔ F a = u) :
    ContDiff ℝ m F := by
  rw [← cd_iff_contDiff (flat 3) line]
  intro a
  let G (z : V 3 × ℝ) := c.t (post p z.1 z.2)
  have cd : CdAt (flat 3 ×ᵐ line) line m G (a, F a) :=
    (c.cd _ (p.mem _)).comp _ (((p.cd _).of_le hm.2).comp _
      ((cd_iff_contDiff (flat 3 ×ᵐ line) (flat 4)).mpr
        (contDiff_snd.tx contDiff_fst) _))
  obtain ⟨v, hv, tv⟩ := post_vel p a (F a)
  have mem : post p a (F a) ∈ U := p.mem _
  have d : (jac line line (c.t ∘ post p a) (F a)).det ≠ 0 := by
    rw [Matrix.det_fin_one, (((c.cd _ mem).hasJacAt hm.1).comp_hasVelAt _ hv).hasJacAt.jac]
    exact ((h.good _ mem).temporal_dot_pos (p := c.cov _) (c.temporal _ mem).pos tv).ne'
  obtain ⟨u, uc, ua, ue⟩ := cd.implicit hm.1 d
  refine uc.congr_of_eventuallyEq ?_
  rw [show G (a, F a) = 0 from (eqn _ _).mpr rfl, ← ua] at ue
  filter_upwards [(tendsto_id.prodMk_nhds uc.continuousAt).eventually ue]
    with b hb using (eqn b _).mp (hb.mpr rfl)

omit [PathTheory] in
include hm in
lemma root_space (h : g.Regular ∞ U) (c : Clock m g U)
    (hc : ContDiff ℝ m F) (zero : ∀ a, c.t (p.graph F a) = 0)
    (a) : p.Spacelike F a := by
  have mem : p.graph F a ∈ U := p.mem _
  have g' := h.good _ mem
  let A := jac (flat 3) M (p.graph F) a
  have cd : CdAt (flat 3) M 1 (p.graph F) a := (graph_cd hm p hc a).of_le hm.1
  change (pull (g.cone _).g A).PosDef
  refine posDef_iff_bil.mpr ⟨g'.isSymm.pull _, fun v hv => ?_⟩
  rw [bil_pull]
  apply g'.temporal_spacelikeKer (p := c.cov _) (c.temporal _ mem).pos
  · change (jac M line c.t _ *ᵥ A *ᵥ v) 0 = 0
    rw [Matrix.mulVec_mulVec, ← jac_comp (M := flat 3) (f := p.graph F) a ((c.cd _ mem).of_le hm.1) cd,
      show c.t ∘ p.graph F = _ from funext zero, jac_const, Matrix.zero_mulVec]
    rfl
  · intro av
    have l := jac_left_inv cd ((foot_cd p mem).of_le (by simp)) (.of_forall (foot_graph p))
    apply hv
    rw [← Matrix.one_mulVec v, ← l, ← Matrix.mulVec_mulVec, av, Matrix.mulVec_zero]

include hm in
lemma through [LimitAPI] [NormalAPI] [GeoAPI] (d : g.Dev U σ) (s : Piece g U S m) :
    ∃ F : V 3 → ℝ, ContDiff ℝ m F ∧ (∀ x, p.Spacelike F x) ∧
      g.Cauchy U (range (p.graph F)) ∧ S ⊆ range (p.graph F) := by
  have h := d.toRegular
  have gh := d.cauchy.gh d.toGoodOn d.isOpen
  obtain ⟨c, z⟩ := clock hm h gh s
  have cau := c.cauchy h gh 0
  choose F HF using fun a => cau.meets (post_line p h a)
  have eqn (a u) : c.t (post p a u) = 0 ↔ F a = u := by
    constructor
    · intro ez
      have line := post_line p h a
      have eu : post p a (F a) = post p a u := by
        rcases le_total (F a) u with l|l
        · exact cau.acausal.eq (HF a) ⟨line.mem _, ez⟩ (line.causal l)
        · exact (cau.acausal.eq ⟨line.mem _, ez⟩ (HF a) (line.causal l)).symm
      simpa only [post, p.left, tx_zero] using congrArg (fun x => p.e.symm x 0) eu
    · rintro rfl
      exact (HF a).2
  have rg : range (p.graph F) = {x | x ∈ U ∧ c.t x = 0} := by
    refine Subset.antisymm (range_subset_iff.mpr HF) ?_
    rintro x ⟨hx, ez⟩
    have e : post p (foot p x) (p.e.symm x 0) = x := by rw [post, foot, tx_sp, p.right hx]
    refine ⟨foot p x, ?_⟩
    change post p _ _ = _
    rwa [(eqn _ _).mp ((congrArg c.t e).trans ez)]
  have cd := root_smooth hm p h c eqn
  exact ⟨F, cd, root_space hm p h c cd (fun a => (HF a).2), by rwa [rg],
    fun _ hx => rg.symm.subset ⟨s.subset hx, z _ hx⟩⟩

omit [PathTheory] in
lemma closed_strip (f : V 3 → M) (ct : Continuous f)
    (left : ∀ a, foot p (f a) = a)
    {K : Set (V 3)} (hK : IsClosed K) :
    IsOpen (U \ f '' K) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, hn⟩
  have c := (foot_cd p hx).continuousAt
  by_cases hk : foot p x ∈ K
  · have ne : f (foot p x) ≠ x := fun e => hn ⟨_, hk, e⟩
    filter_upwards [(openU p).mem_nhds hx,
      ((ct.continuousAt.comp c).prodMk_nhds tendsto_id).eventually
        (isClosed_diagonal.isOpen_compl.eventually_mem ne)] with y hy ny
    refine ⟨hy, ?_⟩
    rintro ⟨a, _, rfl⟩
    exact ny (congrArg f (left a))
  · filter_upwards [(openU p).mem_nhds hx, c.eventually (hK.isOpen_compl.eventually_mem hk)]
      with y hy ny
    refine ⟨hy, ?_⟩
    rintro ⟨a, ha, rfl⟩
    exact ny ((left a).symm ▸ ha)

omit [PathTheory] in
lemma compact_cut {A B : Set M}
    (o : IsOpen (U \ S)) (sa : S ⊆ A) (bu : B ⊆ U) (h : IsCompact (B ∩ A)) :
    IsCompact (B ∩ S) := by
  convert h.diff o using 1
  ext x
  exact ⟨fun ⟨b,s⟩ => ⟨⟨b, sa s⟩, fun n => n.2 s⟩, fun ⟨⟨b,_⟩,s⟩ =>
    ⟨b, by_contra fun n => s ⟨bu b, n⟩⟩⟩

variable [LimitAPI] [NormalAPI] [GeoAPI]

include hm in
lemma finish_graph (d : g.Dev U σ)
    {K : Set (V 3)} {f : V 3 → ℝ} (hK : IsClosed K)
    (hf : ContDiff ℝ m f)
    (ht : ∀ᶠ x in cocompact (V 3), x ∈ K → f x = 0)
    (hs : ∀ x ∈ K, p.Spacelike f x)
    (ha : g.Acausal U (p.graph f '' K)) :
    ∃ F : V 3 → ℝ, ContDiff ℝ m F ∧ EqOn F f K ∧
      (∀ᶠ x in cocompact (V 3), F x = 0) ∧ ∀ x, p.Spacelike F x := by
  let mark := range σ
  have seed := piece_dev d
  have gh := d.cauchy.gh d.toGoodOn d.isOpen
  let patch := p.graph f '' K
  have cd := graph_cd hm p hf
  obtain ⟨C, hC, fixed⟩ := mem_cocompact.mp ht
  let A := p.graph f '' (C ∩ K)
  have hA := (hC.inter_right hK).image cd.continuous
  have mem (a) : p.graph f a ∈ U := p.mem _
  have au : A ⊆ U := image_subset_iff.mpr fun a _ => mem a
  have pa : patch ⊆ A ∪ mark := by
    rintro x ⟨a, hk, rfl⟩
    by_cases hc : a ∈ C
    · exact .inl ⟨a, ⟨hc, hk⟩, rfl⟩
    · exact .inr ⟨a, by rw [graph, fixed hc hk, p.mark]⟩
  -- Keep a distant closed tail, missing both shadows of A.
  let B := (g.future U A ∩ mark) ∪ (g.past U A ∩ mark)
  have hB := (seed.future hA au).union (seed.past hA au)
  have bu : B ⊆ U := union_subset (inter_subset_right.trans seed.subset)
    (inter_subset_right.trans seed.subset)
  have cp : IsCompact (foot p '' B) := hB.image_of_continuousOn
    fun _ hx => (foot_cd p (bu hx)).continuousAt.continuousWithinAt
  obtain ⟨r, rb⟩ := cp.isBounded.subset_ball 0
  let T := (Metric.ball (0 : V 3) r)ᶜ
  let tail := σ '' T
  have ts : tail ⊆ mark := image_subset_range _ _
  have missing {x} (xt : x ∈ tail) (xb : x ∈ B) : False := by
    obtain ⟨a, t, rfl⟩ := xt
    exact t (rb ⟨_, xb, foot_mark p a⟩)

  let S := patch ∪ tail
  have sa : S ⊆ A ∪ mark := union_subset pa (ts.trans subset_union_right)
  have su := sa.trans (union_subset au seed.subset)
  have po := closed_strip p _ cd.continuous (foot_graph p) hK
  have to' : IsOpen (U \ tail) := closed_strip p _ d.embedding.continuous
    (foot_mark p) Metric.isOpen_ball.isClosed_compl
  have o : IsOpen (U \ S) := by
    rw [show U \ S = (U \ patch) ∩ (U \ tail) from by ext; simp [S]; tauto]
    exact po.inter to'
  have ac : g.Acausal U S := by
    rintro x (xp|xt) y (yp|yt) z xz zy
    · exact ha xp yp xz zy
    · rcases pa xp with xa|xs
      · exact (missing yt (.inl ⟨⟨_, xa, xz.trans zy⟩, ts yt⟩)).elim
      · exact seed.acausal xs (ts yt) xz zy
    · rcases pa yp with ya|ys
      · exact (missing xt (.inr ⟨⟨_, ya, xz.trans zy⟩, ts xt⟩)).elim
      · exact seed.acausal (ts xt) ys xz zy
    · exact seed.acausal (ts xt) (ts yt) xz zy
  have piece : Piece g U S m := by
    refine ⟨su, o, ac, fun hL lu => compact_cut o sa future_subset ?_,
      fun hL lu => compact_cut o sa past_subset ?_, ?_⟩
    · rw [inter_union_distrib_left]
      exact (gh.isCompact_future_inter hL lu hA au).union (seed.future hL lu)
    · rw [inter_union_distrib_left]
      exact (gh.isCompact_past_inter hL lu hA au).union (seed.past hL lu)
    intro x hx
    by_cases xt : x ∈ tail
    · have na : x ∉ A := fun xa => missing xt (.inl ⟨subset_future au xa, ts xt⟩)
      obtain ⟨t, h, ht⟩ := seed.germ x (ts xt)
      exact ⟨_, h, (ht.and (hA.isClosed.isOpen_compl.eventually_mem na)).mono fun _ y =>
        ⟨y.1.1.of_le hm.2, fun ys => y.1.2 ((sa ys).resolve_left y.2)⟩⟩
    · obtain ⟨a, hk, rfl⟩ := hx.resolve_right xt
      obtain ⟨t, h, ht⟩ := surface_germ hm d.toRegular cd (graph_emb hm p hf) a (mem a) (hs a hk)
      exact ⟨_, h, (ht.and (to'.eventually_mem ⟨mem a, xt⟩)).mono fun _ y =>
        ⟨y.1.1, fun ys => y.1.2 (image_subset_range _ _ (ys.resolve_right y.2.2))⟩⟩

  obtain ⟨F, fc, space, _, sub⟩ := through hm p d piece
  have pin {a} {u} (hx : p.e (tx u a) ∈ S) : F a = u := by
    obtain ⟨b, e⟩ := sub hx
    have e' : tx (F b) b = tx u a := by simpa [graph, p.left] using congrArg p.e.symm e
    have : b = a := by simpa using congrArg sp e'
    subst b
    exact congrArg (fun q => q 0) e'
  refine ⟨_, fc, fun _ hk => pin (.inl ⟨_, hk, rfl⟩),
    mem_cocompact.mpr ⟨_, isCompact_closedBall 0 r, ?_⟩, space⟩
  exact fun a ha => pin (.inr ⟨a, mt (@Metric.ball_subset_closedBall _ _ _ _ a) ha,
    (p.mark a).symm⟩)

end

/-!
## Arbitrary compact spacelike recut

A compact change of the marking, as long as it is a spacelike immersion, is again a
spacelike embedding with Cauchy image. Use timelike threading: its foot projection must
be a homeomorphism. The graph in threaded coordinates is between two Cauchy levels. To
verify acausality, first work locally. A crossing in the wrong direction would give a
causal relation on the surface by adding vertical segments before and after. Such a relation
is locally impossible near a surface point using the temporal germ and strong causality.
Propagate along causal curves.
-/

section

open Topology

variable {σ τ : V 3 → M}

lemma homeo {f : V 3 → V 3} (cd : Cd (flat 3) (flat 3) 1 f)
    (det : ∀ a, (jac (flat 3) (flat 3) f a).det ≠ 0) (tail : f =ᶠ[cocompact _] id) :
    ∃ e : V 3 ≃ₜ V 3, f = e := by
  have ct := cd.continuous
  have cl : IsClosedMap f := (isProperMap_iff_tendsto_cocompact.mpr
    ⟨ct, tendsto_id.congr' tail.symm⟩).isClosedMap
  have op : IsOpenMap f := isOpenMap_iff_nhds_le.mpr fun a =>
    ((cd a).map_nhds_eq le_rfl (det a)).ge
  have sur : Function.Surjective f := range_eq_univ.mp
    ((show IsClopen _ from ⟨cl.isClosed_range, op.isOpen_range⟩).eq_univ (range_nonempty f))
  let P := {a | ∀ b, f b = f a → b = a}
  have po : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun a pa => ?_
    obtain ⟨e, ae, eq, _⟩ := (cd a).local_inverse' le_rfl (det a)
    have n : f a ∉ f '' e.sourceᶜ := by
      rintro ⟨b, bs, ef⟩
      exact bs ((pa b ef).symm ▸ ae)
    filter_upwards [e.open_source.mem_nhds ae, ct.continuousAt.eventually
      ((cl _ e.open_source.isClosed_compl).isOpen_compl.eventually_mem n)] with y ys yn b ef
    have bs : b ∈ e.source := by by_contra bn; exact yn ⟨_, bn, ef⟩
    exact e.injOn bs ys (by simpa only [eq] using ef)
  have pc : IsClosed P := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a pa => ?_)
    change ¬∀ b, f b = f a → b = a at pa
    push Not at pa
    obtain ⟨b, ef, ne⟩ := pa
    obtain ⟨u,v,ou,ov,bu,av,dj⟩ := t2_separation ne
    filter_upwards [ov.mem_nhds av, ct.continuousAt.eventually
      ((op _ ou).eventually_mem ⟨_, bu, ef⟩)] with y yv fy py
    obtain ⟨z, zu, e⟩ := fy
    exact disjoint_left.mp dj ((py z e) ▸ zu) yv
  have ne : P.Nonempty := by
    obtain ⟨K, cp, eq⟩ := mem_cocompact.mp tail
    obtain ⟨a, ae, na⟩ := (tail.and ((cp.image ct).compl_mem_cocompact)).exists
    change f a = a at ae
    refine ⟨a, fun b be => ?_⟩
    have e := be.trans ae
    exact (eq (show b ∉ K from fun bk => na ⟨_, bk, e⟩)).symm.trans e
  have all := eq_univ_iff_forall.mp ((show IsClopen P from ⟨pc, po⟩).eq_univ ne)
  exact ⟨(Equiv.ofBijective f ⟨fun _ a => all a _, sur⟩).toHomeomorphOfContinuousOpen ct op, rfl⟩

variable (p : Split g U σ)

/-- A spacelike surface always projects with nonsingular differential. -/
public lemma foot_nonsingular (h : g.Regular ∞ U) (a) (ha : τ a ∈ U)
    (cd : CdAt (flat 3) M 1 τ a) (hs : (g.first (flat 3) τ a).PosDef) :
    (jac (flat 3) (flat 3) (foot p ∘ τ) a).det ≠ 0 := by
  rw [← mulVec_injective_iff_det_ne]
  intro i j eq
  by_contra ne
  let v := i - j
  have ker : jac (flat 3) (flat 3) (foot p ∘ τ) a *ᵥ v = 0 := by
    rw [show v = i - j from rfl, Matrix.mulVec_sub, eq, sub_self]
  let w := jac (flat 3) M τ a *ᵥ v
  have pos : 0 < bil (g.mat (τ a)) w w :=
    (bil_pull ..) ▸ hs.bil_pos (sub_ne_zero.mpr ne)
  have e := (cd_sym p ha).of_le (show 1 ≤ ∞ by simp)
  let q := p.e.symm (τ a)
  let z := jac M (flat 4) p.e.symm (τ a) *ᵥ w
  have k : sp z = 0 := by
    change jac (flat 3) (flat 3) ((spCLM 3 ∘ p.e.symm) ∘ τ) a *ᵥ v = 0 at ker
    have t : CdAt (flat 4) (flat 3) 1 (spCLM 3) q :=
      (cd_iff_contDiff (flat 4) (flat 3)).mpr (spCLM 3).contDiff q
    erw [jac_comp _ (t.comp _ e) cd, jac_comp _ t e,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      jac_flat_mulVec, (spCLM 3).hasFDerivAt.fderiv] at ker
    exact ker
  let J := jac (flat 4) M p.e q
  have wz : w = J *ᵥ z := by
    have ee := jac_left_inv e ((p.cd _).of_le (by simp))
      ((h.isOpen.eventually_mem ha).mono fun _ hy => p.right hy)
    dsimp only [z, J, q]
    rw [Matrix.mulVec_mulVec, ee, Matrix.one_mulVec]
  have zs : z = (z 0) • Pi.single 0 1 := by
    calc
      z = tx (z 0) (sp z) := (tx_sp z).symm
      _ = _ := by rw [k, ← tx_single_zero, ← tx_smul, mul_one, smul_zero]
  have t : g.time (τ a) (J *ᵥ Pi.single 0 1) := by
    have v' : g.time (p.e q) (J *ᵥ Pi.single 0 1) := p.timelike q
    rwa [show p.e q = τ a from p.right ha] at v'
  rw [wz, zs, Matrix.mulVec_smul, bil_smul_left, bil_smul_right, ← mul_assoc] at pos
  exact not_le.mpr pos (mul_nonpos_of_nonneg_of_nonpos
    (mul_self_nonneg _) ((h.good _ ha).neg t).le)

variable [PathTheory]

public lemma foot_injOn (h : g.Regular ∞ U) (hs : S ⊆ U) (ha : g.Acausal U S) :
    InjOn (foot p) S := by
  intro x hx y hy eq
  let a := foot p x
  have atpost z (hz : z ∈ S) (e : a = foot p z) : post p a (p.e.symm z 0) = z := by
    rw [post, e, foot, tx_sp, p.right (hs hz)]
  have l := post_line p h a
  rcases le_total (p.e.symm x 0) (p.e.symm y 0) with r|r
  · exact ha.eq hx hy (by simpa only [atpost _ hx rfl, atpost _ hy eq] using l.causal r)
  · exact (ha.eq hy hx (by simpa only [atpost _ hy eq, atpost _ hx rfl] using l.causal r)).symm

lemma graph_cauchy (h : g.Regular ∞ U) (gh : g.GH U)
    {f : V 3 → ℝ} (cf : Continuous f) (b : ∃ r, ∀ a, |f a| ≤ r)
    (germ : ∀ z ∈ range (p.graph f), ∃ t, g.TemporalAt t z ∧
      ∀ᶠ y in 𝓝 z, y ∈ range (p.graph f) → t y = 0) :
    g.Cauchy U (range (p.graph f)) := by
  let S := range (p.graph f)
  let height x := p.e.symm x 0 - f (foot p x)
  have sb : S ⊆ U := range_subset_iff.mpr fun _ => p.mem _
  have cont {x} (hx : x ∈ U) : ContinuousAt height x :=
    (p.temporal _ hx).cdAt.continuousAt.sub (cf.continuousAt.comp (foot_cd p hx).continuousAt)
  have hz {x} (hx : x ∈ S) : height x = 0 := by
    obtain ⟨a, rfl⟩ := hx
    simp [height, graph, p.left, foot]
  let roof x := p.graph f (foot p x)
  have back {x} (hx : x ∈ U) :
      post p (foot p x) (p.e.symm x 0) = x := by rw [post, foot, tx_sp, p.right hx]
  have hit {x} (hx : x ∈ U) (e : height x = 0) : roof x = x :=
    (congrArg (post p _) (sub_eq_zero.mp e).symm).trans (back hx)
  let R a b := a = b ∨ height a < 0 ∨ 0 < height b
  have mono {x y} (xy : g.Causal U x y) : R x y := by
    apply xy.of_local
    · rintro a b c (rfl|lt|lt)
      · exact id
      · exact fun _ => .inr (.inl lt)
      · rintro (rfl|gt|gt)
        · exact .inr (.inr lt)
        · exact (lt.asymm gt).elim
        · exact .inr (.inr gt)
    intro z zu
    rcases lt_trichotomy (height z) 0 with zl|ze|zg
    · exact ⟨_, (cont zu).eventually (gt_mem_nhds zl),
        fun _ _ ab => .inr (.inl ab.left_mem.2)⟩
    · have rz := hit zu ze
      obtain ⟨t, tm, t0⟩ := germ z ⟨_, rz⟩
      let D := {x | g.TemporalAt t x}
      obtain ⟨W, zw, box⟩ := gh.strong zu D (t_near tm h zu)
      have graph_ct : Continuous (p.graph f) := (p.cd.continuous).comp (cf.tx continuous_id)
      have r : Tendsto roof (𝓝 z) (𝓝 z) := by
        have c : ContinuousAt roof z := graph_ct.continuousAt.comp (foot_cd p zu).continuousAt
        simpa only [ContinuousAt, rz] using c
      refine ⟨_, r.eventually ((show ∀ᶠ x in 𝓝 z, x ∈ W from zw).and t0),
        fun a b' ab => ?_⟩
      unfold R
      by_contra! bad
      obtain ⟨au, aw, a0⟩ := ab.left_mem
      obtain ⟨bu, bw, b0⟩ := ab.right_mem
      have ar : g.Causal U (roof a) a :=
        ((post_line p h (foot p a)).causal (sub_nonneg.mp bad.2.1)).trans
          (by rw [back au]; exact .refl au)
      have br : g.Causal U b' (roof b') := by
        have l := (post_line p h (foot p b')).causal (sub_nonpos.mp bad.2.2)
        rw [back bu] at l
        exact l
      have xy' := ab.mono inter_subset_left
      have n : roof a ≠ roof b' := fun e =>
        bad.1 (gh.strong.antisymm xy' (br.trans (by rwa [← e])))
      have rel : g.Causal (U ∩ D) (roof a) (roof b') :=
        ((ar.trans xy').trans br).restrict fun _ l r => ⟨l.right_mem, box aw bw l r⟩
      exact (rel.temporal_lt (h.toGoodOn.mono inter_subset_left) (fun _ hx => hx.2) n).ne
        ((a0 (mem_range_self _)).trans (b0 (mem_range_self _)).symm)
    · exact ⟨_, (cont zu).eventually (lt_mem_nhds zg),
        fun _ _ ab => .inr (.inr ab.right_mem.2)⟩
  refine ⟨sb, fun _ ha _ hb _ az zb => ?_, fun q line => ?_⟩
  · rcases mono (az.trans zb) with e|lt|lt
    · exact gh.strong.antisymm az (by rwa [e])
    · exact (lt.ne (hz ha)).elim
    · exact (lt.ne (hz hb).symm).elim
  · obtain ⟨r, hr⟩ := b
    have lev t : ∃ u, p.e.symm (q u) 0 = t := by
      obtain ⟨u, a, e⟩ := (p.cauchy t).meets line
      exact ⟨u, by rw [← e, Function.comp_apply, p.left, tx_zero]⟩
    obtain ⟨u, hu⟩ := lev (-r)
    obtain ⟨v, hv⟩ := lev r
    have c : Continuous (height ∘ q) :=
      continuous_iff_continuousAt.mpr fun _ => (cont (line.mem _)).comp line.continuous.continuousAt
    have rz : 0 ∈ Icc (height (q u)) (height (q v)) :=
      ⟨sub_nonpos.mpr (hu.le.trans (abs_le.mp (hr _)).1),
        sub_nonneg.mpr ((abs_le.mp (hr _)).2.trans hv.ge)⟩
    obtain ⟨t, _, e⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ v)
      c.continuousOn rz
    exact ⟨t, _, hit (line.mem _) e⟩

lemma compact_dev [LimitAPI] [NormalAPI] [GeoAPI] (d : g.Dev U σ)
    (mem : ∀ a, τ a ∈ U) (cd : Cd (flat 3) M ∞ τ)
    (pos : ∀ a, (g.first (flat 3) τ a).PosDef)
    (eq : τ =ᶠ[cocompact _] σ) :
    g.Dev U τ := by
  obtain ⟨p⟩ := split_dev d
  have c1 := cd.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨e, ef⟩ := homeo (f := foot p ∘ τ)
    (fun a => ((foot_cd p (mem a)).of_le (by simp)).comp a (c1 a))
    (fun a => foot_nonsingular p d.toRegular a (mem a) (c1 a) (pos a))
    (eq.mono fun a ha => (congrArg (foot p) ha).trans (foot_mark p a))
  have emb : IsEmbedding τ := by
    have back a : e.symm (foot p (τ a)) = a := (congrArg e.symm (congrFun ef a)).trans (e.left_inv a)
    refine ⟨isInducing_iff_nhds.mpr fun a => le_antisymm
      (map_le_iff_le_comap.mp cd.continuous.continuousAt) ?_,
      Function.LeftInverse.injective (g := e.symm ∘ foot p) back⟩
    have t := (e.symm.continuous.continuousAt.comp (foot_cd p (mem a)).continuousAt).tendsto.comp
      (tendsto_comap (f := τ))
    apply tendsto_id'.mp
    simpa [Function.comp_def, back] using! t
  let t a := p.e.symm (τ a) 0
  have tc : Continuous t := continuous_iff_continuousAt.mpr fun a =>
    (p.temporal _ (mem a)).cdAt.continuousAt.comp cd.continuous.continuousAt
  have chart : p.graph (t ∘ e.symm) = τ ∘ e.symm := by
    funext a
    have fp : sp (p.e.symm (τ (e.symm a))) = a :=
      (congrFun ef (e.symm a)).trans (e.right_inv _)
    exact (congrArg p.e (show tx ((t ∘ e.symm) a) a = _ from
      (congrArg _ fp.symm).trans (tx_sp _))).trans (p.right (mem _))
  have rg : range (p.graph (t ∘ e.symm)) = range τ := by
    rw [chart, range_comp, e.symm.surjective.range_eq, image_univ]
  refine ⟨d.toVacuum, fun a _ => cd a, emb, pos, ?_⟩
  rw [← rg]
  apply graph_cauchy p d.toRegular (d.cauchy.gh d.toGoodOn d.isOpen) (tc.comp e.symm.continuous)
  · obtain ⟨K, cp, fixed⟩ := mem_cocompact.mp eq
    obtain ⟨r, r0, hr⟩ := (cp.image tc).isBounded.subset_ball_lt 0 0
    refine ⟨r, fun a => ?_⟩
    change |t (e.symm a)| ≤ r
    by_cases hk : e.symm a ∈ K
    · exact le_of_lt (by simpa [Metric.mem_ball] using hr ⟨_, hk, rfl⟩)
    · simp [t, show τ (e.symm a) = _ from fixed hk, ← p.mark, p.left, r0.le]
  · rw [rg]
    rintro _ ⟨a, rfl⟩
    obtain ⟨t', tm, ht⟩ := surface_germ (by simp) d.toRegular cd emb a (mem a) (pos a)
    exact ⟨_, tm, ht.mono fun _ y => y.2⟩

end

/-!
## Maximality after recutting, and assembly
-/

section

variable [LimitAPI] [Cau.CBG40]

/-- Maximality is independent of which Cauchy surface is marked. -/
public lemma remark {σ τ : V 3 → M} (old : g.MG U σ) (d : g.Dev U τ) :
    g.MG U τ := by
  -- Compare with a reference MG for τ.
  have forty : g.DevAt 40 U τ := d.of_le (by decide)
  obtain ⟨N, h, μ, mg, eq⟩ := forty.exists_mg40
  obtain ⟨f, hf, ef⟩ := mg.terminal forty eq.symm

  -- On its image the inverse takes μ to τ; extend it by maximality for σ.
  have : Nonempty M := ⟨τ 0⟩
  have back : Function.invFunOn f U ∘ μ = τ := by
    rw [← ef]
    exact funext fun _ => hf.injOn.leftInvOn_invFunOn (d.mem _)
  have sub : range μ ⊆ f '' U := by
    rw [← ef, range_comp]
    exact image_mono d.cauchy.subset
  have conn := d.cauchy.isConnected d.toGoodOn d.isOpen
    (isConnected_range d.embedding.continuous)
  obtain ⟨r, hr, er⟩ := old.mg40.transfer mg.toVacuum mg.cauchy sub
    (subset_univ _) (conn.isPreconnected.image _ hf.continuousOn)
    (hf.invFunOn.of_le (by decide)) (by rw [← range_comp, back]; exact d.cauchy)
  have mark : r ∘ μ = τ := (funext fun x => er (sub (mem_range_self x))).trans back

  -- Compose to get terminality.
  refine ⟨d, ?_⟩
  intro _ _ _ _ z e
  obtain ⟨i, hi, ei⟩ := mg.terminal z (e.trans eq.symm)
  exact ⟨_, hr.comp hi, by rw [Function.comp_assoc, ei, mark]⟩

variable [PathTheory] [GeoAPI] [NormalAPI]

public theorem api : API where
  split := split_dev
  recut z mem cd pos eq := remark z (compact_dev z.toDev mem cd pos eq)
  complete p := finish_graph (by simp) p
  recut_large old s := by
    have d := old.toDev
    obtain ⟨p⟩ := split_dev d
    have k : (∞ : ℕ∞ω) ∈ Icc 1 ∞ := by simp
    obtain ⟨F, cd, space, cau, sub⟩ := through k p d s
    exact ⟨_, remark old ⟨d.toVacuum, fun x _ => graph_cd k p cd x,
      graph_emb k p cd, space, cau⟩, sub⟩

end

end Joint.Split.Temp
end

public section

namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Joint.Split.Temp.api

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
