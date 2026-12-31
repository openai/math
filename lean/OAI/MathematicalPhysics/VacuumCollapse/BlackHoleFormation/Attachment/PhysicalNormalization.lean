module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.PhysicalNormalizationGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.R4
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Normalization
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge

/-!
# Divergence-free normalization

Links `Attachment.Valid` and the Bondi convention in Paper VI:

* `Attachment.Valid.normalize`: after positive C² rescaling to the indicated
  Bondi gauge, still valid, with zero Hessian and therefore divergence free.
* `Attachment.Valid.comparison_divergenceFree`: competitors in divergence-free
  gauge get the affine condition.

Both statements use vacuum. As in the paper we use C³ adapted charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment

set_option autoImplicit false

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.Assembly.Main

variable {M N : Mfd 4} {a : Attachment M N} {g : Lor M} {R : Set M} {s : Prop}

/-- Vanishing Hessian on the boundary, expressed in adapted charts. -/
@[expose] public def ZeroHessian (a : Attachment M N) : Prop :=
  ∀ x ∈ a.scri, ∃ e, a.Chart x e ∧ IsChart N 3 e ∧
    Coord.IsMetricAt 1 (a.h.inChart e).mat (e x) ∧
    ∀ᶠ z in 𝓝 (e x), z 0 = 0 →
      Coord.hessian (a.h.inChart e).mat (a.Ω ∘ e.symm) z = 0

public lemma ZeroHessian.divergenceFree (h : a.ZeroHessian) : a.DivergenceFree := by
  intro x hx
  obtain ⟨e, he, h3, m, hz⟩ := h x hx
  refine ⟨e, he, h3, m, hz.mono fun z h h0 => ?_⟩
  simp [h h0]

lemma coefficient_zero (ha : a.Good g R) (one : ∀ y, a.scale y = 1)
    {x} (hx : x ∈ a.scri) {k} (expansion : R4.Expansion a.toCollar x k) :
    k = 0 := by
  obtain ⟨p, hp, rfl⟩ := ha.frame.image.symm.subset hx
  have he : ∀ᶠ q in 𝓝 p, R4.AtPoint a.toCollar a.e q 1 := by
    filter_upwards [ha.frame.isOpen.mem_nhds hp] with q hq
    refine ⟨ha.frame.image.subset ⟨q, hq, rfl⟩,
      (ha.frame.cd q hq).cdAt (ha.frame.isOpen.mem_nhds hq), ?_⟩
    simpa [one] using ha.frame.normalization q hq
  let v := vprod 1 2 (0, 1)
  let f (q : ℝ × sph 2) :=
    bil (pull (a.h.mat (a.e q)) (jac (line ×ᵐ sph 2) N a.e q)) v v
  have d : HasDerivAt (fun t => f (t, p.2)) (1 * (2 * (k * f p))) p.1 :=
    expansion a.e (fun _ => 1) p rfl he v
  let r := bil (sph.round p.2) 1 1
  have rp : 0 < r := sph.round_pos _ one_ne_zero
  have eq : (fun t => f (t, p.2)) =ᶠ[𝓝 p.1] (fun _ => r) := by
    have u : Tendsto (fun t => (t, p.2)) (𝓝 p.1) (𝓝 p) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [u (ha.frame.isOpen.mem_nhds hp)] with t ht
    simpa [f, bil_pull, v, r, one] using ha.frame.round (t, p.2) ht v v
  have fp : f p = r := eq.eq_of_nhds
  simpa [fp, rp.ne'] using d.unique ((hasDerivAt_const _ r).congr_of_eventuallyEq eq)

public lemma Good.zeroHessian (ha : a.Good g R) (vac : g.RicciFlat 2 R)
    (chart3 : ∀ x ∈ a.scri, ∃ e, a.Chart x e ∧ IsChart N 3 e)
    (one : ∀ y, a.scale y = 1) : a.ZeroHessian := by
  intro x hx
  obtain ⟨e, he, h3⟩ := chart3 _ hx
  have tx := e.map_source he.source
  obtain ⟨_, sub, reg⟩ := ha.reg
  have m := (reg.inChartOn he.chart).isMetricAt_flat ⟨tx, by
    simpa [e.left_inv he.source] using sub hx.1⟩
  have ev := R4.expansion ha.collar (ha.iso.ricciFlat le_rfl vac ha.regular.reg₂) hx he h3 m
  have t : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e.left_inv he.source] using (e.continuousAt_symm tx).tendsto
  refine ⟨e, he, h3, m, ?_⟩
  filter_upwards [t.eventually ev, t.eventually he.side, e.open_target.mem_nhds tx]
    with z law side tz hz
  have face : e.symm z ∈ a.scri := by
    rw [Bridge.scri, Set.mem_sdiff, side.1, side.2, e.right_inv tz, hz]; simp
  rw [← e.right_inv tz, (law face).1, coefficient_zero ha one face (law face).2, zero_smul]

/-- Normalize into the indicated Bondi gauge. Positive C² change of scale,
same cones and Bondi markings as before; now with vanishing unphysical Hessian
of the defining function on the face. -/
public theorem Valid.normalize (ha : a.Valid g R s) (vac : g.RicciFlat 2 R)
    (chart3 : ∀ x ∈ a.scri, ∃ e, a.Chart x e ∧ IsChart N 3 e) :
    ∃ r, a.Gauge r ∧
      let b := a.normalize r
      b.Valid g R s ∧ b.visible = a.visible ∧ b.sends = a.sends ∧
      b.sendsChron = a.sendsChron ∧ b.ZeroHessian ∧ b.DivergenceFree := by
  obtain ⟨r, pos, cd, eq⟩ := Normalization.extend ha.collar ha.frame
  have h : a.Gauge r := ⟨pos, cd, eq⟩
  have hb := h.valid ha
  have hz : (a.normalize r).ZeroHessian := by
    refine hb.zeroHessian vac ?_ (fun _ => rfl)
    intro x hx
    obtain ⟨e, he, h3⟩ := chart3 x hx
    exact ⟨e, h.chart ha.toGood hx he, h3⟩
  exact ⟨r, h, hb, h.visible, h.sends, h.sendsChron, hz, hz.divergenceFree⟩

/-- In particular the attachment has comparison, with positive affine changes,
for competitors satisfying the divergence-free condition (vanishing wave
operator of the defining function in adapted C³ charts). -/
public theorem Valid.comparison_divergenceFree (ha : a.Valid g R s) (vac : g.RicciFlat 2 R)
    {X : Mfd 4} (b : Bridge M X) (hb : b.End g R) (hor : s ∨ b.Closed)
    (hd : b.DivergenceFree) :
    ∃ S f j r, a.toBridge.Match b S f j r ∧ a.Affine S r := by
  obtain ⟨_, _, _, _, m, aff⟩ := ha.comparison b hb hor
  exact ⟨_, _, _, _, m, aff (DivergenceFreeAPI.sufficient vac hb.collar hd hb.iso)⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment
