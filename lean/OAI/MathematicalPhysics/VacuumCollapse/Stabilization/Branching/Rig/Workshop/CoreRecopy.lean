module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CorePatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Echo covariance of charts

We prove covariance of the formulas everywhere, including on junk
arguments (e.g. beyond the end of the tube).
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight SmoothBranching.Coord

namespace Desk

def copy (D : Desk) (a : ℝ) : Desk :=
  { D with v := D.v.scale a }

structure Sync (D : Desk) (a : ℝ) : Prop where
  pos : 0 < a
  metric x : D.g (a • x) = D.g x
  pole x : D.pole (a • x) = D.pole x
  rising : Rising D.g D.roof

namespace Sync

variable {D : Desk} {a : ℝ} (h : D.Sync a)
include h

lemma normal (z) : (D.copy a).N z = a • D.N z := by
  simp only [N,Vertex.z,copy,Vertex.scale,mul_smul]
  rw [christApply_smul_right,← christ_scale,funext h.metric,smul_sub,smul_add,smul_comm a (2:ℝ)⁻¹]

lemma jac {f f' : V 4 → V 4} (e : ∀ z, f' z = a • f z) (z) :
    (D.copy a).J f' z = D.J f z := by
  have w : jacmat f' z = a • jacmat f z := by
    rw [show f' = a • f from funext e]
    ext
    simp [jacmat_apply,pd,fderiv_const_smul_field]
  simp only [J,copy,Vertex.scale,w,_root_.mul_inv_rev,mul_smul,inv_smul_smul₀ h.pos.ne']

lemma key_scale (z w) : (D.copy a).key z w = D.key z w := by
  simp only [key,H,h.jac h.normal,h.normal]
  rw [show (D.copy a).g = D.g from rfl,h.metric]

lemma note_scale (z w) : (D.copy a).note z w = a⁻¹ • D.note z w := by
  simp only [note,h.normal,h.key_scale,rad_smul,abs_of_pos h.pos,mul_inv,mul_smul]

lemma point (x p q) : Flight.pos D.g (a • x) (a⁻¹ • p) (a*q) = a • Flight.pos D.g x p q := by
  rw [pos_smul (inv_pos.mpr h.pos),Flight.pos,Pi.smul_apply,smul_eq_mul,sp_smul]
  change tx _ (Bichar.ray _ _ (blow a (sp x,p)) _).1 = _
  rw [ray_dilate h.pos,show dilate a D.g = D.g from funext h.metric,tx_blow]
  rfl

lemma reaches (x p q) : Reach D.g (a • x) (a⁻¹ • p) (a*q) ↔ Reach D.g x p q := by
  rw [reach_smul (inv_pos.mpr h.pos),Reach,Pi.smul_apply,smul_eq_mul,sp_smul]
  change Bichar.Through _ _ _ (blow a (sp x,p)) _ ↔ _
  rw [← through_dilate h.pos,show dilate a D.g = D.g from funext h.metric,
    show ((a • ·) ⁻¹' X) = X from Set.ext fun _ => mem_X_smul_iff h.pos.ne']
  rfl

lemma level (x p) : crossing D.g D.roof (a • x) (a⁻¹ • p) = a*crossing D.g D.roof x p := by
  let f x p q := Reach D.g x p q ∧ altitude D.g x p q = D.roof
  have k q : f (a • x) (a⁻¹ • p) (a*q) ↔ f x p q := by
    simp only [f,h.reaches,altitude,h.point,lat_smul h.pos]
  by_cases e : ∃ q, f x p q
  · obtain ⟨q,w⟩ := e
    have v := (k q).mpr w
    rw [← h.rising.hit v.1 v.2,← h.rising.hit w.1 w.2]
  · have ne : ¬∃ q, f (a • x) (a⁻¹ • p) q := by
      rintro ⟨q,w⟩
      exact e ⟨a⁻¹*q,(k _).mp (by rwa [mul_inv_cancel_left₀ h.pos.ne'])⟩
    rw [crossing,crossing,dite_eq_right ne,dite_eq_right e,mul_zero]

lemma born (t) : (D.copy a).birth t = a • D.birth t := h.normal _
lemma aimed (t w) : (D.copy a).aim t w = a⁻¹ • D.aim t w := h.note_scale _ _

lemma height (k t w) : (D.copy a).volume k t w = a*D.volume k t w := by
  simp only [volume, show (D.copy a).roof = D.roof by rfl]
  split
  · simp only [peak,h.born,h.aimed,Pi.smul_apply,smul_eq_mul]
    simp only [copy,h.level,mul_sub]
  · rfl

lemma timer (k t w b) : (D.copy a).clock k t w b = a*D.clock k t w b := by
  simp only [clock,stride,first,h.born,h.height,h.normal,Pi.smul_apply,smul_eq_mul]
  rw [show (D.copy a).γ = D.γ from rfl]
  ring

lemma picture (n z) : (D.copy a).page n z = a • D.page n z := by
  simp only [page,plane,project,h.normal,h.note_scale,Pi.smul_apply,smul_eq_mul]
  exact h.point _ _ _

lemma fill (k z) : (D.copy a).full k z = a • D.full k z := by
  simp only [full,eventOn,event,h.born,h.aimed,h.timer]
  exact h.point _ _ _

lemma chart (z) : (D.copy a).ψ z = a • D.ψ z := by
  simp only [ψ,blend,h.fill,h.normal,smul_add,← smul_sub]
  rw [smul_comm a (mask _ .past _),smul_comm a (mask _ .future _)]
  rfl

lemma framed (x J w) : (D.copy a).frame (a • x) J w = D.frame x J w := by
  simp only [frame,copy,h.metric,h.pole]

lemma page_frame : (D.copy a).skull = D.skull := by
  funext n z
  simp only [skull,h.picture,h.jac (h.picture n),h.framed]

lemma ψ_frame : (D.copy a).helmet = D.helmet := by
  funext z
  have e (D : Desk) : D.normJ z = (hike D.r z)⁻¹ • D.J D.ψ z := by
    rw [normJ,_root_.mul_inv_rev,mul_smul,J]
  simp only [helmet,h.chart,e,h.jac h.chart,h.framed]; rfl

end Sync
end Desk

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

lemma echo_patch [Print] :
    Ev (∀ k : ℤ,
      let j : Lift := (i.1, i.2 + k)
      (chart d j).ψ = dy (k * period) ∘ (chart d i).ψ ∧
      (chart d j).M = (chart d i).M ∧
      (∀ n, (chart d j).plane n = dy (k * period) ∘ (chart d i).plane n) ∧
      (chart d j).planeM = (chart d i).planeM) := by
  filter_upwards [h.period_eq,h.fake,h.bank.axis,h.ceiling] with _ e f p r k
  let a : ℝ := 2 ^ (k * (period:ℤ))
  have s : h.D.Sync a :=
    ⟨by unfold a; positivity,fun x => by
      have y : d.f (a • x) = _ := f.echo.int_mul k x
      change met d.f (a • x) = met d.f x; unfold met; rw [y],p.echo.int_mul k,r⟩
  have v : d.vertex (i.1, i.2+k) = (d.vertex i).scale a := by
    simp only [a,Kit.vertex,e,Vertex.scale]
    rw [add_mul,add_comm (i.2*_),
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_smul,mul_assoc]
  have w : desk d (i.1, i.2+k) = h.D.copy a := by
    unfold D Desk.copy desk; rw [v]
  simp only [Print.chart_eq,w,Desk.patch]
  exact ⟨funext s.chart,s.ψ_frame,fun n => funext (s.picture n),s.page_frame⟩

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
