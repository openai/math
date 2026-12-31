module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Formula for the cone and plane patches

Also the plane frame estimates; cone estimates next.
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
open scoped SmoothBranching.Rig.Pulse.PJ Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

/-- Smooth tail compensation used for frame construction. -/
def hike (r : ℝ) (z : V 4) :=
  Real.exp (Real.smoothTransition (2*R r z - 1) * (R r z / √2))

namespace Desk

variable (D : Desk)

/-- Normalized Jacobian for the cone chart. -/
def normJ (z : V 4) :=
  (D.v.L * hike D.r z)⁻¹ • jacmat D.ψ z

def helmet (z : V 4) :=
  D.frame (D.ψ z) (D.normJ z) (blend D.r bearing z)

def skull (n : V 3) (z : V 4) :=
  D.frame (D.page n z) (D.J (D.page n) z) (dir n)

def patch : ConePatch where
  ψ := D.ψ
  M := D.helmet
  plane := D.page
  planeM := D.skull
  birth := D.birth
  aim := D.aim

end Desk

def blueprint : Blueprint :=
  fun roof r γ p d i => Desk.patch ⟨d.vertex i,met d.f,p,roof,γ,r⟩

class Print [Zoom] [Depth] [Bench] : Prop where
  chart_eq : ∀ [UIdx] d i, chart d i = (desk d i).patch

lemma hike_pos (r z) : 0 < hike r z := Real.exp_pos _

lemma hike_zero {r z} (q : R r z < 1/2) : hike r z = 1 := by
  rw [hike,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul,Real.exp_zero]

lemma hike_band (r z) : 0 < hike r z ∧ hike r z ≤ tail r z ∧
    tail r z ≤ Real.exp 1 * hike r z := by
  refine ⟨hike_pos ..,?_⟩
  rw [hike,tail,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  have q : 0 ≤ R r z / √2 := div_nonneg (R_nonneg ..) (by positivity)
  refine ⟨mul_le_of_le_one_left q (Real.smoothTransition.le_one _),?_⟩
  rcases le_or_gt 1 (R r z) with p|p
  · rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]; linarith
  · exact le_add_of_le_of_nonneg
      ((div_le_one (by positivity)).mpr (p.le.trans (by norm_num)))
      (mul_nonneg (Real.smoothTransition.nonneg _) q)

lemma hike_tick (r : Hy ℝ) (z : Hy (V 4)) :
    Ev (0 < hike r z) ∧ hike r z ≐ tail r z := by
  have s := Ev.of_forall (hike_band r z)
  rigrow [s]

lemma hike_reg {β : Budget} {r : Hy ℝ} {z : Hy (V 4)} (p : Ev (0 < r)) (t : R r z ≲[β] 1) :
    Pulse.Reg β r (hike r z) (hike r) z := by
  have j : Pulse.Reg β r 1 (fun y => 2*R r y - 1) z := by pjet [reg_R _ p z,t]
  have k : Pulse.Reg β r 1 (fun y => Real.smoothTransition (2*R r y - 1)) z :=
    j.jet.comp_left (trans_jet _ _)
  have g : Pulse.Reg β r 1 (fun y => Real.smoothTransition (2*R r y - 1) * (R r y / √2)) z := by pjet [k,reg_R _ p z,t]
  exact g.exp

namespace Station
open SmoothBranching.Extensions

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI] {n : Hy (V 3)} {z : Hy (V 4)}
  (b : Ev (n ∈ bearings)) (g : ‖z‖ ≺[light] 1)
include b g

lemma page_point : h.Caliber (R r z) (0:Hy ℝ) (fun _ => z)
    (fun _ => h.D.page n z) (fun _ => h.D.J (h.D.page n) z) :=
  h.caliber_page (tiny_R g).2 (r_pos.mono fun p => (R_pos p z).ne') (by rigrow [])
    (by rijet [(Ev.of_forall (rad_le_R r z))]) (p:=fun _ => n) b
    (by rijet [(bearing_band b).1])

lemma page_gauge : h.Gauge low (h.D.page n z) (h.D.J (h.D.page n) z) (dir n) :=
  (h.page_point b g).gauge ((bearing_band b).2.mono le_of_eq)

lemma page_J :
    AllJetAt low 1 (fun p => h.D.J (h.D.page p.1) p.2) (n,z) := by
  have u := Tier.right_diff (f:=h.D.page) (h.page_jet (z:=z) (by rigrow [g,low_light]) b)
  refine matrix_jet fun i j => ?_
  simp only [Desk.J,Matrix.smul_apply,smul_eq_mul,jacmat_apply,pd]
  rijet [u]

variable [Print]

lemma plane_at : Prism.PlaneAt d i n z := by
  have gz : ‖z‖ ≺[low] 1 := by rigrow [g,low_light]
  have l := low_light.trans light_mac
  have G := h.page_gauge b g
  have r0 := (h.page_point b g).radius
  obtain ⟨a,u⟩ := bearing_band b
  have w (z : Hy (V 4)) (t : ‖z‖ ≺[low] 1) :
      AllJetAt low 1 (fun p => dir p.1) (n,z) := by
    apply jet_dir (A:=1) <;> first | rigrow [a] | rijet [a,t]
  constructor
  all_goals try unfold Prism.planeTensor
  all_goals simp only [Print.chart_eq,Desk.patch]
  · exact G.prism (l.trans mac_subp) (.of_forall rfl) (.of_forall rfl) (by rigrow [l,r0]) (.refl _)
  · exact (h.page_jet gz b).mono_budget l
  · exact (Gauge.jet G ((h.page_jet gz b).mono r0.2) (h.page_J b g) (w z gz)).mono_budget l
  · filter_upwards [G.align,h.image gz u,h.vp] with _ A m p
    exact A m rfl (inv_pos.mpr p) rfl
  · have j := h.caliber_page (t:=(n,0)) (z:=fun p => z + R r z • p.2)
      (tiny_R g).2 (r_pos.mono fun p => (R_pos p z).ne') (by rigrow [a])
      (by rijet [a,Ev.of_forall (rad_le_R r z)]) (p:=Prod.fst) b (by rijet [a])
    simp only [Prism.compare,← mul_smul_comm]
    exact (j.compare (w _ (by rigrow [])) (u.mono le_of_eq)).mono_budget l

omit g

lemma plane_zero :
    Ev ((chart d i).plane n 0 = (d.vertex i).x ∧
      jacmat ((chart d i).plane n) 0 = (d.vertex i).L • (d.vertex i).E ∧
      (chart d i).planeM n 0 = (d.vertex i).E) := by
  simp only [Print.chart_eq,Desk.patch]
  filter_upwards [h.mounted (bearing_band b).2,h.JN_zero,h.vp,h.vertex_frame] with _ m j p v
  have x : h.D.page n 0 = (d.vertex i).x := h.D.plane_zero
  have f : jacmat (h.D.page n) 0 = jacmat h.D.N 0 := by simp only [Desk.page,jacmat,pd,m.first]
  have l : h.D.J (h.D.page n) 0 = (d.vertex i).E := by
    rw [Desk.J,f]
    exact j
  refine ⟨x,?_,?_⟩
  · rw [← l,Desk.J]
    exact (smul_inv_smul₀ p.ne' _).symm
  · change h.D.skull n 0 = _
    rw [Desk.skull,x,l]; exact v _

omit b

lemma ψ_vertex :
    Ev ((chart d i).ψ 0 = (d.vertex i).x ∧
      jacmat (chart d i).ψ 0 = (d.vertex i).L • (d.vertex i).E ∧
      (chart d i).M 0 = (d.vertex i).E) := by
  simp only [Print.chart_eq,Desk.patch]
  have t : Ev (R r 0 < 1/2) := by rigrow [tiny_R (z:=0) (by rigrow [])]
  filter_upwards [h.ψ_zero,h.JN_zero,h.vp,h.vertex_frame,r_pos,t] with _ x j p v rp t
  have w := (h.D.off_zero rp).jacmat_eq
  have l : h.D.normJ 0 = (d.vertex i).E := by
    have a : hike h.D.r 0 = 1 := hike_zero t
    rw [Desk.normJ,w,a,mul_one]; exact j
  refine ⟨x,?_,?_⟩
  · change jacmat h.D.ψ 0 = _
    rw [w,←j,Desk.J]; exact (smul_inv_smul₀ p.ne' _).symm
  · change h.D.helmet 0 = _
    rw [Desk.helmet,x,l]; exact v _

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
