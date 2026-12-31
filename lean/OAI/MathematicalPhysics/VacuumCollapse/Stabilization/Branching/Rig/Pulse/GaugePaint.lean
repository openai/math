module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Gauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.SymbolFrame
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Glass
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Separator
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Calibrator
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.ArrayPairAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Physical pulses and the gauge estimate

Realize the transverse system in the physical pulses. Use frame
algebra to infer gauge bounds from polarization; exploit vacuum at
the chart background. Once given physical pulses accurate for the
reduced equation (`Bud`), produce the dye and obtain the gauge
estimates of `Tone`.

Finally prove the contract of `PhysicalTheory`, using this for the
pulses obtained by transfer from the synthetic chart. This includes
echo and continuity across the seat family.

Compare Xj4.2.
-/

set_option autoImplicit false

noncomputable section

section
namespace Gauge
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open Filter Matrix SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.WJ SmoothBranching.Render SmoothBranching.Render.Gravity SmoothBranching.Rig.Zoom
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "H" => Ten ℝ

open Bench Set

section geometry
open SmoothBranching.Extensions
local notation "M4" => Mat 4 4

/-! ## Aligned symbol in the gauge sector -/

section

/-- Uniform invertibility and cancellation via the flat symbol. -/
structure Aligned (B : Block) (M : M4) (ξ : X) (w : V 3) (a : ℝ) : Prop where
  inv : M.det ≠ 0
  unit : w ⬝ᵥ w = 1
  align : Mᵀ *ᵥ ξ = a • wick w
  actor : Mᵀ * (B.A * (symbol ξ * B.B)) = cFlat (Mᵀ *ᵥ ξ) * action M

variable {B : Block} {M : M4} {ξ : X} {w : V 3} {a : ℝ} (p : Aligned B M ξ w a)
include p

lemma Aligned.kill :
    B.A * (symbol ξ * B.B) * action M⁻¹ * tt w = 0 := by
  suffices h : Mᵀ * (B.A * (symbol ξ * B.B)) * action M⁻¹ * tt w = 0 by
    replace h := congrArg (Mᵀ⁻¹ * ·) h
    rwa [Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (by simpa [isUnit_iff_ne_zero] using p.inv), Matrix.one_mul] at h
  rw [p.actor, Matrix.mul_assoc (cFlat _), ← action_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.inv), action_one, Matrix.mul_one,
    p.align, cFlat_smul, Matrix.smul_mul, c_tt p.unit, smul_zero]

omit p in
def unitDet (w : V 3) : ℝ :=
  (cFlat (wick w) * symGauge (wick w)).det

lemma Aligned.det :
    B.A.det * (symbol ξ * B.B * (symbol ξ)ᵀ).det = (2⁻¹ * a^2)^4 * unitDet w := by
  let D := cFlat (wick w) * symGauge (wick w)
  have e : Mᵀ * (B.A * (symbol ξ * B.B * (symbol ξ)ᵀ)) =
      ((2⁻¹ * a^2) • D) * Mᵀ := by
    rw [← Matrix.mul_assoc B.A, ← Matrix.mul_assoc, p.actor, symbol, sum_q, transpose_smul,
      transpose_transpose, Matrix.mul_smul, Matrix.mul_assoc, ← symGauge_action, p.align,
      cFlat_smul, symGauge_smul, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    simp only [D, Matrix.smul_mul, smul_smul, pow_two]
  replace e := congrArg Matrix.det e
  rw [det_mul, det_mul, det_mul (_ • D), det_smul, det_transpose, mul_comm _ M.det] at e
  exact mul_left_cancel₀ p.inv e

end

lemma panel_actor (g : Fabric) (Y : VField) {x : X} {M : M4} (hx : x ≠ 0) (hm : M.det ≠ 0)
    (hg : pull (met g x) M = eta 4) (hy : M *ᵥ e₀ = Y x) (ξ : X) :
    Mᵀ * ((panel g Y x).A * (symbol ξ * (panel g Y x).B)) = cFlat (Mᵀ *ᵥ ξ) * action M := by
  rw [panel, puncture_eq _ hx, symbol, sum_q, Matrix.smul_mul,
    c_frame hm hg, hy, Matrix.mul_assoc Mᵀ, rj1_eq]
  rw [block_A, block_B, cSym]

lemma unitDet_lower {w : Hy (V 3)} (hw : Ev (w ⬝ᵥ w = 1)) : 1 ≲ unitDet w := by
  have hk : ∀ v : V 3, unitDet v ≠ 0 ∧ ContinuousAt unitDet v :=
    fun v =>
      let h := wick_cd (contDiffAt_id (n := ∞) (x := v))
      ⟨cFlat_det (wick_ne_zero v),
        ((cFlat_cd h).matrix_mul (symGauge_cd h)).continuousAt.matrix_det⟩
  obtain ⟨c,h⟩ := (isCompact_closedBall (0 : V 3) 1).exists_bound_of_continuousOn
    (f := fun v => (unitDet v)⁻¹) fun v _ => ((hk v).2.inv₀ (hk v).1).continuousWithinAt
  have e : Ev (unitDet w ≠ 0 ∧ ‖(unitDet w)⁻¹‖ ≤ c) := hw.mono fun hw =>
    ⟨(hk w).1,h w (by simpa using (norm_le_rad w).trans (by simp [rad,hw]))⟩
  ugrow [e]

lemma inverse_bound {β : Budget} {p : Hy M4} (hp : ‖p‖ ≲[β] 1) (hd : 1 ≲[β] p.det) :
    ‖p⁻¹‖ ≲[β] 1 := by
  let a : Hy ℝ := ‖p‖ + 1
  obtain ⟨c,h⟩ := (isCompact_closedBall (0 : M4) 1).exists_bound_of_continuousOn
    continuous_id.matrix_adjugate.continuousOn
  have e : Ev (‖p⁻¹‖ ≤ |p.det⁻¹| * (a^3 * c)) := .of_forall <| by
    intro
    have ha : 0 < a := by unfold a; positivity
    rw [inv_def, norm_smul, Ring.inverse_eq_inv', Real.norm_eq_abs]
    gcongr
    have m := h (a⁻¹ • p) (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
        inv_mul_le_iff₀ ha, mul_one]
      exact le_add_of_nonneg_right zero_le_one)
    dsimp only [id] at m
    rw [adjugate_smul, inv_pow, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)] at m
    exact m
  unfold a at e
  ugrow [e,hp,hd]

lemma seen_inv {β : Budget} {p : Hy (X → M4)} {A : Hy ℝ} {eye : Hy Eye}
    (hp : Seen β eye A p) (hd : Ev ((p eye.z).det ≠ 0)) (he : ‖(p eye.z)⁻¹‖ ≲[β] A⁻¹) :
    Seen β eye (A⁻¹) (fun y => (p y)⁻¹) := by
  refine jet_minv hp.jet ?_ ?_ <;> simpa only [Eye.center]

/-! ## Chart estimates -/

variable [Zoom] [Depth] [Bench]

abbrev ψ : Hy (Kit → Lift → X → X) := fun u i => (chart u i).ψ
abbrev M : Hy (Kit → Lift → X → M4) := fun u i => (chart u i).M
abbrev J : Hy (Kit → Lift → X → M4) := fun u i => jacmat (ψ u i)
abbrev undo : Hy (Kit → Lift → X → Mat 10 10) :=
  fun u i y => action (M u i y)⁻¹

def height : Hy (Kit → Lift → X → ℝ) :=
  fun u i y => (lat (ψ u i y) - protect) / (protectMargin - protect)

def env : Hy (Kit → Lift → Half → Env) :=
  fun u i h => ⟨ψ u i, h, panelField u⟩

structure Base (u : Hy Kit) (i : Hy Lift) : Prop where
  spot : Spot u
  has : Ev (u.has i)

structure Point (u : Hy Kit) (i : Hy Lift) (z : Hy X) extends Base u i where
  mem : Ev (z ∈ Ω u i)

variable {u : Hy Kit} {i : Hy Lift} {z : Hy X} {h : Hy Half}

lemma Base.prism (p : Base u i) : Prism u i := p.spot.prism p.has
lemma Base.point (p : Base u i) (hz : Ev (z ∈ Ω u i)) : Point u i z := ⟨p,hz⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Hy ℝ} {f : Hy (X → E)}

namespace Point

variable (p : Point u i z)
include p

lemma here : Prism.At u i z := p.prism.here p.mem

lemma loc : Ev (ψ u i z ≠ 0) := p.here.loc

lemma pos : Ev (0 < rad (ψ u i z)) := p.loc.mono rad_pos_iff.mpr
lemma left : Ev (back u i (ψ u i z) = z) := (p.prism.inj.and p.mem).mono fun h => h.1.leftInvOn_invFunOn h.2

private lemma sight : Dome.Sight u i (ψ u i z) :=
  .at_ψ p.prism p.has p.mem

variable [Early] [Slow] [Brief]

lemma push_iff :
    RoundAt subp (R r z * rad (ψ u i z)) A f (ψ u i z) ↔ Pulse.Reg subp r A (f ∘ ψ u i) z := by
  refine (p.sight.solo_iff le_rfl (s := R r z) (by ugrow [sizes r_pos z]) ?_).trans ?_
  · exact .of_ev_eq (p.left.mono fun h => by rw [Dome.age,h])
  change RoundAt subp (R r z) A (f ∘ ψ u i) (back u i (ψ u i z)) ↔ _
  constructor <;> intro a
  · exact Seen.congr_eye a (p.left.mono fun h => congrArg (disk (R r z)) h)
  · exact Seen.congr_eye a (p.left.mono fun h => congrArg (disk (R r z)) h.symm)

lemma pull (hf : wide A f (ψ u i z)) :
    Pulse.Reg subp r A (f ∘ ψ u i) z :=
  p.push_iff.mp (hf.shrink p.pos (by ugrow [Ω_R p.mem]))

lemma pull_macro (hf : Optic.RawJet mac A 1 f (ψ u i z)) :
    Pulse.Reg subp r A (f ∘ ψ u i) z :=
  p.pull (by
    unfold Optic.RawJet Optic.Raw at hf
    simp only [one_mul] at hf
    exact hf.mono_budget mac_subp)

lemma push (hf : ∀ n : ℕ, Pulse.Reg subp r (A * R r z ^ n) (f ∘ ψ u i) z) :
    wide A f (ψ u i z) := by
  intro n
  have hx := p.push_iff.mpr (hf n)
  apply ordinary (a := R r z) (by ugrow [sizes r_pos z]) (Ω_R p.mem)
  refine AllJetAt.congr hx.jet (.of_forall (.of_forall fun t => ?_))
  simp [disk, mul_comm, smul_smul]

lemma around : Ev (∀ᶠ y in 𝓝 z, y ∈ Ω u i) :=
  (p.mem.and Ω_open).mono fun h => (h.2 _ _).mem_nhds h.1

lemma extend {P : Hy (X → Prop)} (ha : ∀ y : Hy X, Point u i y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 z, P y) := by
  have h : Ev (∀ y ∈ Ω u i, P y) := ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ha y (p.point hy)
  exact (p.around.and h).mono fun h => h.1.mono h.2

omit [Slow] [Brief] in
lemma undoReg : Pulse.Reg subp r 1 (undo u i) z := by
  have hm := seen_inv p.here.M p.here.mdet (by
    change ‖(M u i z)⁻¹‖ ≲[subp] 1⁻¹; tempoB [p.here.minv])
  unfold undo
  exact (jet_action hm.jet).mono (by ugrow [])

lemma regPos : Pulse.Reg subp r (rad (ψ u i z)) (ψ u i) z := by
  apply p.pull (f := id)
  show AllJetAt subp _ (fun y => ψ u i z + rad (ψ u i z) • y) 0
  pjet [Dome.radius_tick (ψ u i z)]

lemma regRad : Pulse.Reg subp r (rad (ψ u i z)) (fun y => rad (ψ u i y)) z := by
  refine (jet_rad p.regPos.jet ?_ ?_).mono ?_ <;>
    simp only [Eye.center]
  · exact p.pos
  · exact .refl _
  · exact .refl _

omit [Early] [Slow] [Brief] in
private lemma rad_go : Ev (rad (ψ u i ((disk (R r z) z).go 0)) = rad (ψ u i z) ∧
    0 < rad (ψ u i z)) :=
  p.pos.mono fun h => ⟨by rw [Eye.center]; rfl,h⟩

lemma regDir : Pulse.Reg subp r 1 (dir ∘ ψ u i) z := by
  unfold dir Function.comp
  pjet [p.regPos,p.regRad,p.pos,p.rad_go]

lemma regLat : Pulse.Reg subp r 1 (lat ∘ ψ u i) z := by
  unfold lat Function.comp
  pjet [p.regPos,p.regRad,p.pos,p.rad_go]

lemma regCols (h : Hy Half) :
    Pulse.Reg subp r 1 (env u i h).columns z := by
  change Pulse.Reg subp r 1 (fun t => rad (ψ u i t) • (J u i t)⁻¹) z
  have a := seen_inv p.here.jac p.here.jdet p.here.jinv
  pjet [p.regRad,a,p.here.scale_rad.1.mono mac_subp]

lemma regPanel :
    Pulse.Reg subp r 1 (panelField u ∘ ψ u i) z :=
  p.pull_macro (p.spot.block_jet p.loc)

lemma regG :
    Pulse.Reg subp r 1 (u.g ∘ ψ u i) z :=
  p.pull_macro (p.spot.g_jet p.loc)

lemma unframe (f : Hy Fabric) :
    Ev (f ∘ ψ u i =ᶠ[𝓝 z] fun t => undo u i t *ᵥ framed (chart u i) f t) :=
  p.extend fun y q => q.here.mdet.mono fun h => by
    dsimp only [undo, framed, M]
    rw [mulVec_mulVec, ← action_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      action_one, one_mulVec]
    rfl

lemma thin {f : Hy Fabric} (hf : Polar subp r A (framed (chart u i) f) z) :
    Thin subp r A (f ∘ ψ u i) z := by
  refine Seen.congr ?_ (p.unframe f)
  pjet [p.undoReg.thin r_pos,hf.thin]

end Point

variable [Early] [Slow] [Brief]

omit [Depth] [Slow] in
lemma margin : Ev (0 < protectMargin - protect) ∧ protectMargin - protect ≐[subp] 1 ∧
    protect ≲[subp] 1 := by
  unfold protectMargin protect
  have e : Ev (cap + (cap0-cap)/3 - (cap+(cap0-cap)/4) = (cap0-cap)/12) := .of_forall (by intro; ring)
  tempoB [e,gap_tick,Brief.cap_std.level_bound]

lemma Point.regHeight (p : Point u i z) : Pulse.Reg subp r 1 (height u i) z := by
  have h : Pulse.Reg subp r 1 (fun t => lat (ψ u i t)) z := p.regLat
  unfold height
  pjet [h,margin]

structure Far (u : Hy Kit) (i : Hy Lift) (z : Hy X) (h : Hy Half) extends
    Point u i z, Scene h z

namespace Far

variable (p : Far u i z h)
include p

lemma extend {P : Hy (X → Prop)} (ha : ∀ y : Hy X, Far u i y h → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 z, P y) := by
  have hm : Ev (∀ᶠ y in 𝓝 z, OnCone h r y → R r z < 2 * R r y → P y) :=
    p.toPoint.extend fun y q => ev_imp.mpr fun hc => ev_imp.mpr fun he =>
      ha y ⟨q,hc,by ugrow [he,p.scale,Ω_R q.mem,sizes r_pos z]⟩
  have hp : Ev (0 < R r z) := by ugrow [sizes r_pos z]
  filter_upwards [hm,p.cone,hp] with _ he hc hp
  have hr : Continuous (fun y => 2 * R r y) := by unfold R soft rad; fun_prop
  filter_upwards [he,hc.eventually,hr.continuousAt.eventually (lt_mem_nhds (show R r z < 2 * R r z by linarith))]
    with y e hc hy using e hc hy

lemma aligned : ∃ a : Hy ℝ, a ≐[subp] 1 ∧
    Ev (Aligned (panelField u (ψ u i z)) (M u i z) ((env u i h).ξ z) (bearing h z) a) := by
  have hc : Ev (Dome.Cone u i h (ψ u i z)) := by
    filter_upwards [p.left,p.cone] with _ hl hr
    rwa [Dome.Cone,hl]
  have hl := (p.spot.length_tick p.has).1.mono fun h => h.1
  refine ⟨_,p.sight.pitch_unit hl hc,?_⟩
  filter_upwards [p.loc,p.here.pull,p.here.axis,p.here.mdet,p.cone,p.left,p.sight.reed_eq hc,
    p.sight.reed_frame hl hc] with _ hx hg hy hm hon e h₁ h₂
  refine ⟨hm, ?_, ?_, panel_actor u.g (pole u) hx hm hg hy _⟩
  · rw [← rad_sq, hon.unit, one_pow]
  · rw [h₁,Dome.mount,Dome.sky,e] at h₂
    rw [Env.ξ,Env.columns,transpose_smul,smul_mulVec]
    exact h₂

lemma Q : Pulse.Reg subp r 1 (env u i h).Q z := by
  refine Seen.sum (s := Finset.univ) (p := fun j t => (env u i h).ξ t j • q j) fun j _ => ?_
  unfold Env.ξ
  pjet [p.regCols h,reg_wick (h := (env u i h).h) subp r_pos p.cone]

lemma det :
    1 ≲[subp] ((env u i h).Q z * (env u i h).B z * ((env u i h).Q z)ᵀ).det := by
  obtain ⟨a,ha,he⟩ := p.aligned
  have e := he.mono fun h => h.det
  have hA : Pulse.Reg subp r 1 (fun t => (panelField u (ψ u i t)).A.det) z :=
    (jet_det (p.regPanel.map Block.aMap).jet).mono (by ugrow [])
  change 1 ≲[subp] (symbol ((env u i h).ξ z) * (panelField u (ψ u i z)).B *
    (symbol ((env u i h).ξ z))ᵀ).det
  have a' : ‖(panelField u (ψ u i z)).A.det‖ ≲[subp] 1 := hA.val
  ugrow [ha,e,a',unitDet_lower (he.mono fun h => h.unit)]

lemma det_ne :
    Ev (((env u i h).Q z * (env u i h).B z * ((env u i h).Q z)ᵀ).det ≠ 0) := by
  ugrow [p.det]

lemma bounds : Bounds (env u i h) z := by
  refine ⟨p.toScene,p.regPanel,p.regDir,p.regCols h,?_⟩
  have hb : Pulse.Reg subp r 1 (env u i h).B z := p.regPanel.map Block.bMap
  have hd : Pulse.Reg subp r 1
      (fun t => (env u i h).Q t * (env u i h).B t * ((env u i h).Q t)ᵀ) z := by pjet [p.Q,hb]
  exact (seen_inv hd p.det_ne (by simpa using inverse_bound hd.val p.det)).mono (by ugrow [])

lemma healthy : Ev ((env u i h).Healthy z) := by
  filter_upwards [p.loc,p.here.jdet,p.det_ne,(p.regPos.thin r_pos).diff r_pos] with _ a b c d
  exact ⟨a,d.self_of_nhds,b,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c)⟩

end Far

/-! ## Gauge detector acting on a polarized pulse -/

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

def coat (b : BlockField) (f : Fabric) (x : X) := (b x).B *ᵥ f x

lemma Env.detect {c : Env} {y : X} (hc : c.Healthy y) {f F : Fabric} {D : X → Mat 10 10}
    (hb : DifferentiableAt ℝ c.P (c.ψ y)) (hf : DifferentiableAt ℝ f (c.ψ y))
    (hd : DifferentiableAt ℝ D y) (hF : DifferentiableAt ℝ F y)
    (e : coat c.P f ∘ c.ψ =ᶠ[𝓝 y] fun t => D t *ᵥ F t)
    (kill : (c.P (c.ψ y)).A * c.Q y * D y * tt (bearing c.h y) = 0) :
    let w := coat c.P f ∘ c.ψ
    gaugeC c.P f (c.ψ y) =
      (c.P (c.ψ y)).A *ᵥ (c.Γ y *ᵥ w y + (∑ j, q j *ᵥ c.tan j w y) +
        c.Q y *ᵥ (pd 0 D y *ᵥ F y + D y *ᵥ offTT c.h F y)) := by
  have dw : DifferentiableAt ℝ (coat c.P f) (c.ψ y) :=
    ((Block.bMap.differentiableAt.comp _ hb).matrix_mulVec hf)
  intro w
  rw [gaugeC_eq hc.ne hb hf]
  change _ *ᵥ (c.Γ y *ᵥ w y + ∑ j, q j *ᵥ rpd j (coat c.P f) _) = _
  simp only [hc.split dw,mulVec_add,mulVec_smul,Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 1
  simp only [← Matrix.smul_mulVec, ← sum_mulVec]
  change _ *ᵥ c.Q y *ᵥ pd 0 _ _ = _
  rw [e.pd_eq,pd_matrix_mulVec hd hF,mulVec_add,mulVec_add]
  congr 1
  simp only [offTT, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    kill, zero_mulVec, sub_zero]

end

omit [Early] [Slow] [Brief] in
lemma Base.panelCd (p : Base u i) (n : ℕ) : Ev (IsCd n (panelField u)) := by
  have h : Ev (∀ x : X, x ≠ 0 → ContDiffAt ℝ n (panelField u) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (p.spot.block_jet hx).cd hx (.of_forall one_ne_zero) n
  filter_upwards [h,p.spot.block_good] with _ h g using ⟨g.2.1, fun hx => h _ hx⟩

lemma Far.gauge (p : Far u i z h) {f : Hy Fabric} (cd : Ev (IsCd 1 f))
    (hf : Polar subp r A (framed (chart u i) f) z) :
    Thin subp r A (gaugeC (panelField u) f ∘ ψ u i) z := by
  let c : Hy Env := env u i h
  let w : Hy Fabric := coat c.P f ∘ c.ψ
  let D : Hy (X → Mat 10 10) := fun t => c.B t * undo u i t
  let F : Hy Fabric := framed (chart u i) f
  have g : Bounds c z := p.bounds
  have hd : Pulse.Reg subp r 1 D z := by unfold D; pjet [g.B,p.undoReg]
  have hw : Thin subp r A w z := by
    change Thin subp r A (fun t => c.B t *ᵥ (f ∘ ψ u i) t) z
    pjet [g.B.thin r_pos,p.thin hf]
  have ha : Thin subp r A (fun y =>
      (c.P (c.ψ y)).A *ᵥ (c.Γ y *ᵥ w y + (∑ j, q j *ᵥ c.tan j w y) +
        c.Q y *ᵥ (pd 0 D y *ᵥ F y + D y *ᵥ offTT c.h F y))) z := by
    have hs (j : Ix) : Thin subp r A (fun y => q j *ᵥ c.tan j w y) z := by
      pjet [g.tan .thin hw j]
    have hl : Pulse.Reg subp r 1 (fun y => (c.P (c.ψ y)).A) z := g.P.map Block.aMap
    pjet [hl.thin r_pos,g.Γ.thin r_pos,g.Q.thin r_pos,hw,hd.thin r_pos,hf.thin,
      (hd.pd r_pos 0).thin r_pos,hf.off g.cone,p.scale,
      Seen.sum (s := Finset.univ) fun j _ => hs j]
  have he : Ev (∀ᶠ y in 𝓝 z, c.Healthy y ∧
      (c.P (c.ψ y)).A * c.Q y * D y * tt (bearing c.h y) = 0) := by
    apply p.extend
    intro y q
    obtain ⟨_,_,e⟩ := q.aligned
    refine q.healthy.and (e.mono fun e => ?_)
    dsimp only [D]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (c.Q y) (c.B y)]
    exact e.kill
  apply ha.congr
  filter_upwards [cd,p.panelCd 1,p.unframe f,(hd.thin r_pos).diff r_pos,hf.thin.diff r_pos,he]
    with _ cd hb eq hd hf he
  filter_upwards [hd,hf,he,eventually_eventually_nhds.mpr eq] with y dy fy ⟨hy,ky⟩ ey
  apply Env.detect hy (hb.differentiableAt hy.ne one_ne_zero) (cd.differentiableAt hy.ne one_ne_zero) dy fy _ ky
  filter_upwards [ey] with t et
  change c.B t *ᵥ (f ∘ ψ u i) t = _
  rw [et,mulVec_mulVec]

/-! ## The Christoffel error -/

section

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

def lowMap : (Ix → H) →L[ℝ] Mat 4 10 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => mat mink * chr (mink,d)
      map_add' := fun x y => by rw [chr_add, Matrix.mul_add]
      map_smul' := fun r x => by rw [chr_smul, Matrix.mul_smul]; rfl }

lemma lowMap_id (g : Jet1 H) (hg : (mat g.1).det ≠ 0) :
    mat g.1 * chr g = lowMap g.2 := by
  change _ = _ * chr (mink,g.2)
  refine Matrix.ext fun i p => ?_
  induction p using ix_induction with
  | _ a b =>
    exact (chr_lower hg i a b).trans (chr_lower (g := (mink,g.2)) det_mink i a b).symm

lemma chr_diff (g f : Fabric) (x : X) (hg : DifferentiableAt ℝ g x)
    (hf : DifferentiableAt ℝ f x) (sg : (met g x).det ≠ 0) (sf : (met (g+f) x).det ≠ 0) :
    chr (rj1 (g+f) x) - chr (rj1 g x) =
      (met (g+f) x)⁻¹ * (lowMap (rj1 f x).2 - met f x * chr (rj1 g x)) := by
  rw [← Matrix.one_mul (_ - _), ← nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr sf),Matrix.mul_assoc]
  congr 1
  have e {k : Fabric} (h : (met k x).det ≠ 0) : met k x * chr (rj1 k x) = _ :=
    lowMap_id (rj1 k x) h
  have hm : met (g+f) x = met g x + met f x := map_add mat _ _
  have rj : (rj1 (g+f) x).2 = (rj1 g x).2 + (rj1 f x).2 := by
    funext i
    simp [rj1_eq,rpd, pd_add hg hf, smul_add]
  rw [Matrix.mul_sub,e sf,hm,Matrix.add_mul,e sg,rj,map_add]
  abel

end

/-- Globally small in value. -/
def Tiny (f : Hy Fabric) : Prop :=
  ∀ x : Hy X, Ev (x ≠ 0) → ‖f x‖ ≺[mac] 1

omit [Early] [Slow] [Brief] in
lemma Base.perturbed (p : Base u i) {f : Hy Fabric} (small : Tiny f)
    {x : Hy X} (hx : Ev (x ≠ 0)) :
    Ev (Sliced (met (u.g + f) x)) ∧ 1 ≲[mac] (met (u.g + f) x).det := by
  obtain ⟨U,hu,he⟩ := p.spot.fair.range
  obtain ⟨a,ha,hn⟩ := NearStd.of_compact hu (he.mono fun h => h.1)
    ((he.and hx).mono fun h => h.1.2.2 _ h.2)
  have s := (he.and ha).mono fun h => h.1.2.1 _ h.2
  have d : dist (met (u.g + f) x) (met u.g x) ≺[mac] 1 := by
    have h : Ev (dist (met (u.g + f) x) (met u.g x) ≤ ‖mat‖ * ‖f x‖) := .of_forall (by
      intro; simp [met]; exact mat.le_opNorm _)
    ugrow [h,show Ev (0 ≤ dist (met (u.g + f) x) (met u.g x)) from .of_forall dist_nonneg,small x hx]
  have h := hn.of_close d
  constructor
  · have e := h.ev (.const (fun b => b.IsSymm → Sliced b)) (s.mono fun s => s.eventually_symm)
    exact e.mono fun e => e (Matrix.ext fun i j => by simp [met, mat_apply, ix_swap j i])
  · exact ((h.map_const continuous_id.matrix_det).order_one (s.mono fun s => s.det_ne)).2

omit [Early] [Slow] [Brief] in
lemma Base.good (p : Base u i) {f : Hy Fabric} (hf : Tiny f) :
    Ev (Good (u.g + f)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (p.perturbed hf hx).1

omit [Early] [Slow] [Brief] in
lemma Base.cd (p : Base u i) (n : ℕ) : Ev (IsCd n u.g) := by
  have h : Ev (∀ x : X, x ≠ 0 → ContDiffAt ℝ n u.g x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (p.spot.g_jet hx).cd hx (.of_forall one_ne_zero) n
  exact (p.spot.reg.and h).mono fun h => ⟨h.1.cd.at_zero,fun hx => h.2 _ hx⟩

def gamma (g : Fabric) (x : X) := chr (rj1 g x)

/-- Change in connection for the actual wave. -/
abbrev delta : Hy (Kit → Lift → Fabric → X → Mat 4 10) :=
  fun u i f => (gamma (u.g + f) - gamma u.g) ∘ ψ u i

omit [Early] [Slow] [Brief] in
lemma Point.gamma_eq (p : Point u i z) (h : Hy Half) :
    Ev (gamma u.g (ψ u i z) = (env u i h).Γ z) :=
  (p.loc.and p.spot.block_good).mono fun hd => (hd.2.2.2.2 hd.1).symm

lemma Far.grad (p : Far u i z h) {f : Hy Fabric}
    (cd : Ev (IsCd 3 f)) (hf : Thin subp r r (f ∘ ψ u i) z) :
    Thin subp r (r / d r z) (fun t => (rj1 f (ψ u i t)).2) z := by
  refine Seen.pi fun j => ?_
  have g := p.bounds
  have hh : Thin subp r (r/d r z)
      (fun t => (env u i h).tan j (f ∘ ψ u i) t +
        (env u i h).ξ t j • pd 0 (f ∘ ψ u i) t) z := by
    pjet [g.tan .thin hf j,g.ξ.thin r_pos,hf.pd r_pos 0,g.thick]
  apply hh.congr
  refine p.extend fun y q => (cd.and q.healthy).mono fun d => ?_
  dsimp only
  rw [rj1_eq]
  exact d.2.split (d.1.differentiableAt d.2.ne (by decide)) j

lemma Far.perturb (p : Far u i z h) {f : Hy Fabric}
    (cd : Ev (IsCd 3 f)) (small : Tiny f) (hf : Thin subp r r (f ∘ ψ u i) z) :
    Thin subp r (r / d r z) (delta u i f) z := by
  have g := p.bounds
  have fm : Thin subp r r (fun t => met f (ψ u i t)) z := hf.map mat
  have m : Thin subp r 1 (fun t => met (u.g + f) (ψ u i t)) z :=
    ((p.regG.thin r_pos).add (hf.mono (by ugrow [g.thick]))).map mat
  obtain ⟨pos,hd⟩ := p.perturbed small p.loc
  have inv := seen_inv m (pos.mono fun h => h.det_ne)
    (by simpa using inverse_bound m.val (hd.mono mac_subp))
  have a : Thin subp r (r / d r z) (fun t => lowMap (rj1 f (ψ u i t)).2) z :=
    (p.grad cd hf).map lowMap
  have hh : Thin subp r (r/d r z) (fun t => (met (u.g + f) (ψ u i t))⁻¹ *
      (lowMap (rj1 f (ψ u i t)).2 - met f (ψ u i t) * (env u i h).Γ t)) z := by
    pjet [a,inv,fm,g.Γ.thin r_pos,g.thick]
  apply hh.congr
  refine p.extend ?_
  intro y q
  filter_upwards [cd,q.loc,q.cd 1,q.spot.good,q.good small,q.gamma_eq h] with _ cd hx hg sg sf e
  rw [← e]
  exact chr_diff _ _ _ (hg.differentiableAt hx one_ne_zero)
    (cd.differentiableAt hx (by decide)) (sg _ hx).det_ne (sf _ hx).det_ne

/-! ## Equations -/

omit [Early] [Slow] in
lemma Point.vac (p : Point u i z) : Ev (grav u.g (ψ u i z) = 0) := by
  filter_upwards [p.spot.reg,p.loc,p.here.lat_le,Brief.caps] with _ g hx l c
  exact g.vac _ ⟨hx,l.trans_lt (show roof < cap0 by unfold roof; linarith [c.2.1])⟩

/-- Gauge error read out on the chart. -/
abbrev uOp : Hy (Kit → Lift → Fabric → VField) :=
  fun u i f => C u.g (pole u) f ∘ ψ u i

abbrev vOp : Hy (Kit → Lift → Fabric → Fabric) :=
  fun u i f => grav (u.g + f) ∘ ψ u i

section
variable [Gravity.API]

lemma Far.linear (p : Far u i z h) {f : Hy Fabric} (cd : Ev (IsCd 3 f)) :
    Ev ((env u i h).Law (uOp u i f) (gravLin u.g f ∘ ψ u i)
      (P u.g (pole u) f ∘ ψ u i) 0 z) := by
  refine Ev.mono ?_ fun hp => Env.law (g := u.g) hp
  apply p.extend
  intro y q
  filter_upwards [cd,q.cd 3,q.panelCd 2,q.spot.good,q.healthy,q.gamma_eq h,
    q.vac,(q.Q.thin r_pos).diff r_pos] with _ cd cg cb sg hc chr hv dq
  refine ⟨hc,
    (gaugeC_isCd (k := 1) cb (cd.of_le (by decide))).differentiableAt hc.ne one_ne_zero,
    (gravLin_isCd (k := 1) sg cg cd).differentiableAt hc.ne one_ne_zero,
    dq.self_of_nhds, ?_, ?_, ?_⟩
  · simp [env,P,panelField,C]
  · rw [Pi.zero_apply,add_zero]; exact chr
  · have e := congrFun (Gravity.API.bianchi_lin sg cg cd) (ψ u i y)
    have hx : ψ u i y ≠ 0 := hc.ne
    rw [Pi.add_apply,divertLin,puncture_eq _ hx,hv,mulVec_zero,add_zero] at e
    exact e

lemma Far.full (p : Far u i z h) {f : Hy Fabric} (cd : Ev (IsCd 3 f)) (small : Tiny f) :
    Ev ((env u i h).Law (uOp u i f) (vOp u i f)
      (F u.g (pole u) f ∘ ψ u i) (delta u i f) z) := by
  refine Ev.mono ?_ fun hp => Env.law (g := u.g+f) hp
  apply p.extend
  intro y q
  filter_upwards [cd,q.cd 3,q.panelCd 2,q.good small,q.healthy,q.gamma_eq h,
    q.vac,(q.Q.thin r_pos).diff r_pos] with _ cd cg cb sg hc chr hv dq
  refine ⟨hc,
    (gaugeC_isCd (k := 1) cb (cd.of_le (by decide))).differentiableAt hc.ne one_ne_zero,
    (grav_isCd (k := 1) sg (cg.add cd)).differentiableAt hc.ne one_ne_zero,
    dq.self_of_nhds, ?_, ?_, congrFun (Gravity.API.bianchi sg (cg.add cd)) _⟩
  · simp [env,F,panelField,C,hv]
  · rw [← chr,delta,Function.comp_apply,Pi.sub_apply,add_sub_cancel]
    rfl

end

/-! ## Collar geometry -/

/-- Region for the transverse system. -/
def wing : Hy (Kit → Lift → Half → Set X) :=
  fun u i h => (tube u i 4).side h ∩ {z | 8 * δ < ρ z}

omit [Early] [Slow] [Brief] in
lemma wing_mem (hz : Ev (z ∈ wing u i h)) : Ev (z ∈ Ω u i) :=
  hz.mono fun hz => Or.inr ⟨h,hz.1⟩

lemma Base.far (p : Base u i) (hz : Ev (z ∈ wing u i h)) : Far u i z h := by
  have ho := wing_mem hz
  have hr : Ev (|r| < δ/100) := by tempoR [δ_tick]
  refine ⟨p.point ho,?_,Ω_R ho,?_⟩
  · filter_upwards [hz,hr] with _ hz hr
    have hw : |s h z| < 4 * δ / 32 := hz.1.2.1
    unfold OnCone
    linarith only [show 8 * δ < ρ z from hz.2, abs_nonneg r, hw, hr, soft_le r (s h z)]
  · have e : Ev (8*δ < R r z) := hz.mono fun hz => lt_of_lt_of_le hz.2 (ρ_le_R r z)
    tempoB [e,δ_tick]

lemma Base.strip (p : Base u i) (h : Hy Half) :
    Strip (env u i h) (wing u i h) (height u i) := by
  refine ⟨fun hz => (p.far hz).bounds,fun hz => (p.far hz).regHeight,?_⟩
  intro z hz
  refine ⟨δ/16,by tempoB [δ_tick],?_⟩
  filter_upwards [hz,Brief.δ_pos] with _ hz hp
  refine ⟨by positivity, ?_⟩
  simp only [wing, Tube.side,env,mem_inter_iff,mem_ofPred,ρ_setS,bearing_setS,s_setS] at hz ⊢
  obtain ⟨⟨hs,hw,hx⟩,hg⟩ := hz
  intro t ht
  have a : |t| < 4*δ/32 := ht.elim (fun h => h.trans_lt hw) (fun h => h.trans_lt (by linarith only [hp]))
  exact ⟨⟨by linarith only [a,hg,hp],a,hx⟩,hg⟩

/-- Simpler signed mask for restricting to a wing, normalized to
be large in the target band. -/
def time : Hy (Half → X → ℝ) :=
  fun h z => h.sign * z 0 / δ

omit [Zoom] [Depth] [Early] [Slow] [Brief] in
lemma time_op : Ev (∀ h z, time h.op z = - time h z) :=
  .of_forall fun h z => by simp [time,Half.sign_op,neg_div]

lemma time_high (hz : Ev (z ∈ Ω u i)) (ht : Ev (20 ≤ time h z)) :
    Ev (z ∈ wing u i h) := by
  filter_upwards [Ω_far,hz,ht,Brief.δ_pos] with _ hf hz ht hd
  have hs := (le_div_iff₀ hd).mp ht
  have eq : |h.sign * z 0| = |z 0| := by rw [abs_mul,sign_abs,one_mul]
  have ht' := hs.trans ((le_abs_self _).trans eq.le)
  obtain ⟨k,hk,hc⟩ := hf _ _ _ hz (by linarith only [ht',hd,time_le_rad z])
  obtain rfl := time_unique hc.time (by linarith only [hs,hd])
  exact ⟨hk,show 8 * δ < ρ z by linarith only [hc.time_bound,hd,ht']⟩

lemma Point.in_band (p : Point u i z)
    (high : Ev (cap ≤ lat (ψ u i z))) :
    ∃ h : Half, Ev (30 ≤ time h z) := by
  have e : Ev (30 ≤ time .past z ∨ 30 ≤ time .future z) := by
    filter_upwards [p.here.high,p.mem,Ω_far,high,Brief.δ_pos] with _ he hz hf hi hd
    have g := he hi
    obtain ⟨h,hz',hc⟩ := hf _ _ _ hz (by linarith only [g,hd])
    have a : |s h z| < 4 * δ / 32 := hz'.2.1
    have m : ρ z ≤ |z 0| + |s h z| := by
      have eq : z 0 - s h z = h.sign * ρ z := by rw [s]; ring
      simpa only [eq,abs_mul,sign_abs,one_mul,abs_of_nonneg (ρ_nonneg _)] using
        abs_sub (z 0) (s h z)
    have n : 30 * δ ≤ |z 0| := by linarith only [g,hd,m,a,rad_le' z]
    rcases le_abs.mp n with n|n
    · right; exact (le_div_iff₀ hd).mpr (by simpa)
    · left; exact (le_div_iff₀ hd).mpr (by simpa)
  exact (ev_or.mp e).elim (fun g => ⟨_,g⟩) (fun g => ⟨_,g⟩)

lemma Point.regTime (p : Point u i z) (h : Hy Half) :
    Pulse.Reg subp r 1 (time h) z := by
  have hs : h.sign ≐[subp] 1 := by ugrow [show Ev (|h.sign| = 1) from .of_forall (sign_abs _)]
  unfold time
  pjet [reg_id subp r_pos z,hs,Ω_R p.mem,show 1 ≲[subp] δ from δ_tick.2.2.mono mac_subp]

/-! ## Travels of the system -/

section

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
variable {K : Hy (Set Seat)} {t : Hy Seat} {f : Hy (Seat → X → E)}

lemma movingRj (hf : Arrives K f t z) (hz : Ev (z ≠ 0)) :
    Arrives K (fun s => rj2 (f s)) t z := by
  have hr : Arrives K (fun _ => rad) t z :=
    Arrives.id.smooth rad (hz.mono contDiffAt_rad)
  unfold rj2 scaleJet2 scaleJet1
  exact (hf.prodMk (hr.smul (Arrives.pi (fun j => hf.pd j)))).prodMk
    ((hr.pow 2).smul (Arrives.pi fun i => Arrives.pi fun j => (hf.pd j).pd i))

lemma movingPuncture (ht : Ev (t ∈ K)) (hz : Ev (z ≠ 0))
    (hf : Arrives K f t z) : Arrives K (fun s => puncture (f s)) t z := by
  refine hf.congr ht (hz.mono fun hz => ?_)
  filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hz)] with q h using (puncture_eq _ h).symm

variable {g : Hy (Seat → Fabric)}

lemma movingGamma (hg : Arrives K g t z) (good : Ev (Good (g t))) (hz : Ev (z ≠ 0)) :
    Arrives K (fun s => gamma (g s)) t z := by
  refine (movingRj hg hz).fst.smooth chr ?_
  filter_upwards [hz,good] with _ hx h using chr_cd contDiffAt_id (h _ hx).det_ne

lemma movingGrav (hg : Arrives K g t z) (good : Ev (Good (g t)))
    (ht : Ev (t ∈ K)) (hz : Ev (z ≠ 0)) :
    Arrives K (fun s => grav (g s)) t z := by
  unfold grav
  refine movingPuncture ht hz ((movingRj hg hz).smooth (ein 0) ?_)
  filter_upwards [hz,good] with _ hx h using ein_cd contDiffAt_const contDiffAt_id (h _ hx).det_ne

lemma movingFirst (hf : Arrives K f t z) (hz : Ev (z ≠ 0)) :
    Arrives K (fun s => rj1 (f s)) t z :=
  (movingRj hf hz).fst

private lemma binarySmooth {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Hy (Seat → X → F)} (hf : Arrives K f t z) (hg : Arrives K g t z)
    (m : E → F → G) (hm : ∀ p : E × F, ContDiffAt ℝ ∞ (fun q => m q.1 q.2) p) :
    Arrives K (fun s y => m (f s y) (g s y)) t z :=
  (hf.prodMk hg).smooth (fun p => m p.1 p.2) (.of_forall (hm _))

lemma movingGauge {b : Hy (Seat → BlockField)}
    (hb : Arrives K b t z) (hg : Arrives K g t z)
    (ht : Ev (t ∈ K)) (hz : Ev (z ≠ 0)) :
    Arrives K (fun s => gaugeC (b s) (g s)) t z := by
  unfold gaugeC
  apply movingPuncture ht hz
  exact binarySmooth (movingFirst hb hz) (movingFirst hg hz) cJet
    (fun _ => cJet_cd contDiffAt_fst contDiffAt_snd)

lemma movingJac {f : Hy (Seat → X → X)} (hf : Arrives K f t z) :
    Arrives K (fun s => jacmat (f s)) t z :=
  (Arrives.pi fun j => hf.pd j).map
    (((Matrix.ofLinearEquiv ℝ).trans
      (Matrix.transposeLinearEquiv ..)).toLinearMap.toContinuousLinearMap)

end

variable {a : Hy Lot} {t : Hy Seat}

/-- Seat within a sweep. -/
structure Ticket (a : Hy Lot) (t : Hy Seat) : Prop where
  sweep : Sweep a
  seat : Ev (t ∈ seats a)

abbrev Ψ : Hy (Lot → Seat → X → X) :=
  fun a t => ψ (useKit a t) (lift0 t)

abbrev context : Hy (Lot → Half → Seat → Env) :=
  fun a h t => env (useKit a t) (lift0 t) h

abbrev ceiling : Hy (Lot → Seat → X → ℝ) :=
  fun a t => height (useKit a t) (lift0 t)

abbrev field : Hy (Lot → Half → Seat → Set X) :=
  fun a h t => wing (useKit a t) (lift0 t) h

namespace Ticket

variable (p : Ticket a t)
include p

section
omit [Early] [Slow] [Brief]

lemma base : Base (useKit a t) (lift0 t) :=
  ⟨p.sweep.seat_spot p.seat, p.sweep.seat_has p.seat⟩

lemma movesΨ (hz : Ev (z ∈ patchSet a t)) :
    Arrives (seats a) (Ψ a) t z :=
  p.sweep.seat_ψ p.seat hz

lemma panels (hz : Ev (z ≠ 0)) :
    Arrives (seats a) (fun s => panelField (useKit a s)) t z := by
  intro n
  filter_upwards [hz,p.sweep.blocks n,p.seat] with _ hz h ht using
    tends_index (h _ ht.1 _ hz)

lemma metrics (hz : Ev (z ≠ 0)) :
    Arrives (seats a) (fun s => (useKit a s).g) t z := by
  intro n
  filter_upwards [hz,p.sweep.steady n,p.seat] with _ hz h ht using
    tends_index (h.g _ ht.1 _ hz)

lemma heights (hz : Ev (z ∈ patchSet a t)) :
    Arrives (seats a) (ceiling a) t z :=
  (p.movesΨ hz).smooth (fun x => (lat x - protect) / (protectMargin - protect))
    ((p.base.point hz).loc.mono fun hx =>
      ((contDiffAt_lat hx).sub contDiffAt_const).div_const _)

lemma pull (hz : Ev (z ∈ patchSet a t)) {f : Hy (Seat → X → E)}
    (hf : Arrives (seats a) f t (Ψ a t z)) :
    Arrives (seats a) (fun s => f s ∘ Ψ a s) t z :=
  (p.movesΨ hz).thenAt (.of_forall rfl) hf

end

lemma moves (hz : Ev (z ∈ field a h t)) :
    Moves (seats a) (context a h) t z := by
  let c : Hy (Seat → Env) := context a h
  have g := p.base.far hz
  have b := p.movesΨ g.mem
  have v := p.pull g.mem (p.panels g.loc)
  have i : Arrives (seats a) (fun s => (c s).columns) t z :=
    (b.smooth rad (g.loc.mono contDiffAt_rad)).smul ((movingJac b).minv g.here.jdet)
  have ξ : Arrives (seats a) (fun s => (c s).ξ) t z :=
    i.transpose.mv (Arrives.id.smooth (fun y => wick (bearing h y))
      (g.cone.mono fun hc => wick_cd (smooth_bearing _ hc.pos)))
  have q : Arrives (seats a) (fun s => (c s).Q) t z :=
    Arrives.sum (s := Finset.univ) fun j _ => (ξ.apply j).smul (.constant (q j))
  have vb : Arrives (seats a) (fun s => (c s).B) t z := v.map Block.bMap
  refine ⟨v.map Block.gammaMap,vb,b.smooth dir (g.loc.mono contDiffAt_dir),q,
    ((q.mm vb).mm q.transpose).minv g.det_ne,fun j => ?_⟩
  exact (i.mv (.constant _)).sub ((ξ.apply j).smul (.constant _))

end Ticket

end geometry

/-! ## Gauge estimates on physical pulses -/

variable [Zoom] [Depth] [Bench]

def Local {E : Type} [Zero E] (u : Hy Kit) (i : Hy Lift) (w : ℝ) (f : Hy (X → E)) : Prop :=
  Ev (tsupport f ⊆ ψ u i '' (tube u i w).region)

/-- Physical waves before dye; models k and k₂ as in the script. -/
structure Leaf (u : Hy Kit) (i : Hy Lift) (k : Hy Keys) (k₂ f₁ f₂ f : Hy Fabric)
    extends Base u i where
  region₁ : Local u i 1 f₁
  region₂ : Local u i 1 f₂
  region : Local u i 1 f
  cd₁ : Ev (IsCd 3 f₁)
  cd₂ : Ev (IsCd 3 f₂)
  cd : Ev (IsCd 3 f)
  verse {z : Hy X} : Ev (z ∈ Ω u i) →
    Verse u i.1 k k₂ (framed (chart u i) f₁) (framed (chart u i) f₂) (framed (chart u i) f) z
  score : Score u i.1 k k₂

/-- A leaf with estimates on the reduced residual. -/
structure Bud (u : Hy Kit) (i : Hy Lift) (k : Hy Keys) (k₂ f₁ f₂ f : Hy Fabric)
    extends Leaf u i k k₂ f₁ f₂ f where
  first_P {z : Hy X} : Ev (z ∈ Ω u i) → Ev (lat (ψ u i z) ≤ protectMargin) →
    ∀ m : ℕ, wide (r^m) (P u.g (pole u) f₁) (ψ u i z)
  second_P {z : Hy X} : Ev (z ∈ Ω u i) → Ev (lat (ψ u i z) ≤ protectMargin) → weak = true →
    Thin subp r (ε z) ((P u.g (pole u) f₂ + quad u.g f₁) ∘ ψ u i) z
  full_F {z : Hy X} : Ev (z ∈ Ω u i) → Ev (lat (ψ u i z) ≤ protectMargin) → weak = false →
    wide (b*r) (F u.g (pole u) f) (ψ u i z)

variable {u : Hy Kit} {i : Hy Lift} {k : Hy Keys} {k₂ f₁ f₂ f : Hy Fabric} {z : Hy X} {h : Hy Half}

namespace Leaf

variable (p : Leaf u i k k₂ f₁ f₂ f)
include p

variable [Early] [Slow] [Brief]

omit [Brief] in
lemma sizeAmp : amp u i.1 ≲[subp] √b :=
  (p.spot.amp_bound p.has).mono mac_subp

lemma value (hw : weak = false) (x : Hy X) :
    ‖f x‖ ≲[subp] amp u i.1 := by
  rcases ev_or.mp (show Ev (f x = 0 ∨ x ∈ ψ u i '' Ω u i) from by
    filter_upwards [p.region,in_Ω] with _ hr ho
    by_cases hx : f x = 0
    · exact .inl hx
    · obtain ⟨y,hy,e⟩ := hr (subset_tsupport f hx)
      exact .inr ⟨y,ho _ _ _ (by norm_num) hy,e⟩) with hx | hx
  · have e : Ev (‖f x‖ = 0) := hx.mono fun h => norm_eq_zero.mpr h
    ugrow [e]
  obtain ⟨z,hz⟩ : ∃ z : Hy X, Ev (z ∈ Ω u i ∧ ψ u i z = x) := ev_exists.mp hx
  have m := hz.mono fun h => h.1
  have t : ‖f (ψ u i z)‖ ≲[subp] amp u i.1 * (r / R r z) :=
    ((p.point m).thin ((p.verse m).full hw)).val
  have e : Ev (‖f (ψ u i z)‖ = ‖f x‖) := hz.mono fun h => by rw [h.2]
  ugrow [e,t,sizes r_pos z]

lemma silent (hw : weak = false) : Ev (amp u i.1 = 0 → f = 0) := by
  refine ev_imp.mpr fun h => ?_
  simp only [funext_iff, Pi.zero_apply, ev_forall]
  intro x
  have e : Ev (‖f x‖ = 0) := by ugrow [h,p.value hw x]
  exact fun j => e.mono fun e => congrFun (norm_eq_zero.mp e) j

lemma tiny (hw : weak = false) : Tiny f := by
  intro x _
  tempoR [p.value hw x,p.sizeAmp,b_tick]

end Leaf

variable [Early] [Slow] [Brief]

omit [Depth] [Slow] in
lemma low_of_protect (h : Ev (lat (ψ u i z) ≤ protect)) : Low (height u i) z := by
  refine ⟨0, by norm_num, ?_⟩
  exact (h.and margin.1).mono fun h => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.1) h.2.le

omit [Depth] [Slow] in
lemma Low.lat (lo : Low (height u i) z) : Ev (lat (ψ u i z) ≤ protectMargin) := by
  obtain ⟨x,hx,h⟩ := lo
  filter_upwards [h,margin.1] with _ h d
  exact (sub_le_sub_iff_right protect).mp (by simpa using (div_le_iff₀ d).mp (h.trans hx.le))

namespace Bud

variable (p : Bud u i k k₂ f₁ f₂ f)
include p

lemma second_C (hw : weak = true) (hz : Ev (z ∈ Ω u i))
    (high : Ev (cap ≤ lat (ψ u i z))) :
    Thin subp r r (uOp u i f₂) z := by
  obtain ⟨h,ht⟩ := (p.point hz).in_band high
  have g := p.far (time_high hz (h := h) (ht.mono fun t => le_trans (by norm_num) t))
  exact (g.gauge (p.cd₂.mono fun c => c.of_le (by decide))
    ((p.verse hz).second hw)).mono (by unfold ε; ugrow [g.scale])

variable [Gravity.API]

lemma negligible (hz : Ev (z ∈ wing u i h)) (lo : Low (height u i) z) (n : ℕ) :
    Thin subp r (r^n) (uOp u i f₁) z := by
  refine (p.strip h).linear (v := gravLin u.g f₁ ∘ ψ u i) (F := P u.g (pole u) f₁ ∘ ψ u i) ?_ hz lo n
  intro z hz lo
  have g := p.far hz
  refine ⟨g.linear p.cd₁,fun m => ?_,fun n =>
    (g.pull (p.first_P g.mem lo.lat n)).thin r_pos⟩
  exact (g.gauge (p.cd₁.mono fun c => c.of_le (by decide))
    ((p.verse g.mem).first m)).mono (by unfold ε; ugrow [g.scale])

lemma first_C (hz : Ev (z ∈ Ω u i))
    (band : Ev (lat (ψ u i z) ∈ Icc cap protect)) (n : ℕ) :
    wide (r^n) (C u.g (pole u) f₁) (ψ u i z) := by
  obtain ⟨h,ht⟩ := (p.point hz).in_band (band.mono fun b => b.1)
  have hw := time_high hz (h := h) (ht.mono fun t => le_trans (by norm_num) t)
  have g := p.far hw
  have neg := p.negligible hw (low_of_protect (band.mono fun b => b.2))
  refine g.push (fun k => Approx.regular g.toScene ?_)
  intro m
  refine ⟨0,.zero,?_⟩
  simp only [sub_zero]
  refine (neg (n+m)).mono ?_
  simp only [pow_add]
  have t := g.scale.2.pow k; simp only [one_pow] at t
  ugrow [t,g.thick.2.1.pow m]

lemma strongGauge (hw : weak = false) (hz : Ev (z ∈ wing u i h)) (lo : Low (height u i) z) :
    Thin subp r (b*r) (uOp u i f) z := by
  have g := p.far hz
  let a : Hy ℝ := amp u i.1
  have size : a ≲[subp] √b := p.sizeAmp
  have u₁ : Thin subp r (b*r) (a • uOp u i f₁) z := by
    have ue : Thin subp r (r^2) (uOp u i f₁) z := p.negligible hz lo 2
    change Thin subp r _ (fun t => a • uOp u i f₁ t) z
    pjet [ue,size,b_tick,r_tick]
  have cd := p.cd.mono fun c => c.of_le (show 1 ≤ _ by decide)
  have cd₁ := p.cd₁.mono fun c => (c.of_le (show 1 ≤ _ by decide)).const_smul a
  have pf : Polar subp r (a^2 * ε z) (framed (chart u i) (f-a • f₁)) z :=
    ((p.verse g.mem).full_rem hw).congr (.of_forall (.of_forall (by simp [a,framed,mulVec_sub,mulVec_smul])))
  have r₁ : Thin subp r (b*r) (uOp u i (f-a • f₁)) z :=
    (g.gauge ((cd.and cd₁).mono fun h => h.1.sub h.2) pf).mono
      (by unfold ε; ugrow [size,g.scale])
  refine (r₁.add u₁).congr ?_
  filter_upwards [cd,cd₁] with _ c d
  simp only [uOp,C,(gaugeC_linear _).sub c d,(gaugeC_linear _).smul]
  exact .of_forall fun t => (sub_add_cancel _ _).symm

lemma strong (hw : weak = false) (h : Hy Half) :
    Strong (env u i h) (wing u i h) (height u i) (uOp u i f)
      (vOp u i f) (F u.g (pole u) f ∘ ψ u i) (delta u i f) where
  toStrip := p.strip h
  law hz _ := (p.far hz).full p.cd (p.tiny hw)
  gauge hz := p.strongGauge hw hz
  residual hz lo := (p.far hz).pull (p.full_F (wing_mem hz) lo.lat hw)
  perturb hz _ :=
    let g := p.far hz
    g.perturb p.cd (p.tiny hw) ((g.thin ((p.verse g.mem).full hw)).mono
      (by unfold ε; tempoR [g.scale,p.sizeAmp]))

end Bud

/-! ## Cutoffs and seating -/

abbrev core : Hy (Kit → Lift → Fabric → Ink) :=
  fun u i f => source (height u i) (delta u i f) (vOp u i f)

def shade : Hy (Half → X → ℝ) :=
  fun h z => cut (-30) (-21) (-time h z)

def cover : Hy (Kit → Lift → X → ℝ) :=
  fun u i z => cut 0 (1/3) (height u i z)

/-- Inner iteration, uncut. -/
def dyeStep : Hy (Kit → Lift → Fabric → Half → ℕ → VField) :=
  fun u i f h n => dye (uOp u i f)
    (iterate (env u i h) (core u i f) n)

def side : Hy (Kit → Lift → Fabric → Half → ℕ → VField) :=
  fun u i f h n => shade h • cover u i • dyeStep u i f h n

abbrev gate : Hy (Kit → Lift → X → ℝ) :=
  tubeSep 1 (3/2)

/-- Actual choice (strong case). -/
def paint : Hy (Kit → Lift → Fabric → ℕ → ℕ → VField) :=
  fun u i f n m => gate u i • (side u i f .past n + side u i f .future m)

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
private lemma support_mul (f : X → ℝ) (g : VField) :
    tsupport (f • g) ⊆ tsupport f :=
  tsupport_smul_subset_left f g

lemma region (f : Hy Fabric) (n m : Hy ℕ) :
    Ev (tsupport (paint u i f n m) ⊆ (tube u i (3/2)).region) :=
  tubeSep_support.mono fun h => (support_mul (gate u i) (side u i f .past n + side u i f .future m)).trans
    (h _ _ _ _ (by norm_num) (by norm_num))

omit [Early] [Slow] [Brief] in
lemma paint_zero (n m : Hy ℕ) : Ev (paint u i 0 n m = 0) := .of_forall <| by
  intro
  have hz : delta u i 0 = 0 := by simp [delta]
  funext t
  simp [paint,side,dyeStep,core,hz,source_zero,iterate_zero,uOp,C,(gaugeC_linear _).zero,dye]

section

omit [Zoom] [Depth] [Early] [Slow] [Brief]

lemma shadeCd : Ev (ContDiff ℝ ∞ (shade h)) :=
  .of_forall ((cut_cd _ _).comp
    (((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).div_const _).neg))

lemma shadeZero (ht : ¬ Ev (20 ≤ time h z)) :
    Ev (shade h =ᶠ[𝓝 z] 0) :=
  (ev_not.mpr ht).mono fun ht => (cut_zero (by norm_num)
    (show -21 < -time h z by linarith)).comp_tendsto
      ((continuous_const.mul (continuous_apply (0 : Ix))).div_const _).neg.continuousAt

lemma shadeOne (ht : Ev (30 ≤ time h z)) :
    Ev (shade h =ᶠ[𝓝 z] 1) :=
  ht.mono fun ht => (cut_one (by norm_num)
    (neg_le_neg ht)).comp_tendsto
      ((continuous_const.mul (continuous_apply (0 : Ix))).div_const _).neg.continuousAt

end

omit [Zoom] [Depth] [Early] [Slow] [Brief] in
lemma side_zero {n : Hy ℕ} (ht : ¬ Ev (20 ≤ time h z)) :
    Ev (side u i f h n =ᶠ[𝓝 z] 0) :=
  (shadeZero ht).mono fun e => e.mono fun t ht => by
    simp [side,ht]

/-- Output we use of a successful (overspill) step. -/
structure Nice (u : Hy Kit) (i : Hy Lift) (f : Hy Fabric) (h : Hy Half) (n : Hy ℕ) : Prop where
  step {z : Hy X} : Ev (z ∈ wing u i h) → Ev (height u i z ≤ 1/2) →
    Pulse.Reg subp r (b*r) (dyeStep u i f h n) z ∧
      Thin subp r (r^2) (uOp u i f - dyeStep u i f h n) z

variable {n m : Hy ℕ}

lemma Nice.reg (s : Nice u i f h n) (p : Point u i z) (j : ℕ) :
    Pulse.Reg subp r (b*r*R r z ^ j) (side u i f h n) z := by
  by_cases ht : Ev (20 ≤ time h z)
  · have hw := time_high p.mem ht
    by_cases hl : Ev (height u i z ≤ 1/2)
    · have a : Pulse.Reg subp r 1 (shade h) z :=
        (p.regTime h).neg.jet.comp_left (jet_cut (show (-30:ℝ) < -21 by norm_num) _ _)
      have c : Pulse.Reg subp r 1 (cover u i) z :=
        p.regHeight.jet.comp_left (jet_cut (show (0:ℝ) < 1/3 by norm_num) _ _)
      change Pulse.Reg subp r _ (fun t => shade h t • cover u i t • dyeStep u i f h n t) z
      have e := (p.far hw).scale.2.pow j; simp only [one_pow] at e
      pjet [a,c,(s.step hw hl).1,e]
    · refine Seen.zero.congr ?_
      filter_upwards [p.regHeight.cd r_pos 0,ev_not.mpr hl] with _ cd hh
      have e : cover u i =ᶠ[𝓝 z] 0 :=
        (cut_zero (by norm_num) (show 1/3 < height u i z by linarith)).comp_tendsto cd.continuousAt
      filter_upwards [e] with t ht
      simp [side,ht]
  · exact Seen.zero.congr (side_zero ht)

lemma Point.gate (p : Point u i z) : Pulse.Reg subp r 1 (gate u i) z :=
  tubeSep_reg (by norm_num) _ _ (Ω_R p.mem)

lemma coverOne (p : Point u i z) (hl : Ev (lat (ψ u i z) ≤ protect)) :
    Ev (height u i z ≤ 1/2 ∧ cover u i =ᶠ[𝓝 z] 1) := by
  filter_upwards [p.regHeight.cd r_pos 0,margin.1,hl] with _ cd d hl
  have hh : height u i z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) d.le
  exact ⟨hh.trans (by norm_num),(cut_one (by norm_num) hh).comp_tendsto cd.continuousAt⟩

lemma Nice.error (s : Nice u i f h n) (p : Point u i z)
    (hl : Ev (lat (ψ u i z) ≤ protect)) (ht : Ev (30 ≤ time h z)) :
    Thin subp r (r^2) (uOp u i f - side u i f h n) z ∧
      ∀ m : Hy ℕ, Ev (side u i f h.op m =ᶠ[𝓝 z] 0) := by
  have hw := time_high p.mem (h := h) (ht.mono fun t => le_trans (by norm_num) t)
  have hh := coverOne p hl
  constructor
  · apply (s.step hw (hh.mono fun h => h.1)).2.congr
    filter_upwards [hh,shadeOne ht] with _ hc hs
    filter_upwards [hc.2,hs] with t hc hs
    simp [side,hs,hc]
  · exact fun m => side_zero (ev_not.mp (by
      filter_upwards [ht,time_op] with _ ht e
      rw [e]; linarith))

lemma gate_fix (p : Point u i z) (region : Local u i 1 f) :
    Ev (gate u i • uOp u i f =ᶠ[𝓝 z] uOp u i f) := by
  apply p.extend
  intro y q
  filter_upwards [region,q.mem,q.prism.inj,in_Ω,tubeSep_one]
    with _ region hy hi nest sep
  change gate u i y • uOp u i f y = _
  by_cases hs : ψ u i y ∈ tsupport f
  · obtain ⟨t,ht,e⟩ := region hs
    have e' := hi (nest _ _ _ (by norm_num) ht) hy e
    subst t
    have g : gate u i y = 1 := (sep _ _ _ _ _ ht).self_of_nhds
    rw [g,one_smul]
  · have he : f =ᶠ[𝓝 (ψ u i y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hs
    unfold uOp C
    rw [Function.comp_apply,gaugeC_congr .rfl he,(gaugeC_linear _).zero,
      Pi.zero_apply,smul_zero]

/-- Estimate for the dye on the chart. -/
structure Painted (u : Hy Kit) (i : Hy Lift) (f : Hy Fabric) (v : Hy VField) : Prop where
  region : Ev (tsupport v ⊆ (tube u i (3/2)).region)
  silent : Ev (f = 0 → v = 0)
  reg {z : Hy X} : Ev (z ∈ Ω u i) → weak = false → ∀ j : ℕ,
    Pulse.Reg subp r (b*r*R r z ^ j) v z
  error {z : Hy X} : Ev (z ∈ Ω u i) → weak = false →
    Ev (lat (ψ u i z) ∈ Icc cap protect) →
    Thin subp r (r^2) (uOp u i f - v) z

lemma painted (p : Base u i) (hr : Local u i 1 f)
    (s : Nice u i f .past n) (t : Nice u i f .future m) :
    Painted u i f (paint u i f n m) where
  region := region ..
  silent := (paint_zero (u := u) (i := i) n m).mono fun h hf => by rwa [hf]
  reg hz _ j := by
    have q := p.point hz
    change Pulse.Reg _ _ _ (fun y => gate u i y • (side u i f .past n y + side u i f .future m y)) _
    pjet [q.gate,s.reg q j,t.reg q j]
  error {z} hz _ band := by
    have q := p.point hz
    have lo := band.mono fun b => b.2
    have a : Thin subp r (r^2) (uOp u i f - (side u i f .past n + side u i f .future m)) z := by
      obtain ⟨h,ht⟩ := q.in_band (band.mono fun b => b.1)
      cases h
      · obtain ⟨hs,e⟩ := s.error q lo ht
        exact hs.congr ((e m).mono fun e => e.mono fun y hy => by
          change side u i f .future m y = 0 at hy
          simp [hy])
      · obtain ⟨ht,e⟩ := t.error q lo ht
        exact ht.congr ((e n).mono fun e => e.mono fun y hy => by
          change side u i f .past n y = 0 at hy
          simp [hy])
    have e := gate_fix q hr
    refine ((((q.gate.thin r_pos).smul a).mono (by ugrow [])).congr ?_)
    filter_upwards [e] with _ e
    filter_upwards [e] with y hy
    rw [Pi.sub_apply,Pi.sub_apply,smul_sub]
    exact congrArg (· - paint u i f n m y) hy.symm

/-! ## Producing the dye across a lot -/

abbrev path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Hy Lot) (f : Hy (Seat → X → E)) :=
  Travels (seats a) (fun _ => Cyl.X) f

structure Group (a : Hy Lot) (k : Hy Keys) (k₂ F₁ F₂ U : Hy (Seat → Fabric)) : Prop where
  sweep : Sweep a
  buds {t : Hy Seat} : Ev (t ∈ seats a) →
    Bud (useKit a t) (lift0 t) k (k₂ t) (F₁ t) (F₂ t) (U t)
  path₁ : path a F₁
  path₂ : path a F₂
  full : path a U

abbrev cores : Hy (Lot → (Seat → Fabric) → Seat → Ink) :=
  fun a U t => core (useKit a t) (lift0 t) (U t)

namespace Group

variable {a : Hy Lot} {K F₁ F₂ U : Hy (Seat → Fabric)}
    (g : Group a k K F₁ F₂ U)

include g

omit [Early] [Slow] [Brief] in
lemma gauges : journey a (fun t => uOp (useKit a t) (lift0 t) (U t)) := by
  intro t ht z hz
  have p : Ticket a t := ⟨g.sweep,ht⟩
  have hx := (p.base.point hz).loc
  exact p.pull hz (movingGauge (p.panels hx) (g.full ht hx) ht hx)

lemma stream (w : weak = false) : journey a (cores a U) := by
  intro t ht z hz
  have p : Ticket a t := ⟨g.sweep,ht⟩
  have hx := (p.base.point hz).loc
  have a₀ := p.metrics hx
  have a₁ := a₀.add (g.full ht hx)
  have good := p.base.good ((g.buds ht).tiny w)
  have hv := p.pull hz (movingGrav a₁ good ht hx)
  have hn := p.pull hz ((movingGamma a₁ good hx).sub (movingGamma a₀ p.base.spot.good hx))
  exact ((p.heights hz).smooth (cut (1/2) (3/4))
    (.of_forall (cut_cd ..).contDiffAt)).smul (.prodMk .zero (hn.mv hv).neg)

lemma palette [Gravity.API] (w : weak = false) (h : Hy Half) :
    Palette (seats a) (field a h) (ceiling a) (context a h) (cores a U) where
  strip ht := (g.buds ht).strip h
  cost ht := ((g.buds ht).strong w h).forcing
  move ht := Ticket.moves ⟨g.sweep,ht⟩
  travel := by
    intro _ ht _ hz
    exact g.stream w ht (wing_mem hz)
  fixed := .of_forall fun _ _ => rfl

lemma choose [Gravity.API] (w : weak = false) (h : Hy Half) :
    ∃ n : Hy ℕ, (∀ t : Hy Seat, Ev (t ∈ seats a) → Nice (useKit a t) (lift0 t) (U t) h n) ∧
    journey a (fun t => side (useKit a t) (lift0 t) (U t) h n) := by
  obtain ⟨n,hn,s,t⟩ := (g.palette w h).choose
  refine ⟨n,fun j hj => ⟨fun hz hl => ((g.buds hj).strong w h).colored hn (s j hj) hz hl⟩,?_⟩
  intro j hj z hz
  by_cases ht : Ev (20 ≤ time h z)
  · have p : Ticket a j := ⟨g.sweep,hj⟩
    exact (Arrives.id.smooth (shade h) (shadeCd.mono fun c => c.contDiffAt)).smul
      (((p.heights hz).smooth (cut 0 (1/3)) (.of_forall (cut_cd ..).contDiffAt)).smul
        ((g.gauges hj hz).sub (t hj (time_high hz ht)).fst))
  · refine Arrives.zero.congr hj ?_
    filter_upwards [shadeZero ht] with _ e
    filter_upwards [tendsto_snd.eventually e] with y hy
    simp [side,hy]

lemma color [Gravity.API] :
    ∃ v : Hy (Seat → VField), journey a v ∧
    ∀ t : Hy Seat, Ev (t ∈ seats a) → Painted (useKit a t) (lift0 t) (U t) (v t) := by
  by_cases w : weak = false
  · obtain ⟨n,hn,s⟩ := g.choose w .past
    obtain ⟨m,hm,t⟩ := g.choose w .future
    refine ⟨fun j => paint (useKit a j) (lift0 j) (U j) n m, ?_, fun j hj =>
      painted (g.buds hj).toBase (g.buds hj).region (hn _ hj) (hm _ hj)⟩
    intro j hj z hz
    exact (tubeSep_travels g.sweep 1 (3/2) hj (.of_forall (mem_univ z))).smul
      ((s hj hz).add (t hj hz))
  · refine ⟨fun _ => 0, ?_, fun j hj =>
      ⟨.of_forall (by simp), .of_forall (by simp), fun _ e => (w e).elim,
        fun _ e => (w e).elim⟩⟩
    intro _ _ _ _
    exact .zero

end Group

/-! ## Extending fields into physical space

We will also use this for the undyed input pulses. Use stability at
an intermediate width to transfer continuity of the family.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
def extendOut : Hy (Kit → Lift → (X → E) → X → E) :=
  fun u i f x => if x ∈ ψ u i '' Ω u i then f (Bench.back u i x) else 0

abbrev send : Hy (Lot → (Seat → X → E) → Seat → X → E) :=
  fun a f t => extendOut (useKit a t) (lift0 t) (f t)

variable {a : Hy Lot} {w : ℝ}

section
omit [NormedSpace ℝ E]

lemma Point.germ (p : Point u i z) (f : Hy (X → E)) :
    Ev (extendOut u i f ∘ ψ u i =ᶠ[𝓝 z] f) := by
  refine p.extend fun y q => ?_
  filter_upwards [q.left,q.mem] with _ e hy
  rw [Function.comp_apply,extendOut,ite_eq_left (mem_image_of_mem _ hy),e]

lemma Base.region (p : Base u i) (hw : w < 4) {f : Hy (X → E)}
    (hr : Ev (tsupport f ⊆ (tube u i w).region)) :
    Local u i w (extendOut u i f) := by
  filter_upwards [hr,Dome.tube_compact,Dome.ψ_continuous p.prism,p.prism.inj,in_Ω]
    with _ hr cp ct inj nest
  have K := (cp u i w hw.le).of_isClosed_subset (isClosed_tsupport f)
    (hr.trans subset_closure)
  have K' : IsCompact (ψ u i '' tsupport f) :=
    K.image_of_continuousOn (ct.mono (hr.trans (nest _ _ _ hw.le)))
  refine (closure_minimal ?_ K'.isClosed).trans (image_mono hr)
  intro y hy
  change extendOut u i f y ≠ 0 at hy
  unfold extendOut at hy
  split at hy
  · rename_i h
    obtain ⟨t,ht,rfl⟩ := h
    have e : Bench.back u i (ψ u i t) = t := inj.leftInvOn_invFunOn ht
    rw [e] at hy
    exact ⟨t,subset_tsupport _ hy,rfl⟩
  · exact (hy rfl).elim

private lemma Base.screen (p : Base u i) (hw : w ≤ 4) {f : Hy (X → E)} (hf : Local u i w f) :
    Ev (tsupport f ⊆ {x | Dome.Screen w u i x}) := by
  filter_upwards [hf,Dome.screen_image p.prism p.has (t := w) (.of_forall hw)]
    with _ h e
  rw [e]
  exact h

lemma Base.zero (p : Base u i) (hw : w ≤ 4) {f : Hy (X → E)} (hf : Local u i w f) :
    Ev (f 0 = 0) := by
  filter_upwards [p.screen hw hf] with _ h
  by_contra hx
  exact (h (subset_tsupport _ hx)).2.1 rfl

end

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
private lemma index_eventually {a : Lot} {t : Seat} {x : X} {P : Kit → Lift → X → Prop}
    (h : ∀ᶠ z in 𝓝[a.K] t.1 ×ˢ 𝓝 x, P (a.d z.1) (lift0 t) z.2) :
    ∀ᶠ z in 𝓝[seats a] t ×ˢ 𝓝 x, P (useKit a z.1) (lift0 z.1) z.2 := by
  filter_upwards [tendsto_fst.eventually index_constant,
    (index_tendsto.prodMap tendsto_id).eventually h] with z e g
  unfold lift0
  rw [e]
  exact g

structure Sends (a : Hy Lot) (w : ℝ) (f : Hy (Seat → X → E)) : Prop where
  path' : path a f
  region {t : Hy Seat} : Ev (t ∈ seats a) → Local (useKit a t) (lift0 t) w (f t)

lemma Sends.cd {f : Hy (Seat → X → E)} (s : Sends a w f) (hw : w ≤ 4)
    {t : Hy Seat} (p : Ticket a t) (n : ℕ) :
    Ev (IsCd n (f t)) := by
  have h : Ev (∀ x : X, x ≠ 0 → ContDiffAt ℝ n (f t) x) := ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => (s.path' p.seat hx n).mono fun h => h.contDiffAt
  exact ((p.base.zero hw (s.region p.seat)).and h).mono fun h => ⟨h.1,fun hx => h.2 _ hx⟩

lemma sends (ha : Sweep a) (hw : w < 2) {f : Hy (Seat → X → E)}
    (j : journey a f)
    (r : ∀ t : Hy Seat, Ev (t ∈ seats a) →
      Ev (tsupport (f t) ⊆ (tube (useKit a t) (lift0 t) w).region)) :
    Sends a w (send a f) := by
  have w4 : w < 4 := by linarith
  have region {t : Hy Seat} (ht : Ev (t ∈ seats a)) :=
    (Ticket.base ⟨ha,ht⟩).region w4 (r _ ht)
  refine ⟨?_,region⟩
  intro t ht x _
  have hK := ht.mono fun h => h.1
  by_cases hx : Ev (Dome.Screen 2 (useKit a t) (lift0 t) x)
  · have hg := hx.mono fun h => h.2.2.2
    have hb := ha.seat_back ht (x := x) (hg.mono fun h => ⟨_,h⟩)
    refine (hb.thenAt (.of_forall rfl) (j ht (hg.mono fun h => h.1))).congr ht ?_
    filter_upwards [ha.stage.stable hK (by norm_num) (by norm_num) hx] with _ he
    filter_upwards [index_eventually (P := Dome.Screen 2) he] with y hy
    have hi : y.2 ∈ Ψ a y.1 '' patchSet a y.1 := ⟨_,hy.2.2.2⟩
    unfold Ψ patchSet at hi
    rw [send,extendOut,ite_eq_left hi]
  · have r : Ev (∀ t ∈ seats a, tsupport (send a f t) ⊆
        {x | Dome.Screen w (useKit a t) (lift0 t) x}) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht =>
        (Ticket.base ⟨ha,ht⟩).screen w4.le (region ht)
    have off := ha.stage.stable_off hK (s := w) (.of_forall hw)
      (.of_forall (by norm_num)) (ev_not.mpr hx)
    refine Arrives.zero.congr ht ?_
    filter_upwards [off,r] with _ he r
    filter_upwards [index_eventually (P := fun u i x => ¬ Dome.Screen w u i x) he,
      tendsto_fst.eventually self_mem_nhdsWithin] with y hy h
    exact (of_not_not (fun e => hy (r _ h (subset_tsupport _ e)))).symm

/-! ## All lifts -/

open Dome

abbrev low (i : Lift) : Lift := (i.1,0)

abbrev jump : Hy (Lift → ℤ) := fun i => i.2 * period

abbrev scale : Hy (Lift → ℝ) := fun i => 2 ^ jump i

def Copies (i : Hy Lift) (f g : Hy (X → E)) : Prop :=
  Ev (dilate (scale i) f = g)

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma quad_dilate {a : ℝ} (ha : 0 < a) (g f : Fabric) :
    quad (dilate a g) (dilate a f) = dilate a (quad g f) := by
  funext x
  by_cases h : x = 0
  · simp [h, quad,dilate_apply]
  · rw [dilate_apply,quad_eq _ _ h,quad_eq _ _ (smul_ne_zero ha.ne' h),
      rj2_dilate ha.le,rj2_dilate ha.le]; rfl

namespace Copies

omit [Zoom] [Depth] [Early] [Slow] [Brief]
variable {f g d b : Hy (X → E)}

lemma add (h : Copies i f g) (k : Copies i d b) : Copies i (f+d) (g+b) :=
  (Ev.and h k).mono fun e => by rw [map_add,e.1,e.2]

lemma sub (h : Copies i f g) (k : Copies i d b) : Copies i (f-d) (g-b) :=
  (Ev.and h k).mono fun e => by rw [map_sub,e.1,e.2]

lemma zero (h : Copies i f g) (z : Ev (g = 0)) : Ev (f = 0) := by
  filter_upwards [h,z] with _ h z
  funext x
  have a := congrFun (h.trans z) ((scale i)⁻¹ • x)
  rwa [dilate_apply,smul_inv_smul₀ (by unfold scale; positivity)] at a

end Copies

namespace Base

omit [Early] [Slow] [Brief]
variable (p : Base u (low i))
include p

lemma echo : Ev (ψ u i = dy (jump i) ∘ ψ u (low i) ∧ M u i = M u (low i)) :=
  p.prism.echo.mono fun h => by
    have g := h i.2
    dsimp only [low] at g
    rw [zero_add] at g
    exact ⟨g.1,g.2.1⟩

section

variable {d l : Hy (X → E)} (hd : Copies i d l)
include hd

lemma chart_copy : Ev (d ∘ ψ u i = l ∘ ψ u (low i)) :=
  (p.echo.and hd).mono fun e => by dsimp only at e; rw [e.1.1, ← e.2]; rfl

lemma thin_copy {A : Hy ℝ} (hl : Thin subp r A (l ∘ ψ u (low i)) z) :
    Thin subp r A (d ∘ ψ u i) z :=
  hl.congr ((p.chart_copy hd).mono fun h => .of_forall (congrFun h))

lemma wide_copy {A : Hy ℝ} (hl : wide A l (ψ u (low i) z)) :
    wide A d (ψ u i z) := by
  refine hl.jet.congr ((p.echo.and hd).mono fun e => .of_forall fun y => ?_)
  dsimp only at e ⊢
  rw [e.1.1,← e.2]
  simp only [disk,dilate_apply,Function.comp_apply,rad_dy,smul_add,smul_smul,scale]
  rfl

lemma region_copy (hr : Local u (low i) w l) :
    Local u i w d := by
  filter_upwards [p.echo,hd,hr] with _ echo e r x hx
  let y := (scale i)⁻¹ • x
  have he : dy (jump i) y = x := smul_inv_smul₀ (by positivity) _
  have d' : d = l ∘ (fun t => (scale i)⁻¹ • t) := by
    funext t
    rw [← e,Function.comp_apply,dilate_apply,smul_inv_smul₀ (by unfold scale; positivity)]
  rw [d'] at hx
  obtain ⟨t,ht,hy⟩ := r (show y ∈ tsupport l from tsupport_comp_subset_preimage l
    (f := fun t => (scale i)⁻¹ • t) (by fun_prop) hx)
  rw [show tube u i = tube u (low i) by rfl]
  exact ⟨t,ht,by rw [echo.1,Function.comp_apply,hy,he]⟩

end

lemma frame_copy (hd : Copies i f₁ f₂) :
    Ev (framed (chart u i) f₁ =ᶠ[𝓝 z] framed (chart u (low i)) f₂) := by
  filter_upwards [p.echo,p.chart_copy hd] with _ echo h
  exact .of_forall fun y => by
    change action (M u i y) *ᵥ (f₁ ∘ ψ u i) y = _
    rw [echo.2,h]
    rfl

lemma background : Copies i u.g u.g :=
  p.spot.echo.mono fun h => funext (h.int_mul i.2)

lemma blocks : Copies i (panelField u) (panelField u) :=
  p.spot.block_good.mono fun h => funext (h.1.int_mul i.2)

lemma c_copy (d : Copies i f₁ f₂) :
    Copies i (C u.g (pole u) f₁) (C u.g (pole u) f₂) := by
  filter_upwards [d,p.blocks] with _ d b
  unfold panelField at b
  unfold C
  rw [← gaugeC_dilate (by unfold scale; positivity),b,d]

lemma z_copy {d l : Hy VField} (e : Copies i d l) :
    Copies i (gaugeZ (panelField u) d) (gaugeZ (panelField u) l) := by
  filter_upwards [e,p.blocks] with _ e b
  rw [← gaugeZ_dilate (by unfold scale; positivity),b,e]

lemma p_copy (e : Copies i f₁ f₂) :
    Copies i (P u.g (pole u) f₁) (P u.g (pole u) f₂) := by
  unfold P
  refine Copies.add ?_ (p.z_copy (p.c_copy e))
  filter_upwards [e,p.background] with _ e b
  rw [← gravLin_dilate (by unfold scale; positivity),b,e]

lemma q_copy (e : Copies i f₁ f₂) :
    Copies i (quad u.g f₁) (quad u.g f₂) := by
  filter_upwards [e,p.background] with _ e b
  rw [← quad_dilate (by unfold scale; positivity),b,e]

lemma f_copy (e : Copies i f₁ f₂) :
    Copies i (F u.g (pole u) f₁) (F u.g (pole u) f₂) := by
  unfold F
  refine Copies.add ?_ (p.z_copy (p.c_copy e))
  filter_upwards [e,p.background] with _ e b
  rw [map_sub, ← grav_dilate (by unfold scale; positivity), ← grav_dilate (by unfold scale; positivity),
    map_add,b,e]

end Base

/-- Reading a suite at any active lift from its zero-lift Bud and dye. -/
lemma play [Gravity.API] {s : Hy Suite} {v : Hy VField}
    (p : Bud u (low i) k (s.k₂ i.1) f₁ f₂ f)
    (col : Painted u (low i) f v)
    (c₁ : Copies i (s.h₁ i) f₁) (c₂ : Copies i (s.h₂ i) f₂)
    (c : Copies i (s.h i) f) (d : Copies i (s.dye i) (extendOut u (low i) v))
    (hz : Ev (z ∈ Ω u i)) :
    Tone u i k s z := by
  have h : Ev (z ∈ Ω u (low i)) := hz
  have g := p.point h
  have hp := p.toBase
  have lat_eq : Ev (lat (ψ u i z) = lat (ψ u (low i) z)) := hp.echo.mono fun e => by
    rw [e.1,Function.comp_apply,lat_dy]
  have pm : Ev (lat (ψ u i z) ≤ protect) → Ev (lat (ψ u (low i) z) ≤ protectMargin) := by
    intro l
    filter_upwards [l,margin.1,lat_eq] with _ a b e using e ▸ a.trans (sub_pos.mp b).le
  have band : Ev (lat (ψ u i z) ∈ Icc cap protect) →
      Ev (lat (ψ u (low i) z) ∈ Icc cap protect) :=
    fun h => (lat_eq.and h).mono fun h => h.1 ▸ h.2
  refine
    { toVerse := (p.verse h).congr (hp.frame_copy c₁) (hp.frame_copy c₂) (hp.frame_copy c)
      first_P := fun m l => hp.wide_copy (hp.p_copy c₁) (p.first_P h (pm l) m)
      first_C := fun m b => hp.wide_copy (hp.c_copy c₁) (p.first_C h (band b) m)
      second_P := fun w l => hp.thin_copy ((hp.p_copy c₂).add (hp.q_copy c₁))
        (p.second_P h (pm l) w)
      second_C := fun w b => hp.thin_copy (hp.c_copy c₂) (p.second_C w h ((band b).mono fun x => x.1))
      full_F := fun w l => hp.wide_copy (hp.f_copy c) (p.full_F h (pm l) w)
      dye := fun w => hp.wide_copy d (g.push fun j => (col.reg h w j).congr (g.germ v))
      full_C := fun w b => hp.thin_copy ((hp.c_copy c).sub d)
        ((col.error h w (band b)).congr ?_) }
  filter_upwards [g.germ v] with _ e using EventuallyEq.sub .rfl e

def rotate : Hy (Lot → (Seat → X → E) → Param → Fans E) :=
  fun a f t i =>
    if i.1 ∈ a.slots then f (t,i.1) ∘ dy (-jump i) else 0

omit [Zoom] [Depth] [Early] [Slow] [Brief] in
lemma copies {t : Hy Param} (hi : Ev (i.1 ∈ a.slots)) (f : Hy (Seat → X → E)) :
    Copies i (rotate a f t i) (f (t,i.1)) := by
  filter_upwards [hi] with _ h
  funext x
  rw [rotate, ite_eq_left h, dilate_apply]
  change f _ (dy (-jump i) (dy (jump i) x)) = _
  rw [← dy_add, neg_add_cancel,dy_zero]

omit [Zoom] [Depth] [Early] [Slow] [Brief] [NormedSpace ℝ E] in
lemma rotation_beat (t : Hy Param) (f : Hy (Seat → X → E)) :
    Ev (OnBeat period (rotate a f t)) := by
  refine .of_forall ?_
  intro _ i x
  have e : -jump (bump i) + period = -jump i := by dsimp [jump,bump]; ring
  simp only [rotate, show (bump i).1 = i.1 from rfl]
  split
  · rw [Function.comp_apply,Function.comp_apply,← dy_add,e]
  · rfl

omit [Early] [Slow] [Brief] in
lemma rotation_voice (ha : Sweep a) {f : Hy (Seat → X → E)}
    (hf : ∀ s : Hy Seat, Ev (s ∈ seats a) → Local (useKit a s) (lift0 s) w (f s))
    {t : Hy Param} (ht : Ev (t ∈ a.K)) :
    Voice (a.d t) w (rotate a f t) := by
  refine ⟨rotation_beat .., ev_forall.mpr fun j => ?_⟩
  by_cases h : Ev (j.1 ∈ a.slots)
  · have p : Ticket a (t,j.1) := ⟨ha,ht.and h⟩
    have q : Base (a.d t) (low j) := p.base
    filter_upwards [q.region_copy (copies (t := t) h f) (hf _ p.seat), q.has]
      with _ r g x hx using ⟨g,r hx⟩
  · filter_upwards [ev_not.mpr h] with _ h
    simp [rotate,h]

omit [Zoom] [Depth] [Early] [Slow] [Brief] in
lemma rotation_tracks {f : Hy (Seat → X → E)} (hf : path a f) (n : ℕ) :
    Ev (∀ i, Tracks n a.K (fun t => rotate a f t i)) := by
  refine ev_forall.mpr fun i => ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  by_cases h : Ev (i.1 ∈ a.slots)
  · have hx' : Ev (dy (-jump i) x ≠ 0) := hx.mono fun hx =>
      smul_ne_zero (by positivity) hx
    have hd : Arrives (seats a) (fun _ => dy (-jump i)) (t,i.1) x :=
      Arrives.id.smooth _ (.of_forall (by intro; unfold dy; fun_prop))
    have g := hd.thenAt (.of_forall rfl) (hf (ht.and h) hx')
    filter_upwards [g n,h] with _ g h
    simp only [rotate,h,ite_true]
    exact g.reindex (seat_tendsto h)
  · have hd : Arrives a.K (fun _ _ => (0:E)) t x := .zero
    filter_upwards [hd n,ev_not.mpr h] with _ g h
    simp only [rotate, ite_eq_right h]
    exact g

abbrev Slot := Seat → Fabric

def sing : Hy (Lot → Keys → Slot → Slot → Slot → Slot → (Seat → VField) → Songs) :=
  fun a k k₂ f₁ f₂ f v =>
  ⟨fun t => ⟨rotate a f₁ t, rotate a f₂ t, rotate a f t,
    rotate a (send a v) t, fun j => k₂ (t,j)⟩, k⟩

lemma Group.sings [Gravity.API] {K F₁ F₂ U : Hy Slot} (g : Group a k K F₁ F₂ U) :
    ∃ s, Singly a s := by
  obtain ⟨v,jv,col⟩ := g.color
  have d := sends g.sweep (show (3:ℝ)/2 < 2 by norm_num) jv (fun t ht => (col _ ht).region)
  refine ⟨sing a k K F₁ F₂ U v,?_,rotation_tracks g.path₁,rotation_tracks g.path₂,
    rotation_tracks g.full,rotation_tracks d.path'⟩
  intro t ht
  refine ⟨rotation_voice g.sweep (fun _ h => (g.buds h).region₁) ht,
    rotation_voice g.sweep (fun _ h => (g.buds h).region₂) ht,
    rotation_voice g.sweep (fun _ h => (g.buds h).region) ht,
    rotation_voice g.sweep (fun _ h => d.region h) ht, ?_, ?_, ?_⟩
  · intro w
    refine ev_forall.mpr fun i => ev_imp.mpr fun h0 => ?_
    by_cases h : Ev (i.1 ∈ a.slots)
    · have s : Ev ((t,i.1) ∈ seats a) := ht.and h
      have hf : Ev (U (t,i.1) = 0) := h0.mp ((g.buds s).silent w)
      have hv : Ev (send a v (t,i.1) = 0) := by
        filter_upwards [hf,(col _ s).silent] with _ he e
        simp [funext_iff,send,extendOut,e he]
      exact ((copies h U).zero hf).and ((copies h (send a v)).zero hv)
    · filter_upwards [ev_not.mpr h] with _ h
      simp [sing,rotate,h]
  · intro i z hi hz
    have h := (g.sweep.has_iff ht).mp hi
    have s : Ev ((t,i.1) ∈ seats a) := ht.and h
    exact play (g.buds s) (col _ s) (copies h F₁) (copies h F₂)
      (copies h U) (copies h (send a v)) hz
  · intro j hj
    have h : Ev (j ∈ a.slots) := (g.sweep.has_iff (i := (j,0)) ht).mp hj
    exact (g.buds (t := (t,j)) (ht.and h)).score

/-! ## Transfer out of a patch -/

def push : Hy (Kit → Lift → Fabric → Fabric) :=
  fun u i f => extendOut u i (fun z => undo u i z *ᵥ f z)

def emit : Hy (Lot → Slot → Slot) :=
  fun a f t => push (useKit a t) (lift0 t) (f t)

lemma emitting (ha : Sweep a) {f : Hy Slot} (j : journey a f)
    (r : ∀ t : Hy Seat, Ev (t ∈ seats a) →
      Ev (tsupport (f t) ⊆ (tube (useKit a t) (lift0 t) 1).region)) :
    Sends a 1 (emit a f) := by
  refine sends ha (show (1:ℝ) < 2 by norm_num)
    (f := fun t z => undo (useKit a t) (lift0 t) z *ᵥ f t z) ?_ ?_
  · intro t ht z hz
    have hd := ((ha.seat_prism ht).here hz).mdet
    exact (((ha.seat_M ht hz).minv hd).action_map).mv (j ht hz)
  · intro t ht
    filter_upwards [r _ ht] with _ h
    refine (closure_mono ?_).trans h
    exact fun z e h => e (by simp only [h,mulVec_zero])

def out : Hy (Kit → Lift → X → Mat 10 10) :=
  fun u i y => (rad (ψ u i y) * (u.vertex i).L⁻¹)^2 • encode (M u i y)⁻¹

namespace Point

variable (p : Point u i z)
include p

lemma framed_push (f : Hy Fabric) :
    Ev (framed (chart u i) (Gauge.push u i f) =ᶠ[𝓝 z] f) := by
  refine p.extend fun y q => ?_
  filter_upwards [q.germ (fun z => undo u i z *ᵥ f z), q.here.mdet] with _ e h
  have e : Gauge.push u i f (ψ u i y) = undo u i y *ᵥ f y := e.self_of_nhds
  change action (M u i y) *ᵥ Gauge.push u i f (ψ u i y) = f y
  rw [e,undo,mulVec_mulVec,← action_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    action_one,one_mulVec]

lemma match_push (f : Hy Fabric) :
    Ev (Matches (ψ u i) (M u i) z f (Gauge.push u i f)) :=
  (p.framed_push f).mono fun e => e.symm

omit [Early] [Slow] [Brief] in
lemma raw : Ev (ReadyRaw u.g (pole u) (ψ u i z)) := by
  filter_upwards [p.spot.reg,p.cd 2,p.spot.axis.unit,
    (p.spot.axis.jet p.loc).cd p.loc (.of_forall one_ne_zero) 2,p.loc]
    with _ g c e d h
  exact ⟨c.contDiffAt h,d,(g.good _ h).toLorentz,lt_of_eq_of_lt (e _ h) (by norm_num)⟩

lemma anchored : Ev (Anchored u.g (pole u) (u.vertex i).L⁻¹ (ψ u i)
    (M u i) (Prism.tensor u i) z) := by
  have h : Ev (∀ᶠ y in 𝓝 z, Anchor u.g (pole u) (u.vertex i).L⁻¹ (ψ u i)
      (M u i) (Prism.tensor u i) y) := by
    refine p.extend fun y q => ?_
    filter_upwards [q.here.mdet,q.here.pull,q.here.axis] with _ d g y
    refine ⟨d,g,y,?_⟩
    unfold Prism.tensor Prism.compare M ψ
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d),
      one_mul]
  filter_upwards [h,p.here.jdet,p.regPos.cd r_pos 3,(p.spot.length_tick p.has).1]
    with _ h j c l using ⟨⟨inv_ne_zero l.1.ne',c,j⟩,h⟩

lemma regOut : Pulse.Reg subp r (tail r z ^ 2) (out u i) z := by
  have hd := p.here.mdet
  have hi : Ev ((M u i z)⁻¹.det ≠ 0) := hd.mono fun h => by
    simpa [det_nonsing_inv] using h
  have hm : Pulse.Reg subp r 1 (fun y => (M u i y)⁻¹) z :=
    (seen_inv p.here.M hd (by
      change ‖(M u i z)⁻¹‖ ≲[subp] 1⁻¹; tempoB [p.here.minv])).mono (by ugrow [])
  have hh : Pulse.Reg subp r (1⁻¹) (fun y => ((M u i y)⁻¹)⁻¹) z :=
    seen_inv hm hi (by
      have e : Ev (‖((M u i z)⁻¹)⁻¹‖ = ‖M u i z‖) := hd.mono fun h => by
        rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
      change ‖((M u i z)⁻¹)⁻¹‖ ≲[subp] 1⁻¹
      have v : ‖M u i z‖ ≲[subp] 1 := p.here.M.val
      ugrow [e,v])
  have he : Pulse.Reg subp r (1^2) (fun y => encode (M u i y)⁻¹) z := by
    refine jet_encode hm.jet ?_ hh.jet
    simp only [Eye.center]
    exact hi
  unfold out
  have e : rad (ψ u i z) ≲[subp] (u.vertex i).L * tail r z :=
    p.here.scale_rad.1.mono mac_subp
  pjet [p.regRad, he, (p.spot.length_tick p.has).1, e]

omit [Early] [Slow] [Brief] in
lemma cd_two (h : Ev (IsCd 3 f)) :
    Ev (ContDiffAt ℝ 2 f (ψ u i z)) :=
  (h.and p.loc).mono fun h => (h.1.contDiffAt h.2).of_le (by decide)

variable [CovarianceAPI]

lemma first_eq (h : Ev (IsCd 3 (Gauge.push u i f))) :
    Ev (P u.g (pole u) (Gauge.push u i f) ∘ ψ u i =ᶠ[𝓝 z]
      fun y => out u i y *ᵥ Lin (Prism.tensor u i) f y) := by
  refine p.extend fun y q => ?_
  filter_upwards [q.anchored, q.raw, q.match_push f, q.cd_two h, q.loc]
    with _ a r e c l
  rw [out, smul_mulVec]
  exact a.to_P e r c l

lemma second_eq (h₁ : Ev (IsCd 3 (Gauge.push u i f₁))) (h₂ : Ev (IsCd 3 (Gauge.push u i f₂))) :
    Ev ((P u.g (pole u) (Gauge.push u i f₂) + quad u.g (Gauge.push u i f₁)) ∘ ψ u i =ᶠ[𝓝 z]
      fun y => out u i y *ᵥ (Lin (Prism.tensor u i) f₂ + Quad (Prism.tensor u i) f₁) y) := by
  refine p.extend fun y q => ?_
  filter_upwards [q.anchored, q.raw, q.match_push f₁, q.cd_two h₁, q.loc, q.first_eq h₂]
    with _ a r e c l t
  rw [Pi.add_apply, mulVec_add]
  refine congrArg₂ (·+·) t.self_of_nhds ?_
  rw [out, smul_mulVec]
  exact a.to_quad e r c l

lemma full_eq (h : Ev (IsCd 3 (Gauge.push u i f))) (s : Tiny (Gauge.push u i f)) :
    Ev (F u.g (pole u) (Gauge.push u i f) ∘ ψ u i =ᶠ[𝓝 z]
      fun y => out u i y *ᵥ Op (Prism.tensor u i) f y) := by
  refine p.extend fun y q => ?_
  filter_upwards [q.anchored, q.raw, q.match_push f, q.cd_two h, q.loc, q.good s]
    with _ a r e c l g
  rw [out, smul_mulVec]
  exact a.to_F e r c l (g _ l).det_ne

end Point

variable [CovarianceAPI]

lemma Leaf.bud (p : Leaf u i k k₂ (push u i f₁) (push u i f₂) (push u i f))
    (s : Script u i k k₂ f₁ f₂ f) :
    Bud u i k k₂ (push u i f₁) (push u i f₂) (push u i f) where
  toLeaf := p
  first_P {z} m c n := by
    have q := p.point m
    refine q.push fun j => .congr ?_ (q.first_eq p.cd₁)
    have e : Ev (r^(n+j) ≤ r^n * R r z ^ j) := (sizes r_pos z).mono fun h => by
      have := h.1
      rw [pow_add]
      gcongr; exact h.2.1.trans h.2.2
    have d : Ev (0 ≤ r^(n+j)) := r_pos.mono fun h => (pow_pos h _).le
    pjet [q.regOut, (s.defects (m.and c)).first (n+j), d, e]
  second_P m c w := by
    have q := p.point m
    refine .congr ?_ (q.second_eq p.cd₁ p.cd₂)
    pjet [q.regOut.thin r_pos, (s.defects (m.and c)).second w]
  full_F m c w := by
    have q := p.point m
    refine q.push fun j => .congr ?_ (q.full_eq p.cd (p.tiny w))
    pjet [q.regOut, (s.defects (m.and c)).full j w]

lemma to_group (ha : Sweep a) {p : Hy Prelude} (s : Staged a p) :
    Group a p.k p.k₂ (emit a p.f₁) (emit a p.f₂) (emit a p.f) := by
  have h₁ := emitting ha s.travel₁ (fun _ m => (s.script m).region.mono fun h => h.1)
  have h₂ := emitting ha s.travel₂ (fun _ m => (s.script m).region.mono fun h => h.2.1)
  have hf := emitting ha s.travel (fun _ m => (s.script m).region.mono fun h => h.2.2)
  refine ⟨ha,?_,h₁.path',h₂.path',hf.path'⟩
  intro t m
  have q : Ticket a t := ⟨ha,m⟩
  have w : (1:ℝ) ≤ 4 := by norm_num
  refine Leaf.bud
    ⟨q.base,h₁.region m,h₂.region m,hf.region m,h₁.cd w q 3,h₂.cd w q 3,hf.cd w q 3,?_,(s.script m).score⟩
    (s.script m)
  intro z hz
  have g := q.base.point hz
  exact ((s.script m).verse hz).congr (g.framed_push _) (g.framed_push _) (g.framed_push _)

end Gauge
end

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

/-- Xh/Mk after-script gauge estimate and construction of dye,
uniformly in the continuous family as specified in Stage. -/
public theorem physicalTheory [Render.Gravity.API] [EAlg.CovarianceAPI] : PhysicalTheory where
  physical := by
    intro _ _ _ _ _ _ _ _ ha _ hp
    exact (Gauge.to_group ha hp).sings

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Pulse.physicalTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
