module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Safety
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Geometry
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates

/-!
# Vacuum estimates in physical space (charging)

Paper II A18, guard and return analysis. The mild vacuum
bound here is global (off the film). In a tube inside
the bore we need sharp control also in anisotropic
coordinates, on the *combined* reading.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ChamberSolution

open scoped FastPack
open Analysis.AsymptoticField Set ThroughLayer Annals Report

variable [Scale] [Params] [Capacity] [MovingLoop] [Annals] [Report]

/-- Vacuum bounds after inserting the charging layer, both for parameter
families and (in the bore) the combined reading. `mild` concerns ordinary
physical coordinates throughout the layer exterior; `beam` the anisotropic
rescaling. Also gives source rigidity in the bore. -/
class BeamLaw : Prop where
  mild {p : Prompt} : p.OK → ∀ q ∈ base first, ∀ x,
    (q, x) ∉ (left p).place '' (left p).film →
    ‖(layer p).b q x‖ ≤ scalePowerNorm (-0.99) ∧
    ∀ d, ‖dirDerivWithin univ d ((layer p).b q) x‖ ≤ scalePowerNorm (-0.99) * ‖d‖
  beam {p : Prompt} : p.OK → ∀ t ∈ first, ∀ D : 𝓡,
    D ≠ 0 → (∀ y, ‖D‖ ≤ ‖MovingLoop.r (t, y)‖) → ∀ x : AsymptoticVector3, ‖x‖ < 1 →
      (∀ σ ∈ disk, layer p (t, σ) (MovingLoop.tube D x) = 0 ∧
        JetBound (Metric.closedBall 0 1)
          (MovingLoop.tube D⁻¹ ∘ (layer p).b (t, σ) ∘ MovingLoop.tube D) x
          (scalePowerNorm (-0.99))) ∧
      (∀ [Slot.Stress],
        JetBound (Metric.closedBall 0 1)
          (MovingLoop.tube D⁻¹ ∘ (layer p).combined t ∘ MovingLoop.tube D) x
          (scalePowerNorm (-0.99)))
  rig [Slot.Stress] (t) : t ∈ first → ∀ D : 𝓡,
    D ≠ 0 → (∀ y, ‖D‖ ≤ ‖MovingLoop.r (t, y)‖) → ∀ x : AsymptoticVector3, ‖x‖ < 1 →
      RigOn (fun p => (layer p).combined t (MovingLoop.tube D x)) promptSet

end HarmonicTransfer.ChamberSolution

end

/-!
## Proof of vacuum estimates in physical space

Read the sharp estimates into bore coordinates: the mild derivative
bound entails an extra radial factor on the radial component, and
this gain then also holds in all the needed derivatives via
interpolation. Read the first variation from these jet bounds.
-/

noncomputable section
namespace HarmonicTransfer.Gap.Beam
open Analysis.AsymptoticField Set Filter Metric ChamberSolution Cavity
open scoped Topology FastCol

variable [Scale]

/-- Tube scaling as a linear map. -/
def scaleBy (d : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := LinearMap.toContinuousLinearMap {
  toFun := MovingLoop.tube d
  map_add' x y := by ext i; fin_cases i <;> simp [MovingLoop.tube, mul_add]
  map_smul' a x := by ext i; fin_cases i <;> simp [MovingLoop.tube, mul_left_comm d a]
}

theorem radial_scale (d : 𝓡) (x : AsymptoticVector3) : radial (scaleBy d x) = ‖d‖ * radial x := by
  change max ‖d * _‖ ‖d * _‖ = _
  rw [norm_mul, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg d)]
  rfl

theorem norm_v (x : AsymptoticVector3) : ‖x‖ = max (radial x) ‖x 2‖ := by
  exact norm_asymptoticVector3_max x

theorem scale_le {d : 𝓡} (hd : ‖d‖ ≤ 1) {x : AsymptoticVector3} (hx : ‖x‖ ≤ 1) :
    ‖scaleBy d x‖ ≤ 1 ∧ radial (scaleBy d x) ≤ ‖d‖ := by
  rw [norm_v, max_le_iff] at hx
  rw [norm_v, radial_scale]
  have hr := mul_le_of_le_one_right (norm_nonneg d) hx.1
  exact ⟨max_le (hr.trans hd) hx.2, hr⟩

theorem unscale_le {d : 𝓡} (hd : d ≠ 0) {x : AsymptoticVector3} {A : ℝ} (hv : ‖x‖ ≤ A)
    (hr : radial x ≤ A * ‖d‖) :
    ‖scaleBy d⁻¹ x‖ ≤ A := by
  rw [norm_v, radial_scale, norm_inv]
  exact max_le ((inv_mul_le_iff₀ (norm_pos_iff.mpr hd)).mpr (hr.trans_eq (mul_comm ..)))
    ((norm_le_pi_norm x 2).trans hv)

abbrev Input := 𝓡 × AsymptoticVector3
abbrev cap (R : ℝ) : Set Input := closedBall 0 R ×ˢ closedBall 0 1
abbrev zone (R : ℝ) : Set Input := ball 0 R ×ˢ ball 0 1

def push (t d : 𝓡) (y : Input) : Spot := ((t, y.1), scaleBy d y.2)

theorem push_reg (t d) (R) : RegularOn (push t d) (zone R) :=
  ((.const t : RegularOn ..).prod RegularOn.id.fst).prod (RegularOn.id.snd.clm _)

theorem push_jet (t : 𝓡) (s) {d : 𝓡} (hd : ‖d‖ ≤ 1) {R} (hR : 0 < R) (y) :
    PositiveOrderJetBound (cap R) (push t d) y (physCap s R t ‖d‖) := by
  have h : PositiveOrderJetBound (cap R) (fun y => y) y (cap R) :=
    .id ⟨mem_closedBall_self hR.le, mem_closedBall_self zero_le_one⟩ subset_rfl
  have h₁ : PositiveOrderJetBound (cap R) Prod.fst y {d | ‖d‖ ≤ R} :=
    h.clm (.fst ..) fun _ h => mem_closedBall_zero_iff.mp h.1
  have h₂ : PositiveOrderJetBound (cap R) Prod.snd y {d | ‖d‖ ≤ 1} :=
    h.clm (.snd ..) fun _ h => mem_closedBall_zero_iff.mp h.2
  have h₀ : PositiveOrderJetBound (cap R) (fun _ => t) y {d | ‖d‖ ≤ (LayerCharging.tempo s t)⁻¹} :=
    .const _ (by simp; unfold LayerCharging.tempo; positivity)
  refine (h₀.prod h₁).prod (h₂.clm (scaleBy d) ?_)
  intro x hx
  obtain ⟨hl, hr⟩ := scale_le hd hx
  exact ⟨hl, max_le_iff.mp hr⟩

section Read
variable {R A : ℝ} {f : Input → AsymptoticVector3} {x : AsymptoticVector3} {σ : 𝓡}

theorem slice_jet (hR : 0 < R) (hf : JetBound (cap R) f (σ, x) A) :
    JetBound (closedBall 0 1) (fun y => f (σ, y)) x A :=
  hf.comp ((PositiveOrderJetBound.const σ (mem_closedBall_self hR.le)).prod
    (.id (mem_closedBall_self zero_le_one) subset_rfl))

variable [Params] [Slot.Stress]

theorem read_mix (M : AsymptoticVector3 →L[𝓡] AsymptoticVector3) (hf : RegularAt f (0, x)) :
    M (Slot.mix (fun σ => f (σ, x))) =
      M (f (0, x)) + dirDerivWithin univ (Slot.tau, 0) (fun y => M (f y)) (0, x) := by
  have h := hf.dirDerivWithin_left 1
  have : (Slot.tau, 0) = Slot.tau • ((1, 0) : Input) := by simp
  rw [Slot.mix, map_add, map_smul, this, hf.cdr.dirDerivWithin_clm,
    dirDerivWithin_smul_dir, map_smul, h]

theorem read_jet (M : AsymptoticVector3 →L[𝓡] AsymptoticVector3) (hR : 0 < R) (ht : ‖Slot.tau‖ ≤ R)
    (hf : RegularAt f (0, x)) (hg : JetBound (cap R) (fun y => M (f y)) (0, x) A) :
    JetBound (closedBall 0 1) (fun y => M (Slot.mix (fun σ => f (σ, y)))) x A := by
  have hm : (Slot.tau, 0) ∈ cap R :=
    ⟨mem_closedBall_zero_iff.mpr ht, mem_closedBall_self zero_le_one⟩
  apply (slice_jet hR ((hg.add (hg.cd hm)).mono (max_le le_rfl le_rfl))).congr
  have hc : Tendsto (fun y => ((0 : 𝓡), y)) (𝓝 x)
    (𝓝 (0, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hc.eventually hf.eventually).mono fun y hy => read_mix M hy

end Read

theorem clear [MovingLoop] {t d : 𝓡} (hd : d ≠ 0)
    (hm : ∀ y, ‖d‖ ≤ ‖MovingLoop.r (t, y)‖) {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    Clear t (scaleBy d x) := by
  rw [norm_v, max_lt_iff] at hx
  refine .inl fun y => lt_of_lt_of_le ?_ (hm y)
  change radial _ < _
  rw [radial_scale]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hd) hx.1

variable [Params]

theorem disk_zero : disk ∈ 𝓝 (0 : 𝓡) :=
  open_disk.isOpen.mem_nhds zero_mem_disk

variable [FarApart]

theorem tau_le [Slot.Stress] : ‖Slot.tau‖ ≤ Slot.sigWorking :=
  Slot.Stress.bound.trans (Real.exp_le_exp.mpr (by separate))

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Reference]

/-- Anisotropic bound, joint in space and solver parameter. Unscaling
the velocity costs a radial factor; before that unscaling we have jet
bounds. Interpolate to recover them after unscaling, using that
the gain is available at order zero by sharp physical-space estimates. -/
theorem beam_jet [LayerCharging.BankJump] [RefGood]
    {s R B a t d} (W : Safe s R B a) (sharp : Sharp B a)
    (hw : ∀ σ, ‖σ‖ < R → (t, σ) ∈ B) (hd : d ≠ 0) (hm : ∀ y, ‖d‖ ≤ ‖MovingLoop.r (t, y)‖)
    {f : Input → AsymptoticVector3} (hf : EqOn f (fun y => ((family a).1 (push t d y)).2) (zone R)) :
    RegularOn f (zone R) ∧
      ∀ y ∈ zone R, JetBound (cap R) (fun y => scaleBy d⁻¹ (f y)) y fee := by
  have hopen : IsOpen (zone R) := isOpen_ball.prod isOpen_ball
  have H : MapsTo (push t d) (zone R) (sea B) := fun y hy =>
    ⟨hw _ (mem_ball_zero_iff.mp hy.1), Safe.clear_ref (clear hd hm (mem_ball_zero_iff.mp hy.2))⟩
  have hf' := ((W.joint.physical.reg.comp (push_reg t d R) H).snd.congr hf)
  have hd' := (hm 0).trans (MovingLoop.Room.r_upper _)
  have hfee : 0 ≤ fee := Real.exp_nonneg _
  have rough : ∀ y ∈ zone R, JetBound (cap R) f y fee := by
    intro y hy
    have hv := W.joint.vel (H hy).1 (H hy).2 (norm_pos_iff.mpr hd) hm
    have hl := (scale_le hd' (mem_ball_zero_iff.mp hy.2).le).1
    change ‖(push t d y).2‖ ≤ 1 at hl
    rw [max_eq_left hl, one_pow, div_one] at hv
    exact (hv.comp (f := push t d) (push_jet t s hd' W.pos y)).congr
      (eventually_of_mem (hopen.mem_nhds hy) fun _ h => hf h)
  refine ⟨hf', (hf'.clm (scaleBy d⁻¹)).interp hopen subset_rfl ?_
    (fun y hy => (rough y hy).clm _) ?_⟩
  · simp only [cap, closedBall, dist_zero_right]
    exact ((JetThick.ball (0 : 𝓡) R).prod (.ball (0 : AsymptoticVector3) 1)).step
  intro y hy
  refine unscale_le hd (rough y hy).norm ?_
  rw [hf hy]
  have hp := (H hy).1
  have hG := RefGood.gentle (W.valid hp) (W.sub hp).1 (sharp _ hp)
  exact (hG.axis (H hy).2).trans
    (mul_le_mul_of_nonneg_left (scale_le hd' (mem_ball_zero_iff.mp hy.2).le).2 hfee)

open PhysicalLayer

/-- The pieces of the prelude report we need in the readout. -/
structure Pick (T : Trial) (L : Vortex) where
  atlas : Atlas T.toSlab
  painted : Painted T L
  offer : 𝓡 → LayerCharging.Offer
  H : Offset
  v : Water
  safe : Safe false Slot.sigWorking (base first) offer
  calf : Calf (base first) offer H v
  sharp : Sharp (base first) offer
  ht : Rise
  vac : Water
  inc : Water
  inlay : Inlay T (moved (base first) H) ht (v, (family offer).2) vac inc

variable {T : Trial} {L : Vortex}

omit [MovingLoop.Room] in
theorem vac_of_not (P : Pick T L) {q x} (hq : q ∈ base first)
    (hx : (q, x) ∉ T.place '' T.film) : (q, x) ∈ T.vacuum := by
  refine ⟨⟨?_, trivial⟩, fun ⟨s, h, e⟩ => hx ⟨s, ⟨h.1, h.2.1.le, h.2.2.le⟩, e⟩⟩
  rw [P.inlay.base]
  exact hq

theorem mild [LayerCharging.BankJump] [RefGood] (P : Pick T L) {q x} (hq : q ∈ base first)
    (hx : (q, x) ∉ T.place '' T.film) :
    ‖L.b q x‖ ≤ fee ∧ ∀ d, ‖dirDerivWithin univ d (L.b q) x‖ ≤ fee * ‖d‖ := by
  have hv := vac_of_not P hq hx
  have he : L.b q =ᶠ[𝓝 x] fun y => (P.vac (q, y)).2 := by
    filter_upwards [(P.atlas.slice_kSet hv.1.1).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (P.painted.bVac _ (vac_of_not P hq hy)).trans (congrFun P.inlay.vac_eq _)
  have ho := Fit.vacuum_sub P.inlay.toFit hv
  have hc := Fit.cut P.inlay.toFit
  obtain ⟨hl, hd⟩ := mild_phys.mp (Safe.mild P.safe P.calf P.sharp hc P.inlay.refill _ ho)
  exact ⟨by rw [he.self_of_nhds]; exact hl,
    fun d => (congrArg norm (cds_congr_nhds (S := univ) he [d])).trans_le (hd d)⟩

theorem clear_eq (P : Pick T L) {q x} (hq : q ∈ base first) (hx : Clear q.1 x) :
    L q x = 0 ∧ L.b q x = ((family P.offer).1 (q, x)).2 := by
  obtain ⟨hn, hv⟩ := Safe.clear P.safe P.calf hq hx
  have hq' : q ∈ T.base := P.inlay.base.symm ▸ hq
  obtain ⟨hh, hb⟩ := far_vacuum (q := (q, x)) P.inlay hq' hn
  refine ⟨P.painted.zero _ hh, (P.painted.bVac _ hh).trans (hb.trans ?_)⟩
  exact congrArg Prod.snd hv

theorem beam [LayerCharging.BankJump] [RefGood] (P : Pick T L) {t} (ht : t ∈ first) {d : 𝓡}
    (hd : d ≠ 0) (hm : ∀ y, ‖d‖ ≤ ‖MovingLoop.r (t, y)‖) {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    (∀ σ ∈ disk, L (t, σ) (MovingLoop.tube d x) = 0 ∧
      JetBound (closedBall 0 1) (MovingLoop.tube d⁻¹ ∘ L.b (t, σ) ∘ MovingLoop.tube d) x fee) ∧
    (∀ [Slot.Stress],
      JetBound (closedBall 0 1) (MovingLoop.tube d⁻¹ ∘ L.combined t ∘ MovingLoop.tube d) x fee) := by
  let f := fun y : Input => L.b (t, y.1) (MovingLoop.tube d y.2)
  obtain ⟨fr, fj⟩ := beam_jet (f := f) P.safe P.sharp (fun _ h => ⟨ht, h⟩) hd hm fun y hy =>
    (clear_eq P ⟨ht, mem_ball_zero_iff.mp hy.1⟩ (clear hd hm (mem_ball_zero_iff.mp hy.2))).2
  constructor
  · intro σ hσ
    exact ⟨(clear_eq P ⟨ht, hσ⟩ (clear hd hm hx)).1, slice_jet P.safe.pos
      (fj (σ, x) ⟨mem_ball_zero_iff.mpr hσ, mem_ball_zero_iff.mpr hx⟩)⟩
  intro _
  have hz : (0, x) ∈ zone Slot.sigWorking :=
    ⟨mem_ball_self P.safe.pos, mem_ball_zero_iff.mpr hx⟩
  exact read_jet (scaleBy d⁻¹) P.safe.pos tau_le
    (fr.regAt ((isOpen_ball.prod isOpen_ball).mem_nhds hz)) (fj _ hz)

open ThroughLayer
open scoped FastPack

theorem reg_zero (P : Pick T L) {t x} (ht : t ∈ first) (hx : Clear t x) :
    RegularAt (fun σ => L.b (t, σ) x) 0 := by
  refine RegularOn.regAt ?_ disk_zero
  refine (P.safe.joint.physical.reg.comp
    (((RegularOn.const t).prod .id).prod (.const x)) ?_).snd.congr ?_
  · exact fun _ h => ⟨⟨ht, h⟩, Safe.clear_ref hx⟩
  · exact fun _ h => (clear_eq P ⟨ht, h⟩ hx).2

variable [Capacity] [Skyline] [EmissionCurve] [Prelude] [Finale] [Annals] [Report]
variable [PreludeSafety] [ReportLaw]

omit [MovingLoop.Room] in
theorem packet {p : Prompt} (hp : p.OK) : ∃ P : Pick (Report.left p) (Annals.layer p),
    (Prelude.reel p).vac = (family P.offer).1 := by
  obtain ⟨a, W, c, e, r, sharp⟩ := PreludeSafety.good hp
  have n := ReportLaw.news hp
  obtain ⟨v, hv⟩ := n.firstEra.inlay
  rw [e] at hv
  exact ⟨⟨n.direct.toAtlas, n.leftHead.toPainted, a, _, _, W, c, sharp, _, v, _, hv⟩, r⟩

/-- On the clear zones the actual exterior velocity component under
consideration is still read directly from the reference solve. -/
public theorem clearVelocity {p : Prompt} (hp : p.OK) {q x} (hq : q ∈ base first)
    (hx : Clear q.1 x) :
    (Annals.layer p).b q x = ((Prelude.reel p).vac (q, x)).2 := by
  obtain ⟨P, e⟩ := packet hp
  rw [e]
  exact (clear_eq P hq hx).2

public theorem rigClear {t x} (ht : t ∈ first) (hx : Clear t x) :
    RigOn (fun z : Prompt × 𝓡 => (Annals.layer z.1).b (t, z.2) x) (promptSet ×ˢ disk) :=
  (PreludeSafety.rig_vac t ht x (Safe.clear_ref hx)).snd.congr fun z hz =>
    (clearVelocity (q := (t, z.2)) hz.1 ⟨ht, hz.2⟩ hx).symm

theorem rig [Slot.Stress] {t x} (ht : t ∈ first) (hx : Clear t x) :
    RigOn (fun p => (Annals.layer p).combined t x) promptSet := by
  intro p hp ho
  let f := fun z σ => (Annals.layer (p z)).b (t, σ) x
  have hf : ∀ᶠ σ in 𝓝 0, Disc (fun z => f z σ) := by
    filter_upwards [disk_zero] with σ hσ
    exact rigClear ht hx (p := fun z => (p z, σ)) (hp.prodMk (.const σ)) (fun z hz => ⟨ho z hz, hσ⟩)
  exact hf.self_of_nhds.add ((Disc.const Slot.tau).smul (Disc.cd hf
    (fun z hz => reg_zero (packet (ho z hz)).choose ht hx) 1))

theorem law [LayerCharging.BankJump] [RefGood] : BeamLaw where

  mild := fun hp _ hq _ => mild (packet hp).choose hq
  beam := fun hp _ ht _ hd hm _ => beam (packet hp).choose ht hd hm
  rig := fun _ ht _ hd hm _ hx => rig ht (clear hd hm hx)

end HarmonicTransfer.Gap.Beam
namespace HarmonicTransfer.Gap
open Analysis.AsymptoticField Cavity ChamberSolution

public theorem beamStep :
    WStep (FarApart MovingLoop.Room RefGood PreludeSafety ReportLaw) (: BeamLaw) := by
  filter_upwards
  intro q
  intros
  exact Beam.law

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
