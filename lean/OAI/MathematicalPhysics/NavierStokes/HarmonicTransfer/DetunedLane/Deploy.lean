module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DetunedLane.Bedrock
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.NormalizedBoreMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DetunedLane.Rectify
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets

/-!
# Slow lane solver

We first prepare vacuum model data.

For a graph near the nominal one, suppose we have closed momentum
of the form free momentum plus gradient of potential; velocity traces
from potential flow, pressure given by Bernoulli. This gives a ModelFlow
if the horizontal velocities have the right wave estimates. A tiny
normal defect r is allowed.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.DetunedLane

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

private theorem trace_bern {R : Type*} [CommRing R]
    (h u Y t b z a w e : R) (hh : 2 * h = 1) :
    h * ((u + z) * (u + z) + (2 * Y * a) * a + 2 * Y * w ^ 2 - 2 * t * w - e) =
      h * (u * u) + u * (z + b * w) -
      (w * (t + u * b) - h * z ^ 2 - Y * (a ^ 2 + w ^ 2)) - h * e := by
  linear_combination (u * z + Y * (a ^ 2 + w ^ 2) - t * w) * hh

section
variable [Scale]

section

/-- A vacuum trace lifted to strip variables. Reference values are `y`
(area) and `p` (reduced pressure); `v` and `w` are horizontal-wave
and radial rates (full horizontal velocity is `free + v`); `φ`
is reduced potential. `f` is the required normal flux in the Neumann
problem, close to that for an exact material surface. The `axial`/`angular`
identities differentiate a trace, so include a radial term. With
kinematic defect r this has an especially good approximate momentum
equation (`pair` energy identity). -/
structure Potential (y p : Qpkt) (v : V) (φ w f bern : Qpkt) : Prop where
  wave : Wave v
  near : ‖y - halfQ‖ ≤ Real.exp (-0.30)
  good : Good .narrow φ
  axial : gz φ = v.1 + dz y * w
  angular : da φ = 2 * y * v.2 + da y * w
  flux : 2 * y * w - dz y * v.1 - da y * v.2 = f
  kin : ‖f - (dt y + free.1 * dz y)‖ ≤ Real.exp (-20)
  bern_eq : bern =
    w * (dt y + free.1 * dz y) - halfQ * v.1 ^ 2 - y * (v.2 ^ 2 + w ^ 2)
  good_bern : Good .narrow bern
  pressure : p = -(dt φ + free.1 * dz φ) + red bern

variable {y p : Qpkt} {v : V} {φ w f bern : Qpkt}
local notation "r" => f - (dt y + Prod.fst free * dz y)
local notation "k" => free + gpred φ
local notation "χ" => Prod.fst free * gz φ - bern

namespace Potential
variable (h : Potential y p v φ w f bern)
include h

private theorem surface : Near y := by
  rw [near_iff, mem_ball_iff_norm]
  exact h.near.trans_lt (by tfast)

private theorem pair :
    vel y k - (free + v) = ((chart y).a * r) • (chart y).rb ∧
    ham y k = halfQ * dot free free + χ -
      halfQ * ((chart y).a * r ^ 2) := by
  have z : free.2 = 0 := rfl
  have m : k = (chart y).flat (free + v) + w • (chart y).b := by
    apply Prod.ext
    · simp only [Chart.flat, chart, Prod.fst_add, gpred_fst, Prod.smul_fst, grad_fst, h.axial,
        smul_eq_mul, add_assoc, mul_comm w]
    · simp only [Chart.flat, chart, Prod.snd_add, gpred_snd, Prod.smul_snd, grad_snd, h.angular,
        z, zero_add, smul_eq_mul, mul_comm w]
  have kin' : r = 2 * y * w - (dt y + dot (grad y) (free + v)) := by
    simp only [← h.flux, dot, Prod.fst_add, Prod.snd_add, grad_fst, grad_snd, z, zero_add,
      mul_add, mul_comm (dz y) free.1]
    abel
  obtain ⟨h₁, h₂⟩ := h.surface.valid.trace m kin'
  refine ⟨h₁, h₂.trans ?_⟩
  rw [← add_sub_assoc, h.bern_eq]
  simp only [Chart.flat, dot, Prod.fst_add, Prod.snd_add, z, zero_add, mul_zero, add_zero,
    h.axial]
  exact trace_bern _ _ y _ _ _ _ _ _ two_mul_halfQ

private theorem reduced : p = -(dt φ + red χ) := by
  have d : red (free.1 * gz φ) = free.1 * dz φ := by
    change red ((U • (1 : Qpkt)) * _) = (U • (1 : Qpkt)) * _
    simp only [smul_mul_assoc, one_mul]
    rw [LinearMapClass.map_smul_of_tower, red_gz]
  rw [h.pressure, map_sub, d]; abel

private theorem energy : ‖ham y k - halfQ * dot free free - χ‖ ≤ Real.exp (-4) := by
  rw [h.pair.2, sub_sub, sub_right_comm, sub_self, zero_sub]
  spend2 [h.surface.a_le, h.kin]

private theorem gap : ‖vel y k - (free + v)‖ ≤ Real.exp (-4) := by
  have b : ‖(chart y).rb‖ ≤ 1 := h.surface.rb_lt.le
  rw [h.pair.1]
  spend2 [h.surface.a_le, h.kin, b]

private theorem bound : ‖k‖ ≤ 1 := by
  have u := h.surface
  rw [← u.mom_vel k]
  apply u.norm_mom
  rw [← sub_add_cancel (vel y _) (free + v)]
  spend2 [h.gap, norm_free, h.wave.size]

/-- From reference area/pressure (`y`, `p`) to template values (`Y`, `b.π+p`). -/
theorem flow {b : Rock} {Y : Qpkt}
    (hy : ‖Y - y‖ ≤ Real.exp (-10)) (my : Match Y b.Y) :
    ModelFlow b Y (b.π + p) φ χ v := by
  have small : ‖2 * Y - 1‖ ≤ Real.exp (-0.30) := by
    rw [dist_half, ← sub_add_sub_cancel _ y]
    spend2 [hy, h.near]
  have n : Near Y := h.surface.of_change (hy.trans (by tfast))
  have a : ‖vel Y k - vel y k‖ ≤ Real.exp (-9) :=
    (n.vel_graph h.surface le_rfl h.bound).trans (by cost_le [hy])
  have b' : ‖ham Y k - ham y k‖ ≤ Real.exp (-9) :=
    (n.ham_graph h.surface le_rfl h.bound).trans (by cost_le [hy])
  refine ⟨h.wave, n, (n.mat_error small).trans (by tfast), my, h.good,
    (macro_free.1.mul_good h.good.gz).sub h.good_bern, ?_, ?_, ?_⟩
  · rw [h.reduced]; rfl
  · rw [← sub_add_sub_cancel _ (ham y k) (halfQ * _), add_sub_assoc]
    spend2 [b', h.energy]
  · rw [← sub_add_sub_cancel _ (vel y k)]
    spend2 [a, h.gap]

end Potential
end

/-! ## The inner reference -/

section

open ElasticDrive

variable [Vacuum] [Reference]

namespace Inner
open Rise

local notation "Y" => origin.iY
local notation "F" => origin.iF
local notation "v" => ExteriorPotential.vel Side.inner Y F
local notation "φ" => ExteriorPotential.pot Side.inner Y F

structure Roots : Prop where
  edge : BoreBounds.Edge .narrow origin
  kin : ‖red F - (dt Y + U • dz Y)‖ ≤ Real.exp (-20)
  pressure : origin.bore = ExteriorPotential.pressure Side.inner Y F

/-- Interface with Engine core: at origin the reduced pressure trace is
exact. We also obtain the regularity and small kinematic defect given
the actual flux input to the vacuum solver. -/
theorem roots [Capacity] [ElasticDrive.Elastic] [DirectMap] [Rectification.Solver] [Demand]
    [ReferenceLaw] [ExactLaw] [BoreLaw] [ElasticLaw] [BoreAfter] :
    Roots where
  edge := ReferenceLaw.core.trial.bore.edge
  kin := by simpa using (BoreAfter.kin ReferenceLaw.core).norm
  pressure := by
    have m : origin.bore = origin.dip := sub_eq_zero.mp ExactLaw.exact
    rw [m, State.dip, ReferenceLaw.feed]
    exact add_zero _

open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub, map_neg → lneg

section
omit [Reference] [Vacuum]

theorem up_one : up 1 = 1 := by
  change liftQ (liftY _) = _
  rw [liftY_one, liftQ_one]

theorem up_two : up 2 = 2 := by rw [← one_add_one_eq_two, ladd, up_one, one_add_one_eq_two]

theorem up_U (g) : up (U • g) = free.1 * up g := by
  change _ = (U • (1 : Qpkt)) * _
  rw [smul_mul_assoc, one_mul, LinearMapClass.map_smul_of_tower]

theorem up_cU (g) : up ((U : 𝓒) • g) = free.1 * up g :=
  (congrArg _ (algebraMap_smul _ _ _)).trans (up_U g)

theorem up_half : up ExteriorPotential.half = halfQ := by
  rw [ExteriorPotential.half_real, LinearMapClass.map_smul_of_tower, up_one, one_div]
  rfl
end

omit [Vacuum] in
theorem split : up Y = halfQ + Template.area .inner := by
  rw [BoreBounds.iY_eq, ladd, up_half]
  rfl

variable (h : Roots) [ExteriorPotential.API]
include h

theorem good : ExteriorPotential.Outputs fun g => Good .narrow (g Y F) :=
  BoreBounds.iY_outputs h.edge.valid h.edge.diY.good h.edge.iF.good

variable [Plate] [Rectification.TraceLaw]
local notation "vel" => (up (v ExteriorPotential.Dir.z), up (v ExteriorPotential.Dir.a))

/-- Pilot rectification applies to these actual trace velocities. -/
theorem wave : Wave vel := by
  have p := Rectification.TraceLaw.pilot
  have g := (good h).vel .inner
  have z := Rectification.TraceLaw.axial
  have a := Rectification.TraceLaw.angular
  refine pilot_wave (pilot p) (drift p)
    ⟨vert.good (g _), vert.good (g _)⟩ (tracks z) ?_
  simpa using tracks a

/-- Lift all vacuum trace data together to the strip, without changing
the area or pressure. -/
theorem potential :
    Potential (up Y) (Template.pressure .inner) vel (up φ) (up (v .w)) (up (red F))
      (up (ExteriorPotential.bern .inner Y F)) where
  wave := wave h
  near := by
    have n := (vert.norm _).trans h.edge.valid
    rw [lsub, up_half] at n
    exact n
  good := vert.good ((good h).pot _)
  axial := by
    simp only [← vert.gz, ExteriorPotential.gz_pot _ h.edge.valid, ladd, up_mul, vert.dz]
  angular := by
    rw [← vert.da]
    simp only [ExteriorPotential.da_pot _ h.edge.valid, ladd, up_two, up_mul, vert.da]
  flux := by
    conv_rhs => rw [← ExteriorPotential.flux_eq .inner h.edge.valid F]
    simp only [lsub, up_two, up_mul, vert.da, vert.dz]
  kin := by
    have n := (vert.norm _).trans h.kin
    simpa only [lsub, ladd, vert.dt, up_U, vert.dz] using n
  bern_eq := by
    simp only [ExteriorPotential.bern, ExteriorPotential.bernTerm,
      ladd, sq, lsub, up_cU, up_mul, up_half, vert.dt, vert.dz]
  good_bern := vert.good ((good h).bern _)
  pressure := by
    change up origin.bore = _
    simp only [h.pressure, ExteriorPotential.pressure_eq,
      ladd, lneg, vert.red, up_cU, vert.dt, vert.dz]

end Inner

open Rise

variable [AxisymmetricTransport] [BedEst] [Challenge] [Layout] [KPop] [DPop] [PadPop] [BedProfile]

omit [Vacuum] [Reference] in
theorem inner_height (i) :
    ‖AxisymmetricTransport.Y .inner i - halfQ‖ ≤ Real.exp (-10) := by
  have c : Sole halfQ := Sole.one.smul _
  rw [((BedEst.base_Y _ _).sole.sub c).norm]
  refine TrigonometricField.norm_le fun x hx => ?_
  have n := BedProfile.Y_approx .inner i hx
  rw [AxisymmetricTransport.level, zero_mul, add_zero, one_div] at n
  rw [halfQ, Pack.sub_apply, Pack.smul_apply, Pack.one_apply, ite_eq_left rfl,
    TrigonometricField.sub_apply, TrigonometricField.smul_apply,
      TrigonometricField.one_apply, Algebra.smul_def, mul_one]
  exact n.trans (by tfast)

variable [ExteriorPotential.API] [LayoutPkt] [Plate] [Rectification.TraceLaw]

theorem inner_case (h : Inner.Roots) [Template.Law] [BedLaneLaw] [LayoutPktLaw] [LayoutBounds]
    (i) (hs : track .inner i = .slow) : ∃ o, Nominal .inner i o := by
  -- Template increments are constant in both strip variables on the
  -- inner block. Only a tiny discrepancy separates the full template
  -- area from the inner vacuum one, by absence of population there
  -- in the approximation to the quiet bed height.
  have p := Inner.potential h
  refine solve _ _ hs (p.flow ?_ ?_)
  · rw [Inner.split, Template.Y, add_sub_add_right_eq_sub]; exact inner_height _
  · exact (Match.rfl (base_macro .narrow (BedEst.base_Y .inner i))).addGood
      (vert.good h.edge.diY.good)

end

/-!
## Deployment

For each slow lane:
* anchor to **fixed ideal data** per strip;
* use the slow sweep to solve, allowing for the actual rectification
  drift on the inner-edge strips;
* transfer that motion and solve the full posted problem.

The comparison to Scene only needs to meet a very coarse threshold: all its
contributions except the leading ideal ones are negligible here.
-/

section

open ElasticDrive Factory

variable [Challenge] [AxisymmetricTransport] [Vacuum] [Reference]

variable {b : Block} {i : Strip} {o : PacketPerturbation}

abbrev budget := Real.exp 2

theorem trial (n : Nominal b i o) {p : Post} (t : Post.Targets p b i) (w : World)
    (hb : b ≠ .cap) :
    o.Trial w.width (p.targetY b i w) (p.targetG b i w) budget (budget ^ 20)⁻¹ := by
  have y : p.targetY b i w - o.Y = p.area b w - Template.area b := by
    rw [Post.targetY, n.y, Template.Y, add_sub_add_left_eq_sub]
  have g : p.targetG b i w - o.res = p.forces b w - -gpred (Template.pressure b) := by
    rw [Post.targetG, n.force, Template.p, map_add, neg_add, add_sub_add_left_eq_sub]
  have d := t.force_diff hb
  refine ⟨n.nice.world w n.wide, n.closed, ?_, ?_, ?_, ?_, le_rfl⟩
  · rw [y]; exact t.delta.good w
  · rw [g]; exact ⟨d.1.good w, d.2.good w⟩
  · rw [y]
    exact (t.delta.bound.all w).norm_const.trans (by tfast)
  · rw [g]
    exact (max_le (d.1.bound.all w).norm_const (d.2.bound.all w).norm_const).trans (by tfast)

omit [Scale] [Challenge] [AxisymmetricTransport] [Vacuum] [Reference] in
private theorem slow (hs : track b i = .slow) :
    b = .inner ∨ b = .outer ∨ b = .reserve := by
  revert hs; cases b <;> cases i <;> decide

variable [SceneRule] [Post.TargetLaw]

theorem factory (hs : track b i = .slow) (n : Nominal b i o) :
    Factory.Open b i (fun _ => o) budget := by
  have t : track b i ≠ .compact := by simp [hs]
  have hb : b ≠ .cap := by rcases slow hs with rfl|rfl|rfl <;> decide
  exact {
    track_ne := t
    ceiling := by tfast
    trial p hp w := trial n (Post.TargetLaw.fields t p hp) w hb
    early _ _ := ⟨n.early, n.shift⟩
    arc w _ _ _ := .const (n.nice.world w n.wide)
    anchor hw := ⟨_, n.nice.charted, n.wide hw, fun _ _ _ mu d =>
      ⟨n.nice.vm.widen, mu, .inl (d.trans (by tfast))⟩⟩
  }

variable [Layout] [KPop] [DPop] [PadPop] [LayoutPkt] [LayoutBounds] [LayoutPktLaw]
  [BedEst] [BedProfile] [BedLaneLaw]
  [Template.Law] [ExteriorPotential.API] [Plate] [Rectification.TraceLaw]

theorem obtain_open (h : Inner.Roots) (hs : track b i = .slow) :
    ∃ o, Factory.Open b i (fun _ => o) budget := by
  suffices ∃ o, Nominal b i o from ⟨_, factory hs this.choose_spec⟩
  rcases slow hs with rfl | hb
  · exact inner_case h _ hs
  refine solve _ _ hs (φ := 0) (χ := 0) (wave := 0) ?_
  have y : Template.area b = 0 := by
    rcases hb with rfl | rfl <;> exact map_zero _
  have q : Template.pressure b = 0 := by
    rcases hb with rfl | rfl <;> exact map_zero _
  rw [Template.Y, Template.p, y, q, add_zero, add_zero]
  exact (bedrock.known b i hs).trivial

end
end

open ElasticDrive

public theorem spool : WStep (LayoutBounds LayoutPktLaw BedEst BedProfile BedLaneLaw
    Template.Law ReferenceLaw ExactLaw BoreLaw ElasticLaw
      BoreAfter ExteriorPotential.API Rectification.TraceLaw
    Post.TargetLaw Factory.Law) (: SlowSpool) := by
  filter_upwards with p
  intros
  refine ⟨fun b i h => ?_⟩
  obtain ⟨_, f⟩ := obtain_open Inner.roots h
  exact ⟨_, f.service⟩

end HarmonicTransfer.DetunedLane

end

end OAI.MathematicalPhysics.NavierStokes
