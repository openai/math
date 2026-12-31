module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.LabFrameJetExpenses
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.SpoolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic

/-!
# State and inertia budget

Equip the reference rail with solver data; estimate inertia and the pressure
source pointwise in the mild regime; define state boxes and validate
reconstruction. The estimates up to the state boxes will also be useful
for comparison in the cylinder overlap.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds

variable [Scale]

/-! ## Static data of the end solver -/

/-- Reference wall and free flow for recovery of the physical fields
from the state variables. The wall has speed close to 1; `cruise` is
the free longitudinal transport guiding the rays for retarded evolution. -/
abbrev reel [EmissionCurve] [Layout] (s : Segment) : Reel s.Ground s.Bulk where
  wall := s.weakSurface
  ri := EmissionCurve.ri s.flimsy
  gi := EmissionCurve.gi s.flimsy
  invsq := ((EmissionCurve.c ^ 2)⁻¹ : 𝓡)
  free := s.cruise

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

-- Work throughout in the background setting of endPlayStep,
-- even for auxiliary lemmas not needing all the classes.

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page
local notation "J#" => s.weakColumn
local notation "W#" => s.weakSurface

section

omit [Layout] [LayoutBounds]

theorem static : P#.Static P#.dom W# :=
  ⟨.of_eq (EmissionCurve.stamp_R _).dt, .of_eq (EmissionCurve.stamp_Z _).dt,
   .of_eq (EmissionCurve.stamp_nr _).dt, .of_eq (EmissionCurve.stamp_nz _).dt⟩

theorem da_R : P#.da W#.R = 0 := (EmissionCurve.stamp_R _).pd_eq_zero rfl

theorem da_Z : P#.da W#.Z = 0 := (EmissionCurve.stamp_Z _).pd_eq_zero rfl

theorem da_nr : P#.da W#.nr = 0 := (EmissionCurve.stamp_nr _).pd_eq_zero rfl

theorem da_nz : P#.da W#.nz = 0 := (EmissionCurve.stamp_nz _).pd_eq_zero rfl

theorem round : P#.Round P#.dom W# :=
  ⟨.of_eq da_R, .of_eq da_Z, .of_eq da_nr, .of_eq da_nz⟩

end

omit [FarApart] [LayoutBounds] in
theorem invsq_norm : ‖G#.invsq‖ = 1 := by
  change ‖(((EmissionCurve.c ^ 2)⁻¹ : 𝓡) : 𝓒)‖ = 1
  simp [norm_pow, EmissionCurve.speed_norm]

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem pd_weight (v : Face) (a : Cord) (b i) :
    TrigonometricField.pd ((v, 0), 0) (s.weight a b i) = 0 := by
  rw [Segment.weight, Segment.weigh, ContinuousLinearMap.comp_apply, TrigonometricField.pd_snd]
  change TrigonometricField.snd (TrigonometricField.pd 0 _) = 0
  rw [TrigonometricField.pd_zero_dir, map_zero]

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem horizontal (d) (a : Cord) : P#.dhL d (s.weight a) = 0 := by
  funext b i
  cases d
  · exact (fld_dtL ..).trans (pd_weight ..)
  · exact (fld_dxL ..).trans (pd_weight ..)
  · exact (fld_daL ..).trans (pd_weight ..)

omit [LayoutBounds] in
theorem level : G#.Level P# where
  static := static
  round := round
  ri := EmissionCurve.surface_R_mul_ri _
  gi := EmissionCurve.surface_g_mul_gi _
  invsq := norm_ne_zero_iff.mp (invsq_norm.trans_ne one_ne_zero)
  metric := by
    refine (congrArg (G#.invsq • ·) (EmissionCurve.surface_arclength s.flimsy)).trans ?_
    rw [show G#.invsq = algebraMap 𝓡 𝓒 ((EmissionCurve.c ^ 2)⁻¹) from rfl, algebraMap_smul,
      Algebra.smul_def, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ EmissionCurve.c_ne), map_one]
  free _ := horizontal _ _

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem Pin.far (p : Pin s) : p.dir ⊆ s.farDirs p.x := by
  unfold dir
  cases p.grade
  · exact Subset.refl _
  · exact Segment.coarse_in_far p.hx
  · exact Segment.coarse_cap.trans (Segment.coarse_in_far p.hx)

omit [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem stampBill (p : Pin s) {F : s.Ground} {f m} (h : EmissionCurve.Stamp F f m) :
    Bill p F (m p.x.1.2) := by
  apply JetBound.mono_set (h.jet p.hx)
  intro v hv
  have h' := (Segment.far_in_seam (s := s) p.hx (p.far hv)).2.1
  exact h'.trans (show ‖Dawn‖ / ‖B‖ ≤ EmissionCurve.span by trop [])

namespace Pin
variable (p : Pin s)

section

omit [Layout] [LayoutBounds]

theorem r : Bill p W#.R p.rad := stampBill p (EmissionCurve.stamp_R _)
theorem nr : Bill p W#.nr 1 := stampBill p (EmissionCurve.stamp_nr _)
theorem nz : Bill p W#.nz 1 := stampBill p (EmissionCurve.stamp_nz _)

end

omit [LayoutBounds] in
theorem ri : Bill p G#.ri p.rad⁻¹ := stampBill p (EmissionCurve.stamp_ri _)
omit [LayoutBounds] in
theorem gi : Bill p G#.gi 1 := stampBill p (EmissionCurve.stamp_gi _)

omit [Layout] [LayoutBounds] in
theorem g : Bill p (W#.g P#.dx 0) 1 := stampBill p (EmissionCurve.stamp_g _)

omit [FarApart] [Layout] [LayoutBounds] in
theorem span : p.rad ≤ EmissionCurve.span := EmissionCurve.r_le _

section

omit [Layout] [LayoutBounds]

theorem sharp_r : Bill p (P#.dx W#.R) (p.rad / EmissionCurve.span) :=
  stampBill p (EmissionCurve.stamp_R _).dz

theorem dx_r : Bill p (P#.dx W#.R) 1 :=
  p.sharp_r.mono ((div_le_one EmissionCurve.span_pos').mpr p.span)

theorem dx_z : Bill p (P#.dx W#.Z) 1 :=
  (stampBill p (EmissionCurve.stamp_Z _).dz).mono (div_self EmissionCurve.span_pos'.ne').le

theorem dd_r : Bill p (P#.dx (P#.dx W#.R)) (scalePowerNorm (-0.80)) :=
  (stampBill p (EmissionCurve.stamp_R _).dz.dz).mono (by trop [p.span])

theorem dd_z : Bill p (P#.dx (P#.dx W#.Z)) (scalePowerNorm (-0.80)) :=
  (stampBill p (EmissionCurve.stamp_Z _).dz.dz).mono (by trop [])

theorem dx_nr : Bill p (P#.dx W#.nr) 1 :=
  (stampBill p (EmissionCurve.stamp_nr _).dz).mono (by trop [])

theorem dx_nz : Bill p (P#.dx W#.nz) 1 :=
  (stampBill p (EmissionCurve.stamp_nz _).dz).mono (by trop [])

theorem slope : Bill p (W#.gSlope P#.dx) 1 :=
  ((p.nr.mul p.dx_nz).sub (p.nz.mul p.dx_nr)).mono (by simp)

private theorem q : Bill p (W#.q P#.dx) p.rad :=
  (((p.nr.mul p.g).add (p.r.mul p.slope)).smul _).mono (by trop [p.facts])

private theorem c : Bill p (W#.c P#.dx) 1 :=
  ((p.nr.mul p.slope).smul _).mono (by trop [])

end

section

omit [LayoutBounds]

theorem b : Bill p G#.b p.rad⁻¹ := (p.ri.mul p.gi).mono (mul_one _).le

theorem quad : Bill p (G#.Q P#) 1 := (p.b.mul p.q).mono (by trop [p.facts])

theorem cube : Bill p (G#.C P#) 1 := (p.b.mul p.c).mono (by trop [p.facts])

end

omit [Layout] [LayoutBounds] in
theorem area {h : s.Ground} {m} (hf : Bill p h m) (hm : m ≤ 1) :
    Bill p (W#.area P#.dx h) (p.rad * m) := by
  rw [Wall.area_cubic, Wall.jac, Wall.r, zero_mul, add_zero]
  have z := ((p.r.mul p.g).mul hf).add (p.q.mul (hf.pow 2))
  exact (z.add (p.c.mul (hf.pow 3))).mono (by trop [p.facts, hf.nonneg, hm])

end Pin

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem ceiling (g : Grade) {f : s.Ground} {m}
    (h : ∀ p : Pin s, p.grade = g → Bill p f m) : ‖f‖ ≤ m :=
  TrigonometricField.norm_le fun x hx => (h ⟨x, hx, g⟩ rfl).jet.norm

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem ceilingL (g : Grade) {f : s.Bulk} {m}
    (h : ∀ p : Pin s, p.grade = g → Bill p f m) : ‖f‖ ≤ m := by
  obtain ⟨x, hx⟩ := s.flimsy.nonempty
  exact (Segment.bulk_bound (h ⟨x, hx, g⟩ rfl).nonneg).mpr fun b i _ hy =>
    ((h ⟨_, hy.1.1, g⟩ rfl).lane b i hy.1.2 hy.2).norm

omit [LayoutBounds] in
theorem shape : G#.Shape P# :=
  ⟨level, ceiling .weak (fun p _ => p.quad), ceiling .weak (fun p _ => p.cube),
    ceilingL .weak (fun p _ => p.quad.lift), ceilingL .weak (fun p _ => p.cube.lift)⟩

namespace Pin
variable (p : Pin s)

-- Any weight has no horizontal variation; the full jets therefore
-- see only the tile cost. This also applies to the free transport.
omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem of_weight {a m} (h : ‖s.weight a‖ ≤ m) : Bill p (s.weight a) m := by
  intro b i y hy q hq
  have w := (strip_norm_le (s.weight a) b i).trans h
  rw [Segment.weight, Segment.weigh, ContinuousLinearMap.comp_apply] at w ⊢
  rw [TrigonometricField.norm_snd] at w
  have z := (PositiveOrderJetBound.id (x := ((p.x, y), q)) (p.lane p.zero) (Subset.refl _)).snd
  exact TrigonometricField.jet_pull ⟨⟨p.hx, hy⟩, hq⟩ z ((TrigonometricField.jet _ hq).mono w)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem weight {a : Cord} (ha : a.Valid) : Bill p (s.weight a) (scalePowerNorm (-1)) := by
  refine p.of_weight ((Segment.bulk_bound (by trop [])).mpr fun b i x hx => ?_)
  rw [s.weight_apply _ _ _ hx]
  exact ((a b i).norm_apply_le _).trans (ha.small b i)

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem cruise : Bill p s.cruise ‖P‖ := p.of_weight Segment.cruise_norm

end Pin

/-!
## Inertial estimates for a mild end evolution

Charge the inertia and pressure source on a single test pin. This applies
both to recovered trial stories (within an iteration box), and to given
cylinder evolutions after controlling density by a transportation
argument. We don't use vacuum here; the momentum source terms are
estimated conditional on the pressure gradients being within budget.
-/

section
variable {p : Pin s} {S : s.Tale} {a : Cord}

abbrev tanVec (S : s.Tale) := P#.tangent G#.wall S.film.h S.thread
abbrev angular (S : s.Tale) := (tanVec S).a
abbrev dirVec (S : s.Tale) := P#.direction G#.wall S.film.h S.thread
abbrev force (a : Cord) (S : s.Tale) := G#.force P# (s.weight a) S

/-- Geometry of a thread close to the reference circle.
No estimate yet on the branch of inverse thread length. -/
structure Tight (p : Pin s) (S : s.Tale) : Prop where
  height : Bill p S.film.h (cost (-0.5))
  wx : Bill p S.thread.wx (cost (-0.2))
  wa : Bill p (S.thread.wa - 1) (cost (-0.2))
  wq : S.thread.wq = 0

/-- Mild flow regime, no kinematic assumption. -/
structure Mild (p : Pin s) (a : Cord) (S : s.Tale) : Prop where
  cord : a.Valid
  low : s.Low S
  dry : S.film.w = 0
  wq : S.thread.wq = 0
  height : Bill p S.film.h 1
  w : Bill p (G#.read P# S).w (cost 0.003 / p.time)
  v : Bill p S.film.v (cost 0.003 / p.time / p.rad)
  wx : Bill p S.thread.wx (cost 0.01)
  wa : Bill p S.thread.wa (cost 0.01)
  k : Bill p S.thread.k (cost 10 / p.rad)

variable [PagesTheory]

namespace Bill

variable {m : ℝ}

section

omit [PagesTheory] [LayoutBounds]

theorem dr (h : Bill p S.film.h m) : Bill p (G#.dr P# S) m :=
  (h.mul p.nr.lift).mono (mul_one _).le

theorem dz (h : Bill p S.film.h m) : Bill p (G#.dz P# S) m :=
  (h.mul p.nz.lift).mono (mul_one _).le

theorem radius (h : Bill p S.film.h 1) : Bill p (G#.r P# S) p.rad :=
  (p.r.lift.add h.dr).mono (max_le le_rfl p.facts.1)

end

omit [Layout] [LayoutBounds] in
private theorem transversal {x y}
    (hx : Bill p S.thread.wx x) (ha : Bill p S.thread.wa y) (wq : S.thread.wq = 0)
    {b : s.Ground} (h : Bill p (P#.dx b) 1) (da : P#.da b = 0) {d} (hd : Bill p d m)
    (hm : m ≤ 1) :
    Bill p (P#.along S.thread (P#.lift b + d)) (max x (y * m) * cost 0.002) := by
  rw [Page.along, wq, zero_mul, add_zero, map_add, map_add, P#.dxL_lift, P#.daL_lift,
    da, map_zero, zero_add]
  exact ((hx.mul (h.lift.add hd.dxL)).add (ha.mul hd.daL)).mono
    (by trop [p.facts, hx.nonneg, ha.nonneg, hd.nonneg, hm])

end Bill

namespace Tight

variable (h : Tight p S)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem wa_unit : Bill p S.thread.wa 1 := h.wa.unit (by trop [])

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem unit : Bill p S.film.h 1 := h.height.mono (by trop [])

omit [LayoutBounds] in
theorem r : Bill p (tanVec S).r (cost (-0.19)) :=
  (h.wx.transversal h.wa_unit h.wq p.dx_r da_R h.height.dr (by trop [])).mono (by trop [])

omit [LayoutBounds] in
theorem z : Bill p (tanVec S).z (cost (-0.19)) :=
  (h.wx.transversal h.wa_unit h.wq p.dx_z da_Z h.height.dz (by trop [])).mono (by trop [])

omit [PagesTheory] [LayoutBounds] in
theorem angular_bill : Bill p (angular S) p.rad :=
  (h.unit.radius.mul h.wa_unit).mono (mul_one _).le

omit [PagesTheory] [LayoutBounds] in
theorem error : Bill p (angular S - G#.R P#) (p.rad * cost (-0.2)) := by
  change Bill p ((G#.R P# + G#.dr P# S) * _ - _) _
  rw [add_mul, add_sub_right_comm, ← mul_one (G#.R P#), mul_assoc, one_mul, ← mul_sub]
  exact ((p.r.lift.mul h.wa).add (h.height.dr.mul h.wa_unit)).mono (by trop [p.facts])

omit [LayoutBounds] in
theorem tilt : Bill p (G#.tilt P# S - 1) (cost (-0.1)) := by
  rw [Reel.tilt_sub level]
  have e := (h.angular_bill.add p.r.lift).mul h.error
  exact ((p.ri.lift.pow 2).mul (((h.r.pow 2).add (h.z.pow 2)).add e)).mono (by trop [p.facts])

end Tight

namespace Mild
variable (h : Mild p a S)
include h

/-! ## Tension -/

section

omit [LayoutBounds]

private theorem r : Bill p (tanVec S).r (cost 0.02) :=
  (h.wx.transversal h.wa h.wq p.dx_r da_R h.height.dr le_rfl).mono (by trop [])

private theorem z : Bill p (tanVec S).z (cost 0.02) :=
  (h.wx.transversal h.wa h.wq p.dx_z da_Z h.height.dz le_rfl).mono (by trop [])

private theorem dir_r : Bill p (dirVec S).r (cost 11) := (h.k.mul h.r).mono (by trop [p.facts])
private theorem dir_z : Bill p (dirVec S).z (cost 11) := (h.k.mul h.z).mono (by trop [p.facts])

end

omit [PagesTheory] [LayoutBounds] in
private theorem dir_a : Bill p (dirVec S).a (cost 11) :=
  (h.k.mul (h.height.radius.mul h.wa)).mono (by trop [p.facts])

omit [LayoutBounds] [PagesTheory] in
private theorem along {f} (hf : Bill p f (cost 11)) :
    Bill p (P#.along S.thread f) (cost 12) := by
  rw [Page.along, h.wq, zero_mul, add_zero]
  exact ((h.wx.mul hf.dxL).add (h.wa.mul hf.daL)).mono (by trop [p.facts])

section

omit [LayoutBounds]

theorem force_r : Bill p (force a S).r (scalePowerNorm (-0.9)) :=
  ((p.weight h.cord).mul ((h.along h.dir_r).sub (h.dir_a.mul h.wa))).mono (by trop [])

theorem force_z : Bill p (force a S).z (scalePowerNorm (-0.9)) :=
  ((p.weight h.cord).mul (h.along h.dir_z)).mono (by trop [])

theorem force_a : Bill p (force a S).a (scalePowerNorm (-0.9)) :=
  ((p.weight h.cord).mul ((h.along h.dir_a).add (h.dir_r.mul h.wa))).mono (by trop [])

end

/-! ## Inertia -/

omit [PagesTheory] in
theorem u : Bill p S.film.u (cost 0.003) := by
  rw [← sub_add_cancel S.film.u s.cruise]
  exact (h.w.add p.cruise).mono (by trop [p.facts])

abbrev reach (p : Pin s) := cost 0.006 / p.time

omit [PagesTheory] in
theorem material {f m} (hf : Bill p f m) :
    Bill p (P#.D S.film f) (m * reach p) := by
  rw [Page.D, h.dry, zero_mul, add_zero]
  exact ((hf.dtL.add (h.u.mul hf.dxL)).add (h.v.mul hf.daL)).mono (by trop [p.facts, hf.nonneg])

abbrev rough (p : Pin s) := cost 0.02 / p.time ^ 2

omit [PagesTheory] [LayoutBounds] in
theorem centrifugal :
    Bill p (G#.r P# S * S.film.v ^ 2) (rough p / p.rad) :=
  (h.height.radius.mul (h.v.pow 2)).mono (by trop [p.facts])

omit [PagesTheory] in
private theorem ar : Bill p (G#.ar P# S) (rough p) :=
  ((h.material (h.material h.height.dr)).sub h.centrifugal).mono (by trop [p.facts])

omit [PagesTheory] in
private theorem az : Bill p (G#.az P# S) (rough p) :=
  (h.material (h.material h.height.dz)).mono (by trop [p.facts])

abbrev inert (a : Cord) (S : s.Tale) := G#.inert P# (s.weight a) S

theorem inert_r : Bill p (inert a S).r (rough p) := by
  rw [inert, Reel.inert_r h.dry level]
  have t := (p.dd_r.lift.mul (h.u.pow 2)).add (p.dx_r.lift.mul (h.material h.w))
  exact (t.add (h.ar.sub h.force_r)).mono (by trop [p.facts])

theorem inert_z : Bill p (inert a S).z (rough p) := by
  rw [inert, Reel.inert_z h.dry level]
  have t := (p.dd_z.lift.mul (h.u.pow 2)).add (p.dx_z.lift.mul (h.material h.w))
  exact (t.add (h.az.sub h.force_z)).mono (by trop [p.facts])

omit [PagesTheory] [LayoutBounds] in
theorem jacInv : Bill p (G#.jacInv P# S.film.h) p.rad⁻¹ := by
  have d : Bill p (1 + G#.delta P# S.film.h) 1 := by
    have q := (Bill.two.mul p.quad.lift).mul h.height
    have c := (Bill.three.mul p.cube.lift).mul (h.height.pow 2)
    exact (Bill.one.add (q.add c)).mono (by simp)
  refine (p.b.lift.mul (d.inverse ?_)).mono (mul_one _).le
  rw [add_sub_cancel_left]
  exact Reel.delta_small shape (h.low.bulk.trans (by trop []))

/-- Pressure primitive increment is cheap. -/
theorem source {m} (mass : Bill p S.film.m m) :
    Bill p (G#.source P# (s.weight a) S) (m * cost 0.02) :=
  let normal := (p.nr.lift.mul h.inert_r).add (p.nz.lift.mul h.inert_z)
  ((mass.neg.mul normal).mul h.jacInv).mono (by trop [p.facts, mass.nonneg])

/-! ## Momentum drives

Here assume also a small height, and bounds on pressure gradients. -/

variable (hh : Bill p S.film.h (cost (-0.5)))

include hh

abbrev sharp (p : Pin s) := cost (-0.46) / p.time ^ 2

/-- Centrifugal term doesn't hurt even with rough velocity: it gains
inverse radius, and radial slope gains radius/span. -/
private theorem radial :
    Bill p (P#.lift (P#.dx W#.R) * (G#.ar P# S - (force a S).r)) (sharp p) := by
  rw [Reel.ar, mul_sub, mul_sub]
  exact (((p.dx_r.lift.mul (h.material (h.material hh.dr))).sub
    (p.sharp_r.lift.mul h.centrifugal)).sub (p.dx_r.lift.mul h.force_r)).mono
    (by trop [p.facts])

theorem kick (hp : Bill p (P#.dxL S.film.p) (sharp p)) :
    Bill p (G#.kick P# (s.weight a) S) (sharp p) := by
  have az : Bill p (G#.az P# S) (sharp p) :=
    (h.material (h.material hh.dz)).mono (by trop [p.facts])
  have lead := (hp.add (h.radial hh)).add (p.dx_z.lift.mul (az.sub h.force_z))
  have z := (lead.add (hh.dr.dxL.mul h.inert_r)).add (hh.dz.dxL.mul h.inert_z)
  exact (z.smul G#.invsq).neg.mono (by rw [invsq_norm]; trop [p.facts])

theorem turn (hp : Bill p (P#.daL S.film.p) (sharp p * p.rad)) :
    Bill p (G#.turn P# (s.weight a) S) (sharp p * p.rad) := by
  have err := h.material (((h.height.radius.add p.r.lift).mul hh.dr).mul h.v)
  have eqn := (hp.add (hh.dr.daL.mul h.inert_r)).add (hh.dz.daL.mul h.inert_z)
  exact ((eqn.neg.sub err).add (h.height.radius.mul h.force_a)).mono (by trop [p.facts])

end Mild
end

/-!
## Trial states and the solver box

Two boxes: with coarser, respectively sharper derivative rates.
Reconstruction on either box is exact and in the mild-flow regime.
-/

abbrev State (s : Segment) := Spool s.Ground s.Bulk

/-- State budget on one pin, possibly discounted by a factor `d`.
Key normalizations:

* density stays tiny on this part of the torus;
* heights are small;
* both meridional velocity error and angular momentum have a
  tide (time) gain; angular momentum also carries one factor of
  radius (so azimuthal speed also has the tide gain);
* the string tangent stays close to its reference (angular). -/
structure Fits (p : Pin s) (y : State s) (d : ℝ) : Prop where
  H : Bill p y.H (d * cost (-0.5))
  w : Bill p y.w (d * (cost (-0.4) / p.time))
  ell : Bill p y.ell (d * (cost (-0.4) / p.time * p.rad))
  m : Bill p y.m (d * scalePowerNorm (-2))
  X : Bill p y.X (d * cost (-0.2))
  A : Bill p y.A (d * cost (-0.2))

abbrev Occupies (g : Grade) (y : State s) (d : ℝ) :=
  ∀ p : Pin s, p.grade = g → Fits p y d

abbrev box (s : Segment) (g : Grade) : Set (State s) :=
  {y | Occupies g y 1}

variable {p : Pin s} {y y' : State s} {d d' : ℝ}

def scale (c : s.Ground) (y : State s) := y.via (c * ·) (P#.lift c * ·)

namespace Fits

omit [Layout] [LayoutBounds] in
theorem zero (hd : 0 ≤ d) : Fits p 0 d := by
  constructor <;> exact Bill.zero.mono (mul_nonneg hd (by trop [p.facts]))

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem add (h : Fits p y d) (k : Fits p y' d) : Fits p (y + y') d :=
  ⟨h.H.add' k.H, h.w.add' k.w, h.ell.add' k.ell, h.m.add' k.m, h.X.add' k.X, h.A.add' k.A⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem sub (h : Fits p y d) (k : Fits p y' d) : Fits p (y - y') d := by
  rw [sub_eq_add_neg]
  exact h.add ⟨k.H.neg, k.w.neg, k.ell.neg, k.m.neg, k.X.neg, k.A.neg⟩

omit [Layout] [LayoutBounds] in
theorem mono (h : Fits p y d) (hd : d ≤ d') : Fits p y d' := by
  refine ⟨h.H.mono ?_, h.w.mono ?_, h.ell.mono ?_, h.m.mono ?_, h.X.mono ?_, h.A.mono ?_⟩
  all_goals exact mul_le_mul_of_nonneg_right hd (by trop [p.facts])

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem scale_one {c} (h : Fits p y d) (hc : Bill p c 1) :
    Fits p (scale c y) d :=
  let j := hc.lift
  ⟨hc.act h.H, j.act h.w, j.act h.ell, j.act h.m, j.act h.X, j.act h.A⟩

theorem smul (h : Fits p y d) (r : 𝓡) : Fits p (r • y) (‖r‖ * d) :=
  ⟨h.H.rsmul r, h.w.rsmul r, h.ell.rsmul r, h.m.rsmul r, h.X.rsmul r, h.A.rsmul r⟩

theorem via (h : Fits p y d) {r} (hr : r ∈ nhds p.x) (e : P#.SpoolEq r y' y) :
    Fits p y' d :=
  ⟨h.H.via hr e.H,
   h.w.viaL hr e.w,
   h.ell.viaL hr e.ell,
   h.m.viaL hr e.m,
   h.X.viaL hr e.X,
   h.A.viaL hr e.A⟩

end

end Fits

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Fits
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.fits_iff

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem Fits.closed : IsClosed {y | Fits p y d} := by
  simp only [fits_iff, ofPred_and]
  refine IsClosed.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_))))
  · exact (Bill.closed (p := p) _).preimage continuous_fst.fst
  · exact (Bill.closed (p := p) _).preimage continuous_fst.snd.fst
  · exact (Bill.closed (p := p) _).preimage continuous_fst.snd.snd
  · exact (Bill.closed (p := p) _).preimage continuous_snd.fst
  · exact (Bill.closed (p := p) _).preimage continuous_snd.snd.fst
  · exact (Bill.closed (p := p) _).preimage continuous_snd.snd.snd

variable {g : Grade}

omit [Layout] [LayoutBounds] in
private theorem Occupies.bound (h : Occupies g y 1) : ‖y‖ ≤ scalePowerNorm 2 := by
  change max (max ‖y.H‖ (max ‖y.w‖ ‖y.ell‖)) (max ‖y.m‖ (max ‖y.X‖ ‖y.A‖)) ≤ _
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ (max_le ?_ ?_))
  · exact ceiling g fun p hp => (h p hp).H.mono (by trop [p.facts])
  · exact ceilingL g fun p hp => (h p hp).w.mono (by trop [p.facts])
  · exact ceilingL g fun p hp => (h p hp).ell.mono (by trop [p.facts])
  · exact ceilingL g fun p hp => (h p hp).m.mono (by trop [p.facts])
  · exact ceilingL g fun p hp => (h p hp).X.mono (by trop [p.facts])
  · exact ceilingL g fun p hp => (h p hp).A.mono (by trop [p.facts])

omit [Layout] [LayoutBounds] in
theorem isBox (s) (g) : IsBox (box s g) where
  zero _ _ := Fits.zero zero_le_one
  add _ _ h k p hp := (h p hp).add (k p hp)
  smul _ _ ha h p hp := ((h p hp).smul _).mono ((mul_one _).trans_le ha)
  isClosed := closedAll fun _ => closedAll fun _ => Fits.closed
  isBounded := (Metric.isBounded_closedBall (x := 0) (r := scalePowerNorm 2)).subset fun _ h =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact Occupies.bound h)

/-! ## Reconstruction -/

variable [PagesTheory]

abbrev sinks := cost (-0.5)

omit [Scale] [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem sinks_reach : sinks < Column.reach := by trop []
omit [Scale] [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem sinks_one : sinks < 1 := by trop []

namespace Bill

omit [PagesTheory] [LayoutBounds] in
theorem lower {f m} (h : Bill p f m) (hm : m ≤ 1) (hf : ‖f‖ < 1) :
    Bill p (G#.lower P# f) m :=
  h.cubic p.quad.neg p.cube.neg hf
    ((norm_neg _).trans_le shape.Q) ((norm_neg _).trans_le shape.C) hm

omit [PagesTheory] [LayoutBounds] in
theorem lowerL {f m} (h : Bill p f m) (hm : m ≤ 1) (hf : ‖f‖ < 1) :
    Bill p (G#.lowerL P# f) m :=
  h.cubic p.quad.lift.neg p.cube.lift.neg hf
    ((norm_neg _).trans_le shape.lQ) ((norm_neg _).trans_le shape.lC) hm

end Bill

namespace Fits
variable (h : Fits p y 1)
include h

section

omit [PagesTheory] [LayoutBounds]

private theorem inside : Bill p (G#.baseIn y) sinks :=
  (p.gi.mul h.H).mono (by trop [])

private theorem outside : Bill p (G#.baseOut P# y) sinks :=
  (h.inside.add (p.b.mul h.m.total)).mono (by trop [p.facts])

private theorem film : Bill p (G#.baseLayer P# y) sinks :=
  (h.inside.lift.add (p.b.lift.mul h.m.mount)).mono (by trop [p.facts])

end

end Fits

omit [PagesTheory] [LayoutBounds] in
theorem small (h : Occupies g y 1) : G#.Small P# y where
  inner := (ceiling g (fun _ e => (h _ e).inside)).trans_lt sinks_one
  outer := (ceiling g (fun _ e => (h _ e).outside)).trans_lt sinks_one
  layer := (ceilingL g (fun _ e => (h _ e).film)).trans_lt sinks_one

abbrev Haze (s : Segment) := Air (Cloud s)

def restore (a : Cord) (v : Haze s) (y : State s) : s.Tale :=
  G#.recover P# (s.weight a) (G#.pressure P# J# v) y

/-- Record of an instantaneous recovery from a state within budget.
We show such recovery is exact and in the mild regime. No vacuum
bounds required yet (no estimates yet for the pressure, only for
its through-film increment). -/
structure Placed (a : Cord) (v : Haze s) (g : Grade) (y : State s) (S : s.Tale) : Prop where
  cord : a.Valid
  fits : Occupies g y 1
  built : G#.Built P# (s.weight a) (G#.pressure P# J# v) y S

variable {a : Cord} {v : Haze s} {S : s.Tale}

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem placed (ha : a.Valid) (h : Occupies g y 1) : Placed a v g y (restore a v y) :=
  ⟨ha, h, G#.built ..⟩

namespace Placed
variable (h : Placed a v g y S)
include h

section

omit [PagesTheory] [LayoutBounds]

theorem height (hp : p.grade = g) (i) : Bill p (S.rim i).h sinks := by
  cases i
  · change Bill p S.inner.h _
    rw [h.built.inner]
    exact (h.fits p hp).inside.lower sinks_one.le (small h.fits).inner
  · change Bill p S.outer.h _
    rw [h.built.outer]
    exact (h.fits p hp).outside.lower sinks_one.le (small h.fits).outer

theorem tight (hp : p.grade = g) : Tight p S where
  height := by
    rw [h.built.h]
    exact (h.fits p hp).film.lowerL sinks_one.le (small h.fits).layer
  wx := by
    rw [h.built.wx]
    exact (h.fits p hp).X.mono (one_mul _).le
  wa := by
    rw [h.built.wa, add_sub_cancel_right]
    exact (h.fits p hp).A.mono (one_mul _).le
  wq := h.built.wq

theorem low : s.Low S where
  bulk := (ceilingL g fun _ e => (h.tight e).height).trans_lt sinks_reach
  rim i := (ceiling g fun _ e => h.height e i).trans_lt sinks_reach

end

section

omit [LayoutBounds]

theorem tilt : ‖G#.tilt P# S - 1‖ < 1 :=
  (ceilingL g fun _ e => (h.tight e).tilt).trans_lt (by trop [])

private theorem valid :
    G#.Ready P# (s.weight a) P#.dom S ∧ G#.Branch P# P#.dom S ∧ G#.read P# S = y :=
  h.built.valid shape (small h.fits) h.tilt

theorem ready : G#.Ready P# (s.weight a) P#.dom S := h.valid.1

theorem branch : G#.Branch P# P#.dom S := h.valid.2.1

theorem read : G#.read P# S = y := h.valid.2.2

end

variable (hp : p.grade = g)
include hp

omit [LayoutBounds] in
theorem holds : Fits p (G#.read P# S) 1 := h.read.symm ▸ h.fits p hp

omit [LayoutBounds] in
theorem k_err : Bill p (G#.R P# * S.thread.k - 1) (cost (-0.1)) := by
  rw [h.built.Rk level]
  have e : cost (-0.1) ≤ 1 := by trop []
  exact ((h.tight hp).tilt.delta_inv h.tilt e).sqrt
    ((norm_inverse_sub_one_le h.tilt).trans_lt h.tilt) e

omit [PagesTheory] [LayoutBounds] in
theorem vel : Bill p S.film.v (cost (-0.4) / p.time / p.rad) := by
  rw [h.built.v]
  exact ((p.ri.lift.pow 2).mul (h.fits p hp).ell).mono (by trop [p.facts])

omit [LayoutBounds] in
theorem mild : Mild p a S where
  cord := h.cord
  low := h.low
  dry := h.built.w
  wq := h.built.wq
  height := (h.tight hp).unit
  w := (h.holds hp).w.mono (by trop [p.facts])
  v := (h.vel hp).mono (by trop [p.facts])
  wx := (h.tight hp).wx.mono (by trop [])
  wa := (h.tight hp).wa_unit.mono (by trop [])
  k := by
    rw [← one_mul S.thread.k, ← Reel.R_mul level, mul_comm (G#.R P#), mul_assoc]
    exact (p.ri.lift.mul ((h.k_err hp).unit (by trop []))).mono (by trop [p.facts])

omit [LayoutBounds] in
theorem dens : Bill p S.film.m (scalePowerNorm (-2)) := (h.holds hp).m.mono (one_mul _).le

theorem source : Bill p (G#.source P# (s.weight a) S) (scalePowerNorm (-1.5)) :=
  ((h.mild hp).source (h.dens hp)).mono (by trop [])

omit [LayoutBounds] in
private theorem conv {f m} (hf : Bill p f m) :
    Bill p (G#.conv P# S f) (m * (cost (-0.39) / p.time)) :=
  (((h.holds hp).w.mul hf.dxL).add ((h.vel hp).mul hf.daL)).mono (by trop [p.facts, hf.nonneg])

/-- Discount achieved, given pressure and flux bounds. -/
theorem drive (px : Bill p (P#.dxL S.film.p) (Mild.sharp p))
    (pa : Bill p (P#.daL S.film.p) (Mild.sharp p * p.rad))
    {F} (flux : Bill p F (p.rad * cost (-1.6))) :
    Fits p (G#.drive P# (s.weight a) S F) (cost (-0.01) / p.time) := by
  have m := h.mild hp
  have t := h.tight hp
  have u := h.holds hp
  have v := h.vel hp
  constructor
  · exact (p.ri.mul flux).mono (by trop [p.facts])
  · rw [Reel.drive_w m.dry level]
    exact ((m.kick t.height px).sub (h.conv hp u.w)).mono (by trop [p.facts])
  · rw [Reel.drive_ell m.dry level]
    exact ((m.turn t.height pa).sub (h.conv hp u.ell)).mono (by trop [p.facts])
  · rw [Reel.drive_m m.dry level]
    exact ((u.m.mul u.w).dxL.add (u.m.mul v).daL).neg.mono (by trop [p.facts])
  · rw [Reel.drive_X m.dry level m.wq]
    exact (((t.wx.mul u.w.dxL).add (t.wa_unit.mul u.w.daL)).sub (h.conv hp u.X)).mono
      (by trop [p.facts])
  · rw [Reel.drive_A m.dry m.wq]
    exact (((t.wx.mul v.dxL).add (t.wa_unit.mul v.daL)).sub (h.conv hp u.A)).mono
      (by trop [p.facts])

end Placed

omit [PagesTheory] in
theorem Bill.along {f m} (h : Bill p f m) :
    Bill p (G#.along P# f) (m * (cost 0.003 / p.time)) :=
  (h.dtL.add (p.cruise.mul h.dxL)).mono (by trop [p.facts, h.nonneg])

omit [PagesTheory] in
/-- Starting state is read from the frozen seed; flow applied there
already fits because of the extra slack. -/
theorem Fits.flow (h : Fits p y (cost (-0.1))) :
    Fits p (G#.flow P# y) (cost (-0.01) / p.time) :=
  ⟨h.H.dt.mono (by trop [p.facts]),
   h.w.along.mono (by trop [p.facts]),
   h.ell.along.mono (by trop [p.facts]),
   h.m.along.mono (by trop [p.facts]),
   h.X.along.mono (by trop [p.facts]),
   h.A.along.mono (by trop [p.facts])⟩

end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
