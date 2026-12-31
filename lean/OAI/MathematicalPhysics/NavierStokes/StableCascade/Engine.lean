module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FuseFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Duty
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House

/-!
# Minus engine

Resources at a raw index; the actual solver; causality; geometry of
the seams; cargo fee algebra.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity.Chamber
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Donation markers

Position the markers on centers of all slots in the intermediate
board for packet assembly/extraction through the minus chamber.
This is done independently of the chamber programs.
The markers alone do not expose their indexing;
`Entered` is held as a further certificate for use when linking
the hardware-indexed measurements to the solver.

-/

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField PhysicalCascade

namespace Studio

variable {d : Dim} (T : Studio d)

abbrev rangeR := T.x.h T.x.Ei * T.x.N ^ (0.11 : ℝ)

abbrev mark (z : T.Pad) : Mark where
  c := T.mid z
  r := T.rangeR
  R := 2 * T.rangeR

open Set Metric Packet LocalizedVorticity.Bridge

open Classical in
def lot : Finset Mark := Finset.univ.image T.mark

lemma member {b} : b ∈ T.lot ↔ ∃ j, T.mark j = b := by
  classical
  simp [lot]

private lemma close (z : T.Pad) : dist (T.mark z).c T.x.recipient ≤ 2 * T.x.W :=
  Slip.mid_dist (by change 0 < T.x.g T.x.Ei; weave) z

private lemma positive : 0 < T.rangeR := by weave

variable [T.x.Tuned]

private lemma gap {z z' : T.Pad} (hne : z ≠ z') :
    2 * T.rangeR + 2 * T.rangeR < dist (T.mark z).c (T.mark z').c :=
  (show 2 * _ + 2 * _ < T.x.g T.x.Ei from by weave).trans_le (Slip.mid_sep hne)

private lemma inject : Function.Injective T.mark := by
  intro z z' h
  by_contra hne
  have hpos := T.positive
  exact (not_lt_of_ge (by rw [h, dist_self]; positivity)) (T.gap hne)

private lemma band (z : T.Pad) :
    (T.mark z).band ⊆ closedBall T.x.recipient (0.19 * T.x.gift) := by
  apply closedBall_subset_closedBall'
  weave [T.close z]

private lemma safe (z : T.Pad) :
    Disjoint (T.mark z).cover
      (closedBall T.x.subreserve (0.009 * T.x.gift)) := by
  apply closedBall_disjoint_closedBall
  apply lt_of_add_lt_add_left (a := dist T.x.recipient (T.mark z).c)
  apply lt_of_lt_of_le _ (dist_triangle ..)
  rw [dist_comm _ T.x.subreserve, Root.reserve_dist, Root.reserve_width, dist_comm]
  weave [T.close z]

end Studio

class Entered [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Markers] : Prop where
  receipt (i) : donors i = (Studio.current i).lot

theorem markers :
    WStep (Root.TunedTable Width Rental Roster Fleet) (Markers Entered : Outfitted) := by
  filter_upwards
  intros
  let m : Markers := ⟨fun i => (Studio.current i).lot⟩
  refine ⟨m, ⟨fun _ => rfl⟩, ⟨?_⟩⟩
  filter_upwards [Root.TunedTable.tuned] with i hi
  let T := Studio.current i
  constructor
  · intro b hb
    obtain ⟨z, rfl⟩ := T.member.mp hb
    constructor
    · weave []
    · exact mul_le_mul_of_nonneg_right (by norm_num) T.positive.le
    · weave []
  · intro a b ha hb hne
    obtain ⟨z, rfl⟩ := T.member.mp ha
    obtain ⟨z', rfl⟩ := T.member.mp hb
    exact Metric.closedBall_disjoint_closedBall (T.gap (ne_of_apply_ne _ hne))
  · intro b hb
    obtain ⟨z, rfl⟩ := T.member.mp hb
    exact T.band z
  · intro b hb
    obtain ⟨z, rfl⟩ := T.member.mp hb
    exact T.safe z

end StableCascade.MemoryGeometry

/-! ## Prices and layout fees -/

namespace StableCascade.Fuse

open Packet Set Metric Analysis.AsymptoticField
open scoped FastVector ContDiff

open MemoryGeometry CapsuleExposure Chamber PhysicalCascade

variable [Scale] [p : Params]

abbrev cap [Rental] (i : ℕ) := Rental.caps .late i
abbrev root (i : ℕ) := Root.system i
abbrev stage [Rental] [Width] [Roster] [MemoryGeometry.Fleet] (i : ℕ) := Studio.current i

section

variable [Rental]

/-- Back-end kits, through this chamber's depth. -/
class Stock (i : ℕ) : Prop where
  depth : 1000011 ≤ (cap i).depth
  fees : (cap i).Funds
  library : (cap i).Library
  scissors : (cap i).Scissors
  feedback : Feedback.Kit (cap i)
  deal : CavityDisplay.Table i

section
variable [Width] [Roster] [MemoryGeometry.Fleet] [Overture] [Halves]

/-- Layout pinned and anchor wind matches. -/
class Wound (i : ℕ) : Prop where
  booked : (stage i).manifest.Booked (root i)
  fixed : Fixed (stage i) (Halves.pair i)
  pre : EqOn (Overture.minus i).H (Halves.pair i).pre.H (Halves.pair i).pre.J
  post : EqOn (Overture.minus i).H (Halves.pair i).post.H (Halves.pair i).post.J

end

/-! ## Exponential prices over the reserve bank -/

variable {i : ℕ}

omit p [Rental] in
lemma cash_rpow (a b : ℝ) :
    scalePower a i ^ b = scalePower (a * b) i :=
  (Real.rpow_mul (Scale.pos i).le _ _).symm

lemma j_price (d) : (cap i).j d =
    Real.exp (scalePower (p.S 146 * (d / 1000000)) i) :=
  congrArg Real.exp (cash_rpow ..)

omit [Rental] in
lemma root_tuned (i) [Separated p] [Funded i] : (root i).Tuned := ⟨‹_›, ‹_›⟩

lemma Stock.depth_low [Stock i] : m ≤ (cap i).depth :=
  (by decide : m ≤ 1000011).trans Stock.depth

end

/-!
## The minus chamber algorithm

The algorithm always solves the literal equation of the actual
chamber, given its weather. There are no lookups into the model
or anchor solution after the chamber is booked.
-/

section

/-- A single uncut burn. -/
structure Cup (i : ℕ) where
  s : LocalizedVorticity.MotionSchedule
  b : Bell.raw i
  f : LocalizedVorticity.VF

variable {i : ℕ} [Rental]

namespace Cup

variable (P : Cup i)

abbrev extra (t : ℝ) : Flow := P.b t
abbrev e := weather P.b
abbrev traj := Duty.traj (cap i) P.s P.e P.f
abbrev whirl := Duty.whirl (cap i) P.s P.e P.f
abbrev drift := P.s.H + P.extra
abbrev velocity := induced (root i).L P.drift P.whirl

def span : CavityDisplay.Span where
  ν := fun _ => viscosity i
  σ := 1
  H := P.drift
  w := P.whirl
  v := P.velocity

def tank : Tank where
  q := P.span.q i
  q' := P.span.qdot i
  v := P.velocity

abbrev report : Fax.raw i := Duty.report (cap i) P.s P.e P.f

/-- End delivery in board units. -/
abbrev endLoad {ι} (A : LocalizedVorticity.Board ι) :=
  (cap i).delivery P.s A P.e P.f

end Cup

variable [Width] [Roster] [MemoryGeometry.Fleet] [Halves]

abbrev prelude (i : ℕ) := (Halves.pair i).pre
abbrev coda (i : ℕ) := (Halves.pair i).post

/-- Donation increment, pulled back to the pad. -/
def drop (f : Mark → Flow) (j : (stage i).Pad) : VF :=
  let d := (stage i).pad.port j
  fun x => complexify (f ((stage i).mark j)) (d.center + d.h • x)

/-- Edits in pad units. -/
abbrev allot (f : Mark → Flow) (j : (stage i).Pad) : VF :=
  ((stage i).pad.fee j)⁻¹ • drop f j

/-- The two takes with complex as well as real inputs. -/
structure Braze (i : ℕ) where
  e : Env
  ingress : (Width.table i).Port .late → VF
  grant : (stage i).Pad → VF

namespace Braze

variable (r : Braze i)

abbrev fuel := (stage i).ingress.weight (cap i) r.ingress

abbrev offered := (cap i).delivery (prelude i) (stage i).pad r.e r.fuel

/-- Vorticity packets after the edit. -/
def restart := r.offered + r.grant

abbrev charge := (stage i).pad.weight (cap i) r.restart

abbrev outLoad := (cap i).delivery (coda i) (stage i).exit r.e r.charge

abbrev early := Duty.traj (cap i) (prelude i) r.e r.fuel

abbrev late := Duty.traj (cap i) (coda i) r.e r.charge

end Braze

namespace Request

variable (r : Request i)

abbrev ingress := showWire ((arrive i).symm r.x)

abbrev grant := allot (i := i) r.add

abbrev braze : Braze i := ⟨weather r.b, r.ingress, r.grant⟩

/-- Into Minus. -/
def before : Cup i where
  s := prelude i
  b := r.b
  f := r.braze.fuel

def after : Cup i where
  s := coda i
  b := r.b
  f := r.braze.charge

def response : Reply i where
  tank
    | .pre => r.before.tank
    | .post => r.after.tank
  proxy := r.before.report + r.after.report
  y j := Pkt.serve m (radius .send i) (r.braze.outLoad j)

end Request

/-! A literal execution pin, retaining proxy and delivery bills. -/

abbrev Cup.SpanFee (P : Fuse.Cup i) :=
  P.span.Fee i P.s.a P.s.b (Duty.cost (root i) (high 946.5 i)) (cap i).proxyRad P.report

variable [Server] [Markers] [Overture]

structure Concrete (i : ℕ) : Prop where
  stock : Stock i
  layout : Wound i
  runs (r : Request i) : Server.reply r = r.response
  fees {r : Request i} {a} : r.Lit a →
    r.before.SpanFee ∧ r.after.SpanFee ∧ showWire r.response.y = r.braze.outLoad

class Embodied : Prop where
  good : Ev i, Concrete i

end

/-!
## Dependence on the past

Two requests need not activate in the same way, nor even (for
the first charge) have the same marker edit.
-/

section

variable [Rental] {i : ℕ}

namespace Cup

lemma determined {P Q : Cup i}
    (hs : P.s = Q.s) (hf : P.f = Q.f) {t} (ht : t ∈ P.s.I)
    (he : EqOn P.b Q.b (Iio t)) :
    P.tank.q t = Q.tank.q t ∧ P.traj t = Q.traj t := by
  have h : P.traj t = Q.traj t := by
    unfold traj
    rw [← hs, ← hf]
    refine chamber_congr_Ico (b := t) (fun _ _ => rfl) ?_ (eqOn_refl ..)
      (right_mem_Icc.mpr ht.1)
    intro z hz
    have e : P.e.w z = Q.e.w z := congrArg (fun f : StableCascade.Sol .. => complexify f) (he hz.2)
    simp only [LocalizedVorticity.MotionSchedule.drift, Pi.add_apply, e]
  exact ⟨congrArg (CavityDisplay.display i ∘ LocalizedVorticity.reVF) h, h⟩

end Cup

variable [Width] [Roster] [MemoryGeometry.Fleet] [Overture] [Halves] [Wound i]

namespace Request

lemma begins (r : Request i) : r.before.s.a = 0.02 :=
  (Wound.fixed (i := i)).begin.trans (by norm_num)

lemma split (r : Request i) : r.before.s.b = 0.027 := (Wound.fixed (i := i)).split
lemma edit (r : Request i) : r.after.s.a = 0.027 := (Wound.fixed (i := i)).edit
lemma finish (r : Request i) : r.after.s.b = 0.055 := (Wound.fixed (i := i)).finish

variable {r u : Request i}

lemma into (hx : r.x = u.x)
    {t} (ht : t ∈ Icc 0.02 0.027) (he : EqOn r.b u.b (Iio t)) :
    r.before.tank.q t = u.before.tank.q t ∧ r.before.traj t = u.before.traj t :=
  Cup.determined (P := r.before) (Q := u.before) rfl
    (congrArg (fun x => (stage i).ingress.weight (cap i) (showWire ((arrive i).symm x))) hx)
    (by rw [LocalizedVorticity.MotionSchedule.I, r.begins, r.split]; exact ht) he

lemma determined : Prefix r u r.response u.response := by
  intro k t ht hx he ha
  cases k with
  | pre => exact ⟨(into hx ht he).1, nofun⟩
  | post =>
    specialize ha rfl
    have offered : r.braze.offered = u.braze.offered := by
      have h := (into hx (t := r.before.s.b) (by rw [r.split]; norm_num)
        (he.mono (Iio_subset_Iio (r.split.le.trans ht.1)))).2
      exact congrArg ((stage i).pad.extract 2) h
    have grant : r.grant = u.grant := by
      unfold Request.grant
      rw [ha]
    have restart : r.braze.restart = u.braze.restart := congrArg₂ (· + ·) offered grant
    have pair := Cup.determined (P := r.after) (Q := u.after) rfl
      (congrArg ((stage i).pad.weight (cap i)) restart)
        (by rw [LocalizedVorticity.MotionSchedule.I, r.edit, r.finish]; exact ht) he
    refine ⟨pair.1, fun _ ht => ?_⟩
    have out : r.braze.outLoad = u.braze.outLoad := by
      have bend' : r.after.s.b = t := r.finish.trans ht.symm
      exact congrArg ((stage i).exit.extract 2)
        (show r.after.traj r.after.s.b = u.after.traj r.after.s.b from bend'.symm ▸ pair.2)
    exact funext fun j => congrArg (Pkt.serve _ _) (congrFun out j)

end Request
end

/-!
## Delivery and donation footprints

All boards for both halves fit the full Minus seat. For the second
half we also use the smaller after-seat within this region.
We check marker addresses of donors *before* invoking recovery or
performing any PDE computation.
-/

section Geometry
-- Uniform scale/booking context for the pointwise checks.

variable [Separated p] {i : ℕ} [Funded i]

abbrev home (i) := closedBall (0 : R3) (2 * (root i).ρ)

lemma recipient_small : ‖(root i).recipient‖ ≤ (root i).ρ / 8 := by
  rw [Root.recipient_norm]
  bank []

lemma after_home : (root i).afterSeat ⊆ home i := by
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  bank [recipient_small (i := i)]

lemma home_small : home i ⊆ closedBall 0 ((root i).L / 8) :=
  closedBall_subset_closedBall (by bank [])

omit [Separated p] [Funded i] in
lemma home_region : home i ⊆ closedBall 0 (region i) :=
  closedBall_subset_closedBall (by bank [])

lemma region_cabin : region i ≤ CavityDisplay.cabin i := by
  bank []

lemma home_cabin : home i ⊆ closedBall 0 (CavityDisplay.cabin i) :=
  home_region.trans (closedBall_subset_closedBall region_cabin)

variable [Rental]

lemma within {ι} {A : LocalizedVorticity.Board ι} (l : A.Loose (cap i))
    (c : ∀ j, ‖(A.port j).center‖ ≤ (root i).ρ) : A.Within (home i) := by
  intro j
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  bank [c j, l.h j, l.rad j]

variable [Width] [Roster] [MemoryGeometry.Fleet]

lemma mid_small (j : (stage i).Pad) : ‖(stage i).mid j‖ ≤ (root i).ρ := by
  refine (norm_triangle _ (root i).recipient).trans ?_
  have h : dist ((stage i).mid j) (root i).recipient ≤ 2 * (root i).W :=
    (stage i).close j
  bank [h, recipient_small (i := i)]

variable [Halves] [Overture] [Wound i]

lemma start_small (ph : ResponseSwitch.Phase) (j : (Width.table i).Port ph) :
    ‖(stage i).start ph j‖ ≤ (root i).ρ := by
  have := root_tuned i
  refine (norm_triangle _ (root i).recipient).trans ?_
  refine (add_le_add (Wound.booked.site ph j).range recipient_small).trans ?_
  bank []

lemma finish_small (j : (Width.table i).Port .late) :
    ‖(stage i).finish .late j‖ ≤ (root i).ρ := by
  have := root_tuned i
  let k := ((Width.table i).portCrew j).side
  have : (root i).Side k ((stage i).manifest.label .late j) :=
    Wound.booked.site .late j
  refine (norm_triangle _ _).trans ((add_le_add this.to
    ((norm_add_le ..).trans (add_le_add (root i).donor_norm ((root i).δ_norm k)))).trans ?_)
  bank []

omit [Halves] [Overture] [Wound i] in
lemma donor_band [Markers] [Entered] {b} (h : b ∈ donors i) :
    b.band ⊆ closedBall 0 (region i) := by
  rw [Entered.receipt, Studio.member] at h
  obtain ⟨j, rfl⟩ := h
  apply subset_trans _ home_region
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  bank [mid_small j]

omit [Separated p] [Funded i] in
lemma ingress_loose [Stock i] : (stage i).ingress.Loose (cap i) :=
  have : ((stage i).caps ResponseSwitch.Phase.late).Funds := Stock.fees (i := i)
  let a := (Wound.fixed (i := i)).afield
  (a.spent.1.sum a.cargo.1 a.spent.2 a.cargo.2).loose

lemma ingress_within [Stock i] : (stage i).ingress.Within (home i) := by
  refine within ingress_loose ?_
  rintro (j | j)
  · exact finish_small (.inl j)
  · exact finish_small (.inr j)

/-- Twice award radius accommodates both pad extraction and markers;
four times is allowed by second-stage shadow. -/
abbrev pads (i) := (stage i).pad.grow 4

omit [Separated p] [Funded i] in
lemma pads_loose : (pads i).Loose (cap i) :=
  Wound.fixed.afield.award.1.widen (by norm_num) (by norm_num)

lemma pads_within : (pads i).Within (home i) :=
  within pads_loose mid_small

abbrev exits (i) := (stage i).exit.grow 2

omit [Separated p] [Funded i] in
lemma exits_loose : (exits i).Loose (cap i) :=
  Wound.fixed.clear.1.widen (by norm_num) (by norm_num)

lemma exits_within : (exits i).Within (home i) := by
  refine within exits_loose ?_
  rintro (j | (j | j))
  · exact start_small .late (.inl j)
  · exact start_small .late (.inr j)
  · exact start_small .early j

end Geometry

/-! ## Cargo: indexing and fees -/

open Helm.Cargo CascadeTransport
variable {i : ℕ}

lemma wire_re {ι} {d} (x : ι → capsule d i) (j : ι) :
    LocalizedVorticity.reVF (showWire x j) = x j := LocalizedVorticity.reVF_complexify _

variable [Width]

lemma cargo_weight (j : (Width.table i).Cargo .late) :
    weight (root i) j.1 = dark (root i) :=
  ite_eq_right j.1.2.2

lemma direct_weight (j : (Width.table i).Port .early) :
    weight (root i) ((Width.table i).portCrew j) = dark (root i) := by
  apply ite_eq_right
  cases j with
  | inl => exact fun h => by cases h
  | inr j =>
    change ↑j.1 ≠ Crew.sign
    intro h
    exact (show Crew.carries .early .sign from h ▸ j.1.2.1)

variable [Rental] [Roster] [MemoryGeometry.Fleet]

lemma accepted_as (x : (SideQ .accept).raw i) :
    accepted i x = (Board.actual (stage i).ingress) (showWire ((arrive i).symm x)) := by
  unfold accepted arrive Board.actual
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [wire_re]
  cases j with
  | inl j =>
    rw [mul_left_comm]
    rfl
  | inr j =>
    rw [Dim.portCrew, cargo_weight]
    rfl

lemma sent_as (x : Outbox i) :
    sent i (depart i x).1 (depart i x).2 = (Board.actual (exits i)) (showWire x) := by
  rw [sent, depart_apply]
  unfold outbound Board.actual
  simp_rw [wire_re, LinearIsometryEquiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, add_assoc]
  conv => rhs; rw [Fintype.sum_sum_type]
  conv => rhs; rhs; rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_))
  · rw [Dim.portCrew, cargo_weight]
    rfl
  · rw [direct_weight]
    rfl

lemma donated_as [Separated p] [Funded i] [Stock i] [Markers] [Entered]
    [Overture] [Halves] [Wound i] (r : Request i) :
    (∑ b ∈ donors i, r.add b) = (Board.actual (pads i)) r.grant := by
  have := Stock.fees (i := i)
  symm
  unfold Board.actual
  classical
  have := root_tuned i
  rw [Entered.receipt, Studio.lot, Finset.sum_image (Studio.inject _).injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  let d := (pads i).port j
  let f := (pads i).fee j
  have hf : f ≠ 0 := (pads_loose.fee_pos j).ne'
  have hh : d.h ≠ 0 := (pads_loose.h_pos j).ne'
  funext y
  change f • reVec ℂ (f⁻¹ • ofRealVec ℂ (r.add _ (d.center + d.h •
    (d.h⁻¹ • (y - d.center))))) = _
  rw [map_smul, smul_inv_smul₀ hf, smul_inv_smul₀ hh, add_sub_cancel, reVec_ofRealVec]

end StableCascade.Fuse

end

end OAI.MathematicalPhysics.NavierStokes
