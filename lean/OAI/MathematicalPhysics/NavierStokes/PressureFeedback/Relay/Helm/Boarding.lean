module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.BoardingSupplies
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Silence
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Charged
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Relay.Helm.Boarding

open Analysis.AsymptoticField Set PressureFeedback Cadence
open BufferedCylinder (Day Hall)
open NonlinearStack MovingDomain DifferentialLayer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion (Room Stage)
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [p : Params]
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Nominal (picture)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Passenger (Y)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room (world)

section Batch

/-!
## Solved batch

Remember one batch witness through boarding. Silence off lanes.
-/

variable [FinalInsertion.Room]

omit [Scale] [Params] [FinalInsertion.Room] in
lemma node_le (j : Node 16) : j ≤ 17 := Fin.le_last _

wvariable FinalInsertion.Stage FinalInsertion.Gates
  BufferedCylinder.Day BufferedCylinder.Hall Encore Act Material.Farm
    VorticityClearance.Rough FinalInsertion.InsertionBounds FinalInsertion.Nominal FinalInsertion.Passenger
  FinalInsertion.Writer FinalInsertion.Radio FinalInsertion.Chosen

namespace Solved

variable (a : Solved)

abbrev y := score.stack.traj a.z (score.tag Y)
abbrev v (i) := (a.z.X i).1
abbrev M := world.writeM (aside (MovingDomain.jacY Y a.P))

wvariable FinalInsertion.Tuned

lemma aligns : Glue.Aligned score.stack a.z 0 (score.tag Y) (score.tag a.P) a.M :=
  (FinalInsertion.Tuned.ok false).aligned a.root

lemma weave : Glue.Weave score.stack (FinalInsertion.stock false) FinalInsertion.terms a.z 17 :=
  a.harvest.weave (FinalInsertion.Tuned.setup false)

/-- Read a node position in the sector workspace. -/
private lemma line [LaunchLabels.Address] (j) :
    Screen.Line (a.y j) (score.lay a.z Y j) := by
  intro q hq
  rw [(FinalInsertion.Tuned.ok false).lay _ a.root.nice j hq,
    Score.physical_one (show score.d0 = 1 from rfl), world.padV_apply _ hq.2.1]

private lemma last_line [LaunchLabels.Address] [FinalInsertion.Location] :
    Screen.Line (a.y 17) picture.Y :=
  fun q hq => (a.line 17 q hq).trans (a.lays (sub_floor hq)).symm

wvariable FinalInsertion.QMandate FinalInsertion.PortMandate FinalInsertion.Zoned Aligned Documented

lemma silent : Silence score a.z 17 deck.lanesᶜ := by
  exact (FinalInsertion.Tuned.ok false).silence a.weave lanesclosed.isOpen_compl
    (fun _ _ hx h ha => ha (active hx h))

include a

wvariable FinalInsertion.Location

lemma off {z} (hz : z ∈ FinalInsertion.floor.S) (hx : z.2.1 ∉ deck.lanes) :
    picture.Y z = Y (z.1, z.2.1) := by
  rw [a.lays hz, Score.lay, Pi.add_apply, Score.physical]
  by_cases h : z.2.1 ∈ Room.world.W
  · rw [world.padV_apply _ h,
      a.silent.offset 17 le_rfl _ ⟨room_span.symm.subset hz.1, h, trivial⟩ hx,
      smul_zero, add_zero]
    rfl
  · rw [world.padV_of_notMem _ h, smul_zero, add_zero]
    rfl

lemma porthole [FinalInsertion.Opened] [Fitted] : Porthole :=
  fun t ht x hx _ η =>
    (a.off (labels ⟨ht, hx.1, trivial⟩) hx.2).trans
      (a.off (z := (t, x, η)) (labels ⟨ht, hx.1, trivial⟩) hx.2).symm

wvariable VorticityClearance.Across

/-- Off lanes even the frame coincides: section positions agree on a neighborhood. -/
lemma off_frame {z} (hz : z ∈ FinalInsertion.floor.S) (hx : z.2.1 ∉ deck.lanes) :
    picture.frame z = Geo.reel Y (z.1, z.2.1) := by
  refine Geo.reel_congr (p := (z.1, z.2.1))
    (Y := picture.station (FinalInsertion.back z.2))
    (Z := Y) ?_
  filter_upwards [open_chart.mem_nhds (show (z.1, z.2.1) ∈ chart from ⟨hz.1, hz.2.1⟩),
    (lanesclosed.isOpen_compl.preimage continuous_snd).mem_nhds hx]
  exact fun q hv hh => a.off
    (z := (q.1, q.2, Stage.reed.phase q.2 + FinalInsertion.back z.2))
    ⟨hv.1, hv.2, trivial⟩ hh

wvariable FinalInsertion.Embarked Atlas.Premium YardLaws
  GridOK HarmonicTransfer.FarApart FinalInsertion.Opened

lemma off_cost {z} (hz : z ∈ FinalInsertion.floor.S) (hx : z.2.1 ∉ deck.lanes) :
    ‖picture.frame z - rough (z.1, z.2.1)‖ ≤ exp (-p.B 820) := by
  rw [a.off_frame hz hx]
  exact nearby ⟨hz.1, hz.2.1⟩

end Solved

end Batch

section Freight

/-!
## Pricing the shipment

Tracing the actual layers by the manifest. Bounds on the
last relative frame and its accuracy.
-/

-- Performance: pay definitional equality (Fin 19 / Index) across
-- the manifest API at an abstract flight, not during expansion
-- of the frozen velocity.
omit p in
private lemma reindex {w : World (Fin 19)} (f : Flight w 16) (i) :
    Flight.v (I := Index) f i = f.v i := rfl

wvariable FinalInsertion.Opened

section
variable [PantryAPI]

private lemma v_column {v r} (h : (FinalInsertion.stock false).v.B v r) : ‖v‖ ≤ exp r :=
  (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => FinalInsertion.Rehearsal.test_norm (h j)

private lemma columns {b F r} (h : ((FinalInsertion.stock false).columns b).B F r) :
    ‖F‖ ≤ exp r :=
  (Matrix.norm_le_iff (Real.exp_pos _).le).mpr fun i j => FinalInsertion.Rehearsal.test_norm (h i j)
end

wvariable HarmonicTransfer.FarApart

/-- All node accuracy budgets at least this deep. -/
lemma deep (j) : p.B 817.9 ≤ FinalInsertion.terms.a j := by
  refine le_trans ?_ (FinalInsertion.Opened.terms_ok.a_decreasing.antitone (node_le j))
  change _ ≤ 0.8 * p.B 818
  separate

/-- Error rate allowance after tax. -/
lemma crossing (i : Slot 16) :
    tax (FinalInsertion.terms.p i) - FinalInsertion.terms.a i.castSucc ≤ -p.B 817.8 :=
  (sub_le_sub_left (deep _) _).trans (by change 1000000 * p.B 812.7 - _ ≤ _; separate)

namespace Solved

wvariable FinalInsertion.Stage FinalInsertion.Gates
  BufferedCylinder.Day BufferedCylinder.Hall Encore Act Material.Farm
    VorticityClearance.Rough FinalInsertion.Nominal FinalInsertion.Passenger
  FinalInsertion.Writer FinalInsertion.Radio FinalInsertion.Chosen
variable (a : Solved) [PantryAPI]

lemma accuracy (j) :
    ‖a.z.F j - FinalInsertion.Chosen.flight.F j‖ ≤ exp (-p.B 817.9) := by
  have h := a.harvest.F_near j (node_le j)
  exact (max_le (columns h.1) (columns h.2)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (deep _)))

lemma accuracy_v (i) :
    ‖a.v i - FinalInsertion.Chosen.flight.v i‖ ≤ exp (-p.B 817.7) := by
  refine le_trans (b := exp (-FinalInsertion.terms.b i))
    (v_column ?_) (Real.exp_le_exp.mpr (neg_le_neg ?_))
  · exact (a.harvest.knob_near i (node_le _)).2.1
  · exact le_trans (by separate) ((deep i.succ).trans (FinalInsertion.Opened.terms_ok.next_lt_b i).le)

wvariable FinalInsertion.Tuned

lemma cost_last [CellTheory] : ‖a.z.F 17‖ ≤ exp (p.B 812.8) := by
  have p0 := (a.harvest.bound 16 le_rfl).1
  have c := a.weave.child 16 le_rfl
  have hc : ‖a.z.F 17 - a.z.F 16‖ ≤ exp (1000000 * p.B 812.7) :=
    max_le (columns c.1) (columns c.2)
  have hp : ‖a.z.F 16‖ ≤ exp (p.B 812.7) :=
    max_le (columns p0.1) (columns p0.2)
  rw [← sub_add_cancel (a.z.F 17) (a.z.F 16)]
  trop [hc, hp]

wvariable FinalInsertion.Location FinalInsertion.QMandate
  FinalInsertion.PortMandate FinalInsertion.Zoned Aligned Documented Deployed

lemma manifest : Manifest ship deck
    (FinalInsertion.score true) FinalInsertion.Chosen.flight FinalInsertion.seed a.y a.v where
  node j k := ((a.weave.node a.aligns j (node_le j)).pref k).1
  vol j := (a.weave.node a.aligns j (node_le j)).vol
  voice i k := ((a.harvest.region.X i).1 k).1.1
  lift i := by
    rw [FinalInsertion.cells]
    exact a.weave.lift a.aligns i (node_le _)
  push i := by
    rw [FinalInsertion.cells]
    exact (a.weave.gate i (node_le _)).1
  converges i := by
    rw [FinalInsertion.cells]
    exact a.weave.converges i (node_le _)
  support i x hx hx' t ht := a.silent.v i (node_le _) (t, x) ⟨ht, hx, trivial⟩ hx'.2
  near i := by
    rw [reindex]
    exact a.accuracy_v i
  osc := a.faint
  sane i j := (Asymptotic.Prism.safeKit FinalInsertion.Opened.ok probe).sane
    (((FinalInsertion.Opened.pantry_ok false).kit.test.mp (a.weave.v_bound i (node_le _) j)).tame)
  root x hx t ht := by
    have h : (t, x) ∈ world.S :=
      ⟨Documented.room.times ht, Documented.room.lanes hx, trivial⟩
    have e := a.line 0 (t, x) h
    rw [Score.lay_zero] at e
    rw [Deployed.RY]
    exact e
  leaf x hx t ht := by
    have h : (t, x) ∈ world.S :=
      ⟨Documented.room.times ht, Documented.room.lanes hx, trivial⟩
    rw [Deployed.leaf]
    exact a.last_line (t, x) h

end Solved

end Freight

section Readout

/-!
## Restoring the absolute pair

An actual layer frame is read in the relative pair.
At the leaf one must undo the carried strain in accessing
`picture.frame`; we use this conversion to compare with the
leader released by rough strain.
-/

open scoped MatRules DiffRules
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra (A)

structure Balanced (F H : DifferentialLayer.Defo 𝓡) : Prop where
  close : ‖F - H‖ ≤ exp (-p.B 817)
  cost : ‖F‖ ≤ exp (p.B 813)

private lemma balance [HarmonicTransfer.FarApart]
    {G H : DifferentialLayer.Defo 𝓡} {D E : AsymptoticMatrix3}
    (near : ‖G - H‖ ≤ exp (-p.B 817.9))
    (cost : ‖G‖ ≤ exp (p.B 812.8))
    (strain : ‖D - E‖ ≤ exp (-p.B 817.7))
    (size : ‖E‖ ≤ exp (p.B 811.6)) :
    Balanced (FinalInsertion.restorePair D G) (FinalInsertion.restorePair E H) := by
  have h : ‖D‖ ≤ exp (p.B 812) := by rw [← sub_add_cancel D E]; trop [strain, size]
  constructor
  · rw [norm_sub_rev] at near strain ⊢
    change ‖(H.1 - G.1, H.2 + E * H.1 - (G.2 + D * G.1))‖ ≤ _
    trop [near, cost, strain, size]
  · unfold FinalInsertion.restorePair; trop [cost, h]

variable [FinalInsertion.Room]

abbrev readPair (F : DifferentialLayer.Defo world.Sym)
    (z : Pt) := world.pathF z.2 F z.1

omit p in
lemma readPair_bound (F : DifferentialLayer.Defo world.Sym)
    (z : Pt) : ‖Boarding.readPair F z‖ ≤ ‖F‖ :=
  max_le_max (A.norm_mat_le ..) (A.norm_mat_le ..)

omit p in
lemma readPair_gap (F G : DifferentialLayer.Defo world.Sym) (z : Pt) :
    ‖Boarding.readPair F z - Boarding.readPair G z‖ ≤ ‖F - G‖ := by
  have e : Boarding.readPair (F - G) z = Boarding.readPair F z - Boarding.readPair G z :=
    Prod.ext (A.mat_sub ..) (A.mat_sub ..)
  rw [← e]
  exact readPair_bound ..

wvariable FinalInsertion.Stage FinalInsertion.Gates
  FinalInsertion.Writer FinalInsertion.Radio FinalInsertion.Chosen

abbrev leader := Boarding.readPair (FinalInsertion.Chosen.flight.F 17)

namespace Solved

wvariable FinalInsertion.InsertionBounds
  BufferedCylinder.Day BufferedCylinder.Hall Encore Act Material.Farm
    VorticityClearance.Rough FinalInsertion.Nominal FinalInsertion.Passenger
variable (a : Solved)

/-- Solved final relative pair evaluated. -/
abbrev relative := Boarding.readPair (a.z.F 17)
/-- Correction strain `M` carried through the layers. -/
abbrev hauled := a.M.map (Glue.carried score.stack a.z 17)
abbrev drape (z : Pt) := world.pathM z.2 a.hauled z.1

wvariable FinalInsertion.Tuned

lemma reading {z} (hz : z ∈ world.S) :
    A.mat (world.here z) a.M = MovingDomain.jacY Y a.P (z.1, z.2.1) :=
  (FinalInsertion.Tuned.ok false).world.writeM_apply
    ((FinalInsertion.Tuned.ok false).write_gradient a.root).1 hz

section

/-- Pair conversion in symbol algebra. -/
lemma absolute :
    DifferentialLayer.jacobian score.stack.dx (score.stack.velocity (a.y 17)) =
      (a.z.F 17).2 + a.hauled * (a.z.F 17).1 := by
  have h := a.weave.node a.aligns 17 le_rfl
  rw [← h.deform]
  simp only [Glue.rel, DifferentialLayer.jacobian_sub, h.jacP]
  exact (sub_add_cancel ..).symm

wvariable FinalInsertion.Location

/-- Pair conversion read out at every phase in the sector workspace. -/
lemma formula {z} (hz : z ∈ world.S) :
    picture.frame z =
      FinalInsertion.restorePair (a.drape z) (a.relative z) := by
  have pass : score.RepV (FinalInsertion.back z.2) (a.y 17)
    (picture.station (FinalInsertion.back z.2)) :=
    a.last_line.sectionAt (s := score) rfl _
  have seat : score.phase.seat (FinalInsertion.back z.2)
    (z.1, z.2.1) = world.here z := by
    simp only [Phase.seat, FinalInsertion.back]
    change world.here (_, _, Stage.reed.phase _ + _) = _
    rw [add_sub_cancel]
  have hp : (z.1, z.2.1) ∈ berth := ⟨hz.1, hz.2.1⟩
  have ok : score.OK := FinalInsertion.Tuned.ok false
  unfold FinalInsertion.Picture.frame Geo.reel
  rw [← pass.frame ok rfl hp, ← (pass.dot ok).frame ok rfl hp, seat,
    a.absolute, A.mat_add, A.mat_mul]
  have e : DifferentialLayer.jacobian score.stack.dx (a.y 17) = (a.z.F 17).1 :=
    congrArg Prod.fst (a.weave.node a.aligns 17 le_rfl).deform
  rw [e]
  rfl
end

wvariable HarmonicTransfer.FarApart GridOK
  FinalInsertion.Location VorticityClearance.Across Atlas.Premium

lemma cost_M (i j) : ‖a.M i j‖ ≤ exp (p.B 812) := by
  apply (FinalInsertion.Tuned.ok false).world.norm_le.mpr
  intro z hz
  apply (Matrix.norm_le_iff (Real.exp_pos _).le
    (A := A.mat (world.here z) a.M)).mp _ i j
  have h : (z.1, z.2.1) ∈ berth := ⟨hz.1, hz.2.1⟩
  rw [a.reading hz, ← sub_add_cancel (MovingDomain.jacY Y a.P _) (roughD (z.1, z.2.1))]
  trop [a.strain _ h, scale_strain (sub h)]

wvariable FinalInsertion.Opened

lemma cost_haul : ‖a.hauled - a.M‖ ≤ exp (-p.B 817.7) := by
  apply (Matrix.norm_le_iff (Real.exp_pos _).le).mpr
  intro i j
  exact (a.weave.carried_err le_rfl (a.aligns.prefB i j)
    (fun k _ => crossing k)).trans (by trop [a.cost_M i j])

lemma cost_drape {z} (hz : z ∈ world.S) :
    ‖a.drape z - roughD (z.1, z.2.1)‖ ≤ exp (-p.B 817.7) := by
  apply um_via (A.mat (world.here z) a.M)
  · rw [drape, World.pathM, ← A.mat_sub]
    exact (A.norm_mat_le ..).trans a.cost_haul
  · rw [a.reading hz]
    exact a.strain _ ⟨hz.1, hz.2.1⟩

variable [PantryAPI]

include a

/-- Absolute comparison to released leader. -/
lemma balance_sheet [CellTheory] {z} (hz : z ∈ world.S) :
    Balanced (picture.frame z)
      (FinalInsertion.released (z.1, z.2.1) (Boarding.leader z)) := by
  rw [a.formula hz]
  exact balance ((readPair_gap ..).trans (a.accuracy _))
    ((readPair_bound ..).trans a.cost_last) (a.cost_drape hz)
    (scale_strain (sub ⟨hz.1, hz.2.1⟩))

wvariable FinalInsertion.Embarked YardLaws
  FinalInsertion.QMandate FinalInsertion.PortMandate FinalInsertion.Zoned Aligned Documented

omit [PantryAPI] in
lemma small_off {z} (hz : z ∈ FinalInsertion.floor.S) (hx : z.2.1 ∉ deck.lanes) :
    ‖picture.frame z‖ ≤ exp (p.B 811.6) := by
  rw [← sub_add_cancel (picture.frame z) (rough (z.1, z.2.1))]
  have s : (z.1, z.2.1) ∈ chart := ⟨hz.1, hz.2.1⟩
  trop [a.off_cost hz hx, scale_rough s]

wvariable CellTheory

lemma cost_all {z} (hz : z ∈ FinalInsertion.floor.S) :
    ‖picture.frame z‖ ≤ exp (p.B 813) := by
  by_cases h : z.2.1 ∈ deck.lanes
  · exact (a.balance_sheet ⟨room_span.symm.subset hz.1, Documented.room.lanes h, trivial⟩).cost
  · exact (a.small_off hz h).trans (by trop [])

theorem sketch : FinalInsertion.Sketch Boarding.leader where
  near := FinalInsertion.Embarked.leaf
  on _ hz := (a.balance_sheet hz).close
  off _ hz hx :=
    (a.off_cost hz (fun h => hx (Documented.room.lanes h))).trans (by trop [])

end Solved

end Readout

end

section Paint

/-!
## Final coat

Paint panel comparison, using zero horizontal component in
rough frame, exact symmetry over room and through-probe bounds.
-/

variable [Scale] [p : Params]

open scoped MatRules DiffRules
open Vertical

variable [HarmonicTransfer.FarApart]

section
variable {F H : DifferentialLayer.Defo 𝓡}

private lemma soften {e E : ℝ}
    (h : ‖F - H‖ ≤ e) (f : ‖F‖ ≤ exp (p.B 813))
    (err : e ≤ exp (p.B 813)) (cost : e * exp (p.B 813) ≤ E) :
    ‖F.1 - H.1‖ ≤ E ∧ ‖DifferentialLayer.beta F - DifferentialLayer.beta H‖ ≤ E := by
  have c := um_transfer f (um_symm h) err
  unfold DifferentialLayer.beta
  constructor <;> exact le_trans (by trop [h, f, c]) cost

lemma Balanced.panel (h : Balanced F H) :
    ‖F.1 - H.1‖ ≤ exp (-p.B 813) ∧
    ‖DifferentialLayer.beta F - DifferentialLayer.beta H‖ ≤ exp (-p.B 813) :=
  soften h.close h.cost (by trop []) (by trop [])

private lemma corner
    (f : ‖F‖ ≤ exp (p.B 811.6)) (e : ‖F - H‖ ≤ exp (-p.B 820))
    (g : DifferentialLayer.beta H 0 1 = 0) :
    ‖F.1‖ ≤ ShearAmplifier.cap 811.8 ∧ ‖DifferentialLayer.beta F‖ ≤ ShearAmplifier.cap 811.8 ∧
    ‖DifferentialLayer.beta F 0 1‖ ≤ exp (-p.B 813) := by
  have b : Balanced F H := ⟨by trop [e], by trop [f]⟩
  exact ⟨by trop [f], by unfold DifferentialLayer.beta; trop [f], by
    rw [← sub_zero (DifferentialLayer.beta F 0 1), ← g]
    exact (Matrix.norm_le_iff (Real.exp_pos _).le).mp b.panel.2 0 1⟩

end

wvariable FinalInsertion.Location FinalInsertion.Opened FinalInsertion.Tuned FinalInsertion.Embarked
  YardLaws GridOK Atlas.Premium VorticityClearance.Across FinalInsertion.Master.Law
  FinalInsertion.QMandate FinalInsertion.PortMandate
    FinalInsertion.Zoned Aligned Fitted Deployed Documented
  PantryAPI CellTheory

private lemma finish (a : Solved) {z} (hz : z ∈ deck.here) (ξ) :
    ‖Deck.cycle deck.F z ξ - deck.F z‖ ≤ matte ∧
    ‖Deck.cycle deck.B z ξ - deck.B z‖ ≤ matte := by
  unfold Deck.cycle
  rw [Deployed.F, Deployed.F z, Deployed.B, Deployed.B z]
  have h : z ∈ deck.labels rate := ⟨deck.span_subset_sea _ hz.1, hz.2⟩
  exact soften (noise a.porthole h ξ) (a.cost_all (labels ⟨h.1, h.2.1, trivial⟩))
    (by trop []) (by unfold matte; trop [])

/-- Comparison on lanes with RR panels, off lanes with cleared,
with band and probe control. -/
theorem finish_coat (a : Solved) {b} (hb : rate ≤ b) : Paint deck b FinalInsertion.Chosen.flight where
  near t ht x hx θ := by
    rw [Deployed.F, Deployed.B]
    have h : (t, x) ∈ berth := ⟨Documented.room.times ht, Documented.room.lanes hx⟩
    have c := (a.balance_sheet (z := (t, x, θ)) ⟨h.1, h.2, trivial⟩).panel
    rw [beta_released h] at c
    dsimp only [panel]
    rw [World.path_beta]
    exact c
  off t ht x hx θ := by
    rw [Deployed.F, Deployed.B]
    have m : (t, x, θ) ∈ FinalInsertion.floor.S := ⟨watch ht, skirting hx.1, trivial⟩
    exact corner (a.small_off m hx.2) (a.off_cost m hx.2) (tangent ⟨m.1, m.2.1⟩)
  saneF z hz i j := by
    unfold Deck.cycle
    simp_rw [Deployed.F]
    exact sane a.porthole (deck.labels_anti hb hz) i j
  oscF _ hz x := (finish a hz x).1
  oscB _ hz x := (finish a hz x).2

end Paint

section Posture

/-!
## Posture at the station

Curl-flux and pose requirements.
-/

variable [Scale]

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Nominal (picture)

section Cauchy

variable {U : Set 𝓡} {Ω K : Set AsymptoticVector3} {τ g P Y H}
    (r : SupplementaryPaths.LaunchedMotion U Ω K τ g P Y H 0) (u : U.OrdConnected)
variable {z : Tx}

include r u

lemma inverse_flux (hz : z ∈ U ×ˢ Ω) :
    (MovingDomain.frame Y z).adjugate *ᵥ MovingDomain.curlY Y
      (MovingDomain.dot Y) z = WaveMatch.spin P z.2 := by
  rw [r.cauchy u z hz, Matrix.mulVec_mulVec, Matrix.adjugate_mul, r.euler.move.vol z hz,
    one_smul, Matrix.one_mulVec]

lemma exterior {x} (hx : x ∈ Ω) (he : x ∉ K) : WaveMatch.spin P x = 0 := by
  have hz : (τ, x) ∈ U ×ˢ Ω := ⟨r.start, hx⟩
  have h : MovingDomain.curlY Y (MovingDomain.dot Y) (τ, x) = 0 := by
    by_contra k
    exact he (r.euler.inside hz k).2
  exact (inverse_flux r u hz).symm.trans (by rw [h, Matrix.mulVec_zero])

/-- Spin on a motion recovered from launch spin. -/
lemma beta_flux (hz : z ∈ U ×ˢ Ω) (a) :
    DifferentialLayer.beta (Geo.reel Y z) *ᵥ a = -crossProduct a (WaveMatch.spin P z.2) := by
  rw [← cross_anticomm, ← inverse_flux r u hz, MovingDomain.curlY, ← axial_pull, MovingDomain.jacY]
  rw [neg_neg, mul_assoc, mul_assoc, inv_mul_of_det_one (r.euler.move.vol z hz), mul_one,
    cross_axial, Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

end Cauchy

variable [p : Params]

section
wvariable Aligned
lemma support : FinalInsertion.pen ⊆ ship.active := by
  rw [Aligned.active]
  exact inter_subset_inter (yard_mono (by norm_num)) WindingPlacement.core_active
end

wvariable FinalInsertion.Location FinalInsertion.Opened

lemma slab_ord : FinalInsertion.span.OrdConnected :=
  room_span ▸ FinalInsertion.Opened.ok.ord

wvariable Fitted Documented
lemma zone : deck.zone ⊆ chart := (deck.zone_subset_area _).trans area

wvariable FinalInsertion.Embarked Atlas.Premium VorticityClearance.Across
  HarmonicTransfer.FarApart GridOK FinalInsertion.Master.Law
  Aligned Deployed
  FinalInsertion.Tuned FinalInsertion.QMandate FinalInsertion.PortMandate FinalInsertion.Zoned

/-- Absolute frame, collar symbols, Cauchy law through the watch. -/
theorem posture (a : Solved) : ship.Pose deck rate := by
  have hp := a.porthole
  have run := FinalInsertion.Embarked.shows.run
  have near := FinalInsertion.Embarked.near
  have cap : altitude ≤ Ship.boom := by separate
  have sym := (frame_symbol hp).mono le_rfl cap
  exact {
    cy := Fitted.CY.symm ▸ speed_clear
    ry := Deployed.RY.symm ▸ speed_root
    cy_le := Fitted.CY.symm ▸ fun _ hz => (clear_jet (zone hz)).norm.trans (by trop [])
    vel_le := Fitted.CY.symm ▸ fun _ hz => (velocity (zone hz)).norm.trans (by trop [])
    tiny := Deployed.RY.symm ▸ Fitted.CY.symm ▸
      fun _ hz => (near _ (zone hz)).1.trans (by trop [])
    tiny_vel := Deployed.RY.symm ▸ Fitted.CY.symm ▸
      fun _ hz => (near _ (zone hz)).2.trans (by trop [])
    place t ht := Fitted.CY.symm ▸ (movement.place t).mono Documented.yard.space
      (fun _ hx => ⟨clockface ht, skirting hx⟩)
    vol := Deployed.RY.symm ▸ fun _ hz => FinalInsertion.Embarked.vol _ (area hz)
    leaf := Deployed.leaf.symm ▸ (light hp).mono le_rfl cap
    F := sym.fst.congr workopen (fun _ _ => Deployed.F _)
    B := ((sym.fst.transpose.matMul sym.snd).sub
      (sym.snd.transpose.matMul sym.fst)).congr workopen (fun _ _ => Deployed.B _)
    jac θ z _ := by
      rw [Deployed.leaf, section_pic]
      rw [Deck.sect, Deployed.F]
      exact (congrArg Prod.fst (turn_pic θ z.1 z.2)).symm
    det z hz := by
      rw [Deployed.F]
      exact (run (FinalInsertion.back z.2)).euler.move.vol _ (area ⟨hz.1, hz.2.1⟩)
    spin θ z hz := by
      rw [Deployed.leaf, section_pic]
      have h := (run θ).euler.move
      rw [spin_eq (h.reg.regAt (open_chart.mem_nhds (area hz))), Deck.sect, Deployed.B]
      exact congrArg DifferentialLayer.beta (turn_pic θ z.1 z.2).symm
    flux z hz a := by
      rw [Deployed.B, Deployed.flux]
      exact beta_flux (run (FinalInsertion.back z.2)) slab_ord
        (z := (z.1, z.2.1)) (area ⟨hz.1, hz.2.1⟩) a
    supported x hx θ := by
      rw [Deployed.flux]
      exact exterior (run (FinalInsertion.back (x, θ))) slab_ord (skirting hx.1)
        (fun h => hx.2 (support h))
    agree t ht x hx θ := by
      rw [Deployed.leaf, Deployed.RY]
      exact a.off (labels ⟨ht, hx.1, trivial⟩) hx.2 }

end Posture

end PressureFeedback.Relay.Helm.Boarding

end


public section
namespace PressureFeedback.Relay.Helm

open PressureFeedback NonlinearStack Boarding

/-- From a solved batch to readiness for replay and pair comparison. -/
theorem boarding [PantryAPI] [CellTheory] :
    WStep (HarmonicTransfer.FarApart YardLaws Cadence.GridOK FinalInsertion.Master.Law
      Atlas.Publish Atlas.Premium VorticityClearance.Across
      FinalInsertion.Location FinalInsertion.Opened FinalInsertion.Tuned
        FinalInsertion.Agreement FinalInsertion.Embarked
      FinalInsertion.QMandate FinalInsertion.PortMandate FinalInsertion.Zoned
      Fitted Aligned Deployed Documented)
      (Compared : Sailing) := by
  filter_upwards with p
  intros
  obtain ⟨a⟩ := FinalInsertion.Embarked.batch
  have u : ship.Ready deck := ⟨Documented.yard, Documented.grows, rate, posture a⟩
  exact ⟨⟨a.sketch⟩, ⟨u, depot, ⟨_, _, a.manifest⟩,
    (Filter.eventually_ge_atTop rate).mono fun _ => finish_coat a⟩⟩

end PressureFeedback.Relay.Helm

end

end OAI.MathematicalPhysics.NavierStokes
