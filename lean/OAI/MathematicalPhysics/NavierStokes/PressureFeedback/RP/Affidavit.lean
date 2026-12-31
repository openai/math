module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Affidavit.Deposition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Sailing


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP

open Analysis.AsymptoticField Cadence MovingDomain PressureFeedback NonlinearStack PolarPhase
open SymbolAlgebra DifferentialLayer Set
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (FinalID GhostID Premiered Opened Semiplay)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (house duo ghost pAng through)
open Playbill.FinalID Playbill.GhostID

section
variable [Scale] [p : Params]

namespace Affidavit
open Screen

/-! ## Returning the root to the desk -/

abbrev low := p.B 462 - p.B 480
abbrev gap := Real.exp low

section
open Motor
wvariable Assigned Hosted

/-- A velocity change with clearance, for a motion with common
launch placement and small distance through velocity. -/
lemma relative_root [EpochAPI] [HarmonicTransfer.FarApart] {Z : StressInverse.Vec}
    (dist : MovingDomain.LineExtensionBound desk.L (now Z - now desk.Y) gap)
    (e : EqOn (MovingDomain.freeze Z desk.launch)
      (MovingDomain.freeze desk.Y desk.launch) Playbill.house) :
    ∃ v, Slow v ∧ EqOn Z (Motor.root desk v) desk.D := by
  have tier : desk.tier ≠ .K := by rw [Hosted.tier]; decide
  have epoch : Epoch desk.L desk.launch desk.pier ∅ := by
    rw [← eraLedger, ← climate.no_sky tier]
    exact climate.epoch
  have cap (x) : ‖desk.L.cap desk.launch x‖ ≤ pr 455.5 * ‖x‖ := by
    rw [aperture]
    exact (StressInverse.cap_upper (Real.exp_pos _) (by trop) x).trans (by trop)
  have price := desk_fee.mono (show pr 338 ≤ pr 455.5 by trop)
  have inv := climate.belt.inv
  rw [Hosted.tier] at inv
  have start : MovingDomain.fibre desk.L.dom desk.launch ⊆ Playbill.house := by
    change MovingDomain.fibre desk.D _ ⊆ _
    rw [floor]
    exact fun _ h => h.2
  obtain ⟨v, s, eq⟩ := Motor.rebase epoch
    (fun _ ht => climate.timing.norm_sub ht climate.timing.start) climate.move (by trop) cap
    price.fst price.snd inv dist.fst dist.snd (by unfold gap low; trop) (e.mono start)
  exact ⟨v, ⟨Real.exp_pos _, clearance_speed, s.mono (by unfold gap low; trop),
    climate.starry tier⟩, eq.symm⟩

end

section
wvariable Shape Datebook
variable [PantryAPI]

private lemma borrow {u v : DifferentialLayer.Vec world.Sym} {f g} {c}
    (a : Line u f) (b : Line v g) (e : pantry.raw.vec.B (u - v) c) :
    MovingDomain.LineExtensionBound pantry.ledger (f - g) (Real.exp c) :=
  (dry.testV.mp e).congr fun _ hp => by
    rw [Pi.sub_apply, ← a _ (dry.mem.mp hp), ← b _ (dry.mem.mp hp)]; rfl

wvariable Ink CoupledStages.StageGeometry Playbill.FinalID
variable {y : DifferentialLayer.Vec world.Sym}
  {z : DifferentialLayer.Run world.Sym 5} (o : Source y z)
include o

/-- Recover the small velocity difference and use its primitive. -/
lemma delta [Separated p] :
    pantry.raw.vec.B (y - top) low ∧
    pantry.raw.vec.B (score.stack.velocity y - score.stack.velocity top) low := by
  have kit := dry.ok.kit
  have v : pantry.raw.vec.B (score.stack.velocity y - score.stack.velocity top) low := by
    intro j
    let diff := (score.stack.velocity y - score.stack.velocity top) j
    have m : pantry.raw.B ((banner.ell 0)⁻¹ • diff) fee := o.cost j
    have c : ‖banner.ell 0‖ ≤ Real.exp (-p.B 480) := by
      rw [show banner.ell = P.ell from Ink.surface.ell, P.norm_ell]
      simp [P.w]
    have cp := kit.stockOK.smul c m
    have ne : banner.ell 0 ≠ 0 := (Shape.ok.ell 0).ne'
    rw [smul_inv_smul₀ ne] at cp
    exact cp.mono (by unfold low fee; rw [sub_eq_add_neg, add_comm])
  refine ⟨fun j => ?_, v⟩
  have e : A.start (y j) = A.start (top j) := congrFun o.init j
  have c := kit.prim 0 0 (by decide) (v j)
  change pantry.raw.B (A.prim (A.dt (y j) - A.dt (top j))) (low + 0) at c
  rw [add_zero, map_sub, A.prim_dt, A.prim_dt, e, sub_sub_sub_cancel_right] at c
  exact c

wvariable Hosted Assigned Anchored Playbill.Premiered Playbill.Semiplay Opened
wvariable HarmonicTransfer.FarApart GridOK Cadence.Calendar
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ YardLaws

lemma pose [EpochAPI] :
    ∃ v, Slow v ∧ Line y (aside (Motor.root desk v)) := by
  let Z := sample banner.theta 0 (score.physical y)
  have hw := Shape.ok.world
  have rd : Line y (aside Z) := early_line hw rfl o.pref
  have dist : MovingDomain.LineExtensionBound desk.L (now Z - now desk.Y) gap := by
    have Y := borrow rd line (delta o).1
    have V := borrow (rd.velocity Shape.ok rfl) (line.vel score hw) (delta o).2
    have l : MovingDomain.LineExtensionBound pantry.ledger (aside (I := KP) (now Z) - now leaf) gap :=
      (Y.prod V).mono (max_le le_rfl le_rfl)
    have tot := l.add_same (shine.mono (show _ ≤ gap by unfold gap low; trop))
    simp only [Pi.sub_apply, sub_add_sub_cancel] at tot
    rw [Anchored.ledger] at tot
    exact Loan.mute tot
  have start : EqOn (MovingDomain.freeze Z desk.launch)
    (MovingDomain.freeze desk.Y desk.launch) Playbill.house := by
    intro x hx
    have hx' : x ∈ world.W := Datebook.W.symm ▸ hx
    rw [desk_Y, ← Anchored.start]
    have hp := site (jornada_g.start) hx 0
    refine (rd.start hw _ hp).symm.trans ?_
    rw [show A.start ∘ y = A.start ∘ top from o.init, line.start hw _ hp]
    refine (fixed hx' 0).trans ?_
    rw [Datebook.start]
    exact (jornada_g.anchor hx).symm
  obtain ⟨v, s, e⟩ := relative_root dist start
  rw [← Anchored.floor] at e
  exact ⟨v, s, fun _ hp => (rd _ hp).trans (e ⟨hp.1, hp.2.1⟩)⟩

end

/-! ## Recognition and activity of that exact run -/

section
wvariable Shape CoupledStages.StageGeometry Playbill.FinalID
  HarmonicTransfer.BufferedCylinder.Day Notch
variable {y : DifferentialLayer.Vec world.Sym} {z : DifferentialLayer.Run world.Sym 5}
  (o : Source y z) (rd : Line y (aside nominal))
include o rd

section
wvariable HarmonicTransfer.FarApart Purpose PivotSheet Hosted Anchored Motor.Canteen

lemma identify [SolverTheory] [CellTheory]
    (fine : tree.Fine .O Notch.dial) (choir : f.mP = tree.choir Notch.dial)
    (slow : Slow Notch.velocity) :
    z = round Notch.dial Notch.velocity Playbill.through := by
  let h := Shape.ok
  refine o.recognize (t := terms) ?_ ?_ ?_ ?_ ?_
  · rw [← PivotSheet.flat]
    exact Shape.setup
  · rw [← PivotSheet.flat]
    exact ready fine slow
  · exact ⟨fun _ => le_rfl, PivotSheet.left fine _, PivotSheet.detects fine _⟩
  · rw [batch, (Purpose.service .O).root, rotor, Motor.motor, correction_eq, sub_zero]
    exact Prod.ext (h.world.nice_writeM (rd.frame h rfl)).2.symm
      (h.world.nice_writeM ((rd.velocity h rfl).frame h rfl)).2.symm
  · intro i
    rw [batch, increment, choir, ((Purpose.service .O).launch fine _ i (Fin.le_last _)).seed]

end

wvariable Playbill.Premiered Playbill.Semiplay Assigned Anchored Datebook
wvariable HarmonicTransfer.FarApart GridOK Cadence.Calendar
  HarmonicTransfer.BufferedCylinder.Dates Depth₁
variable [PantryAPI]

lemma lay : EqOn (score.lay z nominal Playbill.through) leaf world.S := by
  have h := Shape.ok
  have e := h.lay z (rd.nice h.world) Playbill.through
  rw [h.tag_eq (rd.sectionAt rfl), o.restore] at e
  intro q hq
  rw [e hq, Score.physical_one rfl, world.padV_apply _ hq.2.1, line _ hq]

open Glue
wvariable Ink YardLaws

lemma paid [NearlyInternal.ColKernelTheory] :
    Active desk.U Playbill.house desk.launch desk.K (Function.uncurry (f.x.shorter t1 nodeStar))
      nominal (world.draw (score.stack.stress z 0)) (StressInverse.vertical f.seed) 0 := by
  rw [← Anchored.U, ← Anchored.start, ← (show world.W = house from Datebook.W)]
  have h := Shape.ok
  have p := Stack.Structure.stress_loc h.stackLaws o.region 0
  have s := early_plate h.world (MPred.pref p)
  have ev := (rule 0 rd s).mp ⟨o.vol, o.mom⟩ 0
  have m := ((trace 0).sectionAt (s := score) rfl 0).reg h
  rw [note_zero] at ev m
  refine (ev.change (active 0) Shape.matched.core (h.open_U.prod h.core)
    ((rd.sectionAt rfl 0).reg h) ((s.sectionAt rfl 0).reg h)
    (m.comp ((RegularOn.const _).prod RegularOn.id) fun _ hx => ⟨h.start, hx⟩)
    (.const _) ?_).1
  rintro ⟨t, x⟩ ⟨ht, hx, off⟩
  have hp : (t, x, banner.theta x + 0) ∈ world.S := ⟨ht, hx, trivial⟩
  refine (rd _ hp).symm.trans (Eq.trans ?_ (line _ hp))
  exact funext fun j => sub_eq_zero.mp (o.core j _ hp off)

end

/-! ## Approving geometry -/

open Geo

omit p in
lemma bar_fare {d} (hd : 1 ≤ d) {F : 𝓡 → DifferentialLayer.Defo 𝓡} {r}
    (h : Fare F r) : Fare (bar₂ d ∘ F) (r * d) := by
  have c : Fare (fun _ => Geo.scale d) d :=
    (LineExtensionBound.const _ _).mono (norm_scale_le hd)
  exact ((h.fst.matMul c).prod (h.snd.matMul c)).mono (max_le le_rfl le_rfl)

wvariable Shape

def pathF (F : DifferentialLayer.Defo world.Sym) : Final.FrameField :=
  fun q => world.pathF q.2 F q.1

/-- Deformation symbol at the leaf is visible in the actual sections. -/
lemma screen_leaf {Y} (line : Line (world.writeV Y) Y) :
    EqOn (taken banner.theta Y) (pathF (score.stack.deform (world.writeV Y))) world.S := by
  refine score.phase.all_samples ?_
  intro ξ p hp
  have ok := Shape.ok
  have carry := line.sectionAt (s := score) rfl ξ
  unfold taken
  rw [show score.phase.theta p.2 + ξ - banner.theta p.2 = ξ from add_sub_cancel_left _ _]
  exact (Prod.ext (carry.frame ok rfl hp) ((carry.dot ok).frame ok rfl hp)).symm

wvariable Datebook

lemma pair_price [PantryAPI] {F G} {c} (cost : pantry.stock.F.B (F - G) c) :
    MovingDomain.LineExtensionBound pantry.ledger (pathF F - pathF G) (Real.exp c) := by
  have pos := (Real.exp_pos c).le
  have l1 : MovingDomain.LineExtensionBound pantry.ledger
    (fun q => (pathF F q).1 - (pathF G q).1) (Real.exp c) :=
    .of_entry pos fun i j => dry.test.mp (cost.1 i j)
  have l2 : MovingDomain.LineExtensionBound pantry.ledger
    (fun q => (pathF F q).2 - (pathF G q).2) (Real.exp c) :=
    .of_entry pos fun i j => dry.test.mp (cost.2 i j)
  exact (l1.prod l2).mono (max_le le_rfl le_rfl)

wvariable Assigned Anchored Ink GridOK Depth₁

theorem check [PantryAPI] [Separated p] {Y} (line : Line (world.writeV Y) Y)
    {G}
    (price : pantry.stock.F.B (score.stack.deform (world.writeV Y) - G)
      (-(terms.a Playbill.through))) :
    Final.Check Y (pathF G) := by
  have sec := screen_leaf line
  rw [Ink.surface.uses.theta] at sec
  have l := pair_price price
  intro t ht w hw x hx θ
  have bar := bar_fare (one_d t) (l.time_fare dry.ledger
    (dry.mem.mpr (site ht hx θ)) (w := w) (by rw [pantry_clock]; exact hw))
  refine (bar.mono ?_).congr fun _ hz => ?_
  · change Real.exp (- P.gap Playbill.through) * dStar t ≤ _
    trop [P.rungs Playbill.through, d_price t]
  · have hp := site (page ht hw hz) hx θ
    simp only [Function.comp_apply, Pi.sub_apply]
    rw [sec hp]

wvariable Routes Crown Playbill.FinalID

open Playbill.FinalID

/-- With this one final frame cost test passed, the actual full-angle
day is entitled to the leading quotes. -/
theorem ruling [PantryAPI] [Separated p]
    {x} (fine : tree.Fine .O x) (F)
    (line : Line top leaf)
    (price : pantry.stock.F.B
      (score.stack.deform top - (tree.pack x F).F Playbill.through)
      (-(terms.a Playbill.through))) : Ruling := by
  let plan := tree.pack x F
  refine ⟨Vertical.ladder plan.F, ?_, Crown.grade fine F,
    Crown.geometry fine F, check line price⟩
  refine ⟨world, plan.toFrame, Shape.heading.fits, ?_, ?_, Crown.steps fine F, rfl⟩
  · intro j
    rw [dx_norm]
    split <;> exact le_rfl
  rw [Datebook.U]
  exact air_screen

end Affidavit

end

open Affidavit

theorem affidavit [PantryAPI] [SolverTheory] [CellTheory]
    [NearlyInternal.ColKernelTheory] [EpochAPI] :
    WStep (HarmonicTransfer.FarApart GridOK Routes Cadence.Calendar
      Depth₁ HarmonicTransfer.BufferedCylinder.Dates
        Playbill.Semiplay Playbill.Premiered Opened
        YardLaws Assigned Hosted Anchored Datebook Ink Shape
        PivotSheet Fruit Purpose Crown Motor.Canteen)
      (Notch Recall : Ruling) := by
  filter_upwards
  intros
  obtain ⟨y, z, o⟩ := dig
  obtain ⟨x, fine, issued⟩ := Fruit.issued
  obtain ⟨v, slow, rd⟩ := pose o
  let s : Notch := ⟨v, x⟩
  obtain rfl := identify o rd fine issued slow
  refine ⟨s, ⟨issued, fine, slow, paid o rd, lay o rd⟩, ruling fine (rotor v) line ?_⟩
  rw [o.leaf_deform]
  exact (reward fine slow).F_near through le_rfl

theorem quotation : WStep (Ruling) (: Geo.Final.Quoted) := by
  filter_upwards
  intros
  obtain ⟨l, _, _, q, c⟩ := Ruling.governing
  exact ⟨_, q, c⟩

end PressureFeedback.RP

end

end OAI.MathematicalPhysics.NavierStokes
