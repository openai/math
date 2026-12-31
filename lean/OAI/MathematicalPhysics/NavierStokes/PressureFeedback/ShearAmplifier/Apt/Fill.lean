module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Paid
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeSplittingAtPivot
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField FinalInsertion NonlinearStack SymbolAlgebra DifferentialLayer
open scoped FastCol Matrix.Norms.Elementwise
set_option autoImplicit false
-- Keep shared hypotheses through groups of these private helpers.

variable [Scale] [p : Params]

namespace Nib
open Rehearsal
variable [InsertionBounds] [Room] [Stage] [Gates] [Shelf]
variable {x : LoudState} {k : Button} {r : ℝ} {F : DifferentialLayer.Defo Room.world.Sym}

abbrev cup := Shelf.cup 16
abbrev m := Shelf.m 16
abbrev v := cup.v m
abbrev base := Shelf.lead 16
abbrev g := stock false

/-- Conversion from Lag variables (fixes launch). -/
def work (k : Button) : Button := (k.1, Cell.fromLag last base v k.2)

abbrev avg := Score.avgState (w := Room.world) probeAxis
def side (x : LoudState) := x - avg x

def low (x : LoudState) : Button :=
  (0, cup.undo m (avg x))

variable [Chorus] [Stem]

def sound : LoudState → Button := Chorus.all.choose

/-- The full probe pivot, right inverse. -/
def back (x : LoudState) : Button :=
  low x + work (sound (side x))

abbrev writer := Shelf.bind back (work Stem.k)
attribute [local instance] writer

theorem bound : Bound := ⟨rfl, rfl, rfl⟩
theorem signed : Signed := ⟨rfl⟩

/-! ## Solving at the final slot

For the cup in use we can assume `Writer.Script 16`, the contract on
its single-angle input data. (This is independent of how we set
`back` and `shape`.) Wire up to `Commissioned` only at the end.
-/

section
variable [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
variable [Tuned] [Fact (Writer.Script 16)]

omit [Tuned] in
theorem script : Writer.Script 16 := Fact.out

abbrev dark := score true
abbrev loc := dark.stack.compactAt 17

omit [Tuned] in
theorem ref : cup.F = base := script.ref

omit [Tuned] in
theorem good : cup.Good dark 16 := script.good

theorem launch : SingleAngleGeometry.Launch dark 16 m := (Tuned.heading true).fits.vertical_launch script.voice

theorem station : cup.Station dark 16 :=
  ⟨good, Tuned.ok _, SingleAngleGeometry.settles_zero script.flat⟩

theorem slot : cup.SlotFacts dark 16 m :=
  station.slot launch

omit [Tuned] in
theorem suits : cup.Suits dark 16 base :=
  ref ▸ good.self

theorem fits : cup.Fits dark 16 m base := slot.fits suits

omit [InsertionBounds] [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Tuned] [Fact (Writer.Script 16)] in
theorem probe_slot : (score false).slot probeAxis = 16 := rfl

omit [InsertionBounds] [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Tuned] [Fact (Writer.Script 16)] in
theorem last_dark : last = dark.cell 16 := congrFun (dark_cell false) _

theorem child : last.fChild base v = Shelf.lead 17 := by
  rw [last_dark]
  exact fits.child.trans script.link.symm

theorem v_loc : DifferentialLayer.VPred loc v := slot.X.1

theorem v_keep : DifferentialLayer.VPred keep v := fun i => loc_lift (v_loc i)

omit [Tuned] in
theorem base_pref : DifferentialLayer.DPred ((score false).stack.pref 16) base :=
  DPred.mono suits.pref fun _ => pref_lift

theorem bell : (score false).Bell 16 probeAxis base v where
  ok := Tuned.ok false
  slot := probe_slot
  frame := DPred.mono suits.pref fun _ => dark_indep
  velocity := fun i => dark_indep (v_loc i).1
  det := by
    change (last.frozen.km v).det = 1
    rw [last_dark]
    exact det_frozen ((Tuned.ok true).laws 16) (X := cup.X m) fits.zero

def pivot (F : DifferentialLayer.Defo Room.world.Sym) :
    Button → LoudState := fun k => last.lin F v 0 0 k.1 k.2

theorem splice (h : Writer.Margin F) (hk : KPred keep k) :
    pivot F k = pivot base k := by
  have e := Score.audible_frame (i := 16) h.pref base_pref (by
    intro x hx ha t ht
    have a := h.agree hx (script.shore hx ha) t ht
    exact ⟨congrArg Prod.fst a, congrArg Prod.snd a⟩)
  exact (Tuned.ok false).audible_lin (v := v) (x := k.2) (m := k.1) e (fun i => (v_keep i).1)
    (((Tuned.ok false).pref_inv le_rfl).zeroM)
    (fun i => (hk.1 i).1) (SPred.mono hk.2 fun _ h => h.1)

omit [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Tuned] [Fact (Writer.Script 16)] in
theorem throne : (Writer.throne F).pivot last = pivot F := rfl

omit [InsertionBounds] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Tuned] [Fact (Writer.Script 16)] in
theorem pivot_add (k l : Button) : pivot F (k+l) = pivot F k + pivot F l := by
  simpa only [pivot, Prod.fst_add, Prod.snd_add, add_zero] using
    last.lin_add F v 0 0 k.1 k.2 0 0 l.1 l.2

abbrev stable := Stack.Structure.compact_inv ((Tuned.setup false)).toStructure 17

theorem work_loc (h : KPred keep k) : KPred keep (work k) :=
  have a := Tuned.setup false
  show KPred _ (k.1, Cell.fromLag last base v k.2) from
  ⟨h.1, SPred.compact (X := Cell.fromLag last base v k.2)
    (Cell.Inv1.fromLag (a.pref 16) (DPred.mono base_pref fun
      _ => Stack.Structure.pref_succ a.toStructure 16) (VPred.pref v_keep) (SPred.pref h.2))
    (Cell.Ideal.fromLag (a.core 16) (SPred.core h.2))⟩

theorem lag_eq : (Cell.lagOp last) base v = lag := by
  funext x
  rw [Cell.lagOp, child]
  rfl

theorem work_pivot (h : Sound x k r) : pivot base (work k) = x :=
  show last.lin base v 0 0 k.1 (Cell.fromLag last base v k.2) = x from
  (bell.lin_osc (m := k.1) (z := k.2) h.osc.1 (Score.avgState_zero.mpr h.osc.2)).trans
    (by rw [lag_eq, h.solved, add_sub_cancel_right])

omit [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Fact (Writer.Script 16)] in
theorem avg_loc (h : DifferentialLayer.SPred keep x) : DifferentialLayer.SPred loc (avg x) :=
  ⟨fun j => dark_avg (h.1 j), dark_avg h.2⟩

theorem low_loc (h : DifferentialLayer.SPred keep x) : KPred keep (low x) :=
  ⟨stable.zeroV, SPred.mono (slot.undo_loc (avg_loc h)) fun _ => loc_lift⟩

theorem low_pivot (h : DifferentialLayer.SPred keep x) : pivot base (low x) = avg x := by
  rw [pivot, last_dark]
  exact fits.right (SPred.pref (avg_loc h))

/-! ## Cost -/

abbrev p₀ := p.B 812.55
abbrev p₁ := p.B 812.57
abbrev p₂ := p.B 812.62
abbrev cash := g.test 0 0

variable [Opened] [PantryAPI] [Separated p]

omit [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Fact (Writer.Script 16)] [Opened] [PantryAPI] in
theorem sharp : CellLaw g last p₀ (target 16) :=
  Tuned.cell false 16 (by separate)

omit [Opened] [PantryAPI] [Separated p] in
theorem bill : g.F.B base p₀ ∧
    ∃ a, tax a ≤ p₀ ∧ cup.Bill dark 16 m g a a := by
  obtain ⟨a, ha, hp, hc⟩ := script.prices false
  exact ⟨ref ▸ hp.F.mono (untax hp.pos.le ha), a, ha,
    SingleAngleGeometry.Paid.bill ⟨hp, Tuned.ok true, good⟩ launch hc⟩

theorem lag_fee : (Cell.LagFee last) base v cash cash p₀ := by
  obtain ⟨hf, _, ha, hb⟩ := bill
  exact sharp.lag_fee (gaugeOK _)
    ⟨fun i j => test_eqv (hf.1 i j), fun i j => test_eqv (hf.2 i j)⟩
    (fun i => test_eqv ((hb.v i).mono ha))

omit [Stage] [Gates] [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Tuned] [Fact (Writer.Script 16)] [Separated p] in
theorem cash_eq : cash.state.B x r ↔ g.X.B x r :=
  ⟨fun h => ⟨(fun i => test_eqv (h.1 i)), test_eqv h.2⟩,
   fun h => ⟨(fun i => test_eqv (h.1 i)), test_eqv h.2⟩⟩

theorem work_cost : g.knob.Cost g.knob work (10*p₀) := by
  intro k r hk
  have h := lag_fee.cost (cash_eq.mpr hk.2)
  exact ⟨hk.1.mono (by linarith [sharp.nn]), cash_eq.mp h⟩

omit [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Tuned] [Fact (Writer.Script 16)] [Separated p] in
theorem full (h : (g.res last).B x r) : g.X.B x r := by
  have ho : g.X.B (x - LayerSplice.Stock.onState last.avg x) r :=
    ⟨(fun i => test_eqv (h.2.1 i)), test_eqv h.2.2⟩
  exact sub_add_cancel x (LayerSplice.Stock.onState last.avg x) ▸ ho.add h.1

omit [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Fact (Writer.Script 16)] in
theorem res (h : g.X.B x r) : (g.res last).B x (r + p₀) := by
  have hi : g.X.B (LayerSplice.Stock.onState last.avg x) (r + p₀) :=
    ⟨(fun i => sharp.avg_cost _ _ (h.1 i)), sharp.avg_cost _ _ h.2⟩
  have ho := ((h.mono (le_add_of_nonneg_right sharp.nn)).sub hi)
  exact ⟨hi, (fun i => test_eqv (ho.1 i)), test_eqv ho.2⟩

omit [Stage] [Gates] [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Tuned] [Fact (Writer.Script 16)] [Separated p] in
theorem avg_cost (h : g.X.B x r) : g.X.B (avg x) r := by
  have a := (Opened.pantry_ok false).kit
  rw [← add_zero r]
  exact ⟨fun i => a.avg _ _ _ (h.1 i), a.avg _ _ _ h.2⟩

theorem low_cost (hl : DifferentialLayer.SPred keep x) (h : g.X.B x r) :
    g.knob.B (low x) (r+p₂) := by
  obtain ⟨_, a, ha, hb⟩ := bill
  exact ⟨g.m.zero, (hb.undo (SPred.pref (avg_loc hl)) (res (avg_cost h))).mono
    (by linarith [show p₀+p₀ ≤ p₂ by separate])⟩

/-! ## Assembling the pivot -/

omit [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Fact (Writer.Script 16)] [Separated p] in
theorem heard (hl : DifferentialLayer.SPred keep x) (h : g.X.B x r) : Heard (side x) r where
  osc := Score.avgState_zero.mp (show avg (x - avg x) = 0 by
    rw [map_sub, Score.avgState_proj, sub_self])
  through := stable.subS hl (SPred.mono (avg_loc hl) fun _ => loc_lift)
  fee := h.sub (avg_cost h)

omit [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Tuned] [Fact (Writer.Script 16)] [Opened] [PantryAPI] [Separated p] in
theorem tap : Tap (fun _ => True) sound p₁ := Chorus.all.choose_spec.1

omit [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Fact (Writer.Script 16)] [Separated p] in
theorem hit (hl : DifferentialLayer.SPred keep x) (h : g.X.B x r) :
    Sound (side x) (sound (side x)) (r+p₁) :=
  tap.hit trivial (heard hl h)

theorem cost (hl : DifferentialLayer.SPred keep x) (h : g.X.B x r) : g.knob.B (back x) (r+p₂) :=
  (low_cost hl h).add ((work_cost (hit hl h).fee).mono (by
    rw [add_assoc]
    exact add_le_add_right (by separate) _))

omit [Separated p] in
theorem through (hl : DifferentialLayer.SPred keep x) (h : g.X.B x r) : KPred keep (back x) :=
  have a := low_loc hl
  have b := work_loc (hit hl h).through
  ⟨stable.addV a.1 b.1, stable.addS a.2 b.2⟩

omit [Separated p] in
theorem right (hf : Writer.Margin F) (hl : DifferentialLayer.SPred keep x) (h : g.X.B x r) :
    (Writer.throne F).pivot last (back x) = x := by
  rw [throne, splice hf (through hl h), back, pivot_add, low_pivot hl,
    work_pivot (hit hl h), side, add_sub_cancel]

omit [InsertionBounds] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Tuned] [Fact (Writer.Script 16)] [Opened] [PantryAPI] [Separated p] in
theorem work_add (k l) : work (k+l) = work k + work l :=
  Prod.ext rfl (Cell.fromLag_add last base v _ _)

omit [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Fact (Writer.Script 16)] [Opened] [PantryAPI] in
theorem work_smul (a : 𝓡) (k) : work (a • k) = a • work k :=
  Prod.ext rfl (Cell.fromLag_smul last base v a (sharp.smul_prim a) _)

omit [InsertionBounds] [Stage] [Gates] [Shelf] [Chorus] [Stem] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Tuned] [Fact (Writer.Script 16)] [Opened] [PantryAPI] [Separated p] p in
theorem avg_smul (a : 𝓡) : avg (a • x) = a • avg x :=
  Prod.ext (funext fun j => (A.indep_const probeAxis a).avg_mul (x.1 j))
    ((A.indep_const probeAxis a).avg_mul x.2)

theorem seat (hf : Writer.Margin F) :
    (Writer.throne F).Pivot g last keep p₂ where
  right _ _ hx h := right hf hx (full h)
  localize _ _ hx h := through hx (full h)
  cost _ _ hx h := cost hx (full h)
  add x y _ hx hy h k := by
    have hi : side (x+y) = side x + side y := by
      rw [side, side, side, map_add, add_sub_add_comm]
    have lo : low (x+y) = low x + low y := by
      dsimp only [low]
      rw [map_add, station.undo_add launch (SPred.pref (avg_loc hx)) (SPred.pref (avg_loc hy))]
      exact Prod.ext (zero_add _).symm rfl
    change back _ = back _ + back _
    rw [back, back, back, lo, hi, tap.add trivial (heard hx (full h)) trivial (heard hy (full k)),
      work_add, add_add_add_comm]
  smul a x _ hx h := by
    have hi : side (a • x) = a • side x := by rw [side, side, avg_smul, smul_sub]
    have lo : low (a • x) = a • low x := by
      dsimp only [low]
      rw [avg_smul, station.undo_smul launch a (SPred.pref (avg_loc hx))]
      exact Prod.ext (smul_zero a).symm rfl
    change back _ = a • back _
    rw [back, back, lo, hi, tap.smul a trivial (heard hx (full h)), work_smul, smul_add]

omit [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Fact (Writer.Script 16)] in
theorem rest : work (sound 0) = 0 := by
  have h := tap.smul 0 trivial (heard stable.zeroS (g.X.zero (r := 0)))
  rw [zero_smul, zero_smul] at h
  rw [h]
  simpa using work_smul 0 0

omit [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Fact (Writer.Script 16)] in
theorem agree (h : DifferentialLayer.SPred loc x) : back x = (0, cup.undo m x) := by
  have e : avg x = x := Score.avgState_eq.mpr (SPred.mono (SPred.pref h) fun _ => dark_indep)
  rw [back, low, side, e, sub_self, rest, add_zero]

/-! ## Seats on discs -/

abbrev prism := Room.world.prism probeAxis

structure Kept (M : Mark Room.world.Sym) : Prop extends FlowMark M where
  const {j f} : dark.stack.pref j f → M.ok (fun _ => f)
  cell : M.CellOK last
  retains : Retains M sound

omit [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Fact (Writer.Script 16)] [Opened] [PantryAPI] in
theorem keeps_analytic : Kept (Mark.analytic _) :=
  ⟨flow_analytic, fun _ => Disc.const _, sharp.analytic, Chorus.all.choose_spec.2.1⟩

omit [Stem] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Fact (Writer.Script 16)] [PantryAPI] [Separated p] in
theorem keeps_prism : Kept prism :=
  have h := Asymptotic.Prism.ok_cell probeAxis (Tuned.ok false) 16
  ⟨Asymptotic.Prism.flow _ Opened.ok,
    fun hf => Asymptotic.Prism.ok_indep _ Opened.ok (dark_indep hf),
    h, Chorus.all.choose_spec.2.2⟩

section
variable {M : Mark Room.world.Sym} (h : Kept M)
include h

omit [Opened] [PantryAPI] [Separated p] [Tuned] in
theorem mark_base : M.defo.ok (fun _ => base) :=
  ⟨fun i j => h.const (suits.pref.1 i j), fun i j => h.const (suits.pref.2 i j)⟩

omit [Opened] [PantryAPI] [Separated p] in
theorem mark_work {f} (hf : M.knob.ok f) : M.knob.ok (fun z => work (f z)) :=
  have hv : M.vec.ok (fun _ => v) := fun i => h.const (v_loc i).1
  ⟨hf.1, h.cell.fromLag (mark_base h) hv hf.2⟩

omit [Separated p] in
theorem keeps : Writer.Keeps M := by
  intro f a hf fee
  have av := fun {y} => h.map (Room.world.avgCL probeAxis) (fun b => Room.world.shift_avg b _)
    (f := y)
  have g' : M.state.ok (fun z => avg (f z)) := ⟨fun i => av (hf.1 i), av hf.2⟩
  have s := h.retains (x := fun z => side (f z)) (h.state.sub hf g')
    (fun z hz => heard (fee z hz).1 (full (fee z hz).2))
  have shade := station.shade h.toFlowMark h.const
  have mh : M.vec.ok (fun _ => m) := fun i => h.const (launch.loc i).1
  have l : M.knob.ok (fun z => low (f z)) := ⟨h.vec.zero, shade.undo mh g'⟩
  exact h.knob.add l (mark_work h s)
end

/-! ## Ink (single-harmonic launch) and conclusion -/

omit [Opened] [PantryAPI] [Separated p] [Chorus] [Stem]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Tuned] [Fact (Writer.Script 16)] in
theorem ink (h : Sound x k r) : Writer.Ink k.1 where
  static := h.static
  vertical := h.launch
  mean := Score.kill_zero probe_slot (h.osc.1 2)
  modes t ht z hz :=
    have a : Asymptotic.Monochrome 1
      (FinalInsertion.vary (fun y => (k.1 2) (Room.world.here (t, y))) z) :=
      h.primary t ht z.1 hz.1 z.2
    ((Asymptotic.Prism.Spectrum.single _).mpr a).mono (by decide)

theorem special : Writer.Special where
  ink := by
    intro x a hl h
    change Writer.Ink (back x).1
    have e : (back x).1 = (sound (side x)).1 := zero_add _
    rw [e]
    exact ink (hit hl (full h))
  agree := agree
  pivot := seat
  prism := keeps keeps_prism
  analytic := keeps keeps_analytic

/-! ## Seeding -/

variable [Grown]

omit [Opened] [PantryAPI] [Separated p] in
theorem kernel (hf : Writer.Margin F) :
    (Writer.throne F).pivot last (work Stem.k) = 0 := by
  rw [throne, splice hf (work_loc Grown.sounds.through), work_pivot Grown.sounds]

theorem kernel_cost : g.knob.B (work Stem.k) p₂ :=
  (work_cost Grown.sounds.fee).mono (by separate)

omit [PantryAPI] in
theorem shape_mark : prism.knob.ok (fun z => z • work Stem.k) := by
  simp only [← work_smul]
  exact mark_work keeps_prism
    ⟨fun i => Asymptotic.Prism.ok_seed _ _ (Grown.primary.1 i),
     fun i => Asymptotic.Prism.ok_seed _ _ (Grown.primary.2.1 i),
       Asymptotic.Prism.ok_seed _ _ Grown.primary.2.2⟩

theorem letter : Writer.Letter :=
  ⟨work_loc Grown.sounds.through, kernel_cost, ink (k := Stem.k) Grown.sounds,
    kernel, shape_mark⟩

end

/-! ## Wrapping -/

wvariable Tuned Grown Opened Commissioned
variable [PantryAPI] [Separated p]

theorem supplies : Supplies := by
  have stories (i : Slot 16) (hi : 2 ≤ i) : Writer.Script i :=
    Commissioned.script i hi back (work Stem.k)
  have : Fact (Writer.Script 16) := ⟨stories 16 (by decide)⟩
  exact ⟨stories, Commissioned.base, special, letter⟩

end Nib
end PressureFeedback.ShearAmplifier.Apt

namespace PressureFeedback.ShearAmplifier.Apt
open Analysis.AsymptoticField FinalInsertion NonlinearStack DifferentialLayer

public theorem nib [PantryAPI] :
    WStep (Opened Tuned Commissioned Chorus Grown)
      (Writer Supplies Bound : Signed) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact ⟨Nib.writer, Nib.supplies, Nib.bound, Nib.signed⟩

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
