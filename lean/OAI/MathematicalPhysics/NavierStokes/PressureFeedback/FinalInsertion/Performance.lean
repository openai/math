module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.TrayTariff
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Paid
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SingleSlotEstimatesWithPivot
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol
set_option autoImplicit false

variable [Scale] [p : Params]

open SymbolAlgebra DifferentialLayer
open scoped Matrix.Norms.Elementwise

variable [Room] [Stage] [Gates] [Writer] [Radio] [InsertionBounds]

namespace Rehearsal

-- Keep the common class hypotheses in scope throughout these private helpers.

/-! ## Prices and gating: dark to normal -/

abbrev little := p.B 812.55
abbrev high := p.B 812.62
abbrev big := p.B 812.7

/-- Removing moon only lightens the stellar tests. -/
class Skyward : Prop where
  moon : (pantry false).stars ⊆ (pantry true).stars

variable [HarmonicTransfer.FarApart]

section

omit [Scale] [Room] [Stage] [Gates] [Writer] [Radio] [InsertionBounds]

theorem little_le_high : little ≤ high := by separate
theorem high_le_big : high ≤ big := by separate
theorem little_le_big : little ≤ big := little_le_high.trans high_le_big

end

variable [Skyward] [PantryAPI] [Opened]
variable {d : Bool}

omit [Stage] [Gates] [Writer] [Radio] [HarmonicTransfer.FarApart] in
theorem test_lift {i j g a} (h : ((stock true).test i j).B g a) :
    ((stock d).test i j).B g a := by
  cases d
  · have k := (Opened.pantry_ok true).kit.test.mp h
    refine (Opened.pantry_ok false).kit.test.mpr ⟨⟨k.tame, ?_, k.filed⟩, k.day⟩
    exact fun s hs => k.lit s (Skyward.moon hs)
  · exact h

omit [Stage] [Gates] [Writer] [Radio] [HarmonicTransfer.FarApart] in
theorem F_lift {x a} (h : (stock true).F.B x a) : (stock d).F.B x a :=
  ⟨fun i j => test_lift (h.1 i j), fun i j => test_lift (h.2 i j)⟩

omit [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] in
theorem defo_lift {j F} (h : DifferentialLayer.DPred ((score true).stack.pref j) F) :
    DifferentialLayer.DPred ((score d).stack.pref j) F :=
  ⟨fun i k => pref_lift (h.1 i k), fun i k => pref_lift (h.2 i k)⟩

omit [Writer] [Radio] [HarmonicTransfer.FarApart] in
theorem token_lift {x F η} (h : Token d x F η) : Token false x F η := by
  cases d
  · exact h
  · exact ⟨h.dial, defo_lift h.loc, F_lift h.near, h.small, by simp⟩

variable {i : Slot 16}

omit [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] in
theorem legal_lift {x} (h : (flag true).Legal i x) : (flag d).Legal i x :=
  ⟨⟨⟨h.reg, h.loops, h.jet⟩, fun p hp i a ha => h.gated p hp i a (gate_sub ha), h.early⟩, h.small⟩

variable [Tuned]

open Radio
variable {x : Dial}

omit [Tuned] [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward]
    [PantryAPI] [Opened] in
theorem racks (h : legal x) (d) (j) : (flag d).Legal j (rack x j) := by
  by_cases e : j = 1
  · rw [e, rack, Pi.single_eq_same]
    exact legal_lift h
  · rw [rack, Pi.single_eq_of_ne e]
    exact Banner.Legal.zero

omit [Tuned] [Writer] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
    [Opened] in
theorem racks_ok (h : legal x) : isle.Legal (flag d) 2 (rack x) :=
  fun j _ _ => racks h d j

variable [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act]
    [HarmonicTransfer.Material.Farm] [Receives] [Supplies] [StationLaw] [Isle.Theory]

section

variable {j : Node 16}

omit [Writer] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [Supplies] [StationLaw] [Isle.Theory] in
theorem lo (i : Slot 16) : isle.start ≤ i.castSucc := Receives.start ▸ Fin.zero_le _
omit [Scale] p [Room] [Stage] [Gates] [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward]
  [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives] [Supplies] [StationLaw] [Isle.Theory] in
theorem hi (h : i < 2) : i.succ ≤ 2 := h

omit [Writer] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [Supplies] [StationLaw] [Isle.Theory] in
theorem q_issue (d) (ii : i < 2) :
    (isle.jar i).Issue (flag d) (pantry d) terms i cupFee :=
  (Receives.ready d i (lo i) (hi ii)).issue

omit [Writer] [HarmonicTransfer.FarApart] [Skyward]
  [Opened] [Tuned] [Supplies] [StationLaw] [Isle.Theory] in
theorem q_play (h : legal x) (d) (ii : i < 2) :
    (isle.jar i).Play (flag d) (pantry d) terms i cupFee (rack x i) :=
  (q_issue d ii).play (racks h d i)

omit [Writer] [HarmonicTransfer.FarApart] [Skyward]
  [PantryAPI] [Opened] [Tuned] [Supplies] [StationLaw] in
theorem q_facts (d) (ii : i < 2) : isle.Facts (flag d) (pantry d) terms i :=
  (Receives.ready d).slot (lo i) (hi ii)

omit [Writer] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Supplies] [StationLaw] in
theorem q_tide (d) (jj : j ≤ 2) : isle.TideFacts (flag d) (pantry d) cupFee j :=
  ((Receives.ready d).mono jj).tide (Tuned.heading d)

/-! ## The spliced flight -/

section
variable (x)

omit [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [StationLaw] [Isle.Theory] in
theorem q_frame (jj : j ≤ 2) :
    (flight x).F j = isle.ref (rack x) j := by
  rcases jj.lt_or_eq with h | rfl
  · exact ite_eq_left h
  · dsimp only [flight]
    rw [ite_eq_right (lt_irrefl _), Supplies.start, Isle.ref, Receives.base]

section

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives] [Supplies] [StationLaw] [Isle.Theory]

theorem k_frame (jj : 2 ≤ j) :
    (flight x).F j = Writer.lead j + isle.tide (rack x) 2 := ite_eq_right jj.not_gt

theorem q_cup (ii : i < 2) : (flight x).cup i = (isle.jar i).cup := ite_eq_left ii
theorem k_cup (ii : 2 ≤ i) : (flight x).cup i = Writer.cup i := ite_eq_right ii.not_gt

theorem q_m (ii : i < 2) : (flight x).m i = (isle.jar i).m (rack x i) := ite_eq_left ii
theorem k_m (ii : 2 ≤ i) : (flight x).m i = Writer.m i := ite_eq_right ii.not_gt

end

section

omit [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [StationLaw] [Isle.Theory]

theorem start : (flight x).F 0 = root := by
  rw [q_frame x (Fin.zero_le _), ← Receives.start, Isle.ref_start, Receives.base]

theorem link (i : Slot 16) :
    (flight x).F i.succ = (flight x).F i.castSucc +
      ((flight x).cup i).offset ((flight x).m i) := by
  rcases lt_or_ge i 2 with h | h
  · have le := Fin.castSucc_lt_succ.le.trans (hi h)
    rw [q_frame x (hi h), q_frame x le, q_cup x h, q_m x h]
    exact isle.ref_succ _ (lo i)

  · have le : 2 ≤ i.castSucc := h
    rw [k_frame x (le.trans Fin.castSucc_lt_succ.le), k_frame x le, k_cup x h, k_m x h,
      (Supplies.script _ h).link, add_right_comm]

theorem good (i) : ((flight x).cup i).Good (score true) i := by
  rcases lt_or_ge i 2 with h | h
  · rw [q_cup x h]
    exact (q_issue true h).good
  · rw [k_cup x h]
    exact (Supplies.script _ h).good

theorem zero (i) : ((flight x).cup i).small = 0 := by
  rcases lt_or_ge i 2 with h | h
  · rw [q_cup x h]
    exact Receives.flat _ h
  · rw [k_cup x h]
    exact (Supplies.script _ h).flat

end

omit [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [StationLaw] [Isle.Theory] in
theorem listens (i) : ((flight x).cup i).Station (score true) i :=
  ⟨good x i, Tuned.ok true, SingleAngleGeometry.settles_zero (zero x i)⟩

end

variable (hx : legal x)
include hx

section

omit [HarmonicTransfer.FarApart] [Skyward] [Opened] [StationLaw] [Isle.Theory]

theorem issue (i) : SingleAngleGeometry.Launch (score true) i ((flight x).m i) := by
  rcases lt_or_ge i 2 with h | h
  · rw [q_m x h]
    exact (q_play hx true h).launch
  · rw [k_m x h]
    exact (Tuned.heading true).fits.vertical_launch (Supplies.script _ h).voice

theorem slot (i) : ((flight x).cup i).SlotFacts (score true) i ((flight x).m i) :=
  (listens x i).slot (issue hx i)

theorem loc (d j) : DifferentialLayer.DPred ((score d).stack.pref j) ((flight x).F j) := by
  induction j using Fin.induction with
  | zero => rw [start]; exact Tuned.root_loc _
  | succ i ih =>
    rw [link]
    exact (Stack.Structure.pref_inv (Tuned.setup d).toStructure _).addD
      (DPred.mono ih (fun _ => Stack.Structure.pref_succ ((Tuned.setup d)).toStructure i))
      (DPred.mono (slot hx i).offset fun _ h => pref_lift h.1)

end

omit [StationLaw] in
/-- We only need this price at parent nodes. -/
theorem frame_fee (d) (i : Slot 16) :
    (stock d).F.B ((flight x).F i.castSucc) little := by
  apply F_lift
  have le : cupFee ≤ little := by unfold cupFee; separate
  have tide (j) (jj : j ≤ 2) : (stock true).F.B (isle.tide (rack x) j) little :=
    ((q_tide true jj).F ((racks_ok hx).mono jj)).mono le
  rcases lt_or_ge i 2 with h | h
  · have jj := Fin.castSucc_lt_succ.le.trans (hi h)
    rw [q_frame x jj, Isle.ref, Receives.base]
    exact ((Opened.root_fee true).mono (by separate)).add (tide _ jj)
  · have s := Supplies.script i h
    obtain ⟨_, ha, pr, _⟩ := s.prices true
    rw [k_frame x (show 2 ≤ i.castSucc from h), ← s.ref]
    exact (pr.F.mono (untax pr.pos.le ha)).add (tide _ le_rfl)

variable {z : XA} {t : 𝓡}

omit hx p [Stage] [Gates] [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward]
  [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives] [Supplies] [StationLaw] [Isle.Theory] in
theorem join (F G : DifferentialLayer.Defo Room.world.Sym) (z t) :
    Room.world.pathF z (F + G) t = Room.world.pathF z F t + Room.world.pathF z G t :=
  Prod.ext (A.mat_add _ F.1 G.1) (A.mat_add _ F.2 G.2)

omit [StationLaw] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] in
theorem writing (hz : z.1 ∈ Room.world.W) (hs : z.1 ∉ buy) (ht : t ∈ Room.world.U)
    (j) :
    Room.world.pathF z ((flight x).F j) t =
    Room.world.pathF z (Writer.lead (max j 2)) t := by
  have dormant (j) (jj : j ≤ 2) : Room.world.pathF z (isle.tide (rack x) j) t = 0 :=
    (q_tide true jj).dormant ((racks_ok hx).mono jj) hz (fun h => hs (Receives.shore h)) t ht
  rcases le_total j 2 with h | h
  · rw [q_frame x h, max_eq_right h, Supplies.start, Isle.ref, Receives.base, join,
      dormant _ h, add_zero]
  · rw [k_frame x h, max_eq_left h, join, dormant _ le_rfl, add_zero]

omit [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] in
theorem sold (hz : z.1 ∈ Room.world.W) (hs : z.1 ∈ sell)
    (ht : t ∈ Room.world.U)
    (jj : 2 ≤ j) :
    Room.world.pathF z ((flight x).F j) t = Room.world.pathF z (Writer.lead j) t := by
  rw [writing hx hz (apart hs) ht, max_eq_left jj]

omit [HarmonicTransfer.FarApart] [Skyward] [Opened] [StationLaw] in
theorem q_suits (d) (ii : i < 2) :
    (isle.jar i).cup.Suits (score d) i ((flight x).F i.castSucc) :=
  have jj := Fin.castSucc_lt_succ.le.trans (hi ii)
  (q_facts d ii).suits ((racks_ok hx).mono jj) (loc hx d i.castSucc)
    (fun _ _ _ _ => by rw [q_frame x jj])

section

omit [HarmonicTransfer.FarApart] [Skyward] [Opened]

theorem suits (i) :
    ((flight x).cup i).Suits (score true) i ((flight x).F i.castSucc) := by
  have hf := loc hx true i.castSucc
  rcases lt_or_ge i 2 with h | h
  · rw [q_cup x h]
    exact q_suits hx true h
  · rw [k_cup x h]
    refine ⟨hf, ?_⟩
    intro z hz ha t ht
    have s := Supplies.script i h
    have e := sold hx hz (s.shore hz (active_lift ha)) ht (show 2 ≤ i.castSucc from h)
    rw [s.ref]
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem fits (i) :
    ((flight x).cup i).Fits (score true) i ((flight x).m i) ((flight x).F i.castSucc) :=
  (slot hx i).fits (suits hx i)

theorem margin : Writer.Margin ((flight x).F 16) where
  pref := loc hx false 16
  agree hz hs t ht := sold hx hz hs ht (by decide)

theorem path : (flight x).Path (score true) :=
  ⟨issue hx, good _, zero _, suits hx, link _⟩

theorem reception (hz : z.1 ∈ Room.world.W) (hs : z.1 ∉ sell) (ht : t ∈ Room.world.U)
    (j) :
    Room.world.pathF z ((flight x).F j) t =
    Room.world.pathF z (isle.ref (rack x) (min j 2)) t := by
  induction j using Fin.induction with
  | zero =>
    rw [min_eq_left (Fin.zero_le _), q_frame x (Fin.zero_le _)]
  | succ i ih =>
    rcases lt_or_ge i 2 with h | h
    · rw [min_eq_left (hi h), q_frame x (hi h)]
    · have jj : 2 ≤ i.castSucc := h
      have ha : ¬(score true).Active i z := fun a =>
        hs ((Supplies.script i h).shore hz (active_lift a))
      rw [((path hx).tread (Tuned.ok true) i hz).blank ha ht, ih, min_eq_right jj,
        min_eq_right (jj.trans Fin.castSucc_lt_succ.le)]

end

omit [StationLaw] in
theorem q_fit (d) (ii : i < 2) :
    (isle.jar i).Fit (flag d) (pantry d) terms i (rack x i) ((flight x).F i.castSucc) := by
  exact (q_play hx d ii).fit (q_suits hx d ii) ((frame_fee hx d i).mono little_le_big)

def plain (x : Dial) (i) :=
  ((flight x).cup i).seat ((flight x).m i) ((flight x).F i.castSucc)

/-- K ordinary slots, dark score; no change of aperture needed here for the prices. -/
theorem k_plain (d) (ii : 2 ≤ i) {a} (ha : little ≤ a) :
    (plain x i).Ready (stock d) ((score true).cell i)
      ((score true).stack.compactAt i.succ) a a := by
  have h : ∃ b, tax b ≤ little ∧
      ((flight x).cup i).Priced (stock d) b b ∧
      ((flight x).cup i).Cheap (stock d) b ((flight x).m i) := by
    rw [k_cup x ii, k_m x ii]
    exact (Supplies.script _ ii).prices d
  obtain ⟨_, hb, hp, hc⟩ := h
  exact (SingleAngleGeometry.Paid.bill ⟨hp, Tuned.ok true, good x i⟩ (issue hx i) hc).ready
    (suits hx i) ((frame_fee hx d i).mono ha) (hb.trans ha) (hb.trans ha)

omit hx [Skyward] [PantryAPI] [Opened] [Tuned] [StationLaw] [Isle.Theory] in
theorem tariff (x : Dial) (i) :
    ∃ p₀ c, p₀ ≤ big ∧ ((flight x).cup i).Priced (stock true) p₀ c := by
  rcases lt_or_ge i 2 with h | h
  · rw [q_cup x h]
    obtain ⟨_, _, h₁, _, _, hp, _⟩ := (q_issue true h).bill
    exact ⟨_, _, untax (hp.pos.le.trans hp.le) h₁, hp⟩
  · rw [k_cup x h]
    obtain ⟨_, ha, hp, _⟩ := (Supplies.script i h).prices true
    exact ⟨_, _, (untax hp.pos.le ha).trans little_le_big, hp⟩

theorem ticket : (flight x).Ticket := by
  have le : big ≤ Flight.entry := by separate
  constructor
  · intro i j
    obtain ⟨_, _, pp, hp⟩ := tariff x i
    exact test_norm ((hp.k j).mono (pp.trans le))
  · intro i k j
    obtain ⟨_, _, pp, hp⟩ := tariff x i
    exact test_norm ((hp.P k j).mono (hp.le.trans (pp.trans le)))
  · intro i j
    rcases lt_or_ge i 2 with h | h
    · rw [q_m x h]
      exact test_norm (((q_fit hx true h).ready.knob_bound.1 j).mono le)
    · exact test_norm (((k_plain hx true h little_le_big).knob_bound.1 j).mono le)

omit hx in
theorem agrees [Chosen] (hx : legal Chosen.dial) : Agreement :=
  ⟨racks_ok hx, path hx, ticket hx, start _,
    fun hz hs j _ ht => reception hx hz hs ht j,
    fun hz hs j _ ht => writing hx hz hs ht j⟩

end

variable [CellTheory] [SolverTheory]
variable {F : DifferentialLayer.Defo Room.world.Sym} {η : 𝓡}

/-! ## The fast solve -/

omit [Writer] [Radio] [Skyward] [PantryAPI] [Opened] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem cell_final (d) :
    CellLaw (stock d) ((score d).cell 16) high (target 16) := by
  exact Tuned.cell d 16 (by separate)

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem final_seat (x F η) :
    (volley x F η).seat 16 = Writer.throne ((flight x).F 16) := rfl

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem prior_seat (x F η) (ii : i < 16) :
    (volley x F η).seat i = plain x i := by
  dsimp only [volley, Batch.seat]
  rw [ite_eq_right ii.ne]; rfl

omit [CellTheory] [SolverTheory] p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward]
  [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives] [Supplies] [StationLaw] [Isle.Theory] in
theorem jar_seat (x) (ii : i < 2) :
    plain x i = (isle.jar i).seat (rack x i) ((flight x).F i.castSucc) := by
  rw [plain, q_cup x ii, q_m x ii]; rfl

omit [Writer] [Radio] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem cp_smul {j a} (c : 𝓡) (h : (score d).stack.compactAt j a) :
    (score d).stack.compactAt j (c • a) := by
  rw [Algebra.smul_def]
  exact Stack.Structure.compact_mul (Tuned.setup d).toStructure ((Tuned.setup d).constants _ _) h

section

omit [CellTheory] [SolverTheory]

theorem final_plain (d) (hx : legal x) :
    (plain x 16).Ready (stock d) ((score true).cell 16)
      ((score true).stack.compactAt 17) high high :=
  k_plain hx d (by decide : (2 : Slot 16) ≤ 16) little_le_high

theorem pivot_final (d F η) (hx : legal x) :
    ((volley x F η).seat 16).Pivot (stock d)
      ((score d).cell 16) ((score d).stack.compactAt 17) high := by
  rw [final_seat]
  cases d
  · exact Supplies.special.pivot (margin hx)
  -- In dark mode, agree with the ordinary pivot on its dark subspace.
  have p := (final_plain true hx).toPivot
  have agree {z} (pz : DifferentialLayer.SPred ((score true).stack.compactAt 17) z) :
      Writer.back z = (plain x 16).back z :=
    Supplies.special.agree pz
  change ({ plain x 16 with back := Writer.back } : Seat _).Pivot _ _ _ _
  constructor
  all_goals dsimp only [Seat.pivot]
  · intro z r pz hz
    rw [agree pz]
    exact p.right pz hz
  · intro z r pz hz
    rw [agree pz]
    exact p.localize pz hz
  · intro z r pz hz
    rw [agree pz]
    exact p.cost pz hz
  · intro z z' r pz pz' hz hz'
    have dark := Stack.Structure.compact_inv (Tuned.setup true).toStructure 17
    rw [agree (dark.addS pz pz'), agree pz, agree pz']
    exact p.add pz pz' hz hz'
  · intro a z r pz hz
    rw [agree (z := a • z) ⟨fun i => cp_smul a (pz.1 i), cp_smul a pz.2⟩, agree pz]
    exact p.smul a pz hz

theorem bench_final (d F η) (hx : legal x) :
    Bench (score d).stack (stock d) 16 ((volley x F η).seat 16) high (target 16) where
  toStructure := (Tuned.setup d).toStructure
  toPivot := pivot_final d F η hx
  stock := gaugeOK d
  cell := cell_final d
  large := by
    exact lt_of_le_of_lt (show tax high ≤ tax big by unfold tax; separate)
      (Opened.terms_ok.tax_lt_a 16)
  F_local := DPred.mono (loc hx d 16)
    (fun _ => Stack.Structure.pref_succ (Tuned.setup d).toStructure 16)
  knob_local :=
    have k := (final_plain d hx).knob_loc
    ⟨fun i => loc_lift (k.1 i), SPred.mono k.2 fun _ => loc_lift⟩
  F_fee := (frame_fee hx d 16).mono little_le_high
  knob_fee := (final_plain d hx).knob_bound
  frozen_eq := by rw [dark_stack_cell]; exact (fits hx 16).zero

end

omit [Writer] [Radio] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem prior_loc (d) (hi : i < 16) :
    (score d).stack.compactAt i.succ = (score true).stack.compactAt i.succ := by
  cases d
  · funext f
    exact propext ⟨fun h => ⟨dark_pref h.1 (h.1.1 _ hi), h.2⟩, loc_lift⟩
  · rfl

omit [SolverTheory] in
theorem seat (hx : legal x) (d F η i) :
    ((volley x F η).seat i).Ready (stock d)
      ((score d).cell i) ((score d).stack.compactAt i.succ) big big := by
  rcases (Fin.le_last i).lt_or_eq with h | e
  swap
  · subst i
    have r := (bench_final d F η hx).ready
      (show 4 * tax high ≤ big by unfold tax; separate)
    exact { r with
      knob_bound := r.knob_bound.mono high_le_big
      F_bound := r.F_bound.mono high_le_big
      cost := fun _ _ hz hb => (r.cost hz hb).mono (by gcongr; exact high_le_big) }
  rw [prior_seat x F η h]
  rcases lt_or_ge i 2 with ii | ii
  · rw [jar_seat x ii]
    exact (q_fit hx d ii).ready
  rw [prior_loc d h, dark_cell d]
  exact k_plain hx d ii little_le_big

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem seed_formula (x F η i) :
    (volley x F η).seed i = ((volley x F η).seat i).knob +
      (if i = 16 then η • Writer.shape else 0) := rfl

omit [SolverTheory] in
theorem ready (h : Token d x F η) :
    NonlinearStack.Ready (score d).stack (stock d) terms (volley x F η) 17 where
  F_loc j _ := loc h.dial d j
  seat i _ := seat h.dial d F η i
  seam i _ := by
    rw [dark_stack_cell]
    have hh := (fits h.dial i).child.trans (link x i).symm
    change (stock d).F.B (((score true).cell i).fChild ((flight x).F i.castSucc)
      (((flight x).cup i).v ((flight x).m i)) - (flight x).F i.succ) _
    rw [hh, sub_self]
    exact Gauge.zero _
  root_loc := h.loc
  root_close := by
    change (stock d).F.B (F - (flight x).F 0) _
    rw [start]
    exact h.near
  seed_loc i _ := by
    rw [seed_formula]
    have k := Stack.Structure.compact_inv (Tuned.setup d).toStructure i.succ
    apply Cell.Inv.addK k (seat h.dial d F η i).knob_loc
    split
    · subst i
      cases d
      · have h := Supplies.letter.loc
        exact ⟨fun i => cp_smul η (h.1 i), fun i => cp_smul η (h.2.1 i), cp_smul η h.2.2⟩
      · rw [h.dark rfl, zero_smul]
        exact Cell.Inv.zeroK k
    · exact Cell.Inv.zeroK k

  seed_close i _ := by
    rw [seed_formula, add_sub_cancel_left]
    split
    · subst i
      cases d
      · have sm := h.small
        rw [slack, norm_cpowN] at sm
        refine ((gaugeOK false).pay_knob.smul Supplies.letter.fee sm).mono ?_
        change _ ≤ -(p.B 818)
        separate
      · rw [h.dark rfl, zero_smul]
        exact Gauge.zero _
    · exact Gauge.zero _

omit [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
/-- Same model across pricing modes. -/
theorem play_eq (x F η d) :
    play x F η = solve (score d).stack (volley x F η) 17 :=
  solve_congr ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem result (h : Token d x F η) :
    Yield (score d).stack (stock d) terms (volley x F η) 17 (play x F η) := by
  rw [play_eq _ _ _ d]
  exact (Tuned.setup d).facts.yield (ready h)

omit [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem net_eq (x F η d) :
    net x F η = stress (score d).stack (volley x F η) 17 := by
  rw [net, play_eq _ _ _ d]
  rfl

/-! ## Stress leaders -/

omit [CellTheory] [SolverTheory] [StationLaw] in
theorem leadQ (hx : legal x) (d F η) (ii : i < 2) :
    lead (score d).stack (volley x F η) i = isle.offer i (rack x i) := by
  apply (q_facts d ii).embedded ((racks_ok hx).mono (hi ii))
  refine ⟨fun k hk => (hk.not_ge (lo k)).elim,
      fun _ _ k hk => (hk.not_ge (lo k)).elim, fun k _ hk => ?_⟩
  have h : k < 2 := (Fin.succ_le_succ_iff.mp hk).trans_lt ii
  exact ⟨q_m x h,
    (q_fit hx d h).rep rfl
      ((prior_seat x F η (h.trans (by decide))).trans (jar_seat x h))⟩

/-- In physical units. -/
def quote (x : Dial) (i : Slot 16) :=
  (terms.ell i.castSucc) ^ 2 • isle.offer i (rack x i)

omit [Stage] [Gates] [Writer] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem pay_eq (x : Dial) : pay x = quote x 0 + quote x 1 := by
  unfold quote
  rw [show rack x 0 = 0 by rw [rack, Pi.single_eq_of_ne (by decide)]]
  rw [show rack x 1 = x by rw [rack, Pi.single_eq_same]]
  rfl

def lot : Finset (Slot 16) := {0, 1}

omit [Room] [Stage] [Gates] [Writer] [Radio] [InsertionBounds] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem tray : TrayTariff terms lot 0 17 budget discount := by
  refine ⟨2, by decide, ?_, fun _ => ?_⟩
  · intro i hi
    simp only [lot, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> constructor <;>
      dsimp [Terms.total, terms, target, budget, discount, Master.toll, Master.gap] <;>
      separate
  · dsimp [Terms.total, terms, discount, Master.toll, Master.gap]
    separate

theorem item (h : Token d x F η) :
    Motor.Item (score d) (pantry d) (net x F η) (pay x) budget discount := by
  have u := ready h
  have fit := Tuned.setup d
  rw [net_eq x F η d, ← sub_zero (stress _ _ _), ← fit.stress_zero (u.mono (Fin.zero_le _))]
  rw [pay_eq, show quote x 0 + quote x 1 = ∑ i ∈ lot, quote x i by simp [lot]]
  apply tray.item fit u
  intro i hi
  have : ∀ k ∈ lot, k < 2 := by decide
  rw [leadQ h.dial d F η (this i hi)]
  rfl

/-! ## Launches -/

omit [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem ink_add {f g} (hf : Writer.Ink f) (hg : Writer.Ink g) : Writer.Ink (f + g) where
  static := hf.static.add hg.static
  vertical := (congrArg₂ (· + ·) hf.vertical hg.vertical).trans (Pi.single_add ..).symm
  mean := by rw [Pi.add_apply, map_add, hf.mean, hg.mean, add_zero]
  modes t ht z hz := by
    unfold vary
    simp only [Pi.add_apply, A.add_apply]
    exact BasicModes.add (hf.modes t ht z hz) (hg.modes t ht z hz)

omit [Writer] [Radio] [Skyward] [PantryAPI] [Opened] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem ink_smul (c : 𝓡) {f} (hf : Writer.Ink f) : Writer.Ink (c • f) where
  static := ((cell_final false).smul_init _ _).trans (congrArg (c • ·) hf.static)
  vertical := (congrArg (c • ·) hf.vertical).trans (Pi.single_smul ..).symm
  mean := by rw [Pi.smul_apply, (cell_final false).smul_avg, hf.mean, smul_zero]
  modes t ht z hz := by
    unfold vary
    simp only [Pi.smul_apply, A.smul_apply]
    exact BasicModes.smul c (hf.modes t ht z hz)

omit [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem probe {y : Room.world.Sym} {j} (hy : (score true).stack.pref j y)
    (t) (ht : t ∈ Room.world.U) (z) (hz : z ∈ (flag false).S) (ξ : 𝓡) :
    y (Room.world.here (t, z.1, z.2 + Pi.single 18 ξ)) = y (Room.world.here (t, z)) :=
  hy.2 (t, z) ⟨ht, hz⟩ 16 _ (.inr ⟨rfl, fun _ h => by rw [Pi.single_eq_of_ne h]⟩)

/-- Admissible emission symbol. -/
structure Pitch (i : Slot 16) (m : DifferentialLayer.Vec Room.world.Sym) : Prop where
  static : A.Static (m 2)
  vertical : m = Pi.single 2 (m 2)
  mean : ((score false).cell i).avg (m 2) = 0

def melody (x : Dial) (i : Slot 16) :=
  if i < 2 then (isle.jar i).reed.voice (rack x i) else Writer.vowel i

abbrev volume := exp (p.B 806)
abbrev fit := (Tuned.heading true).fits

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem melody_v (x i) :
    (flight x).m i = Room.world.vertical (melody x i) := by
  unfold flight melody
  split <;> simp [*, Jar.m, Writer.m]

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem melody_at (x i) :
    (flight x).m i 2 = Room.world.printZ (melody x i) := by
  rw [melody_v, World.vertical, Pi.single_eq_same]

section
variable (hx : legal x)
include hx

omit [CellTheory] [SolverTheory] [HarmonicTransfer.FarApart]
  [Skyward] [Opened] [Tuned] [StationLaw] [Isle.Theory] in
theorem voice (i) : (flag true).Voice i (melody x i) := by
  unfold melody
  split
  · exact (q_play hx true ‹_›).voice
  · exact (Supplies.script _ (le_of_not_gt ‹_›)).voice

section

omit [CellTheory] [SolverTheory] [HarmonicTransfer.FarApart] [Skyward] [Opened] [StationLaw] [Isle.Theory]

theorem pitch (i) : Pitch i ((flight x).m i) where
  static := by rw [melody_at]; exact fit.static (voice hx i).toNice
  vertical := by rw [melody_at]; exact melody_v x i
  mean := congrFun (issue hx i).mean 2

theorem frozen_ink : Writer.Ink ((flight x).m 16) := by
  have k := pitch hx 16
  refine ⟨k.static, k.vertical, k.mean, fun t ht z hz => ?_⟩
  unfold vary
  rw [funext (probe ((issue hx 16).loc 2).1 t ht z hz)]
  exact BasicModes.const _

theorem bound (i) : ‖(flight x).m i 2‖ ≤ volume := by
  rw [melody_at, fit.norm_printZ (voice hx i).toNice]
  unfold melody
  split
  · intro z hz
    rw [(q_play hx true ‹_›).volume z hz]
    exact Receives.voices _ ‹_› _ hz
  · exact (Supplies.script _ (le_of_not_gt ‹_›)).size

end

end

section
variable (h : Token false x F η)
include h

theorem prior (ii : i < 16) : (play x F η).m i = (flight x).m i := by
  have k := (result h).latch i (Fin.le_last _)
  rw [seed_formula, ite_eq_right ii.ne, add_zero, prior_seat x F η ii] at k
  exact sub_eq_zero.mp (congrArg Prod.fst k.symm)

theorem final_ink : Writer.Ink ((play x F η).m 16) := by
  have k := result h
  have hz := (bench_final false F η h.dial).pivot_loc
    (Cell.Inv.subK (Stack.Structure.compact_inv (Tuned.setup false).toStructure _)
      (x := knobAt (play x F η) 16) ⟨k.region.m 16, k.region.X 16⟩
      ((ready h).seed_loc 16 le_rfl))
  have diff : Writer.Ink (knobAt (play x F η) 16 - (volley x F η).seed 16).1 := by
    rw [← k.latch 16 le_rfl]
    exact Supplies.special.ink hz (k.latch_cost 16 le_rfl)
  change Writer.Ink ((play x F η).m 16 - _) at diff
  rw [← sub_add_cancel ((play x F η).m 16) ((volley x F η).seed 16).1]
  exact ink_add diff
    (ink_add (frozen_ink h.dial) (ink_smul η Supplies.letter.ink))

theorem register (i) : Pitch i ((play x F η).m i) := by
  rcases (Fin.le_last i).lt_or_eq with lt | rfl
  · rw [prior h lt]
    exact pitch h.dial i
  · have k := final_ink h
    exact ⟨k.static, k.vertical, k.mean⟩

theorem loud (i) : ‖(play x F η).m i 2‖ ≤ volume := by
  have e := test_norm (((result h).knob_near i (Fin.le_last _)).1 2)
  have le : exp (-(terms.b i)) ≤ volume := Real.exp_le_exp.mpr <|
    (neg_nonpos.mpr (Opened.terms_ok.b_pos i).le).trans (by separate)
  rw [← sub_add_cancel ((play x F η).m i 2) ((flight x).m i 2)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e.trans le) (bound h.dial i))

theorem read (i p) (hp : p ∈ Room.world.S) :
    (play x F η).m i 2 (Room.world.here p) = launch (play x F η) i p.2 := by
  have k := Opened.ok.initial ((play x F η).m i 2) hp
  rw [show _ = _ from (register h i).static] at k
  exact k

theorem nice (i) : (flag false).Nice (launch (play x F η) i) := by
  have k := Tuned.heading false
  have ht : InsertionBounds.base.pier ∈ Room.world.U := by
    have e := (Opened.patch false).theater
    rw [← e.dom]
    exact e.epoch.stop
  have slice := k.slice ht (Tuned.wide false)
    (k.pantry.kit.test.mp (((result h).bound i (Fin.le_last _)).2.2.1 2)).filed
  exact slice.congr k.ok fun z hz => (read h i (_, z) ⟨ht, hz⟩).symm

theorem live (i) : (flag false).Voice i (launch (play x F η) i) := by
  have r := (result h).region.m i 2
  exact (Tuned.heading false).fits.voice_of_eq (nice h i) _ (read h i)
    r.1 r.2 (register h i).mean

theorem vertical (i) :
    (play x F η).m i = Room.world.vertical (launch (play x F η) i) :=
  (register h i).vertical.trans (congrArg (Pi.single 2)
    (Opened.ok.ext fun p hp => (read h i p hp).trans
      ((Tuned.heading false).fits.printZ (nice h i) hp).symm))

theorem first : (play x F η).m 0 = (isle.jar 0).m 0 := by
  rw [prior h (by decide), q_m x (by decide), rack, Pi.single_eq_of_ne (by decide)]

end

theorem recite (k : Token d x F η) : Recital d x F η := by
  have h := token_lift k
  refine ⟨item k,
    result k, vertical h,
    ⟨Real.exp_nonneg _, fun i _ => live h i,
      fun i _ z hz => Opened.ok.norm_le.mp (loud h i) _ (fit.start_mem hz)⟩,
    ?_, (final_ink h).modes _ Opened.ok.start⟩
  unfold launch
  rw [first h, first (Token.zero false)]

/-! ## Marked volleys -/

abbrev analytic := Mark.analytic Room.world.Sym
abbrev prism := Room.world.prism 18

/-- Marked-family hypotheses supporting both analytic dependence
and grading in the probe (at fixed dial). -/
structure Show (M : Mark Room.world.Sym) (X : 𝓡 → Dial)
    (G : 𝓡 → DifferentialLayer.Defo Room.world.Sym) (Z : 𝓡 → 𝓡) : Prop extends FlowMark M where
  token : ∀ z, ‖z‖ < 1 → Token false (X z) (G z) (Z z)
  root : M.defo.ok G
  shape : M.knob.ok (fun z => Z z • Writer.shape)
  m (i : Slot 16) : M.vec.ok (fun z => (flight (X z)).m i)
  keeps : Writer.Keeps M
  const {j f} : (score true).stack.pref j f → M.ok (fun _ => f)
  cell (i : Slot 16) : M.CellOK ((score false).cell i)

namespace Show

variable {M : Mark Room.world.Sym} {X : 𝓡 → Dial}
  {G : 𝓡 → DifferentialLayer.Defo Room.world.Sym} {Z : 𝓡 → 𝓡}
  (h : Show M X G Z)
include h

omit [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem constD {j} (hF : DifferentialLayer.DPred ((score true).stack.pref j) F) :
    M.defo.ok (fun _ => F) :=
  ⟨fun i k => h.const (hF.1 i k), fun i k => h.const (hF.2 i k)⟩

omit [CellTheory] [SolverTheory] [HarmonicTransfer.FarApart]
  [Skyward] [PantryAPI] [Opened] [StationLaw] [Isle.Theory] in
theorem slot (i) : ((flight 0).cup i).Shade (score true) i M :=
  (listens 0 i).shade h.toFlowMark h.const

omit h p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem fixed (X : 𝓡 → Dial) (z) : (flight (X z)).cup = (flight 0).cup := rfl

section

omit [CellTheory] [SolverTheory] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [StationLaw] [Isle.Theory]

theorem frames (j) : M.defo.ok (fun z => (flight (X z)).F j) := by
  induction j using Fin.induction with
  | zero =>
    simp only [start]
    exact h.constD (Tuned.root_loc true)
  | succ i ih =>
    simp only [link, fixed X]
    exact h.defo.add ih ((h.slot i).offset (h.m i))

theorem key (i) : M.knob.ok (fun z => ((volley (X z) (G z) (Z z)).seat i).knob) :=
  have b : M.state.ok (fun z => (flight (X z)).X i) := by
    simp only [Flight.X, fixed X]
    exact (h.slot i).X (h.m i)
  ⟨h.m i, b⟩

theorem family :
    Family M (score false).stack (stock false)
      (fun z => volley (X z) (G z) (Z z)) 17 where
  cell := h.cell
  root := h.root
  F j _ := h.frames j
  knob i _ := h.key i
  seed i _ := by
    simp only [seed_formula]
    apply h.knob.add (h.key i)
    split
    · exact h.shape
    · exact h.knob.zero
  back i _ := by
    dsimp only [volley]
    split
    · subst i; exact h.keeps
    · simp only [fixed X]
      exact fun _ _ hy _ => ⟨h.vec.zero, (h.slot i).undo (h.m i) hy⟩

end

theorem runs : (M.runs 16).ok (fun z => play (X z) (G z) (Z z)) :=
  (Tuned.setup false).facts.marked (fun z hz => ready (h.token z hz)) h.family

theorem stress : M.mat.ok (fun z => net (X z) (G z) (Z z)) := by
  simp only [net, Stack.stress,
    (Tuned.setup false).ell_eq, ← map_pow, algebraMap_smul]
  exact h.mat.smul _ (h.runs.2.1 0)

end Show

theorem concert {X G Z}
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Token d (X z) (G z) (Z z))
    (hx : (flag false).DiscKnurl X)
    (hf : analytic.defo.ok G) (hz : Disc Z) :
    Concertian X G Z := by
  have r (i) : (flag false).DiscKnurl (fun z => rack (X z) i) := by
    by_cases e : i = 1
    · simpa only [rack, e, Pi.single_eq_same]
    · simp only [rack, Pi.single_eq_of_ne e]
      exact fun _ _ => Disc.const _
  have legal i z sz := racks (h z sz).dial false i
  have k : Show analytic X G Z := by
    refine ⟨flow_analytic, fun z sz => token_lift (h z sz), hf, ?_, ?_, Supplies.special.analytic,
      fun _ => Disc.const _, fun i => ((Tuned.setup false).cell i).analytic⟩
    · exact Mark.ana.knob.mpr (hz.smul (Disc.const _))
    · intro i
      rcases lt_or_ge i 2 with hi | hi
      · simp only [q_m _ hi]
        exact ((q_issue false hi).mark (legal i) (r i)).knob.1
      · simp only [k_m _ hi]
        exact fun _ => Disc.const _
  refine ⟨k.runs, k.stress, ?_, ?_⟩
  · simp only [Function.comp_def, pay_eq]
    have key i (hi : i < 2) : analytic.mat.ok (fun z => quote (X z) i) :=
      k.mat.smul _ (Mark.ana.mat.mpr ((q_facts false hi).disc (legal i) (r i)))
    exact k.mat.add (key 0 (by decide)) (key 1 (by decide))
  · intro i y _
    have d : Disc (fun z => (play (X z) (G z) (Z z)).m i 2) := (k.runs.2.2 i).1 2
    exact d.map ⟨(A.eval (Room.world.here (Room.world.start, y))).toLinearMap, A.continuous_apply _⟩

omit [Writer] [Radio] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem tint {j f} (hf : (score true).stack.pref j f) : prism.ok (fun _ => f) :=
  Asymptotic.Prism.ok_indep _ Opened.ok (dark_indep hf)

omit [Writer] [Radio] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem tint0 {f} (hf : (score false).stack.pref 0 f) : prism.ok (fun _ => f) :=
  Asymptotic.Prism.ok_indep _ Opened.ok (hf.1 _ (Fin.zero_le _))

omit [CellTheory] [SolverTheory] [HarmonicTransfer.FarApart] [Skyward] [StationLaw] [Isle.Theory] in
theorem bloom_show (h : Token false x F η) :
    Show prism (fun _ => x) (fun _ => F) (· * slack) where
  toFlowMark := Asymptotic.Prism.flow _ Opened.ok
  root := ⟨fun i j => tint0 (h.loc.1 i j), fun i j => tint0 (h.loc.2 i j)⟩
  keeps := Supplies.special.prism
  const := tint
  cell := Asymptotic.Prism.ok_cell _ (Tuned.ok false)
  m i k := tint ((issue h.dial i).loc k).1
  shape := (Asymptotic.Prism.laws _).knob.congr
    ((Asymptotic.Prism.laws _).knob.smul slack Supplies.letter.prism)
    (fun z _ => by rw [smul_smul, mul_comm slack])
  token z hz := ⟨h.dial, h.loc, h.near, by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.le, by simp⟩

theorem bloom (h : Token false x F η) : Bloom x F := by
  have k := bloom_show h
  exact ⟨k.token, k.runs, k.stress, fun i y hy =>
    ((k.runs.2.2 i).1 2).along _ Opened.ok.start _ hy.1 y.2⟩

/-! ## Accent -/

omit [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem goal {x F} (h : Bloom x F) : Token false x F tau := seed_slack ▸ h.token _ seed_disc

omit [CellTheory] [SolverTheory] [HarmonicTransfer.FarApart] [Skyward] [Opened] in
theorem kernel (h : Token false x F η) :
    let u := (volley x F η).seat 16
    u.pivot ((score false).stack.cell 16) ((volley x F η).seed 16 - u.knob) = 0 := by
  dsimp only
  rewrite [seed_formula, ite_eq_left rfl, add_sub_cancel_left]
  rewrite [show (score false).stack.cell 16 = (score false).cell 16 from rfl]
  rw [(Tuned.ok false).pivot_smul, final_seat, Supplies.letter.kernel (margin h.dial), smul_zero]

/-- Final slot deviation, velocity component. Use `spread` as an abstraction
boundary in `snow_eq` to keep definitional equality cheap. -/
abbrev snow (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym) (η : 𝓡) :=
  ((play x F η).X 16).1 - ((flight x).X 16).1 - η • Writer.shape.2.1

omit p [Stage] [Gates] [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI]
  [Opened] [Tuned] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Cadence.Act] [HarmonicTransfer.Material.Farm] [Receives]
  [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem viewX (x F η i) : ((volley x F η).seat i).X = (flight x).X i := rfl

omit p [Room] [Stage] [Gates] [Writer] [Radio] [InsertionBounds] [HarmonicTransfer.FarApart]
  [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem spread {B : Type} [AddCommGroup B] [Module 𝓡 B]
    (z : DifferentialLayer.Run B 16) (u : Seat B) (w : LayerSplice.Knob B) (c : 𝓡) (i) :
    (knobAt z i - (u.knob + c • w)).2.1 =
      (z.X i).1 - u.X.1 - c • w.2.1 := (sub_sub _ _ _).symm

omit [InsertionBounds] [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem snow_eq (x F η) :
    (knobAt (play x F η) 16 - (volley x F η).seed 16).2.1 = snow x F η := by
  rw [seed_formula, ite_eq_left rfl, spread, viewX, snow]

theorem snow_norm (h : Token false x F η) (i) :
    ‖snow x F η i‖ ≤ exp (-(1.8 * p.B 818)) := by
  have est := test_norm (((result h).seed_est 16 rfl (kernel h)).2.1 i)
  rewrite [← snow_eq]
  refine est.trans (Real.exp_le_exp.mpr ?_)
  change 10 * tax big - min (2 * p.B 818)
    ((33 - ((16 : Node 16).val : ℝ)) * p.B 823) ≤ _
  rw [sub_le_comm, le_min_iff]
  unfold tax
  constructor <;> separate

def endnote (x F z) := ((play x F (z * slack)).X 16).1

omit [HarmonicTransfer.FarApart] [Skyward] [PantryAPI] [Opened] [Tuned] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [Receives] [Supplies] [StationLaw] [Isle.Theory] [CellTheory] [SolverTheory] in
theorem bright (h : Bloom x F) : prism.vec.ok (endnote x F) :=
  (h.runs.2.2 16).2.1

theorem slip (h : Bloom x F) :
    ‖((play x F tau).X 16).1 - endnote x F 0 - seed‖ ≤ exp (logSeed - p.B 817.7) := by
  have de : Disc (endnote x F) := .pi fun i => (bright h i).disc
  have d : Disc (fun z => snow x F (z * slack)) :=
    (de.sub (.const _)).sub ((Disc.id.mul (.const _)).smul (.const _))
  have g := d.norm_sub_zero_le
    (fun z hz => (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr (snow_norm (h.token z hz)))
    seed_disc
  rw [seed_slack, snow, snow, zero_mul, zero_smul, sub_zero, sub_right_comm,
    sub_sub_sub_cancel_right] at g
  rw [endnote, seed, zero_mul]
  exact g.trans (by tfast)

theorem accent (h : Bloom x F) : Accent x F := by
  refine ⟨⟨_, fun i => Asymptotic.Prism.ok_center _ Opened.ok (bright h i), slip h⟩, fun y hy =>
    ⟨(recite (goal h)).modes y hy, fun ξ => ?_⟩⟩
  have g := ((h.launch 16 y hy).decay (fun z hz _ =>
    (recite (h.token z hz)).loud.bound 16 (by decide) _ ⟨hy.1, trivial⟩) seed_disc).2.2 ξ 0
  unfold vary at *
  rw [seed_slack, Pi.single_zero, add_zero] at g
  exact g.trans (by tfast)

theorem all : Rehearsed where
  recital := recite
  concert := concert
  bloom := bloom
  accent h := accent (bloom h)
  sail := agrees
end Rehearsal
end PressureFeedback.FinalInsertion

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack Rehearsal

variable [PantryAPI] [Isle.Theory]

public theorem rehearsed [CellTheory] [SolverTheory] :
    WStep (HarmonicTransfer.FarApart Settled StationLaw Opened Tuned Receives Supplies)
      (: Rehearsed) := by
  filter_upwards with p
  intros
  have : Skyward := by
    constructor
    apply image_mono
    rintro _ rfl
    rw [station_eq true]
    exact Or.inl Settled.spot
  exact Rehearsal.all

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
