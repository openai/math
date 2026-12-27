module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Flood

/-! # Assembling the finite stage recurrence -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore

variable {R : P2.Realization} {I : Type} {u : I → ℝ}
  {X Y : I → Fog R} {f : ∀ i, X i ⟶ Y i}

lemma ChargeAt.at_point (hx : EasyAt u X) (hy : EasyAt u Y)
    (a : I) (h : (f a).Potent) (z : ∀ i, i ≠ a → f i = 0) :
    ∃ d, ChargeAt u d f := by
  let S := {i // i = a}
  obtain ⟨d,g⟩ := ChargeAt.const (fun i : S => u i) h
  refine ⟨d,ChargeAt.glue (· = a) ?_ ?_⟩
  · have e : (fun i : S => i.val) = (fun _ => a) := funext (·.2)
    exact (congrArg (fun k => ChargeAt (fun i:S => u i) d (fun i => f (k i))) e).mpr g
  · exact (ChargeAt.zero (hx.reindex Subtype.val (.refl _))
      (hy.reindex Subtype.val (.refl _))).congr fun i => (z i i.2).symm

end BSD.P4.Rec

namespace BSD.P4.Basin

open Rec Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore P3.Paired
variable (B : Basin) (Y : Primary)

abbrev stand (s) := (B.refrain Y).stack.slot s

local notation "L" => (B.refrain Y)
local notation "X" => (B.lane Y)

/-- Recipe for the slab matrix. Lift every input on [0,s)
with zero extension off [ν,s); apply d; read [ν,s). -/
def groove (s) :
    StepBlocks (B.stand Y s).lane (B.stand Y s).lane :=
  fun j n => (L).jug 0 s 0 n ≫
    shot ((B.pair Y).blocks.get j n) ((L).pilot _) ⟨r₀.ν,s⟩ s 0 ≫ (L).raise r₀.ν s _

@[instance_reducible] def fuel : Fuel (L).stack where
  phase := B.phase Y
  coil s := (B.stand Y s).beat (B.stand Y s) (B.groove Y s)

lemma charge_coil (s) :
    ChargedLo 0 ((B.fuel Y).coil s) := by
  let h := B.chorus Y
  refine ((L).easy_slot _).beat ((L).easy_slot _) (fun j => ?_)
  exact ((L).charge_jug h.tempo.weather 0 s 0).then0
    (((h.block j).shot h.fair.fleet ((h.fair.reindex _).mono (poly_tag j)) _ s
      (TightPole.const _ 0)).then0 (((L).charge_raise _ _).reindex _ (poly_tag j)))

lemma potent_lieπ (s) : ((L).stack.lieπ s).Potent :=
  ((L).easy_slot s).πecho.potent 0 |>.comp ((L).whole_lie_inv s).potent

lemma charge_feedback (s) : ChargedLo 0 ((B.fuel Y).feedback s) := by
  obtain ⟨_,h⟩ := ChargeAt.at_point (f := (B.fuel Y).feedback s)
    ((L).easy_slot s).term ((L).easy_slot s).term 1
    ((B.potent_lieπ Y s).comp (B.potent_spark Y s))
    (fun i hi => dite_eq_right hi)
  exact h.hurry_to_core 0

lemma charge_d (s) : ChargedLo 0 ((B.fuel Y).d s) :=
  ((ChargeAt.id ((L).easy_slot s).term).sub (B.charge_feedback Y s)).then0 (B.charge_coil Y s)

end BSD.P4.Basin

namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

def tapLift (s n) : (E.rig.slot s).lane n ⟶ E.drum.lane n :=
  E.visor.map (E.L.jug 0 s 0 n) ≫ E.flood (E.X n) s 0

lemma tapLift_p (s n) :
    E.tapLift s n ≫ (E.cup n).p = E.blade.flow s n := by
  rw [tapLift, E.flood_eq Support.zero, E.turn.inv.naturality_assoc,assoc,assoc]
  exact E.turn.inv.app _ ≫= E.L.jug_scan E.weak floor_nu Support.zero s n

def pipeLift (s i) : (E.rig.slot s).term i ⟶ E.drum.term i :=
  (E.rig.slot s).dia E.drum (E.tapLift s) i

lemma pipeLift_p (s i) :
    E.pipeLift s i ≫ (E.D.s i).p = E.knife.flow s i := by
  change _ ≫ E.drum.dia E.gears.slot (fun n => (E.cup n).p) i = _
  rw [pipeLift,Slots.dia_dia, funext (E.tapLift_p s)]
  rfl

lemma tap_block (s j n) :
    E.tapLift s n ≫ E.surf (E.ready j n) ≫ E.sound r₀.ν s _ =
      E.visor.map (E.B.groove E.Y s j n) := by
  rw [tapLift,sound,assoc,E.flood_shot_assoc Support.zero,
      ← Functor.map_comp, ← Functor.map_comp]
  rfl

lemma here_sound (s i) :
    (E.D.s i).p ≫ (E.D.s i).tail r₀.o ≫ E.knife.view s i =
      E.drum.dia (E.rig.slot s) (E.sound r₀.ν s) i := by
  rw [← E.knife_tail le_rfl, ← E.knife.band_view s i,
    Trim.tail_band_assoc _ (by radii₀) (le_max_left ..),
    Trim.tail_band_assoc _ le_rfl (le_max_left ..)]

abbrev fuel := E.B.fuel E.Y

lemma heat : E.repair.Heat E.knife (E.fuel.image E.visor) where
  spark s := by rw [← Fuel.map_zeta]; exact E.activation s
  run s i := by
    rw [Deck.Knife.run, ← E.pipeLift_p, assoc, E.D.p_m_assoc, E.here_sound,
      Pair.complex'_d,E.drum_d,Slots.beat_dia,pipeLift,Slots.dia_beat]
    exact (Slots.map_beat ..).trans (Slots.beat_congr (E.rig.slot s) _ _ (fun j n => (E.tap_block s j n).symm))

lemma match_d (s i) : E.visor.map (E.fuel.d s i) = E.repair.cut E.knife s i :=
  (Fuel.map_d ..).trans (E.heat.match_d ..)

end BSD.P4.Rec.Venue

namespace BSD.P4.Basin
open Rec
variable (B : Basin) (Y : Primary)

lemma fuel_valid : (B.fuel Y).Valid := by
  refine audition B Y (Filter.eventually_true _) ?_
  intro C _ _ E _ _
  exact Fuel.reflect E.heat.valid

abbrev reactor := (B.fuel_valid Y).make

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
