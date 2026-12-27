module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Refrain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.BowRead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Easel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Metal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lanes

/-!
# Archimedean reading formulas for the arithmetic residue recurrence
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth Category Preadditive Limits
open Shore Rec P3.Paired P3.Vol Compare

variable {R : Realization}
variable (B : Basin) (Y : Primary)

public lemma clear_lane : Shore.Clear intParam (B.lanePilot Y) := by
  exact let h := B.seaworthy_hub D₀ Y; ⟨h.fair trivial,h.breeze,h.cock⟩

public lemma clear_pier (k : ℕ) : Shore.Clear intParam (B.pierPilot Y k) := by
  exact let h := B.seaworthy_harbor D₀ Y k; ⟨h.fair trivial,h.breeze,h.cock⟩

@[expose] public section

lemma clear_dest (j : Ray) : Shore.Clear intParam (B.destPilot Y j) := by
  cases j
  · exact B.clear_pier Y _
  · exact B.clear_lane Y
  · exact ((B.clear_lane Y).reindex _).mono (poly_minus 1)

namespace Song

section
variable {X Z : Shore R}

def howl (f : X ⟶ Z) (p : Z.QPilot) {J : Rect.Slab} (h : J.lo ≤ J.hi) :
    X.skyB ⟶ (veil R).obj ((sheet p).K J) :=
  (veil R).map ((fog R).map f.betti) ≫ p.chart.row h


@[reassoc] lemma β_howl (f : X ⟶ Z) (p : Z.QPilot) (d : p.chart.Azure)
    {J : Rect.Slab} (h : J.lo ≤ J.hi) (s a) :
    (veil R).map ((fog R).map (X.β s a)) ≫ howl f p h =
      (veil R).map (shot f p J s a) := by
  obtain ⟨_,ht⟩ := f.reaches s
  obtain ⟨_,ha⟩ := f.spends a
  have pay := Shore.Hom.Pays.mk ht ha
  rw [shot_eq pay, howl, ← assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← pay.sectionMap_β, Functor.map_comp, Functor.map_comp, assoc,
    β_row (J := J) d,Functor.map_comp]

lemma howl_flow {X Z : ℤ → Shore R} {f : ∀ i, X i ⟶ Z i}
    {p : ∀ i, (Z i).QPilot} (e : Drift intParam f) (d : Shore.Clear intParam p)
    {J : Rect.Slab} (h : J.lo ≤ J.hi) :
    Flowing (fun i => howl (f i) (p i) h) := by
  obtain ⟨_,e⟩ := e.betti
  exact (veil_flow e).comp (d.row h)

end

lemma sounder_le : sounder.lo ≤ sounder.hi := by
  change r₀.φ ≤ r₀.ell
  radii₀


variable {B Y} (g : B.Song Y)

/-- The low chord, read on Betti at infinity. -/
def glow (i : ℤ) :
    (mist (banks (B.lane Y))).term i ⟶
      (mist ((B.refrain Y).stack.slot r₀.a)).term i :=
  (mist (banks (B.lane Y))).input i fun b =>
    ∑ j, howl (B.aim Y j b i) (B.destPilot Y j i) sounder_le ≫
          (veil B.R).map (g.chord.post j i)

lemma glow_flow : Flowing g.glow := by
  refine flowing_of_feed g.motif.weather.banks.easy fun b => ?_
  simp only [glow,Slots.feed_input]
  refine flowing_sum (fun j => ?_) .spot Finset.univ
  exact (howl_flow ((B.chorus Y).aim j b) (B.clear_dest Y j) sounder_le).comp
    (veil_flow (g.chord.cost j))

lemma inc_glow (s p i) :
    (veil B.R).map (inc (B.lane Y) s p i) ≫ g.glow i =
      (veil B.R).map (g.motif.F s p r₀.a i) := by
  refine (mist (waves (B.lane Y) s p)).feed_ext i (fun b => ?_)
  rw [← Slots.map_feed, ← assoc, ← Functor.map_comp, ← Functor.map_comp,
      g.feed_low, feed_inc, Functor.map_comp,assoc, Slots.map_feed,
      glow,Slots.feed_input, comp_sum, Functor.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [β_howl_assoc _ _ (((B.clear_dest Y j).point i).azure),Functor.map_comp]

/-- The resulting extension. -/
def lantern : Lantern g.motif :=
  Lantern.make (B.clear_lane Y) g.glow g.inc_glow g.glow_flow


end Song

/-! ## Singleton readings -/

abbrev glowStage (t i) := (mist ((B.refrain Y).stack.slot t)).term i

def rayOne (t) : (B.lane Y 1).skyB ⟶ B.glowStage Y t 1 :=
  (veil B.R).map ((banks (B.lane Y)).feed .new 1) ≫ (B.song Y).lantern.beam t 1

def bowRay (t) : (B.buoy Y B.bow).skyB ⟶ B.glowStage Y t 1 :=
  (cirrus B.R).map (B.draw Y).carry.betti ≫ B.rayOne Y t

@[reassoc]
lemma β_rayOne (s a t) :
    (cirrus B.R).map ((B.lane Y 1).β s a) ≫ B.rayOne Y t =
      (veil B.R).map (B.peep Y s a t) := by
  let p : Rec.Profile := fun _ => a
  have l :
      (waves (B.lane Y) s p).feed .new 1 ≫ inc (B.lane Y) s p 1 =
      (fog B.R).map ((B.lane Y 1).β s a) ≫ (banks (B.lane Y)).feed .new 1 :=
    feed_inc _ s p .new 1
  rw [rayOne, ← veil_fog, ← assoc, ← Functor.map_comp, ← l, Functor.map_comp,
    assoc, Lantern.inc_beam, ← Functor.map_comp]
  exact congrArg _ ((B.song Y).one s p t)

lemma rayOne_lieπ (t) :
    B.rayOne Y t ≫ (veil B.R).map ((B.refrain Y).stack.lieπ t) =
      (B.lanePilot Y 1).chart.row iris_lt.le ≫ (veil B.R).map (B.shade Y) := by
  apply β_ext 0
  intro s a _
  rw [β_rayOne_assoc, ← Functor.map_comp, peep_lieπ, Functor.map_comp,
    ← β_row ((B.clear_lane Y).point 1).azure (J := iris), veil_fog, assoc]

lemma β_bowRay (a t) :
    (cirrus B.R).map ((B.buoy Y B.bow).β 0 a) ≫ B.bowRay Y t = 0 := by
  rw [bowRay, ← assoc, ← Functor.map_comp, ← ((B.fits_draw Y).pays_zero ..).sectionMap_β,
    Functor.map_comp, assoc, β_rayOne, peep_low _ _ (by radii₀), Functor.map_zero, comp_zero]

variable {Y}

lemma ink_bowRay_lieπ (m : Marking Y) (t) :
    (B.bowInk m ≫ B.bowRay m.E t ≫ (veil B.R).map ((B.refrain m.E).stack.lieπ t)) () () =
      B.harpCol m := by
  rw [bowRay, assoc, rayOne_lieπ]
  exact B.ink_lane m ((B.clear_lane m.E).point 1).azure

/-! ## Coefficient square for the residue extension -/

section
variable {Z : Primary} (f : Y ⟶ Z)

def bankDia (i) :=
  (banks (B.lane Y)).dia (banks (B.lane Z))
    (fun n => (fog B.R).map (B.laneCoeff f n).betti) i

lemma inc_bank (s p i) :
    inc (B.lane Y) s p i ≫ B.bankDia f i =
      B.axialDia f s p i ≫ inc (B.lane Z) s p i := by
  rw [bankDia, axialDia, inc, inc, Slots.dia_dia, Slots.dia_dia]
  refine Slots.dia_congr fun n => ?_
  rw [axialLane, ← Functor.map_comp, ← Functor.map_comp,
    (B.laneCoeff_pays f n s (p n)).sectionMap_β]

variable (align : B.Aligned Y Z)
include align

lemma beam_bearing (t i) :
    (B.song Y).lantern.beam t i ≫ (veil B.R).map (B.bearingDia f t i) =
      (veil B.R).map (B.bankDia f i) ≫ (B.song Z).lantern.beam t i := by
  refine inc_ext fun s p => ?_
  rw [Lantern.inc_beam_assoc, ← Functor.map_comp, F_bearing _ _ align,
    ← assoc, ← Functor.map_comp, inc_bank,
    Functor.map_comp, Functor.map_comp, assoc, Lantern.inc_beam]

lemma rayOne_bearing (t) :
    B.rayOne Y t ≫ (veil B.R).map (B.bearingDia f t 1) =
      (cirrus B.R).map (B.hubCoeff D₀ f 1).carry.betti ≫ B.rayOne Z t := by
  rw [rayOne, rayOne, assoc, beam_bearing _ _ align, ← assoc, ← Functor.map_comp,
    bankDia, Slots.feed_dia, Functor.map_comp, assoc, veil_fog]
  rfl

lemma bowRay_bearing (t) :
    B.bowRay Y t ≫ (veil B.R).map (B.bearingDia f t 1) =
      (cirrus B.R).map (B.cCoeff f B.bow).carry.betti ≫ B.bowRay Z t := by
  rw [bowRay, bowRay, assoc, rayOne_bearing _ _ align,
    ← assoc, ← Functor.map_comp, ← comp_betti, ← Calm.comp_carry, draw_coeff,
    Calm.comp_carry, comp_betti, Functor.map_comp, assoc]

omit align in
lemma bearing_lieπ (t) :
    B.bearingDia f t 1 ≫ (B.refrain Z).stack.lieπ t =
      (B.refrain Y).stack.lieπ t ≫ (earth B.R).map (B.pool.mapJ f) := by
  unfold bearingDia Stack.lieπ
  erw [Slots.dia_πecho_assoc (i := 0)]
  conv => rhs; rw [assoc]
  refine congrArg _ ?_
  erw [← cancel_epi ((B.refrain Y).stack.lie t).hom, ← assoc, lie_bearing, assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, comp_id]
end

/-! ## Projection of marks -/
variable {B} {s : Soundings} {S : Finset Nat.Primes} {m : Marking Y}

namespace Bout
variable (h : B.Bout Y s S)

/-- Projection supplied by the corrected readings. -/
abbrev archBridge := (B.song Y).lantern.bridge h.stable

lemma π_dye (c : B.Touch m) (t) :
    (veil B.R).map (h.dye c) ≫ h.archBridge.π t 1 =
      -((veil B.R).map c.b ≫ B.bowRay Y t) := by
  rw [dye, Functor.map_comp, Vertical.map_qB, assoc,
      h.archBridge.qB_π, comp_neg, fleck, dab, Functor.map_comp,
      Functor.map_comp, assoc, assoc, veil_fog]
  rfl

lemma π_paint_bearing (m : Marking Y) (t) :
    (veil B.R).map (h.paint m) ≫ h.archBridge.π t 1 ≫
      (veil B.R).map (B.bearingDia m.ι t 1) =
    B.bowInk m ≫ B.bowRay m.E t := by
  have align : B.Aligned Y m.E := (B.aligned_desig m.designated).1
  let c : B.Touch m := (B.exists_flush s S m).choose
  rw [paint, ← assoc, h.π_dye c, neg_comp, assoc, bowRay_bearing _ _ align,
      ← assoc, ← veil_fog, ← Functor.map_comp]
  erw [c.b_i]
  rw [Functor.map_sub, Functor.map_comp, veil_fog, veil_fog,
    sub_comp, assoc, β_bowRay, comp_zero, zero_sub, neg_neg]

lemma π_paint (m : Marking Y) (t) :
    ((veil B.R).map (h.paint m) ≫ h.archBridge.π t 1 ≫
      (veil B.R).map ((B.refrain Y).stack.lieπ t)) () () =
    B.harp.map (B.pool.wickCol m) := by
  have k :
      (((veil B.R).map (h.paint m) ≫ h.archBridge.π t 1 ≫
          (veil B.R).map ((B.refrain Y).stack.lieπ t)) ≫
        (veil B.R).map ((earth B.R).map (B.pool.mapJ m.ι))) () () =
      B.harpCol m := by
    erw [assoc, assoc, ← Functor.map_comp, ← bearing_lieπ,
      (veil B.R).map_comp (B.bearingDia m.ι t 1),
      reassoc_of% h.π_paint_bearing m t, ink_bowRay_lieπ]
  have := B.pool.isIso_mark_mapJ_real m
  erw [← cancel_mono (B.harp.map (B.pool.mapJ m.ι).real)]
  erw [low_core] at k
  exact k

lemma arch_of_ticket {Y' : Pair (ArchSea B.R) ℤ}
    (f : Y' ⟶ ((B.song Y).lantern.window h.stable).kernel)
    (ticket : Returns.Ticket _ _ (turn Y') (turn _) f.f) :
    ∃ K : ArchKit ((B.song Y).motif.outlay h.stable) Y',
      ∀ m : Marking Y,
        (K.letter (fun _ => le_refl _) (h.paint m)) () () = B.harp.map (B.pool.wickCol m) := by
  refine ⟨((B.song Y).lantern.window h.stable).kit _ f ticket,fun m => ?_⟩
  rw [Bridge.Window.kit_letter]
  exact h.π_paint m _

end Bout
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
