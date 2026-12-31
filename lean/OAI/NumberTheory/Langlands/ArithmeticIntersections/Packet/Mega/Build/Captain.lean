module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.VoyageArray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Pieces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Flight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Route
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires.Kit

/-! # The hub and landing ports -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Arith Filter
open scoped Ac

variable {R S : Arith} {I : Type} {U : UFrame I}
  {l : ALim (frame U) (fun _ => R) (Map.id S)} {m : Map R S}

structure Captain (d : Diagonal l.pass m) (W : Wires R) where
  hub : S.Bundle
  br : Bridge l.pass (obj W) hub
  land (s : Spot) : BPort (m.bundle (W.obj s.w)) hub
  voyage (s : Spot) : (d.bridge (W.obj s.w)).Voyage br
    (fun k => Spot.Line W s k.2) (land s)

namespace Captain

variable {W : Wires R}

variable [R.Ambient]

theorem unit_obj (hw : ∀ t, (W.bundle t).rank = 1) (X : Word) :
    (W.obj X).Neutral ∧ (W.obj X).rank = 1 :=
  ⟨W.neutral_obj X, W.rank_obj hw X⟩

theorem exists_captain (d : Diagonal l.pass m) (hw : ∀ t, (W.bundle t).rank = 1) :
    Nonempty (Captain d W) := by
  obtain ⟨_, ⟨br⟩⟩ := bridge_exists_neutral_one (A := obj W) l.pass (fun _ => unit_obj hw _)
  choose land h using fun s : Spot =>
    exists_voyage (P := fun k => Spot.Line W s k.2) (d.bridge _) br
      (fun _ => unit_obj hw _) (fun _ => unit_obj hw _)
      ((eventual_const U s).mono fun _ hs => ⟨_, hs, rfl⟩)
  exact ⟨⟨_,br,land,h⟩⟩

variable {d : Diagonal l.pass m} (c : Captain d W)

noncomputable def flight : Flight U W m where
  hub := c.hub
  L := c.br.arrayUL
  land e := c.land ⟨_,e⟩

variable (O : Outcome W) {T : Space} (Q : Space.UL U (fun _ => O.space) T)
  (hw : ∀ t, (W.bundle t).rank = 1)

include hw in
theorem props : c.hub.Neutral ∧ c.hub.rank = 1 :=
  c.br.unit_properties (fun _ => unit_obj hw _)

omit [R.Ambient] in
theorem land_pull {X Y : Word} (f : X.Ar Y) (e : Y.Placement) :
    c.land ⟨_,e.pull f⟩ = ((W.port f).map m.bundleT).trans (c.land ⟨_,e⟩) :=
  (c.voyage ⟨_,e.pull f⟩).unique ((d.voyage _).trans (c.voyage ⟨_,e⟩)) (Eventually.of_forall (by
    rintro _ _ _ hp ⟨_,_,rfl,hq,rfl⟩
    exact hp.unique ((Spot.line_pull W ⟨_,e⟩ f).trans hq)))

variable [U.CI]

noncomputable abbrev model := c.flight.mega O Q hw

variable {a : Mat}

theorem read_chip {f : I → Chip W a} {y : Family W I a} (h : Bears U f y) :
    (c.model O Q hw).rep (Q.cls (fun i => (f i).put O)) = c.br.arrayUL.cls y :=
  (h.align O).rep_eq Q hw _

theorem rep_put {X : Word} (e : X.Placement) (x : (W.obj X).arrayPP.pred a) :
    (c.model O Q hw).rep ((c.model O Q hw).put e x) =
      (c.land ⟨_,e⟩).arrayPP (m.arrayPP _ x) := by
  obtain ⟨y,t⟩ := exists_bears U (fun _ => (⟨⟨_,e⟩,x⟩ : Chip W a))
  refine (c.read_chip O Q hw t).trans ((c.br.arrayUL_iff ..).mpr ?_)
  refine (c.voyage ⟨_,e⟩).cut_array (d.array_Cut _ x) ?_
  filter_upwards [t] with k hk
  obtain ⟨_,eq⟩ := hk
  rintro _ ⟨_,rfl⟩
  exact eq.symm

end Captain
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
