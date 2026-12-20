module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Expressions
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VerticalWindow
public import OAI.NumberTheory.BSD.C07.Pair.Plus.HorizontalWindow
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Red.API
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Central.Point.TensorMaps
import OAI.NumberTheory.BSD.C14.Box.PointSpec

/-!
# Lift cylinders; conclude the coupled laws

Use the cylinder theorem for binary products (cut of a reduction to
cut of reduction). Identify the evaluations in the window of fitted
diagonals via the comparison and splitting isomorphisms.

* Arbitrary reflected family on the vertical window lifts at the
point, hence so does the vertical cylinder.
* Seed families: the factors lift at good points (including
generic), hence so do these cylinders.

All that remains uses length and specialization (window/expression
theorems).
-/

noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {E G : Geo}

private theorem Window.lifts_iff {A : AC} [A.Tensor] {J : Scope}
    {F : BLex (widthChart E J) A} {α : Type} (w : Window F α) [LexRedAPI]
    {P : A.Point} {V : ∀ x, (P.obj (w.obj x)).DCut} :
    w.Lifts P V ↔ ∃ Y : (F.red P).Cut, ∀ x, w.fit x →
      (P.map (w.map x)).dmap (V x) =
      toDual ((F.compareEval P (w.wt x)).comap (Y.eval (w.wt x))) := by
  refine exists_congr fun Y => forall₂_congr fun x hx => ?_
  have inj : Function.Injective (F.compareEval P (w.wt x)).dmap :=
    (F.compareIso P (w.good hx)).dmapIso.injective
  rw [← inj.eq_iff, ← Hom.comp_dmap, pt, BLex.compareTo_comp]
  rfl

variable [RFClosed] [VerticalAPI] [Horiz.PlainAPI] [Horiz.DiagAPI] [AmbientAPI]
variable {S : ArithSys} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid)

variable [AG.stage.GradeAPI]

namespace Coupled.Valid

private abbrev yWindow : Window C.V (κ → ℚ) :=
  h.scored.window h.view C.B C.w

variable (P : S.A.Point) {a : κ → ℚ} {c : η → ℚ}

private theorem split_dmap (hf : C.Fit a c)
    {U : (P.obj (C.board a c).vert).DCut}
    {V : (P.obj (C.board a c).horiz).DCut}
    {X : (P.obj (C.F.eval (C.wt a c))).Cut}
    (k : (h.box.isBox.pointSplit P h.parts _ _
        (h.good_V hf.vert).valid (h.good_H hf.horiz).valid).hom.map X =
      ofDual ((P.map (C.yMap a)).dmap U ⊗ᵈ (P.map (C.zMap c)).dmap V)) :
    (P.map (C.splitMap a c)).dmap (P.dbox (C.board a c).vert (C.board a c).horiz U V) =
      toDual X := by
  have sy : Function.Surjective (P.map (C.yMap a)) :=
    (P.mapIso (h.yIso hf.vert)).surjective
  have sz : Function.Surjective (P.map (C.zMap c)) :=
    (P.mapIso (h.zIso c)).surjective
  rw [C.splitMap_def,
    h.box.boxSplitHom_eq h.parts (C.wt a c) _ _ (h.good_V hf.vert).valid (h.good_H hf.horiz).valid rfl,
    P.map_comp, Hom.comp_dmap, P.map_tens, P.dmap_tensHom_dbox_epi sy sz, AC.Point.dbox,
    ← Hom.comp_dmap]
  let e := h.box.isBox.pointSplit P h.parts _ _
    (h.good_V hf.vert).valid (h.good_H hf.horiz).valid
  change e.hom.dmap ((P.map (C.yMap a)).dmap U ⊗ᵈ (P.map (C.zMap c)).dmap V) = _
  apply ofDual.injective
  rw [Hom.ofDual_dmap, ← k]
  exact Hom.comap_map_of_injective e.injective X

end Coupled.Valid

variable [LexRedAPI] [RedCylAPI]

namespace Coupled.Valid

variable {P : S.A.Point}

set_option backward.isDefEq.respectTransparency false in
private theorem lifts_left
    {U : RootFamily C.pkt P C.B C.w} (hu : h.yWindow.Lifts P U) :
    h.window.Lifts P (fun x =>
      P.dbox (C.board x.1 x.2).vert (C.board x.1 x.2).horiz (U x.1) ⊤) := by
  obtain ⟨X,k⟩ := h.yWindow.lifts_iff.mp hu
  obtain ⟨D,s⟩ := h.box.isBox.exists_redCyl P X h.parts
  refine h.window.lifts_iff.mpr ⟨D,?_⟩
  rintro ⟨a,c⟩ (hf : C.Fit a c)
  apply h.split_dmap P hf
  have e : (P.map (C.yMap a)).dmap (U a) = _ := k a hf.vert
  have t : (P.map (C.zMap c)).dmap ⊤ = ⊤ := map_top (P.mapIso (h.zIso c)).dmapIso
  rw [e, t, DCut.ofDual_tens, ofDual_top, Cut.cross_bot]
  exact (s (h.good_V hf.vert) (h.good_H hf.horiz)).2

set_option backward.isDefEq.respectTransparency false in
private theorem lifts_right
    {U : ∀ c : η → ℚ, (P.obj (horizObj S.coord c)).DCut} (hu : h.zWindow.Lifts P U) :
    h.window.Lifts P (fun x =>
      P.dbox (C.board x.1 x.2).vert (C.board x.1 x.2).horiz ⊤ (U x.2)) := by
  obtain ⟨X,k⟩ := h.zWindow.lifts_iff.mp hu
  obtain ⟨D,s⟩ := h.box.isBox.exists_redCyl' P X h.parts
  refine h.window.lifts_iff.mpr ⟨D,?_⟩
  rintro ⟨a,c⟩ (hf : C.Fit a c)
  apply h.split_dmap P hf
  have e : (P.map (C.zMap c)).dmap (U c) = _ := k c hf.horiz
  have t : (P.map (C.yMap a)).dmap ⊤ = ⊤ := map_top (P.mapIso (h.yIso hf.vert)).dmapIso
  rw [e, t, DCut.ofDual_tens, ofDual_top, Cut.bot_cross]
  exact (s (h.good_V hf.vert) (h.good_H hf.horiz)).2

private theorem liftable_left
    {U : ∀ a, (C.pkt.slot (Herm.diag a) C.B C.w).DCut}
    (hu : h.yWindow.Liftable U) :
    h.window.Liftable (fun x => U x.1 ⊗ᵈ (⊤ : (C.board x.1 x.2).horiz.DCut)) := by
  intro P hp
  have hx := h.lifts_left (P := P) (U := fun a => P.dspec _ (U a)) (hu P hp)
  refine (congrArg (h.window.Lifts P) (funext ?_)).mp hx
  intro x
  exact ((P.dspec_tens (C.board x.1 x.2).vert (C.board x.1 x.2).horiz (U x.1) ⊤).trans
    (congrArg (P.dbox _ _ _) (P.dspec_top _))).symm

private theorem liftable_right
    {U : ∀ c : η → ℚ, (horizObj S.coord c).DCut}
    (hu : h.zWindow.Liftable U) :
    h.window.Liftable (fun x => (⊤ : (C.board x.1 x.2).vert.DCut) ⊗ᵈ U x.2) := by
  intro P hp
  have hx := h.lifts_right (P := P) (U := fun a => P.dspec _ (U a)) (hu P hp)
  refine (congrArg (h.window.Lifts P) (funext ?_)).mp hx
  intro x
  exact ((P.dspec_tens (C.board x.1 x.2).vert (C.board x.1 x.2).horiz ⊤ (U x.2)).trans
    (congrArg (fun Z => P.dbox _ _ Z _) (P.dspec_top _))).symm

end Coupled.Valid

variable [MarkAPI] [MarkRR] [AG.EncodeAPI]
variable [AG.Curve.CoordAPI] [AG.Curve.ThetaAPI] [AG.stage.SetupAPI]
variable [LexCogenAPI] [LexSiteAPI]

public theorem fillCoupledLiftAPI [LexLength] [LexJoin] : CoupledLiftAPI where
  liftLaw h P := h.liftLaw_of_lifts P fun W hw =>
    h.lifts_left (h.scored.lifts h.view _ _ P W (fun _ _ ha hb _ s =>
      ⟨fun _ => hw.step ha hb s, fun e => hw.basic ha hb s (sub_eq_iff_eq_add'.mp e)⟩))

variable [GeoMarkAlg] [PacketSys.Shortening] [SlotAPI]
variable [CoupledActAPI] [Horiz.OKAPI] [Horiz.UnaryAPI] [Horiz.Reflected]
variable [Horiz.PktPanelAPI] [LocalPanel.TensorAPI]

private theorem Coupled.Valid.seeds : h.Seeds := by
  obtain ⟨_,_,_,hp⟩ := h.packet
  constructor
  · intro b
    exact h.liftable_left
      (U := fun a => (C.pkt.R (Herm.diag a)).slotCut C.B C.w b)
      (h.marker.liftable_slot hp.toBase h.view C.B C.w b)
  · intro i g d
    exact h.liftable_left
      (U := fun a => C.pkt.Y (Herm.diag a) C.B C.w (.axis i) g d)
      (h.marker.liftable_packet hp.toBase h.view C.B C.w i g d)
  · intro j g d
    exact h.liftable_right
      (U := fun c => horizPkt S.coord G c j g d)
      (h.liftable_zPacket j g d)

public theorem fillCoupledCutsAPI [BoardAPI] [LexLength] [LexJoin] : CoupledCutsAPI where
  cuts h := h.seeds.cutLaw

end OAI.NumberTheory.BSD.C07
