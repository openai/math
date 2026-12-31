module

public import OAI.NumberTheory.Langlands.BlochKato.World.ReelBar
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReelSamples
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobileSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetGen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.PostBox

/-!
# External journeys
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool)

local notation "G" => C.G k
local notation "J" => Chart G Early
local notation "X" => Cut W.fresh.space

omit [HaveMarker] in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.World.high_hi (W : World C k B E r s) (P : J) :
    W.high (W.slots.obj P).hi = (W.stage.slots.obj (P.reindex Subtype.val)).hi := by
  rw [← W.high_obj]; rfl

theorem film_bot (P : Square.Post G Early) :
    b.viewer.FilmStrip P i ⊥ (W.slots.obj (P.get i)).hi where
  integral := bot_le
  has := ⟨(W.slots.obj _).le, le_rfl⟩
  fresh := (P.apart_objs b.payload.toSeams i).hiK
  apart := P.supported.apart (by intro g _; rw [smul_eq_ren, map_bot])
  eval := by rw [b.viewer.eval_bot, P.box_eq W.slots i, Square.Post.cyl, Ivl.cyl_hi]


omit [HaveMarker] in
lemma square_unit : Supports ∅ (Cut.unit : Cut W.mega.space) := by intro g _; simp

theorem reel_bot :
    b.ReelFilm i ∅ 0 0 ⊥ (fun P => (W.slots.obj P).hi) ⊤ where
  near := Local.empty
  nonneg := le_rfl
  integral := bot_le
  eval _ _ := film_bot ..
  size p := by
    rw [Ivl.size_hi, b.payload.mds.rk_obj, max_eq_left p.2.le, ← Cut.rk_place (Frame.single 0),
      ← Cut.unit, Cut.rk_unit, mul_one, add_zero]
  epi _ _ g _ := by
    rw [g.horizontal.hom.rel.image_hi, (g.epic b.payload.mds).ran]
  gen := by
    intro P Q _ _
    rw [high_hi, high_hi]
    have h := Inset.gen_cap b.stagePayload.mds (P.reindex Subtype.val) (Q.reindex Subtype.val)
      Cut.unit le_rfl square_unit
    simpa [Ivl.badge, sup_eq_left.mpr (Ivl.le _)] using h
  spark := by
    intro P _
    rw [high_hi, Chart.reindex_chart, ← Cut.unit]
    refine Tinder.of ((supported_wire _).apart square_unit).symm
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Cut.unit_tensor, ← Slots.slot_chart]
    exact (b.stagePayload.mds.has_slot ..).2

variable [W.slots.DetectionLaws] [W.slots.DivisorAlgebra]
  [b.F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI]

theorem ext_samples [LMS.CompletionTheory.{0}] (p : T.Bad)
    (m : W.fresh.space.pred Mat.one) :
    b.Samples i p (b.Visits i p) (b.viewer.bar m) (W.fresh.emb m) := by
  obtain ⟨u,n,h⟩ := W.fresh.space.supported m
  have k := (b.reel_bot i).bar n h disjoint_bot_right square_unit
  simpa using k.samples p

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
