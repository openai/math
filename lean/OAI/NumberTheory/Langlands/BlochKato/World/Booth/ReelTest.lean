module

public import OAI.NumberTheory.Langlands.BlochKato.World.ReelExt
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmTile
public import OAI.NumberTheory.Langlands.BlochKato.Inset.CrestSize
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetGen
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb

/-!
# Triangle journeys
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Analysis.Langlands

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

open Inset

variable (Q : Pack)

include b

theorem high_tri {P : J} (d : P.wire ≠ Q.wire) (f) :
    W.high (tri W.slots P Q f) =
      tri W.stage.slots (P.reindex Subtype.val) Q f := by
  have d' : (P.reindex Subtype.val).wire ≠ Q.wire := d
  have x := W.high_has P (has_tri P Q b.payload.mds f)
  have y := has_tri (P.reindex Subtype.val) Q b.stagePayload.mds f
  suffices e : W.high (tri W.slots P Q f) ⊗ᵤ Cut.axis Q.keys =
      tri W.stage.slots (P.reindex Subtype.val) Q f ⊗ᵤ Cut.axis Q.keys from
    le_antisymm (reflect Q b.stagePayload.mds d' x y e.le)
      (reflect Q b.stagePayload.mds d' y x e.ge)
  rw [tri_repeat b.stagePayload.mds d', high,
    ← Cut.map_axis W.fresh.emb.toHom, ← Cut.map_tensor, tri_repeat b.payload.mds d,
    Slots.map_tri, W.map_slots,
    b.stagePayload.toGenerated.tri_reindex Subtype.val_injective d, Chart.reindex_chart]
  exact W.fresh.emb.cut_isometry.continuous

theorem high_triangle {P : J} (d : P.wire ≠ Q.wire) (f) :
    W.high (triangle W.slots P Q f) =
      triangle W.stage.slots (P.reindex Subtype.val) Q f := by
  rw [Inset.triangle, Inset.triangle, high, Cut.map_span W.fresh.emb.cut_isometry.continuous]
  · exact congrArg Cut.span (funext fun _ => b.high_tri Q d _)
  exact ⟨_, Set.forall_mem_range.mpr fun _ => (has_tri P Q b.payload.mds _).2⟩

omit b [HaveMarker] in
private theorem wire_ne {d} {P : J} (p : Sky {Q.wire} d P) : P.wire ≠ Q.wire := p.1

omit b [HaveMarker] in
private theorem apart_q {P : Square.Post G Early} {d}
    (p : Sky {Q.wire} d (P.get i)) (q : Sky {Q.wire} 0 (P.get (!i))) : Apart P Q :=
  FilmPath.apart p.1 q.1 (Local.singleton _) Q.supports

theorem reel_test {f} (hf : 0 ≤ f) (n : T.score.Null f) (l : Age.H f ≤ Q.size) :
    b.ReelFilm i {Q.wire} (Age.V f) ((1 - Age.H f / Q.size) * Age.V f)
      (b.viewer.triangle i Q f) (fun P => Inset.triangle W.slots P Q f)
      (⨆ m : ℕ, W.stage.slots.core Q (.single 0 (f.trunc m).toProfile)) where
  near := Local.singleton _
  nonneg := Age.V_nonneg hf
  integral := by rw [b.viewer.triangle_bite]; exact inf_le_left
  eval p q := b.viewer.film_triangle _ i b.payload.toSeams (apart_q i Q p q) f
  size p := by
    rw [← Cut.rk_place (Frame.single 0), ← crest_eq, rk_crest_H _ _ b.stagePayload hf l]
    exact size_triangle Q b.payload _ (wire_ne Q p) hf n p.2.le l
  epi p q g s := image_triangle_low Q b.payload.mobile b.payload.toGenerated g
    (wire_ne Q p) (wire_ne Q q) (apart_singleton.mp s.symm) f
  gen p q := by
    rw [b.high_triangle Q (wire_ne Q p), b.high_triangle Q (wire_ne Q q)]
    exact gen_triangle Q b.stagePayload.mobile b.stagePayload.mds _ _ f rfl
  spark {P} p := by
    rw [b.high_triangle Q (wire_ne Q p), Chart.reindex_chart, ← crest_eq]
    exact tinder_crest _ Q f b.stagePayload.mds b.stagePayload.mobile P (wire_ne Q p)

variable [W.slots.DetectionLaws] [W.slots.DivisorAlgebra]
  [b.F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI]
variable [LMS.CompletionTheory.{0}]

theorem trellis (p : T.Bad) (l : b.ShadowLaw) : b.Trellis i p (b.Visits i p) where
  cube := Visits.cube
  label h := h.label
  inf h j := (h.pair l j).1
  sup h j := (h.pair l j).2
  ext := b.ext_samples i p
  test Q _ m hf n j d := by
    obtain ⟨w,k,h,a⟩ := (Local.singleton Q.wire).apart_set.mp
      (apart_singleton.mpr (d.symm.map Pack.wire (fun _ => rfl)))
    exact ((b.reel_test i Q hf n j.le).bar k h a (by
      rw [← crest_eq]
      exact supports_crest _ _ _ b.stagePayload.mobile)).samples p

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
