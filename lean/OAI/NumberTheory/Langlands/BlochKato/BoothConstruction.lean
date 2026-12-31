module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.BlochKato.World.BoothTheory
public import OAI.NumberTheory.Langlands.BlochKato.World.Comparison
public import OAI.NumberTheory.Langlands.Glazier
public import OAI.NumberTheory.Langlands.Mixer
public import OAI.NumberTheory.Langlands.BlochKato.Square.StudioTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Proxy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
import OAI.NumberTheory.Langlands.ArrayRect
import OAI.NumberTheory.Langlands.BlochKato.World.Spec
import OAI.NumberTheory.Langlands.BlochKato.Spines.Extension

/-! Putting the booth together from valid data. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet Spines

private theorem plugRect : PlugRect where
  rect T F G H i _ _ x y := ⟨_,T.arrayPort_rect F G H i x y⟩


section
variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {S : Space}

private lemma lit [Nonempty ι] {A : Slots G ι S} [A.DetectionLaws] (s : A.Scene) : Lit A := by
  refine ⟨A.number,s.market, fun P Q pq small D h f => ?_⟩
  have eq := D.cost s (P := P.chart) (Q := Q.chart) pq (by simpa) f
  simpa [Slots.box,Ivl.size_def,Ivl.cyl,Ivl.rect,Ivl.tensor_lo,
    pack_lo s,pack_one Q small,small] using eq.le

private lemma cover (T : Stage G ℝ S) (P : Pack) (A : Cut S)
    (a : Apart A P.wire) : Shadow.Cover T P A := by
  intro δ pos
  filter_upwards [T.fee_thin P 1 pos] with t h
  obtain ⟨X,u,v,w,r,b⟩ := h 0
  exact ⟨X,u, (T.slots.bare_obj P.chart).hi.of_le b,
    (apart_singleton.mpr a).of_support (.singleton _) r,v,by simpa using w⟩

end

namespace World

open Arith

theorem theory [EvalSimplex] [EvalRank] [EvalMPAPI] [HaveTiltTrick]
    [Port.Observe] [SpCylAPI] [∀ R, _root_.OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit R]
    [Stabilization] [RawSpace.HaveComplete] [Space.ULExists] [SatTheory]
    [Zoom] [ZoomGeometry] [FaceTheory] [DivisorTheory]
    [ColumnLaw] [Square.StudioTheory] : BoothTheory := by
  have := plugRect
  have := Spines.extension
  constructor
  intro K _ _ _ C k B E r s W _ _ _ S T hv hr eq good phi closed fin hs
  have g := hv.glassCover hr
  obtain ⟨d,k⟩ := hv.makeData eq good phi closed fin hs (lit W.sceneSlots) g
  obtain ⟨F,u,v,⟨m⟩⟩ := d.payload.studio d.spines d.opening _ W.exact_freshActuator
  exact ⟨⟨d,F,m⟩,Data.comparison hv.toAligned k g (fun _ => Shadow.mix ..)
    W.weight (cover _)⟩

end World
end OAI.NumberTheory.Langlands.BlochKato
