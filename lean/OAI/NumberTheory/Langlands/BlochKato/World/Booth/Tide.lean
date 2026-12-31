module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.WaterEmbed
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Fount
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Cruise.Radio
import OAI.NumberTheory.Langlands.BlochKato.World.PoolGlass
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Crossing.Ferry

/-!
# Water embedding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

variable [Cart.WindowAPI] [Scope.SunAPI] [BT.AptAPI.{0}] [Scope.RoomAPI]
variable [LMS.JTheory.{0}]
variable [Kit.SiteAPI] [StabilizeAPI] [Fam.SweepAPI]

theorem Fleets.waterEmbed [Fam.BasicAPI] (c : Fleets b i p h R)
    (v : (b.kit h).Valid) (air : W.AtmosphereOK h p.val) :
    WaterEmbed b i p R h where
  concave a := W.marker.concave_goodwill ..
  improves w z := by
    rw [wet_iff_buoyant c.water_eq] at w
    rw [c.water_eq]
    exact W.marker.improves_goodwill _ _ _ w (c.pond_stable.proj z)
  embed := by
    have d : Crossing b i p h R :=
      ⟨c,air,c.small_eq,c.sails W.smokeMirror air,c.spring,v.toBasic.far i p⟩
    exact ⟨d.ferry, fun _ => d.anchor_ferry, d.eval_ferry, d.projected⟩

omit [HaveMarker] [LMS.CompletionTheory] in
theorem waterAux : WaterAPI where
  works := by
    intros
    exact (makeFleets ‹_› ‹_›).waterEmbed ‹_› ‹_›

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
