module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureAPI
public import OAI.NumberTheory.Langlands.RepEmbed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Prize
public import OAI.NumberTheory.Langlands.BlochKato.Site

/-!
# Large-water calibrations and embedding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  (b : W.Booth T) (i : Bool) (p : T.Bad)

open EN Lab

variable (R : b.Room i p → W.Sea p.val → Prop)
variable [Fam.BasicAPI] (h : Heat W.Ext)

structure WaterEmbed : Prop where
  concave (a : W.mega.space.pred Mat.one) :
    GeoConcaveOn Set.univ (fun z : W.Air p.val =>
      W.mega.margin (W.spec p.val) z.ref.pt (.place (.single 0) a))
  improves {a} (w : b.Wet i p R a) (z : W.Air p.val) :
    W.mega.margin (W.spec p.val) z.ref.pt (.place (.single 0) a) ≤
      W.mega.margin (W.spec p.val) (geoProj (b.water i p R) z).ref.pt (.place (.single 0) a)
  embed :
    ∃ e : ((b.kit h).remote.H i p).Embed (W.outer h p.val),
      (∀ A t, e (anchor _ A t) = anchor _ A t) ∧
      (∀ {A : Lab finiteKit} (w : Mark.Place A) x,
        R ((b.kit h).far i p w x) ((W.atmosphere h p.val).eval w (e x)).ref) ∧
      (∀ {A : Lab finiteKit} (w : Mark.Place A) y,
        (W.atmosphere h p.val).eval w (e (e.project y)) =
          geoProj (b.water i p R) ((W.atmosphere h p.val).eval w y))

class WaterAPI : Prop where
  works {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
      {T : Surface (C.G k)} [LMS.CompletionTheory.{0}] [Fam.BasicAPI]
      {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h) (v : (b.kit h).Valid)
      {i : Bool} {p : T.Bad} {R} (t : b.Pasture i p R)
      (w : W.AtmosphereOK h p.val) :
    WaterEmbed b i p R h

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
