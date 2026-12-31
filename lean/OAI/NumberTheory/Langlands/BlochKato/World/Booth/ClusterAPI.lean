module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureAPI
public import OAI.NumberTheory.Langlands.BlochKato.Slim
public import OAI.NumberTheory.Langlands.BlochKato.World.Poise

/-!
# Extending the wet ray lemma to clustered active cuts

Compression/scaling of margin too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Analysis.Langlands

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  (b : W.Booth T) (i : Bool) (p : T.Bad)

variable [Fam.BasicAPI] (h : Heat W.Ext)
variable (R : b.Room i p → W.Sea p.val → Prop)

structure Cluster : Prop where
  copies (z : W.Sea p.val) (D : Finset Key) (a : W.mega.space.pred Mat.one) :
    W.tip p.val z (.copies D a) =
      D.card * W.tip p.val z (.place (.single 0) a)
  wet (l : Stitches (C.G k) W.Ext) (hl : l.Valid)
      (j : Bool)
      {u} (hu : Local u) (based : l.Based u)
      (P : Pack) (d : P.wire ∉ u)
      (w : Age.H (Stitch.turn j l.cap) < P.size) :
    b.Wet i p R (l.slim W.fresh.emb j W.stage 0 P)

class ClusterAPI : Prop where
  cluster {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
      {T : Surface (C.G k)} [LMS.CompletionTheory.{0}] [Fam.BasicAPI]
      {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h)
      {i : Bool} {p : T.Bad} {R} (t : b.Pasture i p R)
      (spr : Pasture.Spring b i p R h) :
    Cluster b i p R

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
