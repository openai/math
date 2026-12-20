module
public import OAI.NumberTheory.EllipticRank.Ambient.Production
public import OAI.NumberTheory.EllipticRank.Arrow.Refrain
public import OAI.NumberTheory.EllipticRank.Gate.Unwrap
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.FQ.Ore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Production
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

variable (P : Production)

abbrev db (w : Oracle.World) := P.script.lyr P.shard (P.reader.table w)

theorem voice {w} (hw : P.frame.Good w) :
    P.script.Voice P.shard (P.reader.table w) :=
  (Cast.unwrap (m := P.cast.meets) hw).2

theorem on_rate (w x) :
    (P.db w).rate x ≤ P.frame.rate (.key (.mark x)) + (P.dial.I.M : ℝ)⁻¹ :=
  sub_le_iff_le_add'.mp <| (abs_le.mp ((P.reader.blanket w).fresh (.key (.mark x)))).2

theorem on_chorus (w x y a b c d) (L : Lyric (P.stage.S P.shard)) :
    P.frame.feeMap (P.script.chorus P.shard x y a b c d) L.chord w =
      L.ent (P.db w) (Lyric.Col.tuple x y a b c d) :=
  P.script.chorus_ent _ (P.reader.blanket w).toInvariant L x y a b c d

theorem on_plain (w u s) :
    let n := P.script.note P.shard (.mask (some u))
    P.frame.feeMap (n.prod n) (P.script.gong P.shard s) w =
      P.script.PlainSum P.shard (P.reader.table w) u s :=
  P.script.gong_ent _ (P.reader.blanket w).toInvariant u s

end OAI.NumberTheory.EllipticRank.Casting.Production
