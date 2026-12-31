module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Valid.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Fill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinSector
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampSector

/-!
# Stream hits the requested ramp locally
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}
  {s : Trip z p F} {v : AbovePrime (T.K k) p}


variable [Digit.API] [GoodModelAPI] [B.R.GroupingKit] [SystemGrouping B.R]

theorem Valid.res_stream (h : s.Valid) (hm : s.Matches v)
    {j c y t} (ht : s.Touch j c y t) (pos : 0 < t) :
    (B.prime p).resLat (B.place _ (.finite v.val)) (s.stream.Y y t) = (s.ramp j c).lat _ t := by
  let u := B.prime p
  let w := B.place _ (.finite v.val)
  have hs : w.SectorOf u := B.subsector_prime v.property
  obtain ⟨Y,hY,hx⟩ := (h.climbs hm ht pos).win
  have e : Y = (fun i => (u.partOut w 0 t _).push (s.filled i y t)) := by
    funext i
    have ht := congrArg (u.res w) (s.grow_filled i y pos.le)
    rw [hs.system.res_pt, hs.system.resLat_grow, hs.system.res_sup, hs.system.res_zero] at ht
    have et := (hY i).trans ht.symm
    have eg := Place.Lat.isUniformEmbedding_pt.injective et
    simpa only [w, Place.Lat.peek_grow] using congrArg (fun x => Place.Lat.peek x 0 t) eg
  rw [e, PlaceBridge.win_push_partOut _ (fun _ => hs) hs (z.r.prime p) _ pos.le] at hx
  rw [Stream.Y, hs.system.resLat_grow]
  exact hx

theorem Valid.stamp [EvalRank] (h : s.Valid)
    {e : (B.prime p).Eval} (hm : B.Matches T e s.q.ι)
    (hx : 0 < z.d.X.rank) {j c y t} (ht : s.Touch j c y t) (pos : 0 < t) :
    s.stream.act e hx y t = (s.ramp j c).pt e hx t := by
  obtain ⟨v,hw,he⟩ := matching hm
  exact (h.good_ramp j c).stamp (B.subsector_prime v.property) pos.le he hx
    (h.res_stream hw ht pos)

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
