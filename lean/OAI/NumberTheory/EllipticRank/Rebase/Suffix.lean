module
public import OAI.NumberTheory.EllipticRank.Rebase.Invoice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s p m} (hs : z.Live s) (hp : z.Has p) (hm : b.paper.Valid m)
include hs hp hm

theorem rollY (d) :
    (b.ry s p m).down ((z.Y s p m).rollIm d) = (b.paper.Y s p m).rollIm d :=
  (b.fy hs hp m).roll_down
    ((b.syncU.free_knot hs hp m).inf_rollIm (z.free_Y_mass hs hp (b.valid hm)) d)

theorem sends_pow (e) :
    Sends (b.ry s p m) (b.ry s p m) (z.powY s p m e) (b.paper.powY s p m e) :=
  b.sends_fly hs hp hm hm (z.flies_pow ..)

variable {e : ℕˢ} {d : z.G.R}

theorem strict_pow (k : d < z.B) (i : (z.Y s p m).rollIm d ≤ (z.powY s p m e).range) :
    (b.paper.powY s p m e).range = (b.ry s p m).down (z.powY s p m e).range := by
  have f := b.sends_pow hs hp hm e
  have r := b.fy hs hp m
  have a := z.free_Y_mass hs hp (b.valid hm)
  have u := b.syncU.free_knot hs hp m
  exact f.range_down r r <| Hom.saturation a a u u k i (f.high r r)

theorem pow_down (he : z.Seat e) :
    (b.paper.powY s p m e).range = (b.ry s p m).down (z.powY s p m e).range :=
  b.strict_pow hs hp hm (half_lt_self z.B_pos) (z.pow_half hs hp (b.valid hm) he)

theorem into_roll (i : (z.powY s p m e).range ≤ (z.Y s p m).rollIm d) :
    (b.paper.powY s p m e).range ≤ (b.paper.Y s p m).rollIm d := by
  rw [(b.sends_pow hs hp hm e).range (b.fy hs hp m),← b.rollY hs hp hm]
  exact down_mono _ ((Hom.image_le_range ..).trans i)

theorem suffix (i : (z.Y s p m).rollIm d ≤ (z.powY s p m e).range) :
    (b.paper.Y s p m).rollIm d ≤ (b.paper.powY s p m e).range := by
  rcases lt_or_ge d z.B with k|k
  · rw [b.strict_pow hs hp hm k i,← b.rollY hs hp hm]
    exact down_mono _ i
  exact (rollIm_anti _ k).trans ((b.short_free hs hp hm).kill.le.trans bot_le)

end Span

end OAI.NumberTheory.RankCircuits.Square
