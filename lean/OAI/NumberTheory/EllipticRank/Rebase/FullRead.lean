module
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughPre
public import OAI.NumberTheory.EllipticRank.Rebase.PrefixSplit
public import OAI.NumberTheory.EllipticRank.Rebase.Ember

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

variable {p x a} (hp : b.paper.Has p) (hx : b.paper.Width x)
    (ha : b.paper.Width a) (ax : a ≤ₐ[b.paper.sharp.v] x)
include hp hx ha ax

theorem cut_vy : (b.paper.cut p x a).comp (b.paper.vy p a x 1) = Hom.id _ :=
  ((b.sends_cut hp hx ha ax).comp (b.sends_vy hp (ha.pass hx ax))).self
    (z.cut_vy hp (b.width ha) (b.width hx) (b.near_le ax))

theorem cut_comp {w} (hw : b.paper.Width w) (xw : x ≤ₐ[b.paper.sharp.v] w) :
    (b.paper.cut p x a).comp (b.paper.cut p w x) = b.paper.cut p w a :=
  ((b.sends_cut hp hx ha ax).comp (b.sends_cut hp hw hx xw)).eq
    (b.sends_cut hp hw ha (by trop))
    (z.cut_comp hp (b.width ha) (b.width hx) (b.width hw) (b.near_le ax) (b.near_le xw))

theorem down_read (s : Slot) (d) :
    ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
        ((b.paper.Vy a p).rollIm d) =
      (b.rf x p).down (((z.arc p a s.a s.b).comp (z.cut p x a)).preimage
        ((z.Vy a p).rollIm d)) := by
  have f := b.ff (b.slim ha) hp
  rw [Hom.preimage_comp,Hom.preimage_comp,
    ← f.roll_down ((b.syncU.free_bind hp (b.width ha)).inf_rollIm (z.free_Vy_dim hp _) _),
    (b.sends_arc hp ha s.a_pos s.b).pre_projector
      ((z.arc_on hp (b.width ha) s.a_pos).proj s.b),
    (b.sends_cut hp hx ha ax).preimage (b.ff (b.slim hx) hp) f
      (b.syncL.cut hp (b.width ha) (b.width hx) (b.near_le ax))]
  rw [Hom.image_rollIm]
  exact Sub.roll_le_rollIm ..

variable {s h} (hs : b.paper.Live s) (hh : b.paper.G.Mod h)
include hs hh

theorem suffix_rolls (g : s.t * p.log + h * s.b ≤ₐ[b.paper.sharp.v] a) :
    ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
        ((b.paper.Vy a p).rollIm (b.paper.G.res h)) ≤
      (b.paper.ey s p x).preimage ((b.paper.Y s p .canon).rollIm (b.paper.G.res h)) := by
  rw [b.down_read hp hx ha ax, ← b.rollY hs hp b.paper.valid_canon]
  exact (down_mono _ (z.prefix_le_ey hs hp (b.width hx) (b.width ha) (b.near_le ax) hh
    (b.near_le g))).trans ((b.sends_ey hs hp hx).down_pre _)

set_option maxHeartbeats 400000 in
/-- Prefix comparison after rebasing. -/
theorem full_read {e : ℕˢ} (he : a =ₐ[b.paper.sharp.v] b.paper.fare p e)
    (g : a + h * s.b ≤ₐ[b.paper.sharp.v] s.t * p.log) :
    (b.paper.ey s p x).preimage
      ((b.paper.powY s p .canon e).range ⊔
        (b.paper.Y s p .canon).rollIm (z.G.res h)) =
      ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
        ((b.paper.Vy a p).rollIm (z.G.res h)) := by
  -- First widen x to w ≥ s.t ℓ so that ey lifts on lower frame
  let w := max x (s.t * p.log)
  have hw : b.paper.Width w := by unfold w; trop
  have xw : x ≤ₐ[b.paper.sharp.v] w := by unfold w; trop
  have aw : a ≤ₐ[b.paper.sharp.v] w := by trop
  have ex : (b.paper.ey s p w).comp (b.paper.vy p x w 1) = b.paper.ey s p x := by
    rw [b.paper.ey_vy hs hp (hx.pass hw xw),
      b.paper.verY_one hs hp b.paper.valid_canon,Hom.id_comp]
  have cx : (b.paper.cut p w a).comp (b.paper.vy p x w 1) = b.paper.cut p x a := by
    rw [← b.cut_comp hp hx ha ax hw xw,Hom.comp_assoc,b.cut_vy hp hw hx xw,Hom.comp_id]
  rw [← ex, ← cx,← Hom.comp_assoc,Hom.preimage_comp,Hom.preimage_comp]
  congr 1

  have seat : b.paper.Seat e := by trop
  have k := b.fy hs hp .canon
  have split := k.down_sup (b.syncU.prefix_split hs hp (b.width ha) (b.near_eq he) hh (b.near_le g))
  rw [b.pow_down hs hp b.paper.valid_canon (b.seat seat), ← b.rollY hs hp b.paper.valid_canon,
    ← split, (b.sends_ey hs hp hw).preimage (b.ff (b.slim hw) hp) k
      (b.syncL.ey_eq hs hp (b.width hw) (by unfold w; trop)),
    z.ey_prefix_eq hs hp (b.width hw) (b.width ha) (b.near_le aw) (b.near_eq he) hh (b.near_le g),
    b.down_read hp hw ha aw]

end Span

end OAI.NumberTheory.RankCircuits.Square
