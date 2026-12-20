module
public import OAI.NumberTheory.EllipticRank.Rebase.FullRead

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

instance digit : DigitPage b.paper where
  cut_vy hp hx hy xy := b.cut_vy hp hy hx xy
  cut_comp hp hx hy hw xy yw := b.cut_comp hp hy hx xy hw yw
  arc_on hp hx ha := fan (z.arc_on hp (b.width hx) ha) (b.sends_arc hp hx ha)
  arc_step hp hx ha ad dc c := ((b.sends_arc hp hx ha _).sub (b.sends_arc hp hx ha _)).eq
    (b.sends_arc hp hx (ha.trans_le ad) _) (z.arc_step hp (b.width hx) ha ad dc c)
  arc_shift {p _ _} hp hx ha d k := by
    have p0 : 0 < p.num ^ k := by
      have i := p.num_pos
      standardize with i; positivity
    exact (b.sends_arc hp hx (mul_pos ha p0) _).eq (b.sends_arc hp hx ha _)
      (z.arc_shift hp (b.width hx) ha d k)
  arc_free_mass {p x a d} hp hx ha ad s := by
    have f := z.arc_on hp (b.width hx) ha
    have s' := b.sends_arc hp hx ha
    apply free_projected ((fan f s').proj d) (b.paper.free_Vy_dim hp x) le_top
    have r : VF.SliceOK p a d := ⟨ha,ad,s⟩
    rw [Hom.image_top,(s' d).projector_dim (b.ff (b.slim hx) hp) (f.proj d),
      (b.syncU.arc_free hp (b.slim hx) r).dim,(b.syncL.arc_free hp (b.slim hx) r).dim,
      ← mul_sub, ← sub_mul]
    rfl
  cut_arc hp hx hy xy ha d := ((b.sends_cut hp hy hx xy).comp (b.sends_arc hp hy ha d)).eq
    ((b.sends_arc hp hx ha d).comp (b.sends_cut hp hy hx xy))
    (z.cut_arc hp (b.width hx) (b.width hy) (b.near_le xy) ha d)
  arc_vy hp j ha d := ((b.sends_arc hp j.right ha d).comp (b.sends_vy hp j)).eq
    ((b.sends_vy hp j).comp (b.sends_arc hp j.left ha d))
    (z.arc_vy hp (b.pass j) ha d)
  arc_shift_vy {p _ _ e _} hp hx hy w ha d := by
    have t := b.sends_vy hp (b.paper.pass_power (p := p) (e := e) hx hy (by trop))
    exact ((b.sends_arc hp hy ha d).comp t).eq (t.comp (b.sends_arc hp hx ha d))
      (z.arc_shift_vy hp (b.width hx) (b.width hy) (b.near_eq w) ha d)
  cut_shift_zero hp hx hy w hd i := ((b.sends_cut hp hy hd (by trop)).comp
    (b.sends_vy hp (b.paper.pass_power hx hy w))).zero_of
      (z.cut_shift_zero hp (b.width hx) (b.width hy) (b.near_le w) (b.width hd) (b.near_le i))
  ey_arc_surj {s _ _} hs hp hx w := ((b.sends_ey hs hp hx).comp (b.sends_arc hp hx s.a_pos _)).surj
    (b.ff (b.slim hx) hp) (b.fy hs hp _) (by rw [Hom.image_comp,b.syncU.ey_arc hs hp w])
  ey_prefix_eq hs hp hx ha g e h := b.full_read hp hx ha g hs h e
  prefix_le_ey hs hp hx ha g h := b.suffix_rolls hp hx ha g hs h

end Span

end OAI.NumberTheory.RankCircuits.Square
