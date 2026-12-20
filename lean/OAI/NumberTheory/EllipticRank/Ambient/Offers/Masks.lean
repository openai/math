module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Dues

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} (f : Advert z)

@[internal] def Ready (t : ℝˢ) := ℙᵖ(∃ d, f.room d t)
@[internal] def clear := ℙᵖ(f.A = 0)

variable [z.OffBook] [PrismAPI] {f}

theorem free (fit : f.Fit) (a : f.clear) : f.Stock f.total 0 := by
  have b : f.Backed (z.rods * f.vsum) 0 := by
    have g := z.score
    pstd with g a
    have := g.laws
    exact f.cube_back a
  refine stock fit b fit.normal.2.2.1 (by trop) ?_ ?_
  · rw [z.unit_par]; exact f.units.1.symm.le
  · rw [zero_div]; trop

theorem mask (fit : f.Fit) {t : ℝˢ} (ready : f.Ready t) (size : StageSize.R.Mod t) :
    f.Stock f.earn (f.fare t) := by
  have b : f.Backed (z.rods * f.entry) (z.rods * f.due t) := by
    have g := z.score
    have m := z.order_pos f.s
    have n := z.wax.1
    pstd with g m n ready
    have := g.laws
    obtain ⟨d,hd⟩ := ready
    exact f.generic_back g.packets m n hd
  refine stock fit b fit.normal.2.2.2 (by trop only [fit.mild size]) ?_ ?_
  · rw [z.unit_par]; exact fit.entry.symm.le
  · rw [z.unit_rent]; exact (fit.due (by trop only [size])).le

end Advert

end OAI.NumberTheory.EllipticRank.Casting
