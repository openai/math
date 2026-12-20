module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Law

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

/-- Accuracy after decoupling. -/
@[trop_unfold] abbrev acc := QS 875

variable {j : Marker} {u v : Keys E}

theorem Bed.right (a : Bed j u) : Right (port (lead j)) u := by
  rw [← lane_zero]
  have h : 0 < num := by exact_mod_cast (show (0:ℝˢ) < num by trop)
  exact (a.zone.extend (range_one j h)).right a.cost.fit

namespace Book

open Arena.Pt

variable (c : Console E V) [Oven V]

private theorem many (p q : Pass) (a : Bed j u) (d : Bed j v) :
    ((c.rise (copies j p u num)).d (c.rise (copies j q v num))).val ^ 2 ≼ num * Q 710 := by
  obtain ⟨i,e⟩ := play_radius c (copies_ok j p a.cost le_rfl)
  obtain ⟨k,f⟩ := play_radius c (copies_ok j q d.cost le_rfl)
  set x := c.rise (copies j p u num)
  set y := c.rise (copies j q v num)
  rtrop [d_triangle x c.center y, d_comm y c.center, d_nonneg x y,
    copies_small j p a.cost le_rfl i,copies_small j q d.cost le_rfl k]

private theorem rest_small (a : Bed j u) (d : Bed j v) :
    tiny.Mod (sqd c u v).val := by
  unfold sqd; rtrop [a.cost.mod c d.cost]

variable {c} (b : Book c)
include b

private theorem imbalance (p q : Pass) (a : Bed j u) (d : Bed j v) :
    acc.Tiny (((span c j p q u v num).val - (span c j p q u u num).val)/num) := by
  have e := b.span_rest q d a
  unfold span sqd at e ⊢
  have h := many c p q a d
  have k := many c p q a a
  set x := c.rise (copies j p u num)
  set y := c.rise (copies j q v num)
  set z := c.rise (copies j q u num)
  have t : tiny.Mod (y.d z).val := by rtrop [d.cost.mod c a.cost]
  have f : ((x.d y)^2).val - ((x.d z)^2).val =ₐ[topS.v]
      ((x.d y).val+(x.d z).val)*((x.d y).val-(x.d z).val) := by rw [← sq_sub_sq]; rtrop
  rtrop only [f,t,h,k,
    d_triangle x y z,d_triangle x z y,d_comm y z]

/-- Cost separates the scalar pair from a vertical pair. -/
theorem decouple (p q : Pass) (a : Bed j u) (d : Bed j v) :
    (sqd c (voice (lead j) p ⋈ u) (voice (lead j) q ⋈ v)).val =ₐ[acc.v]
      (sqd c (voice (lead j) p) (voice (lead j) q)).val + (sqd c u v).val := by
  have e := b.contrast p q a d
  have f := sqd_echo c (b.left (left_voice _ p) (left_voice _ q) a.right)
  trop [b.imbalance p q a d,rest_small c a d]
