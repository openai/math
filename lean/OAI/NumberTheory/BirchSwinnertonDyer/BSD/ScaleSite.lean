module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

variable {r : ℝ}

lemma Profile.Triangle.smul {p q s} (h : Profile.Triangle p q s) (hr : 0 < r) :
    Profile.Triangle (r • p) (r • q) (r • s) := by
  intro u v w
  simpa [← mul_add, hr, mul_pos_iff_of_pos_left, mul_le_mul_iff_right₀] using h u v w

lemma Profile.Covers.smul {p A B} (h : Profile.Covers p A B) (hr : 0 < r) :
    Profile.Covers (r • p) (r • A) (r • B) := by
  refine ⟨h.left.smul _, h.right.smul _, fun u v => ?_⟩
  simpa [← mul_add, hr, mul_pos_iff_of_pos_left, mul_le_mul_iff_right₀] using h.bound u v

lemma Profile.Side.smul {p A B} (h : Profile.Side p A B) (hr : 0 < r) :
    Profile.Side (r • p) (r • A) (r • B) := by
  refine ⟨h.left.smul _, h.right.smul _, fun u v => ?_⟩
  simpa [← mul_add, hr, mul_pos_iff_of_pos_left, mul_le_mul_iff_right₀] using h.bound u v

lemma PreservesSite.smul (hr : 0 < r) :
    PreservesSite (fun p : Pole => r • p) (fun x : Seam => r • x) where
  edge _ h := Profile.Compact.smul h _
  triangle _ _ _ h := Profile.Triangle.smul h hr
  costPin x y z h := by
    obtain ⟨hy, py, g⟩ := (Seam.costPin_pole ..).mp h
    rw [Seam.costPin_pole]
    refine ⟨smul_nonneg hr.le hy, py.smul _, ?_⟩
    simpa [Rx.ofSeam_smul,Rx.ofX_smul] using g.smul hr.le
  costEdges x y z h := by
    rw [Seam.costEdges_pole]
    simpa [Rx.ofSeam_smul] using ((Seam.costEdges_pole ..).mp h).smul hr.le
  covers x y z h := by
    obtain ⟨hx, hy, g⟩ := (Seam.covers_pole ..).mp h
    rw [Seam.covers_pole]
    exact ⟨smul_nonneg hr.le hx, smul_nonneg hr.le hy, g.smul hr⟩
  side x y z h := by
    obtain ⟨hy, hz, g⟩ := (Seam.side_pole ..).mp h
    rw [Seam.side_pole]
    exact ⟨smul_nonneg hr.le hy, smul_nonneg hr.le hz, g.smul hr⟩

end BSD.P2

namespace BSD.P6.Motion

open P2

lemma Scale.site {I J : Type} {u : I → ℝ} {v : J → ℝ} (S : Scale u v) :
    PreservesSite S.geo.pole S.geo.seam where
  edge _ h := (Seam.Short.reindex h S.idx S.lin).smul _
  triangle _ _ _ h i := (PreservesSite.smul (S.place i).len_pos).triangle (h _)
  costPin _ _ _ h i := (PreservesSite.smul (S.place i).len_pos).costPin (h _)
  costEdges _ _ _ h i := (PreservesSite.smul (S.place i).len_pos).costEdges (h _)
  covers _ _ _ h i := (PreservesSite.smul (S.place i).len_pos).covers (h _)
  side _ _ _ h i := (PreservesSite.smul (S.place i).len_pos).side (h _)

end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
