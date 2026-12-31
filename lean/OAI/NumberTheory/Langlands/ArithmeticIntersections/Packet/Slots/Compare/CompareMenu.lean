module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CompareSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MenuChange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Le.AsymMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Menu comparison on a seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}

namespace Slots.Compare

open Langlands

variable {A : Slots G ι S} {P Q : Chart G ι}
    {p : Prop} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
    {b : Band l z f m} (c : Compare A P Q b p)
variable {κ : Type} [Fintype κ] {K : Chart G ι}

include c in
theorem serving_eq [l.NeBot] (e : P.wire ≠ K.wire) (d : Q.wire ≠ K.wire)
    (X Y : κ → MP G ι) (j : ∀ i, p → (X i).Jordan) :
    A.serving P K X Y = A.serving Q K (fun i => (X i).zoom z) Y * scale z := by
  have r := IsScale.Le.sum0 (fun i =>
    (c.deficiencyL.add0 c.deficiencyR).add0 (c.dist_slot (j i)))
  apply ((c.dist_lo.add0 r).mul_right0 (A.obj K).hi.rk_nonneg).force
  set X' := fun i => (X i).zoom z
  filter_upwards [c.widthL, c.widthR, b.isScale.pos] with a u v ha
  have u' := serving_borrow c.mds c.mobile e (K := c.L a) c.sep.symm d X Y
  have v' := serving_borrow c.mds c.mobile d (K := c.R a) c.sep e X' Y
  rw [u, max_eq_left ha.le] at u'
  rw [v, max_eq_left (mul_pos (scale_pos z) ha).le] at v'
  rw [mul_assoc, ← u', ← v']
  apply Ivl.stencil_bound (c.hiL a) (c.hiR a) (c.mds.has_round _ _ X)
    (c.mds.has_round _ _ X')
    (c.mds.has_items K Y) (A.bare_obj _)
    (c.mobile.apart_round (K := c.L a) e d X Y) (c.mobile.apart_round (K := c.R a) d e X' Y)
  exact ⟨_, _, Local.singleton _, (Local.singleton _).insert _,
    c.mobile.supports_items K Y, c.supports a, by simp [e.symm, d.symm]⟩

end Slots.Compare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
