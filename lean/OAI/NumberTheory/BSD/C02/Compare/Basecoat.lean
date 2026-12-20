module

public import OAI.NumberTheory.BSD.C02.Wall
public import OAI.NumberTheory.BSD.C02.Format
public import OAI.NumberTheory.HeckeWeil.T.Generator

/-!
# A rational cold price with wide extension

This data is needed to price the fixed tensors for separation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

/-- Embed the pricing plane in the wide site space. -/
def liftWide (p : Arena2) : HeckeWeil.T.Site :=
  WithLp.toLp 2 (-p.snd, EuclideanSpace.single 0 p.fst)

theorem liftWide_wall (j : ℝ) : liftWide (wall j) = HeckeWeil.T.hub j := by
  simp [liftWide, HeckeWeil.T.hub]

theorem liftWide_vert (h : ℝ) :
    liftWide (vert h) = HeckeWeil.T.cloud 1 (EuclideanSpace.single 0 h) := by
  simp [liftWide, HeckeWeil.T.cloud]

theorem liftWide_zero : liftWide 0 = 0 := by simp [liftWide]

theorem isometry_liftWide : Isometry liftWide := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2 x y]
  simp [liftWide, add_comm]

structure Basecoat where
  base : HeckeWeil.T.Price Arena2 (.cold ℚ)
  wide : HeckeWeil.T.Price HeckeWeil.T.Site (.cold ℚ)
  agree : ∀ (F : Format Arena2) (t : F → ℚ),
    base.score F.view F.score t = wide.score (F.view.map liftWide) F.score t

end OAI.NumberTheory.BSD.C02
