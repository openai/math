module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import OAI.NumberTheory.Langlands.PosReal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Similarities, in squared units -/

@[expose] public section
namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def SimilarSq (a : PosReal) (f : X → Y) : Prop :=
  ∀ x y, dist (f x) (f y) ^ 2 = a.val * dist x y ^ 2

namespace SimilarSq

open NumberTheory

variable {a : PosReal} {f : X → Y} (hf : SimilarSq a f)
include hf

theorem dist_eq (x y : X) : dist (f x) (f y) = √a.val * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [hf, mul_pow, Real.sq_sqrt a.property.le]

theorem lipschitzWith : LipschitzWith ⟨√a.val,Real.sqrt_nonneg _⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y => (hf.dist_eq x y).le

theorem continuous : Continuous f := hf.lipschitzWith.continuous

theorem antilipschitzWith : AntilipschitzWith (Real.sqrt a.val).toNNReal⁻¹ f := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  rw [hf.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr a.property).ne']

theorem injective : Function.Injective f := hf.antilipschitzWith.injective

theorem isClosed_range [CompleteSpace X] : IsClosed (Set.range f) :=
  hf.antilipschitzWith.isClosed_range hf.lipschitzWith.uniformContinuous

theorem interp [CAT0 X] [CAT0 Y] (x y : X) (t) :
    f (interp x y t) = interp (f x) (f y) t := by
  have hl := le_max_left 0 (min t 1)
  have hu := max_le zero_le_one (min_le_right t 1)
  rw [← interp_clamp x, ← interp_clamp (f x)]
  apply eq_interp hl hu
  · rw [hf.dist_eq, hf.dist_eq, dist_interp_left _ _ hl hu, mul_left_comm]
  · rw [hf.dist_eq, hf.dist_eq, dist_interp_right _ _ hl hu, mul_left_comm]

theorem convex_range [CAT0 X] [CAT0 Y] : GeoConvex (Set.range f) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t _ _
  exact ⟨_, hf.interp x y t⟩

variable [Zero X] [Zero Y] [CAT0Cone X] [CAT0Cone Y]

theorem dilate (h0 : f 0 = 0) (r) (x : X) : f (dilate r x) = dilate r (f x) := by
  rw [← dilate_clamp _ x, ← dilate_clamp _ (f x)]
  have hr := le_max_right r 0
  refine IsRadialPoint.eq ⟨?_,?_⟩ hr
  · rw [← h0, hf.dist_eq, hf.dist_eq, dist_dilate_zero _ hr, mul_left_comm]
  · rw [hf.dist_eq, ← h0, hf.dist_eq, dist_dilate_self _ hr, mul_left_comm]

theorem coneAdd (h0 : f 0 = 0) (x y : X) :
    f (coneAdd x y) = coneAdd (f x) (f y) := by
  rw [Langlands.coneAdd, Langlands.coneAdd, hf.dilate h0, hf.interp]

end SimilarSq
end OAI.Geometry.Langlands
