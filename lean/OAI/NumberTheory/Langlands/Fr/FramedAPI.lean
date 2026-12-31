module

public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.Fr.Degree
public import OAI.NumberTheory.Langlands.Digit.Geometry.Ray

/-!
Theorem interface for the framed lattice and ray calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p

/-- Residue valuation interface. -/
class DegreeAPI : Prop where
  -- Degree
  ord_mul {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    ord (x * y) = ord x + ord y
  ord_padic (x : ℚ_[p]) : ord (algebraMap _ R x) = x.valuation
  isInt_some (x : R) : (∃ d : ℝ, 0 < d ∧ IsInt d x) ↔ 0 ≤ ord x

/-- Length of a framed interval. -/
class SpanAPI : Prop where
  boxOut_span {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℝ} {x y : Fr p ι}
      (hd : 0 ≤ d) (h : SubAt d x y) :
    boxOut p (span d y) (span d x) =
      ENNReal.ofReal (d * ((deg x : ℝ) - deg y))

/-- Shape bridge. -/
class ShapeAPI : Prop where
  present_surj {ι : Type} [Fintype ι] [DecidableEq ι] (g b : GL ι ℚ_[p]) : Function.Surjective (present g b)
  ker_dp {ι : Type} [Fintype ι] [DecidableEq ι] {g b : GL ι ℚ_[p]} (hbg : lat b ≤ lat g) :
    LinearMap.ker (dp g b) = (LinearMap.range (cols (rat b).val)).comap (cols (rat g).val)
  map_ker_dp {ι : Type} [Fintype ι] [DecidableEq ι] {g b : GL ι ℚ_[p]} (hbg : lat b ≤ lat g) :
    (LinearMap.ker (dp g b)).map (cols (rat g).val) = LinearMap.range (cols (rat b).val)
  shape_deep {ι : Type} [Fintype ι] [DecidableEq ι] (g b : GL ι ℚ_[p]) {d : ℝ} (hd : 0 ≤ d) :
    shape g b (deep p ι d) = shift d (std p _)
  boxOut_shape {ι : Type} [Fintype ι] [DecidableEq ι] {g b : GL ι ℚ_[p]} {d : ℝ}
      {X Y : Submodule A (ι → R)}
      (hbg : lat b ≤ lat g) (hX : X ≤ span d (rat g)) (hY : span d (rat b) ≤ Y)
      (hX' : deep p ι d ≤ X) :
    boxOut p (shape g b X) (shape g b Y) = boxOut p X Y
  shape_map_le {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
      {g b : GL ι ℚ_[p]} {g' b' : GL κ ℚ_[p]}
      {X : Submodule A (ι → R)} {Y : Submodule A (κ → R)}
      (m : Matrix κ ι ℚ_[p]) (f : Rel g b →+ Rel g' b')
      (hm : ∀ x : lat g, ∃ y : lat g',
        (y : κ → ℚ_[p]) = m *ᵥ x.val ∧ f (digit g b x) = digit g' b' y)
      (h : ∀ x ∈ X, m.map (algebraMap _ R) *ᵥ x ∈ Y) :
    (shape g b X).map (DA.loc p f) ≤ shape g' b' Y

/-- Main facts, for all finite ranks. -/
class API : Prop extends DegreeAPI p, SpanAPI p, ShapeAPI p where
  path_ray {ι : Type} [Fintype ι] [DecidableEq ι] {g b : GL ι ℚ_[p]}
      {M : ℝ → Fr p ι} {T : ℝ} (h : Bounds g b M T) :
    (physical p (Rel g b)).Ray T (rate g M) (path g b M)

export DegreeAPI (ord_mul ord_padic isInt_some)
export SpanAPI (boxOut_span)
export ShapeAPI (present_surj ker_dp map_ker_dp shape_deep boxOut_shape shape_map_le)
export API (path_ray)

namespace API
export DegreeAPI (ord_mul ord_padic isInt_some)
export SpanAPI (boxOut_span)
export ShapeAPI (present_surj ker_dp map_ker_dp shape_deep boxOut_shape shape_map_le)
end API

end OAI.NumberTheory.Langlands.Fr
