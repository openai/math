module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawsImpl

/-!
# Fundamental properties of curves

Degree, vanishing, Riemann–Roch bounds and base change.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries

namespace BSD.Common

variable {K F : Type} [Field K] [Field F]
variable {X Y Z : Sch K} [X.IsCurve] [Y.IsCurve] [Z.IsCurve]

namespace Sch

theorem infinite_points [IsAlgClosed K] : Infinite (X.pts K) := by
  exact infinite_points_impl (X := X)

theorem param_nonempty (x : X.pts K) : Nonempty (X.Param x) := by
  exact param_nonempty_impl x

theorem Param.exists_bc {x : X.pts K} (p : X.Param x) (i : K →+* F) :
    ∃ t : (X.bc i).Param (X.bcPoint i x), t.arc = X.bcArc i p.arc := by
  exact Param.exists_bc_impl p i

theorem genus_bc (i : K →+* F) : (X.bc i).genus = X.genus := by
  exact genus_bc_impl i

end Sch

namespace LineBundle
variable {L M : LineBundle X}

theorem Section.order_param (s : L.Section) {x : X.pts K} (p : X.Param x)
    (e : (L.fiber p.arc).Frame) :
    s.order x = (L.taylor p.arc e s).order := by
  exact Section.order_param_impl s p e

theorem Section.order_ne_top {s : L.Section} (hs : s ≠ 0) (x : X.pts K) :
    s.order x ≠ ⊤ := by
  exact Section.order_ne_top_impl hs x

theorem finite_sections (L : LineBundle X) : FiniteDimensional K L.Section := by
  exact finite_sections_impl L

theorem exists_basis_bc (i : K →+* F) {ι : Type} (b : Module.Basis ι K L.Section) :
    ∃ b' : Module.Basis ι F (L.bc i).Section, ∀ j, b' j = (b j).bc i := by
  exact exists_basis_bc_impl i b

theorem degree_bc (L : LineBundle X) (i : K →+* F) :
    (L.bc i).degree = L.degree := by
  exact degree_bc_impl L i

theorem degree_mul (L M : LineBundle X) :
    (L * M).degree = L.degree + M.degree := by
  exact degree_mul_impl L M

theorem Iso.degree_eq (f : Iso L M) : L.degree = M.degree := by
  exact Iso.degree_eq_impl f

theorem finrank_one :
    Module.finrank K (1 : LineBundle X).Section = 1 := by
  exact finrank_one_impl (X := X)

theorem finrank_lower (L : LineBundle X) :
    L.degree + 1 - X.genus ≤ (Module.finrank K L.Section : ℤ) := by
  exact finrank_lower_impl L

theorem finrank_large (h : 2 * (X.genus : ℤ) - 2 < L.degree) :
    (Module.finrank K L.Section : ℤ) = L.degree + 1 - X.genus := by
  exact finrank_large_impl h

theorem Section.degree_nonneg {s : L.Section} (h : s ≠ 0) :
    0 ≤ L.degree := by
  exact Section.degree_nonneg_impl h

section Closed
variable [IsAlgClosed K]

theorem Section.order_eq_zeros {s : L.Section} (h : s ≠ 0) (x : X.pts K) :
    s.order x = ↑(s.zeros x) := by
  exact Section.order_eq_zeros_impl h x

theorem Section.degree_eq_zeroCount {s : L.Section} (h : s ≠ 0) :
    L.degree = s.zeroCount := by
  exact Section.degree_eq_zeroCount_impl h

theorem Section.divides {s : L.Section} (t : (L*M).Section)
    (h : ∀ x, s.order x ≤ t.order x) :
    ∃ u : M.Section, t = s.mul u := by
  exact Section.divides_impl t h

theorem exists_section_with_zeros (D : X.pts K →₀ ℕ) :
    ∃ (L : LineBundle X) (s : L.Section), s ≠ 0 ∧ s.zeros = D := by
  exact exists_section_with_zeros_impl D

end Closed

theorem degree_pull (L : LineBundle Y) (f : X ⟶ Y) :
    (L.pull f).degree = f.curveDegree * L.degree := by
  exact degree_pull_impl L f

theorem Section.order_pull {L : LineBundle Y} (s : L.Section) (f : X ⟶ Y) (x : X.pts K) :
    (s.pull f).order x = s.order (f.onPts _ x) * f.ramification x := by
  exact Section.order_pull_impl s f x

end LineBundle

namespace Sch.NatHom

theorem ramification_pos (f : X ⟶ Y) (x : X.pts K) : 0 < f.ramification x := by
  exact ramification_pos_impl f x

theorem ramification_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pts K) :
    (f ≫ g).ramification x = f.ramification x * g.ramification (f.onPts _ x) := by
  exact ramification_comp_impl f g x

theorem curveDegree_bc (f : X ⟶ Y) (i : K →+* F) :
    (f.bc i).curveDegree = f.curveDegree := by
  exact curveDegree_bc_impl f i

theorem curveDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).curveDegree = f.curveDegree * g.curveDegree := by
  exact curveDegree_comp_impl f g

theorem curveDegree_pos_iff (f : X ⟶ Y) :
    0 < f.curveDegree ↔ AlgebraicGeometry.IsFinite f.scheme.left := by
  exact curveDegree_pos_iff_impl f

end Sch.NatHom
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
