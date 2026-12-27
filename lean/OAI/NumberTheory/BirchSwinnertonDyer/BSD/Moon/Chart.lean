module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension

/-! Dimension for arithmetic charts. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSDSpec.Moon

namespace BSD.Moon

private lemma aux {X B : Scheme.{0}} {d : ℕ}
    [FiniteTypeZ X] [FiniteTypeZ B]
    [Nonempty X] [AlgebraicGeometry.IsIntegral B] [IsAffine B]
    (g : X ⟶ 𝔸(Fin d; B)) [LocallyQuasiFinite g] [Flat g] :
    dim X = d + dim B := by
  let R := Γ(B, ⊤)
  let P := MvPolynomial (Fin d) R
  have : FiniteTypeZ (Spec R) := FiniteTypeZ.of_open B.isoSpec.inv
  have : Algebra.FiniteType ℤ R := (FiniteTypeZ.spec_iff _).mp this
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  have : IsDomain R := by infer_instance
  have : Algebra.FiniteType ℤ P := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : FiniteTypeZ (Spec (.of P)) := (FiniteTypeZ.spec_iff _).mpr this
  rw [Geo.dim_flat_qf (g ≫ (AffineSpace.isoOfIsAffine (Fin d) B).hom),
    Geo.dim_flat_qf B.isoSpec.hom]
  have : topologicalKrullDim (Spec (.of P)) = d + topologicalKrullDim (Spec R) := by
    rw [Common.Dimension.spec, Common.Dimension.spec, add_comm]
    simp [P]
    rfl
  rw [Geo.dim_eq, Geo.dim_eq] at this
  exact_mod_cast this

public lemma Chart.dim_eq {X B : Land} {d : ℕ} {f : X ⟶ B}
    [FiniteTypeZ X.scm] [FiniteTypeZ B.scm]
    [Nonempty X.scm] [AlgebraicGeometry.IsIntegral B.scm] [IsAffine B.scm]
    (h : Chart d f) :
    BSDSpec.Moon.dim X.scm = d + BSDSpec.Moon.dim B.scm := by
  obtain ⟨s, _, he⟩ := h
  have := he.lqf
  exact aux (coord f s).scm

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
