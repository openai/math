module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Through

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
open Common CategoryTheory
open scoped Common.Analytic

open TruncPath

/-- Realize finitely many homotopy classes between rational points by a path
on an auxiliary affine curve, also over the rationals. -/
public theorem throughPaths {ι : Type} [Finite ι] [Nonempty ι]
    (X : QP ℚ) [AlgebraicGeometry.IsAffine X.space.scheme.left]
    (e : ℚ →+* ℂ) (x y : X.Seat) (p : ι → Arc (x.tip e) (y.tip e)) :
    ∃ (C : QP ℚ), C.AffCurve ∧
      ∃ (a b : C.Seat) (f : C ⟶ X) (ha : a ≫ f = x) (hb : b ≫ f = y)
        (q : ι → Arc (a.tip e) (b.tip e)),
        a ≠ b ∧ ∀ i, send (f.pt e).hom (f.tip_eq ha e) (f.tip_eq hb e) (q i) = p i := by
  obtain ⟨x, rfl⟩ := X.seat_surjective x
  obtain ⟨y, rfl⟩ := X.seat_surjective y
  let v : X.space.pts (DualNumber ℚ) := X.space.map (algebraMap _ _) rfl x
  have hv : X.space.map (DualNum.proj ℚ) rfl v = x := by
    unfold v
    rw [Sch.map_map]
    exact X.space.map_id x
  obtain ⟨T, hc, a, b, _, f, -, ha, hb, _, _, q, -, hne, h⟩ :=
    Journey.throughPaths X.space e x y v hv p
  have := AlgebraicGeometry.isAffine_of_isAffineHom T.scheme.hom
  let C : QP ℚ := ⟨T, inferInstance, inferInstance, QProj.of_affine _⟩
  let g : C ⟶ X := ⟨f⟩
  have aux (u) {z} (hu : f.app (.id ℚ) u = z) : C.seat u ≫ g = X.seat z := by
    subst z
    ext _ _ r _ : 2
    exact f.naturality r rfl u
  exact ⟨C, hc, _, _, g, aux _ ha, aux _ hb, q,
    fun h => hne (C.trivialHomEquiv.symm.injective h), h⟩

/-- Realize a homotopy class between rational points by a path
on an auxiliary affine curve, also over the rationals. -/
public theorem throughPath (X : QP ℚ) [AlgebraicGeometry.IsAffine X.space.scheme.left]
    (e : ℚ →+* ℂ) (x y : X.Seat) (p : Arc (x.tip e) (y.tip e)) :
    ∃ (C : QP ℚ), C.AffCurve ∧
      ∃ (a b : C.Seat) (f : C ⟶ X) (ha : a ≫ f = x) (hb : b ≫ f = y)
        (q : Arc (a.tip e) (b.tip e)),
        a ≠ b ∧ send (f.pt e).hom (f.tip_eq ha e) (f.tip_eq hb e) q = p := by
  obtain ⟨C, hC, a, b, f, ha, hb, q, h, hp⟩ :=
    throughPaths X e x y (fun _ : Unit => p)
  exact ⟨_, hC, a, b, f, ha, hb, q (), h, hp ()⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
