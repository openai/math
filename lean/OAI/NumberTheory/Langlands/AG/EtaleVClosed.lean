module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.VClosed.VClosedLift
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Smooth.Flat

/-! # Étale covers split on VClosed points -/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space IsLocalRing

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}
variable [IsLocalRing A]

private lemma etale_alg (hA : VClosed A) (φ : A ⟶ B) (h : φ.hom.toRingHom.Etale)
    (p : PrimeSpectrum B) (hp : primeMap φ p = closedPoint A) :
    ∃ ψ : B ⟶ A, φ ≫ ψ = 𝟙 _ ∧ primeMap ψ (closedPoint A) = p := by
  let := φ.hom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  have : Algebra.Etale A B := h
  obtain ⟨g, hg⟩ := hA.lift p.asIdeal (congrArg PrimeSpectrum.asIdeal hp)
  refine ⟨CommAlgCat.ofHom (g.restrictScalars k), ?_, PrimeSpectrum.ext hg⟩
  ext x
  exact g.commutes x

theorem Etale.lift_vClosed {f : X ⟶ Y} (h : Etale f) (hA : VClosed A) (y : Y A) (p : X.Pt)
    (hp : ptMap f p = point y (closedPoint A)) :
    ∃ x, f.app x = y ∧ point x (closedPoint A) = p := by
  let j := ofPoint y
  obtain ⟨z, h₁, h₂⟩ := (pb.isPullback f j).exists_pt p
    ((ptSpec A).symm (closedPoint A)) (by simpa [j])
  have : IsScheme (pb f j) := h.representable (pb.isPullback f j)
  obtain ⟨B, v, hv, q, rfl⟩ := IsScheme.exists_chart z
  have eq := congrArg (ptSpec A) h₂
  rw [Homeomorph.apply_symm_apply, ptMap_point, ptSpec_point] at eq
  obtain ⟨ψ, eψ, ep⟩ := etale_alg hA _ (h.charts.test j v hv) q eq
  refine ⟨X.map ψ v.1.1, ?_, by rw [point_map, ep]; exact h₁⟩
  rw [f.naturality, v.2]
  change Y.map ψ (Y.map v.1.2 y) = _
  erw [← Y.map_comp]
  change Y.map ((pb.snd f j).app v ≫ ψ) _ = _
  rw [eψ, Y.map_id]

end OAI.NumberTheory.Langlands.AG
