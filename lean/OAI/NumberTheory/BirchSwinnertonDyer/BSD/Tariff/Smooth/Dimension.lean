module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! On an irreducible smooth scheme over a field the dimension is constant. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {U : X.Opens} {m n : ℕ}

private def spot (U : X.Opens) (n : ℕ) :=
  (f.appLE ⊤ U le_top).hom.IsStandardSmoothOfRelativeDimension n

private lemma shrink (hu : IsAffineOpen U) (h : spot f U n) (r : Γ(X,U)) :
    spot f (X.basicOpen r) n := by
  have := hu.isLocalization_basicOpen r
  rw [spot, ← Scheme.Hom.appLE_map f (U := ⊤) le_top (homOfLE (X.basicOpen_le r)).op]
  exact (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).right
    Γ(X, X.basicOpen r) r (f.appLE ⊤ U le_top).hom h

private lemma same_spot [Nonempty U] (h : spot f U m) (k : spot f U n) : m = n := by
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  change Algebra.IsStandardSmoothOfRelativeDimension m Γ(Y, ⊤) Γ(X,U) at h
  change Algebra.IsStandardSmoothOfRelativeDimension n Γ(Y, ⊤) Γ(X,U) at k
  exact Nat.cast_inj (R := Cardinal.{0}) |>.mp
    ((Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := Γ(Y, ⊤)) (S := Γ(X,U)) m).symm.trans
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n))

variable [Subsingleton Y] [Smooth f]

private lemma around (x : X) :
    ∃ (U : X.Opens) (n : ℕ), IsAffineOpen U ∧ x ∈ U ∧ spot f U n := by
  obtain ⟨V,_,U,hu,hx,e,h⟩ := Smooth.exists_isStandardSmooth f x
  have : V = ⊤ := top_unique (fun y _ => Subsingleton.elim (f x) y ▸ (show f x ∈ V from e hx))
  subst V
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  change Algebra.IsStandardSmooth Γ(Y, ⊤) Γ(X,U) at h
  obtain ⟨_,_,_,_,⟨p⟩⟩ := h.out
  exact ⟨U,_,hu,hx,p.isStandardSmoothOfRelativeDimension rfl⟩

lemma exists_dimension [IrreducibleSpace X] [IsAffine Y] :
    ∃ d, SmoothOfRelativeDimension d f := by
  let η := genericPoint X
  obtain ⟨U,n,hu,he,h⟩ := around f η
  refine ⟨n, ⟨fun x => ?_⟩⟩
  obtain ⟨V,m,hv,hx,k⟩ := around f x
  obtain ⟨r,s,e,hη⟩ := exists_basicOpen_le_affine_inter hu hv η
    ⟨he,(genericPoint_specializes x).mem_open V.isOpen hx⟩
  have : Nonempty (X.basicOpen r) := ⟨⟨_,hη⟩⟩
  obtain rfl := same_spot f (shrink f hu h r) (e.symm ▸ shrink f hv k s : spot f _ m)
  exact ⟨⊤,isAffineOpen_top Y,V,hv,hx,le_top,k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
