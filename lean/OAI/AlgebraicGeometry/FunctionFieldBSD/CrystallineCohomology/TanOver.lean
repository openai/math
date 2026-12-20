module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Coord
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomTan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.MapOver
/-!
# Tangent coordinates for fibre homomorphisms of UVEs
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {k l R S : Type} [CommRing k] [CommRing l] [CommRing R] [CommRing S]
    {A : AGp (Sp k)} {B : AGp (Sp l)}
    {s : k →+* R} {t : l →+* R}
    {s' : k →+* S}

namespace TanBasis
variable {ι : Type} (b : A.TanBasis ι)

lemma coord_tanMapPt (φ : R →+* S) (h : φ.comp s = s') (x : A.TanAt s) :
    b.coord s' (A.tanMapPt φ h x) = φ ∘ b.coord s x :=
  b.naturality φ h x

lemma tanMapPt_coord_symm (φ : R →+* S) (h : φ.comp s = s') (v : ι → R) :
    A.tanMapPt φ h ((b.coord s).symm v) = (b.coord s').symm (φ ∘ v) :=
  b.tanMap_coord_symm ..

lemma tanMapPt_basis [Finite ι] (φ : R →+* S) (h : φ.comp s = s') (i : ι) :
    A.tanMapPt φ h (b.basis s i) = b.basis s' i :=
  b.tanMap_basis ..

end TanBasis

namespace UVBase
variable (U : A.UVBase)

lemma ptReindex_i {a b : (Sp k).pt R} (h : a = b) (v : Fin U.n → R) :
    U.E.ptReindex h (U.i a v) = U.i b v := by subst b; simp

lemma thickEquiv_i (s : k →+* R) (v : Fin U.n → R[ε]) :
    U.E.thickEquiv s (U.i _ v) = U.i _ v :=
  U.ptReindex_i ..

@[simp] lemma over_tanI (s : k →+* R) (v : Fin U.n → R) :
    (U.tanI (Sp.pt s) v).over = U.i _ (fun i => .inr (v i)) := by
  rw [Tan.over_eq, pt_tanI, thickEquiv_i]

@[simp] lemma tanLogAt_i (s : k →+* R) (v : Fin U.n → R[ε]) :
    U.E.tanLogAt s (U.i _ v) = U.tanI _ (fun i => (v i).snd) := by
  rw [← U.thickEquiv_i s, tanLogAt_thickEquiv, tanLog_i]

@[simp] lemma tanMapPt_tanI (φ : R →+* S) (h : φ.comp s = s') (v : Fin U.n → R) :
    U.E.tanMapPt φ h (U.tanI _ v) = U.tanI _ (φ ∘ v) :=
  U.tanMap_tanI ..

end UVBase

namespace UVE

variable (U : A.UVE) (V : B.UVE) (f : HomOver A s B t)

lemma tan_p_mapOver (x : U.E.TanAt s) :
    V.p.tanPt _ ((U.mapOver V f).tanPt x) =
      f.tanPt (U.p.tanPt _ x) := by
  apply Tan.ext_over
  rw [Hom.over_tan, HomOver.over_tan, HomOver.over_tan, Hom.over_tan, p_mapOver]

lemma tan_mapOver_tanI (v : Fin U.n → R) :
    (U.mapOver V f).tanPt (U.tanI _ v) =
      V.tanI _ (U.onVecOver V f (.id R) v) := by
  apply Tan.ext_over
  rw [HomOver.over_tan, UVBase.over_tanI, mapOver_i, UVBase.over_tanI]
  congr 1
  let a := algebraMap R R[ε]
  have e (x : R) : (TrivSqZeroExt.inr x : R[ε]) = ε * a x := by ext <;> simp [a]
  rw [show (fun i => TrivSqZeroExt.inr (v i)) = (ε : R[ε]) • (fun i => a (v i)) from
    funext fun _ => e _]
  rw [map_smul]
  rw [U.onVecOver_nat V f a (RingHom.comp_id a)]
  exact funext fun _ => (e _).symm

end UVE
end OAI.NumberTheory.Transcendence.AGp
