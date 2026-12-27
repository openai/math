module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
import Mathlib.FieldTheory.Finite.Basic

/-!
# Absolute Frobenius
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {k : Type} [Field k] [Finite k]
variable {R : Type} [CommRing R]

section

-- As Common.qfrob; also used for rings of local sections.
private def powEnd (i : k →+* R) : R →+* R :=
  letI := i.toAlgebra
  letI := Fintype.ofFinite k
  (FiniteField.frobeniusAlgHom k R).toRingHom

private theorem powEnd_apply (i : k →+* R) (x : R) : powEnd i x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

variable {X Y : Scheme.{0}}

private def powSec (i : k →+* Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) →+* Γ(X, U) :=
  powEnd ((X.presheaf.map (homOfLE le_top).op).hom.comp i)

private def powMap (i : k →+* Γ(X, ⊤)) :
    PresheafedSpace.Hom X.toPresheafedSpace X.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app U := CommRingCat.ofHom (powSec i U.unop)
    naturality U V f := by
      ext s
      change powSec i V.unop ((X.presheaf.map f).hom s) =
        (X.presheaf.map f).hom (powSec i U.unop s)
      unfold powSec
      rw [powEnd_apply, powEnd_apply, map_pow]
  }

private theorem stalk_pow (i : k →+* Γ(X, ⊤)) (x : X) (a : X.presheaf.stalk x) :
    ((powMap i).stalkMap x).hom a = a ^ Nat.card k := by
  obtain ⟨U, h, s, rfl⟩ := X.presheaf.exists_germ_eq a
  refine (PresheafedSpace.stalkMap_germ_apply (powMap i) U x h s).trans ?_
  change (X.presheaf.germ U x h).hom (powSec i U s) = _
  rw [powSec, powEnd_apply, map_pow]

private def powScm (i : k →+* Γ(X, ⊤)) : X ⟶ X where
  toHom := powMap i
  prop x := ⟨fun a h => by
    rw [stalk_pow] at h
    exact (isUnit_pow_iff Nat.card_pos.ne').mp h⟩

private theorem powScm_app (i : k →+* Γ(X, ⊤)) (U : X.Opens) (s : Γ(X, U)) :
    ((powScm i).app U).hom s = s ^ Nat.card k :=
  powEnd_apply ((X.presheaf.map (homOfLE le_top).op).hom.comp i) s

private theorem powScm_nat (i : k →+* Γ(X, ⊤)) (j : k →+* Γ(Y, ⊤)) (g : X ⟶ Y) :
    powScm i ≫ g = g ≫ powScm j := by
  refine Scheme.Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  change ((powScm i).app _).hom ((g.app U).hom s) =
    (g.app U).hom (((powScm j).app U).hom s)
  rw [powScm_app, powScm_app, map_pow]

private theorem powScm_spec (i : k →+* Γ(Spec (.of R), ⊤))
    (b : R →+* R) (h : ∀ r, b r = r ^ Nat.card k) :
    powScm i = Spec.map (CommRingCat.ofHom b) := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso _).hom, Scheme.ΓSpecIso_naturality]
  ext s
  change (Scheme.ΓSpecIso _).hom.hom (((powScm i).app ⊤).hom s) = b _
  rw [powScm_app, map_pow, h]
  rfl

end

variable {X Y : Land}

/-- Absolute Frobenius (for #k). -/
def Frob (f : X ⟶ spec k) : X ⟶ X :=
  arrow (powScm f.resSpec)

private theorem Frob_scm (f : X ⟶ spec k) : (Frob f).scm = powScm f.resSpec :=
  arrow_scm _

theorem Frob_top (f : X ⟶ spec k) (x : X.scm) : (Frob f).scm x = x := by
  rw [Frob_scm]; rfl

theorem Frob_nat (f : X ⟶ spec k) (g : Y ⟶ spec k) (h : X ⟶ Y) :
    Frob f ≫ h = h ≫ Frob g := by
  apply arrow_ext
  rw [comp_scm, comp_scm, Frob_scm, Frob_scm, powScm_nat _ g.resSpec]

theorem Frob_test (f : X ⟶ spec k) (x : Spec (.of R) ⟶ X.scm)
    (b : R →+* R) (h : ∀ r, b r = r ^ Nat.card k) :
    x ≫ (Frob f).scm = Spec.map (CommRingCat.ofHom b) ≫ x := by
  rw [Frob_scm, ← powScm_nat (x.appTop.hom.comp f.resSpec), powScm_spec _ _ h]

theorem Frob_res (f : X ⟶ spec k) (s : X.Sec) :
    (Frob f).res s = s ^ Nat.card k := by
  unfold Arrow.res
  rw [Frob_scm]
  exact powScm_app ..

variable [IsNoetherianRing R] [Countable R]

theorem Frob_point (f : X ⟶ spec k) (x : spec R ⟶ X)
    (b : R →+* R) (h : ∀ r, b r = r ^ Nat.card k) :
    x ≫ Frob f = specMap b ≫ x := by
  apply arrow_ext
  rw [comp_scm, comp_scm, specMap_scm, Frob_test _ _ b h]

theorem Frob_ring (f : spec R ⟶ spec k) (r : R) :
    (Frob f).ring r = r ^ Nat.card k := by
  change specEquiv R ((Frob f).res ((specEquiv R).symm r)) = _
  rw [Frob_res, map_pow, RingEquiv.apply_symm_apply]

theorem Frob_id : Frob (𝟙 (spec k)) = 𝟙 (spec k) := by
  apply ext_ring
  rw [id_ring]
  let := Fintype.ofFinite k
  ext r
  rw [Frob_ring, Nat.card_eq_fintype_card, FiniteField.pow_card]; rfl

theorem Frob_over (f : X ⟶ spec k) : Frob f ≫ f = f := by
  rw [Frob_nat f (𝟙 _), Frob_id, Category.comp_id]

theorem Frob_rat (f : X ⟶ spec k) (x : spec k ⟶ X) : x ≫ Frob f = x := by
  rw [← Frob_nat (𝟙 _) f, Frob_id, Category.id_comp]

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
