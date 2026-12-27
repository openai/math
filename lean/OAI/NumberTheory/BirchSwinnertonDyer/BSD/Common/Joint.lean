module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PiRing

/-!
# Jointly injective families on separated schemes

Extension of `Sch.map_injective_sep` (`SemiMap.lean`) to families.
We check schematic density on the affine.

Also, array-ring surjectivity for quasi-compact schemes and local coefficients.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AlgebraicGeometry CategoryTheory Limits

variable {R S : Type} [CommRing R] [CommRing S]
section
variable {ι : Sort*} {T : ι → Type} [∀ i, CommRing (T i)]

/-- If each member of a jointly schematically dense family of maps to an affine
factors through the same closed immersion, it is an isomorphism. -/
theorem iso_of_closed_joint (j : ∀ i, S →+* T i)
    (hinj : ∀ x y : S, (∀ i, j i x = j i y) → x = y)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) [IsClosedImmersion f]
    (h : ∀ i, ∃ g, g ≫ f = spMap (j i)) : IsIso f := by
  apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply]
  apply (RingHom.injective_iff_ker_eq_bot _).mp
  intro x y e
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).hom).1
  apply hinj; intro i
  obtain ⟨g, heg⟩ := h i
  let a := CommRingCat.ofHom (j i)
  change ((Scheme.ΓSpecIso _).hom ≫ a) x = ((Scheme.ΓSpecIso _).hom ≫ a) y
  rw [← Scheme.ΓSpecIso_naturality]
  change g ≫ f = Spec.map a at heg
  rw [← heg, Scheme.Hom.comp_appTop]
  exact congrArg (g.appTop ≫ (Scheme.ΓSpecIso _).hom) e

theorem scheme_ext_joint (j : ∀ i, S →+* T i)
    (hinj : ∀ x y : S, (∀ i, j i x = j i y) → x = y)
    {X : Scheme.{0}} [X.IsSeparated] {f g : Spec (.of S) ⟶ X}
    (h : ∀ i, spMap (j i) ≫ f = spMap (j i) ≫ g) : f = g := by
  have := iso_of_closed_joint j hinj (equalizer.ι f g)
    (fun i => ⟨_, equalizer.lift_ι _ (h i)⟩)
  exact (cancel_epi (equalizer.ι f g)).mp (equalizer.condition f g)

variable {a : R →+* S} {b : ∀ i, R →+* T i}

theorem Sch.maps_ext (X : Sch R) [IsSeparated X.scheme.hom]
    (j : ∀ i, S →+* T i) (w : ∀ i, (j i).comp a = b i)
    (hinj : ∀ x y : S, (∀ i, j i x = j i y) → x = y)
    {x y : X.pt a} (h : ∀ i, X.map _ (w i) x = X.map _ (w i) y) :
    x = y := by
  have : X.scheme.left.IsSeparated := by
    constructor; rw [← terminal.comp_from X.scheme.hom]; infer_instance
  apply (X.model.equiv a).injective
  ext1
  refine scheme_ext_joint j hinj (fun i => ?_)
  have he := congrArg (X.model.equiv (b i)) (h i)
  rw [X.model.naturality, X.model.naturality] at he
  exact congrArg (·.left) he

theorem GS.maps_ext (X : GS R) [X.Separated]
    (j : ∀ i, S →+* T i) (w : ∀ i, (j i).comp a = b i)
    (hinj : ∀ x y : S, (∀ i, j i x = j i y) → x = y)
    {x y : X.pt a} (h : ∀ i, X.map _ (w i) x = X.map _ (w i) y) :
    x = y :=
  haveI : IsSeparated X.space.scheme.hom := inferInstanceAs (IsSeparated X.scheme.hom)
  X.space.maps_ext j w hinj h

end

/-- A covariant affine probe covering all points with local coefficients,
by taking a finite affine open cover and its disjoint union. -/
theorem Sch.exists_cover_local (X : Sch R) [QuasiCompact X.scheme.hom] :
    ∃ (C : Type) (_ : CommRing C) (a : R →+* C) (p : X.pt a),
      ∀ (T : Type) [CommRing T] [IsLocalRing T] (b : R →+* T) (x : X.pt b),
        ∃ (j : C →+* T) (w : j.comp a = b), X.map j w p = x := by
  obtain ⟨ι, _, c, hc⟩ := X.exists_finite_atlas
  obtain ⟨p,hp⟩ := (X.ptPi_bijective (fun i => (c i).a)).surjective (fun i => (c i).pt)
  refine ⟨_, inferInstance, _, p, ?_⟩
  intro T _ _ b x
  obtain ⟨i,hi⟩ := hc.exists_contains x
  obtain ⟨j,w,hj⟩ := (c i).exists_lift hi
  have h := (congrArg (X.map j w) (congrFun hp i)).trans hj
  dsimp only at h
  rw [X.map_map] at h
  exact ⟨_, _, h⟩

variable {ι : Type} {T : ι → Type} [∀ i, CommRing (T i)]

theorem Sch.pi_surjective_local (X : Sch R) [QuasiCompact X.scheme.hom] [∀ i, IsLocalRing (T i)]
    (b : ∀ i, R →+* T i) :
    Function.Surjective (fun (x : X.pt (.pi b)) i =>
      X.map (g := b i) (Pi.evalRingHom T i) rfl x) := by
  intro x
  obtain ⟨C,_,a,p,h⟩ := X.exists_cover_local
  choose j w e using fun i => h _ _ (x i)
  have hw : (RingHom.pi j).comp a = RingHom.pi b := by
    ext r i; exact RingHom.congr_fun (w i) r
  refine ⟨X.map _ hw p, funext fun i => ?_⟩
  dsimp only
  rw [X.map_map]
  exact e i

theorem GS.pi_surjective_local (X : GS R) [QuasiCompact X.scheme.hom] [∀ i, IsLocalRing (T i)]
    (b : ∀ i, R →+* T i) :
    Function.Surjective (fun (x : X.pt (.pi b)) i =>
      X.map (g := b i) (Pi.evalRingHom T i) rfl x) :=
  haveI : QuasiCompact X.space.scheme.hom := inferInstanceAs (QuasiCompact X.scheme.hom)
  X.space.pi_surjective_local b

theorem Sch.pi_injective (X : Sch R) [IsSeparated X.scheme.hom] (b : ∀ i, R →+* T i) :
    Function.Injective (fun (x : X.pt (.pi b)) i =>
      X.map (g := b i) (Pi.evalRingHom T i) rfl x) :=
  fun _ _ h => X.maps_ext (b := b) (Pi.evalRingHom T) (fun _ => rfl)
    (fun _ _ => funext) (congrFun h)

theorem GS.pi_injective (X : GS R) [X.Separated] (b : ∀ i, R →+* T i) :
    Function.Injective (fun (x : X.pt (.pi b)) i =>
      X.map (g := b i) (Pi.evalRingHom T i) rfl x) :=
  fun _ _ h => X.maps_ext (b := b) (Pi.evalRingHom T) (fun _ => rfl)
    (fun _ _ => funext) (congrFun h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
