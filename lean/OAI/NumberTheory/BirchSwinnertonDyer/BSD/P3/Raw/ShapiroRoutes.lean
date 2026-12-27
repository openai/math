module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geographic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShapiroCompact

/-!
# Shapiro routes for evaluation

Matches the strict Shapiro cochain maps on the ambient side. On the label
side, along a fixed root, one simply evaluates the coinduction at 1 on the
sector selected by the geographic seat, and takes zero off the sector.

Compatibility with localization is *not* by equality of routes (tuple
translation intervenes), but by equality of turns, and strictly on ambient
cochains.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open Common CategoryTheory

namespace FRep

variable {H J : Type} [Group H] [TopologicalSpace H] [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] [CompactSpace J]
    (φ : H →ₜ* J) (hφ : Topology.IsOpenEmbedding φ)
    (M : FRep H)

abbrev coind : FRep J :=
  ⟨M.obj.coind φ hφ, M.obj.finite_coind φ hφ, M.obj.discrete_coind φ hφ⟩

abbrev coindFunctor : FRep H ⥤ FRep J where
  obj := coind φ hφ
  map f := ⟨f.hom.coind φ hφ⟩

instance : (coindFunctor φ hφ).Additive where
  map_add := by intros; rfl

abbrev coindAux {R : Type} [CommRing R] (N : CRep R H) (g : J) :
    ModuleCat.of R (N.coind φ hφ) ⟶ ModuleCat.of R N :=
  ModuleCat.ofHom ((LinearMap.proj g).comp (Representation.coindV φ.toMonoidHom N.ρ).subtype)

abbrev coindEv (g : J) : (M.coind φ hφ).ab ⟶ M.ab :=
  ⟨coindAux φ hφ M.obj g⟩

@[reassoc]
theorem spin_coindEv (g x) :
    (M.coind φ hφ).spin x ≫ M.coindEv φ hφ g = M.coindEv φ hφ (g * x) := rfl

@[reassoc]
theorem coindEv_spin (g y) :
    M.coindEv φ hφ g ≫ M.spin y = M.coindEv φ hφ (φ y * g) :=
  FAb.hom_ext (fun f => (f.2 y g).symm)

/-- Ticks cancel across evaluation, even with translation. -/
theorem tick_coindEv (t : J) (y : H) {x : J} (e : x = φ y * t) :
    (M.coind φ hφ).spin x⁻¹ ≫ M.coindEv φ hφ t ≫ M.spin y = M.coindEv φ hφ 1 := by
  rw [e, coindEv_spin, spin_coindEv, mul_inv_cancel]

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    {T : Set Nat.Primes} (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (h : FieldUnram K L T)

abbrev coindRam (M : FRep (GalRam L T)) : FRep (GalRam K T) :=
  M.coind _ (GalRam.restrict_isOpenEmbedding i h)

abbrev coindRamFunctor : FRep (GalRam L T) ⥤ FRep (GalRam K T) :=
  coindFunctor _ (GalRam.restrict_isOpenEmbedding i h)

end FRep

namespace geographic
open Ref

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (M : FRep (GalS K S))
    {v : Place ℚ} {w : Place K} (hw : w.below ℚ = v)

abbrev globRoute :
    Route ((rational S).M (M.coindRam i h)) ((geographic i h r).M M) :=
  ⟨globChange i h, M.obj.coindEval _ (GalRam.restrict_isOpenEmbedding i h)⟩

abbrev locRoute (hw : w.below ℚ = v) :
    Route ((rational S).L (M.coindRam i h) v) ((geographic i h r).L M w) :=
  ⟨locChange i r hw, M.obj.coindRamEval i h (canon ℚ) r hw⟩

theorem globRoute_ambient :
    (globRoute i h r M).ambient = M.obj.ambientGlobalShapiro i h := rfl

theorem locRoute_ambient :
    (locRoute i h r M hw).ambient = M.obj.ambientPlaceShapiro i h (canon ℚ) r hw := rfl

/-- The coefficient projection seen at a fixed root. -/
abbrev ev : (M.coindRam i h).ab ⟶ M.ab :=
  M.coindEv _ (GalRam.restrict_isOpenEmbedding i h) 1

theorem globRoute_ab :
    (globRoute i h r M).ab = ev i h M := rfl

theorem locRoute_ab :
    (locRoute i h r M hw).ab = M.coindEv _ (GalRam.restrict_isOpenEmbedding i h)
      (GalS.proj ℚ S (translator i (canon ℚ) r hw)) := rfl

theorem globRoute_matched :
    (globRoute i h r M).Matched :=
  (globRoute i h r M).spin_ab

variable {F : Finset ℝ} {j : ℝ}

theorem turn_glob (hj : j ∈ F) (x) :
    (globRoute i h r M).turn F j j x = ev i h M ≫ (geoGlob i h).marker F M.ab x :=
  (globRoute_matched i h r M).turn hj x

theorem turn_loc_hit (hj : j ∈ F) {x} (hx : (geoLaur i r w).Hit F x) :
    (locRoute i h r M hw).turn F j j x = ev i h M := by
  obtain ⟨g,hg⟩ := hx
  refine ((locRoute i h r M hw).turn_tags hj hj hg).trans ?_
  let t := translator i (canon ℚ) r hw
  exact M.tick_coindEv _ (GalRam.restrict_isOpenEmbedding i h)
    (GalS.proj ℚ S t) (GalS.proj K S (g j))
    ((map_mul (GalS.proj ℚ S) (GalAbs.restrict i (g j)) t).trans
      (congrArg (· * _) (GalRam.restrict_proj _ i _).symm))

theorem turn_loc (hj : j ∈ F) (x) :
    (locRoute i h r M hw).turn F j j x = ev i h M ≫ (geoLaur i r w).marker F M.ab x := by
  by_cases hx : (geoLaur i r w).Hit F x
  · rw [turn_loc_hit _ _ _ _ _ hj hx, Seat.marker_hit _ hx, Category.comp_id]
  · rw [Route.turn_miss _ _ _ hx, Seat.marker_miss _ hx, Limits.comp_zero]

theorem turn_square (hj : j ∈ F) (x) :
    ((globRoute i h r M).trans ((geographic i h r).locRoute M w)).turn F j j x =
      (((rational S).locRoute (M.coindRam i h) v).trans (locRoute i h r M hw)).turn F j j x := by
  by_cases hx : (geoLaur i r w).Hit F x
  · rw [Route.turn_trans _ _ (Finset.Subset.refl _) hj hj hj,
      Route.turn_trans _ _ (Finset.Subset.refl _) hj hj hj]
    rw [((geographic i h r).locRoute_matched M w).turn_hit hj hx,
      (globRoute_matched i h r M).turn_hit hj (hit_glob_of_laur i h r hx),
      ((rational S).locRoute_matched (M.coindRam i h) v).turn_hit hj (Seat.hit_full rfl),
      turn_loc_hit i h r M hw hj hx]
    rfl
  · rw [Route.turn_miss _ _ _ hx, Route.turn_miss _ _ _ hx]

variable {M} {N : FRep (GalS K S)}

theorem globRoute_naturality (f : M ⟶ N) :
    ((ratGlob S).coeff (Atlas.globDial ℚ S) ((FRep.coindRamFunctor i h).map f)).trans
        (globRoute i h r N) =
      (globRoute i h r M).trans ((geoGlob i h).coeff (Atlas.globDial K S) f) :=
  rfl

theorem locRoute_naturality (f : M ⟶ N) :
    ((ratLaur v).coeff ((rational S).locDial v) ((FRep.coindRamFunctor i h).map f)).trans
        (locRoute i h r N hw) =
      (locRoute i h r M hw).trans ((geoLaur i r w).coeff ((geographic i h r).locDial w) f) :=
  rfl

end geographic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
