module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-!
# Euler characteristics: morphisms

Three compatibilities, usable in combination:
* change of base field of definition (structure-map scalar restriction),
* affine pushforward,
* base extension.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {k K : Type} [Field k] [Field K]

section Restrict
variable (M : X.Mod) (f : X ⟶ Sp K)

lemma h_restrict [Algebra k K] (i : ℤ) :
    M.h (f ≫ Sp.map (algebraMap k K)) i = Module.finrank k K * M.h f i := by
  let α := (f ≫ Sp.map (algebraMap k K)).spSections
  let := M.scalar α
  let := M.scalar f.spSections
  have : IsScalarTower k K (M.H i) := by
    refine .of_algebraMap_smul (fun a x => ?_)
    have e : α a = f.spSections (algebraMap k K a) :=
      DFunLike.congr_fun (f.spSections_comp_map _) a
    rw [← M.smulEnd_H, ← M.smulEnd_H α, e]
  exact (Module.finrank_mul_finrank k K (M.H i)).symm

lemma euler_restrict [Algebra k K] :
    M.euler (f ≫ Sp.map (algebraMap k K)) = Module.finrank k K * M.euler f := by
  rw [euler,euler,mul_finsum]
  refine finsum_congr fun i => ?_
  rw [h_restrict,Nat.cast_mul,mul_left_comm]

lemma h_restrict_bijective {σ : k →+* K} (hs : Function.Bijective σ) (i : ℤ) :
    M.h (f ≫ Sp.map σ) i = M.h f i := by
  let := σ.toAlgebra
  have e : Module.finrank k K = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap k K) hs).finrank_eq]
    simp
  exact (M.h_restrict (k := k) f i).trans (by rw [e,one_mul])

lemma euler_restrict_bijective {σ : k →+* K} (hs : Function.Bijective σ) :
    M.euler (f ≫ Sp.map σ) = M.euler f := by
  simp only [euler, M.h_restrict_bijective f hs]
end Restrict

variable {p : Y ⟶ X} {M : X.Mod} {N : Y.Mod} {u : Map p.map𝒪 M N}

section Push
variable [IsAffineHom p] (f : X ⟶ Sp k)

lemma Map.IsPush.h_eq (hu : u.IsPush) (hN : N.QC) (i : ℤ) :
    M.h f i = N.h (p ≫ f) i := by
  let := M.scalar f.spSections
  let := N.scalar (p ≫ f).spSections
  have h : p.map𝒪.LiesOver (RingHom.id k) f.spSections (p ≫ f).spSections :=
    (p.comp_spSections f).symm
  exact (LinearEquiv.ofBijective (u.HLinear h i) (hu.bijective_H_affine hN i)).finrank_eq

lemma Map.IsPush.euler_eq (hu : u.IsPush) (hN : N.QC) :
    M.euler f = N.euler (p ≫ f) := by
  simp only [euler, hu.h_eq f hN]

lemma h_fwd (hN : N.QC) (i : ℤ) :
    (N.fwd p).h f i = N.h (p ≫ f) i :=
  (N.isPush_counit p).h_eq f hN i

lemma euler_fwd (hN : N.QC) : (N.fwd p).euler f = N.euler (p ≫ f) :=
  (N.isPush_counit p).euler_eq f hN
end Push

section BaseChange
open TopologicalSpace

variable [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X ⟶ Sp k} {g : Y ⟶ Sp K} {σ : k →+* K}

lemma Map.IsBC.h_eq (hu : u.IsBC) (sq : IsPullback p g f (Sp.map σ))
    (hM : M.QC) (i : ℤ) : N.h g i = M.h f i := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have flat : σ.Flat := by
    let := σ.toAlgebra
    exact inferInstanceAs (Module.Flat k K)
  exact ((OAI.NumberTheory.Transcendence.QC.flatBC sq flat).module u hM hu i).finrank_eq

lemma Map.IsBC.euler_eq (hu : u.IsBC) (sq : IsPullback p g f (Sp.map σ))
    (hM : M.QC) : N.euler g = M.euler f := by
  simp only [euler, hu.h_eq sq hM]

lemma h_pb (sq : IsPullback p g f (Sp.map σ)) (hM : M.QC) (i : ℤ) :
    (M.pb p).h g i = M.h f i :=
  (M.isBC_unit p).h_eq sq hM i

lemma euler_pb (sq : IsPullback p g f (Sp.map σ)) (hM : M.QC) :
    (M.pb p).euler g = M.euler f :=
  (M.isBC_unit p).euler_eq sq hM

end BaseChange

end OAI.NumberTheory.Transcendence.ModSh
