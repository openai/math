module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Uniqueness lifting from a residue field
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsLocalRing

variable {R A : Type} [CommRing R] [CommRing A]

namespace Sch.NatHom
variable {X Y : Sch R} [IsLocalRing A]

-- As in SquareZero.ext_nilSurj, now the diagonal open contains
-- the closed point.
set_option backward.isDefEq.respectTransparency false in
lemma ext_local (u : X ⟶ Y) [FormallyUnramified u.scheme.left]
    [LocallyOfFiniteType u.scheme.left]
    {B : Type} [CommRing B] [IsLocalRing B] {f : R →+* A} {g : R →+* B}
    (p : A →+* B) [IsLocalHom p] (hp : p.comp f = g)
    {x y : X.pt f}
    (h₁ : X.map p hp x = X.map p hp y) (h₂ : u.app f x = u.app f y) : x = y := by
  let d := pullback.diagonal u.scheme.left
  have : IsOpenImmersion d := by unfold d; infer_instance
  have e : X.probe x ≫ u.scheme.left = X.probe y ≫ u.scheme.left := by
    rw [← probe_app, ← probe_app, h₂]
  let k := pullback.lift _ _ e
  have he : spMap p ≫ k = X.probe (X.map p hp x) ≫ d := by
    apply pullback.hom_ext
    · simp [k, d, probe_map]
    · rw [h₁]; simp [k, d, probe_map]
  have hh : Set.range k ⊆ Set.range d := by
    rintro _ ⟨a,rfl⟩
    apply ((specializes_closedPoint a).map k.continuous).mem_open d.isOpenEmbedding.isOpen_range
    rw [← show spMap p (closedPoint B) = closedPoint A from comap_closedPoint p,
      ← Scheme.Hom.comp_apply, he]
    exact ⟨_,rfl⟩
  apply X.probe_injective
  refine (pullback.lift_fst _ _ e).symm.trans (Eq.trans ?_ (pullback.lift_snd _ _ e))
  change k ≫ pullback.fst _ _ = k ≫ pullback.snd _ _
  rw [← IsOpenImmersion.lift_fac d k hh, Category.assoc, Category.assoc]
  unfold d
  rw [pullback.diagonal_fst, pullback.diagonal_snd]

lemma ext_residue (u : X ⟶ Y) [FormallyUnramified u.scheme.left]
    [LocallyOfFiniteType u.scheme.left]
    {f : R →+* A} {x y : X.pt f}
    (h₁ : X.map (g := (residue A).comp f) (residue A) rfl x = X.map (residue A) rfl y)
    (h₂ : u.app f x = u.app f y) : x = y :=
  u.ext_local _ rfl h₁ h₂

end Sch.NatHom

namespace GS

variable [IsLocalRing A]

lemma nsmul_ext_local (G : GS R) [G.IsSmooth] (n : ℕ) (hn : IsUnit (n : A))
    {B : Type} [CommRing B] [IsLocalRing B] {f : R →+* A} {g : R →+* B}
    (p : A →+* B) [IsLocalHom p] (hp : p.comp f = g)
    {x y : G.pt f} (h₁ : G.map p hp x = G.map p hp y) (h₂ : n • x = n • y) : x = y := by
  subst g
  let u := (n • 𝟙 (G.bc f)).space
  have : Etale u.scheme.left := (G.bc f).nsmul_etale n hn
  exact u.ext_local (f := .id A) p rfl h₁ h₂

lemma nsmul_ext_residue (G : GS R) [G.IsSmooth] (n : ℕ) (hn : IsUnit (n : A))
    {f : R →+* A} {x y : G.pt f}
    (h₁ : G.map (g := (residue A).comp f) (residue A) rfl x = G.map (residue A) rfl y)
    (h₂ : n • x = n • y) : x = y :=
  G.nsmul_ext_local n hn _ rfl h₁ h₂

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
