module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Strictly Henselian local rings
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Polynomial Function IsLocalRing

/-- Strictly Henselian local ring. -/
class StrictLocal (R : Type) [CommRing R] [IsLocalRing R] : Prop where
  hensel (R) : HenselianLocalRing R
  sep (R) : IsSepClosed (ResidueField R)

namespace StrictLocal

variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K]

/-- Can lift all simple roots along φ. -/
def Solves (φ : R →+* K) : Prop :=
  ∀ f : R[X], f.Monic → ∀ x : K, f.eval₂ φ x = 0 → f.derivative.eval₂ φ x ≠ 0 →
    ∃ a : R, f.eval a = 0 ∧ φ a = x

lemma simple_mem {k : Type} [Field k] [IsSepClosed k] (φ : k →+* K)
    (f : k[X]) (hf : f.Monic) (x : K) (hx : f.eval₂ φ x = 0)
    (hd : f.derivative.eval₂ φ x ≠ 0) : x ∈ φ.range := by
  let := φ.toAlgebra
  change aeval x f = 0 at hx
  change aeval x (derivative f) ≠ 0 at hd
  have hix : IsIntegral k x := ⟨f, hf, hx⟩
  have hir := minpoly.irreducible hix
  apply minpoly.mem_range_of_degree_eq_one k x
  apply IsSepClosed.degree_eq_one_of_irreducible _ hir
  rw [separable_iff_derivative_ne_zero hir]
  intro h
  obtain ⟨g, rfl⟩ := minpoly.dvd k x hx
  exact hd (by rw [derivative_mul, h, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul])

lemma closed_iff (φ : R →+* K) [IsLocalHom φ] (a : R) :
    φ a = 0 ↔ a ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff φ, isUnit_iff_ne_zero, not_not]

lemma solves [StrictLocal R] (φ : R →+* K) [IsLocalHom φ] :
    Solves φ := by
  have := sep R
  have := hensel R
  intro f hf x hx hd
  obtain ⟨x, rfl⟩ := simple_mem (ResidueField.lift φ) _ (hf.map (residue R)) x
      (by rwa [eval₂_map, ResidueField.lift_comp_residue])
      (by rwa [derivative_map, eval₂_map, ResidueField.lift_comp_residue])
  obtain ⟨a, rfl⟩ := residue_surjective x
  rw [← RingHom.comp_apply, ResidueField.lift_comp_residue] at hx hd ⊢
  rw [eval₂_at_apply, closed_iff] at hx
  rw [eval₂_at_apply, ← isUnit_iff_ne_zero, isUnit_map_iff] at hd
  obtain ⟨b, hb, hb'⟩ := HenselianLocalRing.is_henselian f hf a hx hd
  exact ⟨b, hb, by rwa [← sub_eq_zero, ← map_sub, closed_iff]⟩

lemma of_solves [IsSepClosed K] (φ : R →+* K) [IsLocalHom φ] (h : Solves φ) :
    StrictLocal R where
  hensel := {
    is_henselian f hf a hx hd := by
      obtain ⟨b, hb, hb'⟩ := h f hf (φ a) (by rwa [eval₂_at_apply, closed_iff])
        (by rwa [eval₂_at_apply, ← isUnit_iff_ne_zero, isUnit_map_iff])
      exact ⟨b, hb, by rwa [← closed_iff φ, map_sub, sub_eq_zero]⟩ }
  sep := by
    apply IsSepClosed.of_exists_root
    intro f hf hir hsep
    let := (ResidueField.lift φ).toAlgebra
    obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero (ResidueField.lift φ) f
      (degree_pos_of_irreducible hir).ne' hsep
    have hd : f.derivative.eval₂ (ResidueField.lift φ) x ≠ 0 :=
      hsep.aeval_derivative_ne_zero (x := x) hx
    obtain ⟨f, rfl, -, hf⟩ := lifts_and_natDegree_eq_and_monic
      (mem_lifts_of_surjective residue_surjective f) hf
    rw [derivative_map] at hd
    rw [eval₂_map, ResidueField.lift_comp_residue] at hx hd
    obtain ⟨a, ha, -⟩ := h f hf x hx hd
    exact ⟨_, by rw [eval_map, eval₂_at_apply, ha, map_zero]⟩

lemma field (K : Type) [Field K] [IsSepClosed K] : StrictLocal K :=
  of_solves (.id K) fun _ _ x hx _ => ⟨x, hx, rfl⟩

end StrictLocal

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Etale lifting characterizes strictly Henselian local rings
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open Polynomial IsLocalRing Algebra

variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]

lemma of_pair_lifting [IsLocalHom (algebraMap R K)] [IsSepClosed K]
    (h : ∀ (P : StandardEtalePair R) (x : P.Ring →ₐ[R] K),
      ∃ s : P.Ring →ₐ[R] R, ∀ b, algebraMap R K (s b) = x b) :
    StrictLocal R := by
  apply of_solves (algebraMap R K)
  intro f hf x hx hd
  let P : StandardEtalePair R := ⟨f, hf, derivative f, 1, 0, 1, by simp⟩
  have hx : P.HasMap x := ⟨hx, hd.isUnit⟩
  obtain ⟨s, hs⟩ := h P (P.lift x hx)
  exact ⟨s P.X, (P.hasMap_X.map s).1, by rw [hs, StandardEtalePair.lift_X]⟩

variable [StrictLocal R] [IsLocalHom (algebraMap R K)]
variable {B : Type} [CommRing B] [Algebra R B]

lemma lift_pair (P : StandardEtalePair R) (x : P.Ring →ₐ[R] K) :
    ∃ s : P.Ring →ₐ[R] R, (Algebra.ofId R K).comp s = x := by
  have hx := P.hasMap_X.map x
  obtain ⟨a, ha, ha'⟩ := solves (algebraMap R K) P.f P.monic_f _ hx.1
    (hx.isUnit_derivative_f P).ne_zero
  have ha : P.HasMap a := by
    refine ⟨ha, ?_⟩
    rw [← isUnit_map_iff (algebraMap R K), ← aeval_algebraMap_apply, ha']
    exact hx.2
  refine ⟨P.lift a ha, StandardEtalePair.hom_ext ?_⟩
  rwa [AlgHom.comp_apply, Algebra.ofId_apply, StandardEtalePair.lift_X]

lemma lift_standard [IsStandardEtale R B] (x : B →ₐ[R] K) :
    ∃ s : B →ₐ[R] R, ∀ b, algebraMap R K (s b) = x b := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation R B) :=
    IsStandardEtale.nonempty_standardEtalePresentation
  obtain ⟨s, hs⟩ := lift_pair _ (x.comp P.equivRing.symm.toAlgHom)
  refine ⟨s.comp P.equivRing.toAlgHom, fun b => ?_⟩
  change ((Algebra.ofId R K).comp s) (P.equivRing b) = x b
  rw [hs, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma lift_etale [Algebra.Etale R B] (x : B →ₐ[R] K) :
    ∃ s : B →ₐ[R] R, ∀ b, algebraMap R K (s b) = x b := by
  have := RingHom.ker_isPrime x
  obtain ⟨f, hf, h⟩ := IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker x)
  have g : ∀ y : Submonoid.powers f, IsUnit (x y) := by
    rintro ⟨_, n, rfl⟩
    rw [Subtype.coe_mk, map_pow]
    exact ((show x f ≠ 0 from hf).isUnit).pow _
  obtain ⟨s, hs⟩ := lift_standard
    (IsLocalization.liftAlgHom (S := Localization.Away f) g)
  refine ⟨s.comp (IsScalarTower.toAlgHom _ _ _), fun b => ?_⟩
  rw [AlgHom.comp_apply, hs, IsScalarTower.toAlgHom_apply, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq g _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
