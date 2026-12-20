module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.FixedLocal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBBasis
import OAI.NumberTheory.Transcendence.MixedTate.AV.Flat
import OAI.RingTheory.Frobenius.Localization

/-!
# Euler constants on schemes

Given a single unit p-basis, a point is fixed for the Euler derivation
if and only if it descends along the Frobenius.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

variable {X : Scheme} {R : Type} [CommRing R]

private lemma ff_desc {A : Type} [CommRing A] (i : A →+* R) (flat : i.FaithfullyFlat)
    (x : X.pt R)
    (h : ∀ {B : Type} [CommRing B] [IsLocalRing B] (f g : R →+* B),
      f.comp i = g.comp i → x.map f = x.map g) :
    ∃ y : X.pt A, y.map i = x := by
  let := i.toAlgebra
  have : Module.FaithfullyFlat A R := flat
  apply Scheme.pt.faithfullyFlat_desc A
  apply Scheme.pt.ext_local
  intro B _ _ j
  rw [x.map_map, x.map_map]
  apply h
  ext x
  change j (Algebra.TensorProduct.includeLeft (algebraMap A R x)) =
         j (Algebra.TensorProduct.includeRight (algebraMap A R x))
  rw [AlgHom.commutes, AlgHom.commutes]

variable {p : ℕ} [Fact p.Prime] {t : R} (h : PB p t)

lemma fro_map_injective : Function.Injective (fun x : X.pt R => x.map (fro p h.char)) := by
  let := (fro p h.char).toAlgebra
  exact @Scheme.pt.faithfullyFlat_injective R R _ _ _ h.faithfullyFlat X

variable {B : Type} [CommRing B]

private lemma fixed_local [IsLocalRing R] [IsLocalRing B]
    (x : X.pt R) (hx : h.δ.Fixed x)
    (f g : R →+* B) [IsLocalHom f] [IsLocalHom g]
    (e : f.comp (fro p h.char) = g.comp (fro p h.char)) :
    x.map f = x.map g := by
  apply Scheme.pt.eq_of_eval
  · rw [x.support_map, x.support_map]
  · intro r
    obtain ⟨a,ha⟩ := (h.δ_eq_zero_iff _).mp ((Derivation.fixed_iff_eval _ _).mp hx r)
    rw [x.eval_map, x.eval_map, ← ha, ← fro_apply p h.char]
    exact DFunLike.congr_fun e a

include h in
lemma localization (A : Type) [CommRing A] [Algebra R A] (M : Submonoid R)
    [IsLocalization M A] :
    PB p (algebraMap R A t) :=
  ⟨h.unit.map _, fro_char (algebraMap R A) h.char, h.basis.localization M A⟩

private lemma factor (A : Type) [CommRing A] [Algebra R A] (M : Submonoid R)
    [IsLocalization M A] (f : R →+* B) (u : ∀ x, IsUnit (f x) ↔ x ∈ M) :
    ∃ g : A →+* B, IsLocalHom g ∧ g.comp (algebraMap R A) = f := by
  have h' (x : M) := (u _).mpr x.property
  refine ⟨IsLocalization.lift h', ⟨?_⟩, IsLocalization.lift_comp h'⟩
  intro x hx
  obtain ⟨⟨a,b⟩, hb⟩ := IsLocalization.surj M x
  have v := hx.mul ((IsLocalization.map_units A b).map (IsLocalization.lift h'))
  rw [← map_mul, hb, IsLocalization.lift_eq] at v
  have w : IsUnit (x * algebraMap R A b) := hb.symm ▸
    IsLocalization.map_units A (⟨a,(u a).mp v⟩ : M)
  exact (IsUnit.mul_iff.mp w).1

lemma fixed_desc (x : X.pt R) (hx : h.δ.Fixed x) :
    ∃ y, Scheme.pt.map y (fro p h.char) = x := by
  apply ff_desc _ h.faithfullyFlat
  intro B _ _ f g e
  let P := Ideal.comap f (IsLocalRing.maximalIdeal B)
  have uf (a) : IsUnit (f a) ↔ a ∈ P.primeCompl := IsLocalRing.notMem_maximalIdeal.symm
  have ug (a) : IsUnit (g a) ↔ a ∈ P.primeCompl := by
    rw [← uf, ← isUnit_pow_iff (NeZero.ne p), ← map_pow, ← fro_apply p h.char,
        ← RingHom.comp_apply, ← e, RingHom.comp_apply, fro_apply, map_pow,
        isUnit_pow_iff (NeZero.ne p)]
  obtain ⟨f',_,hf⟩ := factor (Localization.AtPrime P) _ f uf
  obtain ⟨g',_,hg⟩ := factor (Localization.AtPrime P) _ g ug
  rw [← hf, ← hg, ← x.map_map, ← x.map_map]
  have h' := h.localization (Localization.AtPrime P) P.primeCompl
  apply h'.fixed_local _ (hx.map _ (h.δ_map _ h' rfl))
  apply IsLocalization.ringHom_ext P.primeCompl
  rw [RingHom.comp_assoc, RingHom.comp_assoc, fro_comp p h.char,
      ← RingHom.comp_assoc, ← RingHom.comp_assoc, hf, hg, e]

lemma fixed_of_fro (x : X.pt R) : h.δ.Fixed (x.map (fro p h.char)) :=
  (Derivation.fixed_zero _).map _ (fun a => by rw [Derivation.zero_apply, map_zero, fro_apply, h.δ_pow])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
