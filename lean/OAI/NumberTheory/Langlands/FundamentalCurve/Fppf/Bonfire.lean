module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Flat.Stability

/-!
# Witnesses for refining an affine map into a finite sequence of
principal and positive finite free covers
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fppf

open Module
open scoped TensorProduct

def Log (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Prop :=
  ∃ n, Nonempty (Basis (Fin (n+1)) R B)

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]

theorem Log.finite [Algebra R B] (l : Log R B) : Module.Finite R B := by
  obtain ⟨_, ⟨b⟩⟩ := l
  exact .of_basis b

theorem Log.base [Algebra R B] (l : Log R B) (C : Type) [CommRing C] [Algebra R C] :
    Log C (C ⊗[R] B) := by
  obtain ⟨n, ⟨b⟩⟩ := l
  exact ⟨n, ⟨b.baseChange C⟩⟩

variable (a : R →+* A)

/-- The last step: through one positive finite free algebra. -/
def Lights (u : R →+* B) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra B T) (_ : Log B T) (f : A →+* T),
    ∀ x, f (a x) = algebraMap B T (u x)

def Hot (u : R →+* B) (x : B) : Prop :=
  ∀ ⦃C : Type⦄ [CommRing C] (v : B →+* C), IsUnit (v x) → Lights a (v.comp u)

def Warm (u : R →+* B) (w : Ideal B) : Prop :=
  ∃ x ∉ w, Hot a u x

/-- From a positive finite free cover, principal-locally can light. -/
def Flares (u : R →+* C) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra C B) (_ : Log C B),
    ∀ (w : Ideal B), w.IsPrime → Warm a ((algebraMap C B).comp u) w

variable {a} {u : R →+* B}

open Algebra.TensorProduct in
theorem Lights.mono (l : Lights a u) (v : B →+* C) : Lights a (v.comp u) := by
  let := v.toAlgebra
  obtain ⟨T, r, t, g, f, e⟩ := l
  refine ⟨_, _, _, g.base C, (includeRight.toRingHom.comp f), fun x => ?_⟩
  rw [RingHom.comp_apply, e]
  exact (includeRight.commutes _).trans (IsScalarTower.algebraMap_apply B C _ _)

theorem Warm.away {w : Ideal B} [w.IsPrime] {b : B} (n : b ∉ w)
    [Algebra B C] [IsLocalization.Away b C]
    (h : Warm a ((algebraMap B C).comp u) (w.map (algebraMap B C))) : Warm a u w := by
  obtain ⟨y, m, t⟩ := h
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers b) y
  change y * algebraMap B C (b^k) = _ at e
  have z : x ∉ w := by
    intro hx
    have g : IsUnit (algebraMap B C (b^k)) :=
      IsLocalization.map_units C (⟨_, k, rfl⟩ : Submonoid.powers b)
    apply m
    rw [← Ideal.mul_unit_mem_iff_mem _ g, e]
    exact Ideal.mem_map_of_mem _ hx
  refine ⟨b*x, w.primeCompl.mul_mem n z, fun D _ v g => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at g
  let f := IsLocalization.Away.lift b g.1 (S := C)
  have q (s) : f (algebraMap B C s) = v s := IsLocalization.Away.lift_eq ..
  rw [show v = f.comp (algebraMap B C) from RingHom.ext fun _ => (q _).symm]
  apply t f
  have p := g.2
  rw [← q, ← e, map_mul, IsUnit.mul_iff] at p
  exact p.1

open Algebra.TensorProduct in
theorem Warm.of_free {w : Ideal B} [w.IsPrime] [Algebra B C] [FinitePresentation B C]
    (fr : Free (Localization.AtPrime w) (Localization.AtPrime w ⊗[B] C))
    (nz : Nontrivial (Localization.AtPrime w ⊗[B] C))
    (f : A →+* C) (e : ∀ x, f (a x) = algebraMap B C (u x)) :
    Warm a u w := by
  let S := Localization.AtPrime w
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    ((finrank_pos_iff_of_free S (S ⊗[B] C)).mpr nz).ne'
  obtain ⟨r, nr, b, _⟩ := FinitePresentation.exists_basis_localizedModule_powers
    w.primeCompl (TensorProduct.mk B S C 1) S (finBasisOfFinrankEq _ _ hn)
  let T := Localization.Away r
  have l : Lights a ((algebraMap B T).comp u) := by
    refine ⟨T ⊗[B] C, _, _, ⟨n, ⟨b.map (LocalizedModule.equivTensorProduct _ C)⟩⟩,
      includeRight.toRingHom.comp f, fun x => ?_⟩
    rw [RingHom.comp_apply, e]
    exact (includeRight.commutes _).trans (IsScalarTower.algebraMap_apply B T _ _)
  refine ⟨r, nr, fun D _ v g => ?_⟩
  rw [show v = (IsLocalization.Away.lift r g).comp (algebraMap B T) from
    RingHom.ext fun _ => (IsLocalization.Away.lift_eq _ g _).symm]
  exact l.mono (IsLocalization.Away.lift r g)

/-- If over a prime a positive finite free algebra is warm, then
over a basic open neighborhood we get flares. -/
theorem spread {p : Ideal B} [p.IsPrime] [Algebra B C] (l : Log B C)
    (h : ∀ w : Ideal C, w.IsPrime → w.comap (algebraMap B C) = p →
      Warm a ((algebraMap B C).comp u) w) :
    ∃ x ∉ p, ∀ ⦃D : Type⦄ [CommRing D] (g : B →+* D), IsUnit (g x) → Flares a (g.comp u) := by
  let I := Ideal.span {y | Hot a ((algebraMap B C).comp u) y}
  have := l.finite
  have f : ¬ I.comap (algebraMap B C) ≤ p := by
    intro le
    obtain ⟨w, m, t, k⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I le
    obtain ⟨_, n, e⟩ := h w t k
    exact n (m (Ideal.subset_span e))
  obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.mp f
  refine ⟨x, n, fun D _ g k => ?_⟩
  let := g.toAlgebra
  let v : C →+* D ⊗[B] C := Algebra.TensorProduct.includeRight.toRingHom
  let i := algebraMap D (D ⊗[B] C)
  have e (x) : v (algebraMap B C x) = i (g x) :=
    (Algebra.TensorProduct.includeRight.commutes _).trans (IsScalarTower.algebraMap_apply B D _ _)
  refine ⟨_, _, _, l.base D, fun w t => ?_⟩
  rw [show i.comp (g.comp u) = v.comp ((algebraMap B C).comp u) from
    RingHom.ext fun z => (e _).symm]
  by_contra no
  have j : I ≤ w.comap v := by
    apply Ideal.span_le.mpr
    intro y hot
    by_contra n
    exact no ⟨v y, n, fun _ _ a h => hot (a.comp v) h⟩
  exact t.ne_top (w.eq_top_of_isUnit_mem (show i (g x) ∈ w by rw [← e]; exact j m)
    (k.map i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Fppf
