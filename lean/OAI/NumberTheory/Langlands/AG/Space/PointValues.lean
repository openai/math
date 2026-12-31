module

public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
public import OAI.NumberTheory.Langlands.AG.SpacePoint

import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.PointEq
import Mathlib.FieldTheory.PerfectClosure

/-! # Perfect field points -/

public section
namespace OAI.NumberTheory.Langlands.AG.Space
open CategoryTheory

variable (p : ℕ) [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {A : CommAlgCat.{0} k}

lemma residuePerfect (t : PrimeSpectrum A) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : ZeroCast K p) (_ : PerfectRing K p)
      (φ : A ⟶ CommAlgCat.of k K), primeMap φ ⊥ = t := by
  let B := residueAlg t
  have := ZeroCast.algebra k B p
  have := ZeroCast.charP B p
  let r := PerfectClosure.of B p
  let := (r.comp (algebraMap k B)).toAlgebra
  let ψ : B ⟶ CommAlgCat.of k (PerfectClosure B p) :=
    CommAlgCat.ofHom ({ r with commutes' := fun _ => rfl } :
      B →ₐ[k] PerfectClosure B p)
  exact ⟨_,inferInstance,inferInstance,
    ZeroCast.algebra k (PerfectClosure B p) p,inferInstance,
    toResidue t ≫ ψ,primeMap_toResidue t (primeMap ψ ⊥)⟩

lemma pointPerfect (t : X.Pt) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : ZeroCast K p) (_ : PerfectRing K p)
      (x : X (CommAlgCat.of k K)), Space.point x ⊥ = t := by
  induction t with | _ A y t =>
    obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
    exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,X.map φ y,point_map ..⟩

lemma valuesPerfect {α : Type*}
    (v : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
      X (CommAlgCat.of k K) → α)
    (h : ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L]
      [ZeroCast K p] [ZeroCast L p] [PerfectRing K p] [PerfectRing L p]
      (φ : CommAlgCat.of k K ⟶ CommAlgCat.of k L) (x),
      v L (X.map φ x) = v K x) :
    ∃ f : X.Pt → α, ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)), f (point x ⊥) = v K x := by
  have (t : X.Pt) : ∃ a, ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)), point x ⊥ = t → a = v K x := by
    obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect p t
    refine ⟨v K x,fun L _ _ _ _ y e => ?_⟩
    obtain ⟨A,φ,ψ,q,-,-,he⟩ := (point_eq_iff ..).mp e.symm
    obtain ⟨F,_,_,_,_,ρ,-⟩ := residuePerfect p q
    rw [← h K F (φ ≫ ρ), ← h L F (ψ ≫ ρ),X.map_comp,X.map_comp,he]
  choose f hf using this
  exact ⟨f, fun K _ _ _ _ x => hf _ K x rfl⟩

lemma perfect_zero (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]
    [ZeroCast R p] [PerfectRing R p] (x : R)
    (h : ∀ (K : Type) [Field K] [ZeroCast K p] [PerfectRing K p] (φ : R →+* K), φ x = 0) :
    x = 0 := by
  have hz : IsNilpotent x := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    let R' := CommAlgCat.of R R
    let t : PrimeSpectrum R' := ⟨I,hI⟩
    obtain ⟨K,_,_,_,_,φ,e⟩ := residuePerfect p t
    change x ∈ t.asIdeal
    rw [← e]
    exact h K φ.hom.toRingHom
  have hi := (pfrobEquiv R p).injective
  obtain ⟨n, hn⟩ := hz
  suffices ∀ m : ℕ, x ^ (p^m) = 0 → x = 0 from
    this n (pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_mul]
    exact fun h => ih (hi (h.trans (map_zero (pfrobEquiv R p)).symm))

end OAI.NumberTheory.Langlands.AG.Space
