module

public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

public import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-! # Criterion for a perfect subspace to be a closed immersion -/

public section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} (U : Subsp X)
  {A B : CommAlgCat.{0} k}

namespace Subsp

/-- A local ideal of membership at an affine. -/
private def Cuts (x : X A) (I : Ideal A) : Prop :=
  ∀ {B} (φ : A ⟶ B), U.mem (X.map φ x) ↔ I ≤ RingHom.ker φ.hom

private lemma cuts_map {x : X A} {I} (h : U.Cuts x I) (φ : A ⟶ B) :
    U.Cuts (X.map φ x) (I.map φ.hom) := by
  intro C ψ
  rw [← X.map_comp,h,Ideal.map_le_iff_le_comap]
  rfl

private lemma cuts_le {x : X A} {I J} (h : U.Cuts x I) (h' : U.Cuts x J) : I ≤ J := by
  obtain ⟨_,φ,-,rfl⟩ := exists_quotient J
  exact (h φ).mp ((h' φ).mpr le_rfl)

/-- Criterion for saturated subspaces defined locally by ideals. -/
lemma closedImm_of_cuts (hu : U.Saturated)
    (hl : ∀ {A} (x : X A), ZLocal A fun φ => ∃ I, ∀ {B} (ψ : _ ⟶ B),
      U.mem (X.map ψ (X.map φ x)) ↔ I ≤ RingHom.ker ψ.hom) :
    ClosedImm U.ι := by
  obtain ⟨I,hI⟩ := QIdeal.exists_ideal U.Cuts (fun φ _ _ h => U.cuts_map h φ)
    (fun h h' => le_antisymm (U.cuts_le h h') (U.cuts_le h' h))
    (fun x => (hl x).fpqc)
  refine QIdeal.Defines.closedImm (I:=I) ⟨inferInstance, fun {A} x => ?_⟩
  have k : ZLocal A fun φ => U.mem (X.map φ x) ↔ I.val x ≤ RingHom.ker φ.hom := by
    refine (hl x).mono ?_
    rintro B φ ⟨J,h⟩
    rw [← ideal_map_bot_iff,← I.naturality,hI _ _ h]
    rw [← le_bot_iff]
    have e := h (𝟙 B)
    rw [X.map_id] at e
    exact e
  constructor
  · rintro ⟨y,rfl⟩
    refine le_bot_iff.mp (fun a ha => ?_)
    exact FLocal.ring_eq (k.fpqc.mono fun φ h =>
      (show φ a = 0 from (h.mp (U.map φ y.2)) ha).trans (map_zero φ.hom).symm)
  · intro h
    exact ⟨⟨x, hu (k.mono fun _ g => g.mpr (by rw [h]; exact bot_le))⟩, rfl⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [PerfectLocal p X] [PerfectLocal p U.space]

variable [PerfectRing A p]

private lemma lift_le (x : X A) (I : Ideal A)
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B),
      U.mem (X.map φ x) → I ≤ RingHom.ker φ.hom)
    (φ : A ⟶ B) (hx : U.mem (X.map φ x)) : I ≤ RingHom.ker φ.hom := by
  let W := pb U.ι (ofPoint x)
  let w : W B := ⟨⟨⟨_,hx⟩,φ⟩,rfl⟩
  intro a ha
  change φ a = 0
  apply FLocal.ring_eq
  have : PerfectLocal p W := by unfold W; infer_instance
  apply ((PerfectLocal.zarEquiv (p := p)).surj w).fpqc.mono
  rintro C ψ ⟨⟨⟨⟨u,hu⟩,ρ⟩,e⟩,he⟩
  change A ⟶ core p C at ρ
  change u = X.map ρ x at e
  subst u
  have he' : ρ ≫ core.proj p C = φ ≫ ψ := congrArg (pb.snd ..).app he
  change (φ ≫ ψ) a = _
  rw [← he']
  change (core.proj p C).hom (ρ a) = ψ.hom 0
  rw [show ρ a = 0 from h ρ hu ha,map_zero,map_zero]

open PrimeSpectrum

private lemma perfect_cuts (x : X A) {T : Set X.Pt} (ht : IsClosed T)
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (y : X B),
      U.mem y ↔ ∀ t, point y t ∈ T) :
    ∃ I, U.Cuts x I := by
  let S := point x ⁻¹' T
  let I := vanishingIdeal S
  have c : IsClosed S := ht.preimage (continuous_point x)
  refine ⟨I, fun {B} φ => ⟨U.lift_le p x I ?_ φ, ?_⟩⟩
  · intro C _ ψ hy a ha
    change ψ a = 0
    have := presentation_reduced_ring C p
    apply IsNilpotent.eq_zero
    rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
    intro J hJ
    have hx : primeMap ψ ⟨J,hJ⟩ ∈ S := by
      change point x _ ∈ T
      rw [← point_map]
      exact (h _).mp hy _
    exact (mem_vanishingIdeal _ _).mp ha _ hx
  intro hi
  obtain ⟨Q,π,hπ,eπ⟩ := exists_quotient I
  obtain ⟨ψ,rfl⟩ := (ker_le_iff_factor hπ φ).mp (by rwa [eπ])
  rw [X.map_comp]
  apply U.map ψ
  have : PerfectRing Q p := by
    refine ⟨?_,?_⟩
    · apply (injective_iff_map_eq_zero (pfrob Q p)).mpr
      intro q hq
      obtain ⟨a,rfl⟩ := hπ q
      have ha : a^p ∈ I := by
        rw [← eπ]
        exact (map_pow π.hom a p).trans hq

      change a ∈ RingHom.ker π.hom
      rw [eπ]
      apply (mem_vanishingIdeal _ _).mpr
      intro t ht
      exact t.isPrime.mem_of_pow_mem _ ((mem_vanishingIdeal _ _).mp ha _ ht)
    · intro q
      obtain ⟨a,rfl⟩ := hπ q
      obtain ⟨b,rfl⟩ := (pfrobEquiv A p).surjective a
      exact ⟨π b,(map_pow π.hom b p).symm⟩
  refine (h _).mpr fun t => ?_
  suffices primeMap π t ∈ S by rw [point_map]; exact this
  rw [← c.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure]
  change I ≤ _
  rw [← eπ]
  exact fun a ha => show π a ∈ t.asIdeal by rw [show π a = 0 from ha]; exact t.asIdeal.zero_mem

lemma perfect_closedImm (hs : U.Saturated) {T : Set X.Pt} (ht : IsClosed T)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      U.mem x ↔ ∀ t, point x t ∈ T) :
    ClosedImm U.ι := by
  apply U.closedImm_of_cuts hs
  intro A x
  apply ((PerfectLocal.zarEquiv (p:=p)).surj x).mono
  rintro B φ ⟨y,e⟩
  obtain ⟨I,hI⟩ := U.perfect_cuts p (A := core p B) y ht h
  change ∃ _, U.Cuts _ _
  rw [← e]
  exact ⟨_,U.cuts_map hI _⟩

end Subsp
lemma PerfectLocal.red_closedImm (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [PerfectLocal p X] {T : Set X.Pt} (ht : IsClosed T) :
    ClosedImm (X.red T).ι := by
  have := PerfectLocal.red p ht
  refine Subsp.perfect_closedImm _ p (fun _ _ h => red_saturated (ZLocal.fpqc h)) ht ?_
  intro A _ x
  have := presentation_reduced_ring A p
  exact mem_red_iff x

end OAI.NumberTheory.Langlands.AG
