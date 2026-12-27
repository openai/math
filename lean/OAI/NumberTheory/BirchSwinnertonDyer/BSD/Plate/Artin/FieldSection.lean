module

public import OAI.NumberTheory.BirchSwinnertonDyer.WebSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Normal.Defs

/-!
# Field web sections

Over an algebraic extension of ℚ there are no paths to consider.
Given mild Galois transport axioms with continuity, over such a
field every element extends to a Web-section after finite extension.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Plate.Artin

variable {R S : Type} [CommRing R] [CommRing S]

structure Coherent (W : Web R) : Prop where
  trans {K : Type} [Field K] [IsAlgClosed K] (r : R →+* K)
    (σ τ ν : K →+* ℂ) (x) :
    W.gal r τ ν (W.gal r σ τ x) = W.gal r σ ν x
  extend {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [IsAlgClosed Ω] (r : R →+* K)
    (i : K →+* Ω) (σ τ : Ω →+* ℂ) (x) :
    W.gal (i.comp r) σ τ x = W.gal r (σ.comp i) (τ.comp i) x

lemma Coherent.bc {W : Web R} (h : Coherent W) (a : R →+* S) : Coherent (W.bc a) where
  trans r := h.trans (r.comp a)
  extend r := h.extend (r.comp a)


private lemma Coherent.change {W : Web R} (h : Coherent W)
    {K : Type} [Field K] [IsAlgClosed K] (r : R →+* K)
    (i : K →+* K) (e : r = i.comp r)
    (σ τ : K →+* ℂ) (x : W.F (σ.comp r)) :
    W.gal r (σ.comp i) (τ.comp i) (W.cast (congrArg σ.comp e) x) =
      W.cast (congrArg τ.comp e) (W.gal r σ τ x) := by
  rw [← h.extend]
  suffices ∀ s (p : r = s), W.gal s σ τ (W.cast (congrArg σ.comp p) x) =
      W.cast (congrArg τ.comp p) (W.gal r σ τ x) from this _ e
  rintro _ rfl; rfl

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

lemma prolong {Ω : Type} [Field Ω] [IsAlgClosed Ω] (σ : k →+* Ω) :
    ∃ τ : K →+* Ω, τ.comp (algebraMap k K) = σ := by
  let := σ.toAlgebra
  let τ : K →ₐ[k] Ω := IsAlgClosed.lift
  exact ⟨τ.toRingHom, RingHom.ext τ.commutes⟩


variable [IsAlgClosed K]

local notation "r" => algebraMap k K

private lemma conjugate (σ τ : K →+* ℂ) (h : σ.comp r = τ.comp r) :
    ∃ i : K →+* K, r = i.comp r ∧ τ = σ.comp i := by
  let := σ.toAlgebra
  let := (σ.comp r).toAlgebra
  have : IsScalarTower k K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let a : K →ₐ[k] ℂ := ⟨τ,DFunLike.congr_fun h.symm⟩
  have : Normal k K := ⟨fun _ => IsAlgClosed.splits _⟩
  let i := a.restrictNormal K
  exact ⟨i.toRingHom, (RingHom.ext i.commutes).symm,
    (RingHom.ext (a.restrictNormal_commutes K)).symm⟩

variable {W : Web k} [CharZero k] [Algebra.IsAlgebraic ℚ k]

private lemma paths (s : ∀ b, W.F b) {b b'} (p : Path b b') : W.tr p (s b) = s b' := by
  let a := Param.of p (continuous_ringHom_iff.mp p.continuous)
  have h t : p t = b := (a.equal_of_isAlgebraic t 0).trans p.source
  obtain rfl : b = b' := (h 1).symm.trans p.target
  rw [show p = Path.refl b from Path.ext (funext h),W.tr_refl]

private lemma invariant_section (h : Coherent W)
    (σ : K →+* ℂ) (x : W.F (σ.comp r))
    (inv : ∀ τ (e : σ.comp r = τ.comp r), W.gal r σ τ x = W.cast e x) :
    ∃ s : W.Section, s.app (σ.comp r) = x := by
  have orbit (τ ν : K →+* ℂ) (e : τ.comp r = ν.comp r) :
      W.cast e (W.gal r σ τ x) = W.gal r σ ν x := by
    obtain ⟨i,hi,rfl⟩ := conjugate τ ν e
    rw [← h.trans r σ (σ.comp i) (τ.comp i),inv (σ.comp i) (congrArg σ.comp hi)]
    exact (h.change r i hi σ τ x).symm
  choose t ht using prolong (k := k) (K := K) (Ω := ℂ)
  let s (b) : W.F b := W.cast (ht b) (W.gal r σ (t b) x)
  have eq (τ : K →+* ℂ) : s (τ.comp r) = W.gal r σ τ x := orbit _ _ _
  refine ⟨⟨s,paths s,?_⟩,(eq σ).trans (inv σ rfl)⟩
  intro Ω _ _ a τ ν
  obtain ⟨i,rfl⟩ := prolong (K := K) a
  rw [h.extend]
  exact ((congrArg (W.gal r (τ.comp i) (ν.comp i)) (eq _)).trans
    (h.trans ..)).trans (eq _).symm

lemma field_extends (h : Coherent W) (σ : K →+* ℂ) (x : W.F (σ.comp r))
    (cont : ∃ s : Set K, s.Finite ∧ ∀ (τ : K →+* ℂ) (e : σ.comp r = τ.comp r), Set.EqOn σ τ s →
      W.gal r σ τ x = W.cast e x) :
    W.Extends x := by
  obtain ⟨s,hs,g⟩ := cont
  let L := IntermediateField.adjoin k s
  let i := algebraMap k L
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ k L
  have := hs.to_subtype
  have : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let y : (W.bc i).F (σ.comp (algebraMap L K)) := x
  have inv (τ) (e : σ.comp (algebraMap L K) = τ.comp (algebraMap L K)) :
      (W.bc i).gal (algebraMap L K) σ τ y = (W.bc i).cast e y := by
    rw [Web.bc_cast]
    exact g τ (congrArg (·.comp i) e)
      (fun z hz => DFunLike.congr_fun e ⟨z,IntermediateField.subset_adjoin _ _ hz⟩)
  obtain ⟨u,hu⟩ := invariant_section (h.bc i) σ y inv
  exact ⟨L,_,i,etale_field,σ.comp (algebraMap L K),rfl,u,hu⟩

lemma extends_bc {W : Web R} (i : R →+* S) (t : S →+* ℂ)
    (x : W.F (t.comp i)) (h : W.Extends x) :
    (W.bc i).Extends (b := t) x := by
  obtain ⟨U,_,j,hj,b,e,s,hs⟩ := h
  obtain ⟨V,_,k,l,h⟩ := RingPushout.exists_ET j i
  obtain ⟨d,rfl,rfl⟩ : ∃ d : V →+* ℂ, d.comp k = b ∧ d.comp l = t :=
    ⟨h.desc b t e,h.desc_left,h.desc_right⟩
  exact ⟨V,_,l,h.etale_ET hj,d,rfl,s.pull k h.comm,hs⟩

end BSD.Plate.Artin

end OAI.NumberTheory.BirchSwinnertonDyer
