module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Parameters
public import OAI.AlgebraicGeometry.Langlands.Polybox
public import OAI.AlgebraicGeometry.Langlands.Affinoid.AnalyticLocalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.TateAlg.PolyFlat
import OAI.AlgebraicGeometry.Langlands.Affinoid.DomainFlat
import OAI.AlgebraicGeometry.Langlands.Polybox.LaurentApprox
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-!
# Regular disks and boxes
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid.Parameters

open RingTheory.Sequence Ideal

section

variable {R S : Type} [CommRing R] [CommRing S]

private def System (m : Ideal R) (d : ℕ) : Prop :=
  ∃ l : List R, l.length = d ∧ ofList l = m ∧ IsWeaklyRegular R l

private lemma System.map {m : Ideal R} {d} (h : System m d)
    (f : R →+* S) (hf : f.Flat) : System (m.map f) d := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  obtain ⟨l,hl,rfl,hr⟩ := h
  exact ⟨l.map f, by simpa, (map_ofList ..).symm, hr.of_flat⟩

private lemma System.lift {m : Ideal S} {d} (h : System m d)
    (f : R →+* S) (hf : Function.Surjective f)
    (x : R) (hx : RingHom.ker f = span {x}) (hr : IsSMulRegular R x) :
    System (m.comap f) (d+1) := by
  let := f.toAlgebra
  obtain ⟨l,hl,rfl,hreg⟩ := h
  obtain ⟨l,rfl⟩ : ∃ l' : List R, l'.map f = l :=
    ⟨_, by rw [List.map_map, show f ∘ Function.surjInv hf = id from
      funext (Function.surjInv_eq hf), List.map_id]⟩
  refine ⟨x::l, by simpa using hl, ?_, ?_⟩
  · rw [ofList_cons,← map_ofList, comap_map_of_surjective _ hf,← hx,sup_comm]; rfl
  rw [isWeaklyRegular_cons_iff]
  refine ⟨hr, ?_⟩
  have e : Nonempty ((R ⧸ span {x}) ≃ₗ[R] S) := by
    rw [← hx]
    exact ⟨(quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hf).toLinearEquiv⟩
  obtain ⟨e⟩ := e
  let e' := ((QuotSMulTop.equivQuotTensor x R).trans ((TensorProduct.rid ..).trans e))
  exact (e'.isWeaklyRegular_congr _).mpr ((isWeaklyRegular_map_algebraMap_iff S S _).mp hreg)

open Polynomial

variable {K : Type} [Field K] [Algebra K R] [Algebra K S] {d : ℕ}

private def Good (K : Type) [Field K] (R : Type) [CommRing R] [Algebra K R] (d : ℕ) :=
  ∀ x : R →ₐ[K] K, System (RingHom.ker x) d

private lemma Good.iso (h : Good K R d) (f : R ≃ₐ[K] S) : Good K S d := by
  intro x
  rw [← map_comap_of_surjective f.toAlgHom.toRingHom f.surjective (RingHom.ker x)]
  apply System.map _ _ (RingHom.Flat.of_bijective f.bijective)
  exact h (x.comp f.toAlgHom)

private lemma Good.poly (h : Good K R d) : Good K R[X] (d+1) := by
  intro x
  let y := x.comp (IsScalarTower.toAlgHom K R R[X])
  let a := algebraMap K R (x X)
  have he : y.toRingHom.comp (evalRingHom a) = x.toRingHom := by
    ext
    · simp [y]
    · simp [a]
  rw [show RingHom.ker x = RingHom.ker x.toRingHom from rfl, ← he]
  exact (h y).lift (evalRingHom a) (fun r => ⟨C r, by simp⟩)
    _ (ker_evalRingHom _) (monic_X_sub_C a).isRegular.left

private lemma Good.mv (h : Good K R d) (σ : Type) [Finite σ] :
    Good K (MvPolynomial σ R) (d + Nat.card σ) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [← Nat.card_congr e]
    exact ih.iso ((MvPolynomial.renameEquiv R e).restrictScalars K)
  | h_empty =>
    simpa using h.iso ((MvPolynomial.isEmptyAlgEquiv R PEmpty).symm.restrictScalars K)
  | h_option ih =>
    simpa [Nat.card_eq_fintype_card, ←add_assoc] using ih.poly.iso
      ((MvPolynomial.optionEquivLeft R _).symm.restrictScalars K)

lemma field (F : Type) [Field F] : Parameters F 0 :=
  fun m hm => ⟨[], rfl,(ofList_nil.trans (Ideal.eq_bot_of_prime _).symm),by simp⟩

private lemma good (K : Type) [Field K] [Algebra K R] (h : Parameters R d) :
    Good K R d := by
  intro x
  apply h
  exact RingHom.ker_isMaximal_of_surjective x fun z => ⟨_,x.commutes z⟩

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

variable {d : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra K R]

private lemma Good.loc (h : Good K R d) {f : R →ₐ[K] B}
    (hf : IsAnalyticLocalization f) : Parameters B d := by
  intro m hm
  obtain ⟨x,rfl⟩ := exists_pt_of_maximal K m hm
  rw [← hf.map_comap _ hm]
  exact System.map (h (x.comp f)) f.toRingHom hf.flat

lemma loc (h : Parameters R d) {f : R →ₐ[K] B}
    (hf : IsAnalyticLocalization f) : Parameters B d :=
  (good K h).loc hf

lemma dom {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] (h : Parameters A d)
    {U} {f : A →ₐ[K] B} (hf : IsDom U f) : Parameters B d := by
  have := isNoetherianRing K A
  exact h.loc hf.isAnalyticLocalization

variable (K)
include K

lemma tate (h : Parameters B d) (σ : Type) [Finite σ] :
    Parameters (TateAlg σ B) (d + Nat.card σ) := by
  have := isNoetherianRing K B
  exact ((good K h).mv σ).loc (TateAlg.localization_ofPoly ..)

lemma disk (σ : Type) [Finite σ] : Parameters (TateAlg σ K) (Nat.card σ) := by
  simpa using tate K (field K) σ

variable {K} {ι : Type} [Finite ι]

lemma box (P : Polybox K ι) : Parameters P.A (Nat.card ι) :=
  (disk K ι).dom P.dom

lemma _root_.OAI.AlgebraicGeometry.Langlands.Polybox.isDomain (P : Polybox K ι) : IsDomain P.A := by
  have := P.nontrivial
  have := isNoetherianRing K P.A
  exact (box P).domain P.idem

end OAI.AlgebraicGeometry.Langlands.Affinoid.Parameters
