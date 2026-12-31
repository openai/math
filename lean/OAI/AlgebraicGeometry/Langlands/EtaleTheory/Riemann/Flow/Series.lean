module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Power series motion via formal étaleness -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Flow
open PowerSeries

variable {A : Type} [CommRing A]

def ad (A : Type) [CommRing A] := RingHom.ker (constantCoeff (R := A))

abbrev cut (A : Type) [CommRing A] (n : ℕ) := Ideal.Quotient.mk (ad A ^ n)

variable {n : ℕ} {y z : PowerSeries A}

lemma cut_iff : cut A n y = cut A n z ↔ ∀ m < n, coeff m y = coeff m z := by
  have e : ad A = Ideal.span {X} := by
    ext; rw [Ideal.mem_span_singleton,X_dvd_iff]; rfl
  rw [Ideal.Quotient.eq,e,Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]

lemma cut_X (h : cut A n y = cut A n z) :
    cut A (n+1) (X*y) = cut A (n+1) (X*z) := by
  rw [Ideal.Quotient.eq, ← mul_sub,pow_succ']
  exact Ideal.mul_mem_mul (by exact constantCoeff_X) (Ideal.Quotient.eq.mp h)

lemma cut_ext (h : ∀ n, cut A n y = cut A n z) : y = z :=
  PowerSeries.ext fun n => cut_iff.mp (h (n+1)) _ (by omega)

lemma limit (y : ℕ → PowerSeries A) (h : ∀ n, cut A n (y n) = cut A n (y (n+1))) :
    ∃ z, ∀ n, cut A n (y n) = cut A n z := by
  refine ⟨mk (fun n => coeff n (y (n+1))), fun n => cut_iff.mpr (fun m l => ?_)⟩
  rw [coeff_mk]
  induction n,show m+1 ≤ n from l using Nat.le_induction with
  | base => rfl
  | succ n hl ih => exact (cut_iff.mp (h n) m hl).symm.trans (ih hl)

private lemma smod : y ≡ z [SMOD ad A ^ n • (⊤ : Ideal (PowerSeries A))] ↔
    cut A n y = cut A n z := by
  rw [SModEq.sub_mem, Ideal.Quotient.eq]
  change _ ∈ _ * (⊤ : Ideal (PowerSeries A)) ↔ _
  rw [Ideal.mul_top]

local instance : IsAdicComplete (ad A) (PowerSeries A) where
  haus' y h := cut_ext (fun n => smod.mp (h n))
  prec' f h := by
    obtain ⟨y,g⟩ := limit f (fun n => smod.mp (h (Nat.le_succ n)))
    exact ⟨_,fun n => smod.mpr (g n)⟩

section General
variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
  [Algebra.FormallyEtale R D]

lemma lift (g : D →+* A) (f : R →+* PowerSeries A)
    (h : ∀ a, constantCoeff (f a) = g (algebraMap R D a)) :
    ∃ t : D →+* PowerSeries A,
      (∀ a, constantCoeff (t a) = g a) ∧ (∀ a, t (algebraMap R D a) = f a) := by
  let := f.toAlgebra
  let q := Ideal.Quotient.mk (ad A)
  let u := q.comp (C.comp g)
  have e a : u (algebraMap R D a) = q (f a) := by
    apply Ideal.Quotient.eq.mpr
    change constantCoeff (C (g _) - _) = 0
    simp [h]
  obtain ⟨t,v⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    ({ u with commutes' := e } : D →ₐ[R] _)
  refine ⟨t.toRingHom, fun a => ?_, t.commutes⟩
  have z : q (t a) = q (C (g a)) := DFunLike.congr_fun v a
  have p : constantCoeff (t a - C (g a)) = 0 := Ideal.Quotient.eq.mp z
  simpa [sub_eq_zero] using p

lemma congruent (t u : D →+* PowerSeries A)
    (m : ∀ a, constantCoeff (t a) = constantCoeff (u a))
    (h : ∀ a, cut A n (t (algebraMap R D a)) = cut A n (u (algebraMap R D a))) (a) :
    cut A n (t a) = cut A n (u a) := by
  by_cases hn : n = 0
  · simp [cut_iff,hn]
  let q := cut A n
  let := ((q.comp t).comp (algebraMap R D)).toAlgebra
  have l : ad A ^ n ≤ ad A := Ideal.pow_le_self hn
  have nil : IsNilpotent (RingHom.ker (Ideal.Quotient.factor l)) := by
    use n
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow,Ideal.map_quotient_self]
    rfl
  refine DFunLike.congr_fun (Algebra.FormallyUnramified.ext' (R := R) _ nil
    { q.comp t with commutes' := fun _ => rfl }
    { q.comp u with commutes' := fun _ => (h _).symm } (fun b => ?_)) a
  apply Ideal.Quotient.eq.mpr
  change constantCoeff (t b - u b) = 0
  simp [m]

end General

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω}
open scoped IntermediateField

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma etale [CharZero Ω] [Algebra.IsAlgebraic K⟮x⟯ Ω] :
    Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω := by
  have : Algebra.FormallyEtale (Algebra.adjoin K {x}) K⟮x⟯ :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale K⟮x⟯ Ω := .of_isSeparable _ _
  exact .comp _ K⟮x⟯ _

variable [Algebra K A]

local notation "Rx" => Algebra.adjoin K (singleton x)

def letter (K : Type) [Field K] [Algebra K Ω] (x : Ω) : Algebra.adjoin K {x} :=
  ⟨x,Algebra.subset_adjoin (Set.mem_singleton _)⟩

open Polynomial (aeval)
lemma dense : Function.Surjective (aeval (letter K x) : Polynomial K →ₐ[K] Rx) := by
  intro b
  obtain ⟨p,h⟩ := (Algebra.adjoin_singleton_eq_range_aeval K x).le b.property
  exact ⟨p,Subtype.ext ((Polynomial.aeval_algHom_apply (Rx).val (letter K x) p).symm.trans h)⟩

lemma letter_ext (f g : Rx →ₐ[K] A) (e : f (letter K x) = g (letter K x)) (b) :
    f b = g b := by
  obtain ⟨p,rfl⟩ := dense b
  simp only [← Polynomial.aeval_algHom_apply,e]

lemma write (hx : Transcendental K x) (a : A) :
    ∃ f : Rx →ₐ[K] A, f (letter K x) = a := by
  have inj : Function.Injective (aeval (letter K x) : Polynomial K →ₐ[K] Rx) := by
    intro p q h
    apply (transcendental_iff_injective.mp hx)
    change aeval ((Rx).val (letter K x)) _ = aeval ((Rx).val (letter K x)) _
    rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,h]
  let e := AlgEquiv.ofBijective _ ⟨inj,dense⟩
  refine ⟨(aeval a).comp e.symm.toAlgHom, ?_⟩
  have eq : e.symm (letter K x) = Polynomial.X := e.injective
    ((e.apply_symm_apply _).trans (Polynomial.aeval_X _).symm)
  change aeval a (e.symm _) = _
  rw [eq,Polynomial.aeval_X]

lemma motion [Algebra.FormallyEtale Rx Ω] (hx : Transcendental K x)
    (g : Ω →ₐ[K] A) (y : PowerSeries A) (e : constantCoeff y = g x) :
    ∃ t : Ω →ₐ[K] PowerSeries A, t x = y ∧ ∀ a, constantCoeff (t a) = g a := by
  let c : PowerSeries A →ₐ[K] A :=
    { constantCoeff with commutes' := by intro; simp [PowerSeries.algebraMap_apply] }
  obtain ⟨f,h⟩ := write hx y
  obtain ⟨t,m,n⟩ := lift g.toRingHom f.toRingHom
    (letter_ext (c.comp f) (g.comp (Rx).val) ((congrArg c h).trans e))
  have u a : t (algebraMap K Ω a) = algebraMap K (PowerSeries A) a :=
    (n (algebraMap K _ a)).trans (f.commutes a)
  exact ⟨{ t with commutes' := u }, (n (letter K x)).trans h,m⟩

lemma sound [Algebra.FormallyEtale Rx Ω] (t u : Ω →ₐ[K] PowerSeries A)
    (m : ∀ a, constantCoeff (t a) = constantCoeff (u a))
    (h : cut A n (t x) = cut A n (u x)) (a) :
    cut A n (t a) = cut A n (u a) := by
  let q := Ideal.Quotient.mkₐ K (ad A ^ n)
  exact congruent t.toRingHom u.toRingHom m (letter_ext
    ((q.comp t).comp (Rx).val) ((q.comp u).comp (Rx).val) h) a

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Flow

