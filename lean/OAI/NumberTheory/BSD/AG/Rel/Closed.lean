module
public import OAI.NumberTheory.BSD.AG.Rel.Rational
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
import OAI.NumberTheory.BSD.AG.Space.Prime
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Closed-set detection

Rational points detect closed sets over an algebraically closed field
if affine locally the coordinate ring is integral over a finite type
algebra. This includes the finite type case.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

/-- Locally of finite type: affine charts of finite type suffice. -/
def LFT (A : Type) [CommRing A] (X : Space) [Over A X] : Prop :=
  ∀ p : Point X, ∃ U : Open X, p ∈ U ∧ Affine U.space ∧ Algebra.FiniteType A (O U.space)

variable {K : Type} [Field K] [IsAlgClosed K]

private theorem nullstellensatz {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →+* S)
    (hc : ∀ x, φ (algebraMap K _ x) = algebraMap K _ x)
    (hi : φ.IsIntegral) (hf : Algebra.FiniteType K R)
    (P : Ideal S) [hP : P.IsPrime] {a : S} (ha : a ∉ P) :
    ∃ g : S →ₐ[K] K, P ≤ RingHom.ker g ∧ g a ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  have jac := isJacobsonRing_of_isIntegral' φ hi
  rw [← isJacobsonRing_iff_prime_eq.mp jac P hP, Ideal.jacobson,
    Ideal.mem_sInf] at ha
  push Not at ha
  obtain ⟨m,⟨hle,hm⟩,ha⟩ := ha
  let n := Ideal.comap φ m
  have hn : n.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal φ hi m
  let := Ideal.Quotient.field n
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ n)
  have hi' : (algebraMap K (R ⧸ n)).IsIntegral :=
    Algebra.isIntegral_def.mp inferInstance
  let q := Ideal.quotientMap m φ (le_refl n)
  have e : algebraMap K (S ⧸ m) = q.comp (algebraMap K (R ⧸ n)) := by
    ext x
    change Ideal.Quotient.mk m (algebraMap _ S x) = q (Ideal.Quotient.mk n _)
    rw [← hc,Ideal.quotientMap_mk]
  have hi'' : (algebraMap K (S ⧸ m)).IsIntegral := by
    rw [e]
    exact hi'.trans _ _ (hi.quotient _)
  have : Algebra.IsIntegral K (S ⧸ m) := Algebra.isIntegral_def.mpr hi''
  let := Ideal.Quotient.field m
  let g : S ⧸ m →ₐ[K] K := IsAlgClosed.lift
  have zero (x : S) : g (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m :=
    (map_eq_zero g).trans Ideal.Quotient.eq_zero_iff_mem
  exact ⟨g.comp (Ideal.Quotient.mkₐ K m), fun x hx => (zero x).mpr (hle hx),
    fun h => ha ((zero a).mp h)⟩

variable [Over K X]

theorem DetectClosed.affine_integral [Affine X] {R : Type*} [CommRing R] [Algebra K R]
    (φ : R →+* O X) (hc : ∀ x, φ (algebraMap K _ x) = algebraMap K _ x)
    (hi : φ.IsIntegral) (hf : Algebra.FiniteType K R) :
    DetectClosed (rational K X) := by
  rintro U hU Z hZ ⟨p,hp,hZp⟩
  obtain ⟨a,hpa,ha⟩ := Affine.mem_nhds_iff.mp (hU.mem_nhds hp)
  obtain ⟨g,hle,hga⟩ := nullstellensatz φ hc hi hf _ (Germ.notMem_prime.mpr hpa)
  obtain ⟨x,hx,rfl⟩ := Affine.exists_rationalEval g
  refine ⟨⟨_,x⟩,⟨ha (isUnit_iff_ne_zero.mpr hga), ?_⟩,hx⟩
  by_contra hz
  obtain ⟨b,hxb,hb⟩ := Affine.mem_nhds_iff.mp (hZ.isOpen_compl.mem_nhds hz)
  have hpb : b ∈ Germ.prime p :=
    not_not.mp (fun hn => hb (Germ.notMem_prime.mp hn) hZp)
  exact (isUnit_iff_ne_zero (a := O.rationalEval x hx b)).mp hxb (hle hpb)

theorem DetectClosed.of_integral [Affine X] [Over K Y] (f : Hom X Y) (hf : f.IsOver K)
    (hi : f.reg.IsIntegral) (hY : Algebra.FiniteType K (O Y)) :
    DetectClosed (rational K X) :=
  affine_integral _ hf hi hY

theorem DetectClosed.affine_finiteType [Affine X] (hf : Algebra.FiniteType K (O X)) :
    DetectClosed (rational K X) :=
  affine_integral (RingHom.id _) (fun _ => rfl)
    (RingHom.isIntegral_of_surjective _ (fun x => ⟨x,rfl⟩)) hf

theorem DetectClosed.of_lft (h : LFT K X) : DetectClosed (rational K X) := by
  apply cover_open
  intro p
  obtain ⟨U,hp,_,hf⟩ := h p
  refine ⟨U,hp,?_⟩
  have e : U.incl.IsOver K := fun _ => rfl
  rw [e.preimage_rational]
  exact affine_finiteType hf

end OAI.NumberTheory.BSD.AG
