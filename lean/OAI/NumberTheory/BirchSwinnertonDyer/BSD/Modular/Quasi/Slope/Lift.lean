module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.DualNumber

/-!
Existence of derivations with prescribed values on a monomially-independent triple.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Slope

open Algebra

section
variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

private theorem smooth : FormallySmooth K L := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K L
  have := h.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

variable {ι : Type*} {x : ι → L}

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smooth_over :
    FormallySmooth (adjoin K (Set.range x)) L := by
  let P := IntermediateField.adjoin K (Set.range x)
  have : FormallySmooth P L := smooth
  have : FormallySmooth (adjoin K (Set.range x)) P := .of_isLocalization (nonZeroDivisors _)
  exact .comp _ P _

private theorem lift (hx : AlgebraicIndependent K x)
    {B : Type*} [CommRing B] [Algebra K B] (π : B →ₐ[K] L)
    (hs : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π))
    (y : ι → B) (hy : ∀ i, π (y i) = x i) :
    ∃ f : L →ₐ[K] B, (∀ a, π (f a) = a) ∧ ∀ i, f (x i) = y i := by
  let R := adjoin K (Set.range x)
  let e := hx.aevalEquiv
  let t : R →ₐ[K] B := (MvPolynomial.aeval y).comp e.symm.toAlgHom
  have te (p) : t (e p) = MvPolynomial.aeval y p :=
    congrArg (MvPolynomial.aeval y) (e.symm_apply_apply p)
  have ex (i) : (e (MvPolynomial.X i) : L) = x i := by simp [e]
  have ht : (π.comp t).comp e.toAlgHom = R.val.comp e.toAlgHom := by
    ext i
    change π (t (e (MvPolynomial.X i))) = (e (MvPolynomial.X i) : L)
    rw [te, MvPolynomial.aeval_X, hy, ex]
  let : Algebra R B := t.toRingHom.toAlgebra
  have : IsScalarTower K R B := .of_algebraMap_eq (fun a => (t.commutes a).symm)
  let g : B →ₐ[R] L :=
    { π.toRingHom with
      commutes' := by
        rintro r
        obtain ⟨p,rfl⟩ := e.surjective r
        exact DFunLike.congr_fun ht p }
  have : FormallySmooth R L := smooth_over
  let f := FormallySmooth.liftOfSurjective (AlgHom.id R L) g hs hn
  refine ⟨f.restrictScalars K, FormallySmooth.liftOfSurjective_apply _ g hs hn, fun i => ?_⟩
  rw [← ex i]
  exact (f.commutes _).trans ((te _).trans (MvPolynomial.aeval_X ..))

open TrivSqZeroExt

private theorem deriv (hx : AlgebraicIndependent K x) (u : ι → L) :
    ∃ D : Derivation K L L, ∀ i, D (x i) = u i := by
  have hs : Function.Surjective (fstHom K L L) := fun a => ⟨⟨a,0⟩,rfl⟩
  have hn : IsNilpotent (RingHom.ker (fstHom K L L)) := by
    use 2
    refine (pow_two (RingHom.ker (fstHom K L L))).trans ?_
    rw [ ← bot_eq_zero, ← le_bot_iff, Ideal.mul_le]
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x*y = 0
    ext <;> simp [hx,hy]
  obtain ⟨f,hf,e⟩ := lift hx _ hs hn (fun i => ⟨x i,u i⟩) (fun _ => rfl)
  change ∀ a, (f a).fst = a at hf
  let D : Derivation K L L := {
    toLinearMap := ((sndHom L L).restrictScalars K).comp f.toLinearMap
    map_one_eq_zero' := by
      change (f 1).snd = _
      rw [map_one,snd_one]
    leibniz' := by
      intro a b
      change (f (a*b)).snd = a • (f b).snd + b • (f a).snd
      rw [map_mul,snd_mul,hf,hf,op_smul_eq_smul]
  }
  exact ⟨D, fun i => congrArg snd (e i)⟩

end

variable {L : Type*} [Field L] [Algebra ℂ L] {a x y : L}

open MvPolynomial in
private theorem algebraic (h : LinearIndependent ℂ (m3 a x y)) :
    AlgebraicIndependent ℂ ![a,x,y] := by
  rw [algebraicIndependent_iff]
  intro p hp
  let t (d : Fin 3 →₀ ℕ) : Tri := (d 0,d 1,d 2)
  have ht : Function.Injective t := by
    intro d e hd
    simp only [t,Prod.mk.injEq] at hd
    ext i
    fin_cases i
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2
  rw [p.as_sum,map_sum] at hp
  have z : ∑ d ∈ p.support, AddMonoidAlgebra.coeff p d • (m3 a x y ∘ t) d = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hp
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three, Algebra.smul_def]
    rfl
  have b := linearIndependent_iff'.mp (h.comp t ht) _ _ z
  rw [p.as_sum]
  exact Finset.sum_eq_zero (fun d hd => by rw [b d hd,map_zero])

public theorem prescribe [CharZero L] (h : LinearIndependent ℂ (m3 a x y)) (A X Y : L) :
    ∃ D : Derivation ℂ L L, D a = A ∧ D x = X ∧ D y = Y := by
  obtain ⟨D,e⟩ := deriv (algebraic h) ![A,X,Y]
  exact ⟨D,e 0,e 1,e 2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope
