module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# p-completion wrapper

Hiding representation to make complicated ring types easier for elaboration.
We provide an algebra structure over `ℤ_[p]`, but not generally (avoid diamonds
at `ℤ` etc); use `of` or `ofₐ`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

/-- The ideal (p). -/
abbrev pIdeal (p : Nat.Primes) (A : Type*) [CommRing A] : Ideal A :=
  Ideal.span {(p : A)}

variable (p : Nat.Primes) {A : Type*} {B : Type*} [CommRing A] [CommRing B]

lemma mem_pIdeal_pow (a : A) (n : ℕ) : a ∈ pIdeal p A ^ n ↔ (p : A)^n ∣ a := by
  rw [pIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]


lemma fg_pIdeal : (pIdeal p A).FG := Submodule.fg_span_singleton _

lemma map_pIdeal (f : A →+* B) : Ideal.map f (pIdeal p A) = pIdeal p B := by
  simp [pIdeal, Ideal.map_span]

lemma pHaus [IsHausdorff (pIdeal p A) A] {a : A} (h : ∀ n : ℕ, (p : A)^n ∣ a) : a = 0 :=
  IsHausdorff.haus' (I := pIdeal p A) _ fun n ↦ by
    simpa [SModEq.sub_mem, mem_pIdeal_pow] using h n

/-- Opaque wrapper of the p-completion of a commutative ring. -/
def PComp (p : Nat.Primes) (A : Type*) [CommRing A] :=
  AdicCompletion (pIdeal p A) A

namespace PComp

@[no_expose] instance : CommRing (PComp p A) := inferInstanceAs (CommRing (AdicCompletion _ A))

def equiv : PComp p A ≃+* AdicCompletion (pIdeal p A) A := RingEquiv.refl _

instance : IsAdicComplete (pIdeal p (PComp p A)) (PComp p A) := by
  let C := AdicCompletion (pIdeal p A) A
  change IsAdicComplete (pIdeal p C) C
  rw [← map_pIdeal p (algebraMap A C), IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (fg_pIdeal _)

def of : A →+* PComp p A := algebraMap A (AdicCompletion (pIdeal p A) A)

lemma equiv_of (a : A) : equiv p (of p a) = AdicCompletion.of _ _ a := by rfl

lemma of_injective [IsHausdorff (pIdeal p A) A] : Function.Injective (of p (A := A)) :=
  AdicCompletion.of_injective (pIdeal p A) A

instance [Algebra ℤ_[p] A] : Algebra ℤ_[p] (PComp p A) :=
  ((of p).comp (algebraMap ℤ_[p] A)).toAlgebra

@[expose] def ofₐ [Algebra ℤ_[p] A] : A →ₐ[ℤ_[p]] PComp p A :=
  { of p with commutes' := fun _ ↦ rfl }

@[simp] lemma ofₐ_apply [Algebra ℤ_[p] A] (a : A) : ofₐ p a = of p a := rfl

@[simp] lemma of_algebraMap [Algebra ℤ_[p] A] (x : ℤ_[p]) :
    of p (algebraMap _ A x) = algebraMap ℤ_[p] _ x := rfl

def eval (n : ℕ) : PComp p A →+* A ⧸ pIdeal p A ^ n :=
  (AdicCompletion.evalₐ _ n).toRingHom

@[simp] lemma eval_of (n : ℕ) (a : A) : eval p n (of p a) = Ideal.Quotient.mk _ a := by rfl

lemma eval_eq_zero (x : PComp p A) (n : ℕ) :
    eval p n x = 0 ↔ (p : PComp p A)^n ∣ x := by
  let I := pIdeal p A
  let C := AdicCompletion I A
  have ker : AdicCompletion.eval I A n x = 0 ↔ (p : C)^n ∣ x := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval (fg_pIdeal p),
      Ideal.smul_top_eq_map, Ideal.map_pow, map_pIdeal]
    exact mem_pIdeal_pow p _ _
  change AdicCompletion.evalₐ I n x = 0 ↔ (p : C)^n ∣ x
  rw [← ker]
  constructor
  · intro h
    rw [← AdicCompletion.factor_evalₐ_eq_eval _ _ (by simp), h, map_zero]
  · intro h
    rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (by simp), h, map_zero]

lemma pow_dvd_of_iff (n : ℕ) (a : A) :
    (p : PComp p A)^n ∣ of p a ↔ (p : A)^n ∣ a := by
  rw [← eval_eq_zero, eval_of, Ideal.Quotient.eq_zero_iff_mem, mem_pIdeal_pow]

lemma approx (x : PComp p A) (n : ℕ) : ∃ a, (p : PComp p A)^n ∣ x - of p a := by
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective (eval p n x)
  exact ⟨a, by rw [← eval_eq_zero, map_sub, eval_of, e, sub_self]⟩

lemma isRegular (hp : IsRegular (p : A)) : IsRegular (p : PComp p A) := by
  refine isLeftRegular_iff_isRegular.mp fun x y e ↦ sub_eq_zero.mp (pHaus p fun n ↦ ?_)
  obtain ⟨a, ha⟩ := approx p (x - y) n
  have dm : (p : A)^n ∣ a := by
    rw [← hp.left.dvd_cancel_left, ← pow_succ', ← pow_dvd_of_iff p, map_mul, map_natCast]
    have := mul_dvd_mul_left (p : PComp p A) ha
    dsimp only at e
    rw [mul_sub, mul_sub, e, sub_self, zero_sub, dvd_neg, ← pow_succ'] at this
    exact this
  simpa using dvd_add ha ((pow_dvd_of_iff _ _ _).mpr dm)

section nil
variable {S : Type*} [Semiring S]

/-- Extension into a ring killed by `p^n`. -/
def liftNil (f : A →+* S) (n : ℕ) (h : (p : S)^n = 0) : PComp p A →+* S :=
  (Ideal.Quotient.lift _ f fun a ha ↦ by
    have := map_dvd f ((mem_pIdeal_pow p a n).mp ha)
    simpa [h] using this).comp (eval p n)

@[simp] lemma liftNil_of (f : A →+* S) (n : ℕ) (h) (a : A) :
    liftNil p f n h (of p a) = f a := by simp [liftNil]
end nil

lemma nil_ext {S : Type*} [Ring S] (n : ℕ) (h : (p : S)^n = 0) (f g : PComp p A →+* S)
    (e : ∀ a, f (of p a) = g (of p a)) : f = g := by
  ext x
  obtain ⟨a, ha⟩ := approx p x n
  have H (k : PComp p A →+* S) : k x = k (of p a) := by
    simpa [h, sub_eq_zero] using map_dvd k ha
  exact (H _).trans ((e a).trans (H _).symm)

private lemma qnil (n : ℕ) : (p : B ⧸ pIdeal p B ^ n)^n = 0 := by
  have : (p : B)^n ∈ pIdeal p B ^ n := (mem_pIdeal_pow _ _ _).mpr (dvd_refl _)
  simpa using Ideal.Quotient.eq_zero_iff_mem.mpr this

lemma hom_ext [IsHausdorff (pIdeal p B) B] (f g : PComp p A →+* B)
    (e : ∀ a, f (of p a) = g (of p a)) : f = g := by
  ext x
  apply sub_eq_zero.mp
  refine pHaus p fun n ↦ ?_
  rw [← mem_pIdeal_pow, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (nil_ext p n (qnil _ _)
    ((Ideal.Quotient.mk _).comp f) ((Ideal.Quotient.mk _).comp g) (by simp [e])) x

private def family (f : A →+* B) (n : ℕ) : PComp p A →+* B ⧸ pIdeal p B ^ n :=
  liftNil p ((Ideal.Quotient.mk _).comp f) n (qnil _ _)

private lemma coh (f : A →+* B) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow _ h).comp (family p f n) = family p f m := by
  apply nil_ext p m (qnil _ _)
  intro a; simp [family]

section
variable [IsAdicComplete (pIdeal p B) B]

/-- Extension by completeness. -/
def lift (f : A →+* B) : PComp p A →+* B :=
  IsAdicComplete.liftRingHom (pIdeal p B)
    (family p f) (coh p f)

@[simp] lemma lift_of (f : A →+* B) (a : A) : lift p f (of p a) = f a := by
  apply sub_eq_zero.mp
  refine pHaus p fun n ↦ ?_
  rw [← mem_pIdeal_pow, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact (IsAdicComplete.mk_liftRingHom _ _ (coh p f) n _).trans (by simp [family])

variable [Algebra ℤ_[p] A] [Algebra ℤ_[p] B]

@[expose] def liftₐ (f : A →ₐ[ℤ_[p]] B) : PComp p A →ₐ[ℤ_[p]] B :=
  { lift p f.toRingHom with
    commutes' := fun x ↦ (lift_of p _ (algebraMap _ A x)).trans (f.commutes x) }

@[simp] lemma liftₐ_of (f : A →ₐ[ℤ_[p]] B) (a : A) : liftₐ p f (of p a) = f a :=
  lift_of p _ _

end

variable [Algebra ℤ_[p] A] [Algebra ℤ_[p] B]

lemma algHom_ext [IsHausdorff (pIdeal p B) B] (f g : PComp p A →ₐ[ℤ_[p]] B)
    (e : ∀ a, f (of p a) = g (of p a)) : f = g :=
  let H := DFunLike.congr_fun (hom_ext p f.toRingHom g.toRingHom e)
  AlgHom.ext H

@[expose] def map (f : A →ₐ[ℤ_[p]] B) : PComp p A →ₐ[ℤ_[p]] PComp p B :=
  liftₐ p ((ofₐ p).comp f)

@[simp] lemma map_of (f : A →ₐ[ℤ_[p]] B) (a : A) : map p f (of p a) = of p (f a) :=
  liftₐ_of p _ _

@[simp] lemma map_id : map p (AlgHom.id _ A) = AlgHom.id _ _ :=
  algHom_ext p _ _ (by simp)

lemma map_comp {C : Type*} [CommRing C] [Algebra ℤ_[p] C] (g : B →ₐ[ℤ_[p]] C)
    (f : A →ₐ[ℤ_[p]] B) : map p (g.comp f) = (map p g).comp (map p f) :=
  algHom_ext p _ _ (by simp)

@[expose] def congr (e : A ≃ₐ[ℤ_[p]] B) : PComp p A ≃ₐ[ℤ_[p]] PComp p B :=
  AlgEquiv.ofAlgHom (map p e) (map p e.symm) (by simp [← map_comp]) (by simp [← map_comp])

@[simp] lemma congr_of (e : A ≃ₐ[ℤ_[p]] B) (a : A) :
    congr p e (of p a) = of p (e a) := map_of p _ _

lemma symm_congr (e : A ≃ₐ[ℤ_[p]] B) : (congr p e).symm = congr p e.symm :=
  AlgEquiv.ext (fun _ ↦ rfl)

end PComp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
