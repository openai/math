module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Values on crystal tests

The target group M := R[1/p]/R for rings where p is regular. The map
`cls n` identifies R/(p^n) with the p^n torsion in M. Using this rather than
individual quotients avoids casts when the level varies.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

/-- The target R[1/p]/R. -/
def Val (p : Nat.Primes) (R : Type) [CommRing R] : Type :=
  let S := Localization.Away (p.val : R)
  S ⧸ (Algebra.linearMap R S).range

variable (p : Nat.Primes)
variable {R S : Type} [CommRing R] [CommRing S]

class Regular (p : Nat.Primes) (R : Type) [CommRing R] : Prop where
  isRegular (p R) : IsRegular (p : R)

namespace Val

open IsLocalization

local notation "Loc" => Localization.Away (p : R)
local notation "VR" => LinearMap.range (Algebra.linearMap R Loc)

instance : AddCommGroup (Val p R) := inferInstanceAs (AddCommGroup (Loc ⧸ VR))
instance : Module R (Val p R) := inferInstanceAs (Module R (Loc ⧸ VR))

private def pp (n : ℕ) : Submonoid.powers (p : R) := ⟨p^n,n,rfl⟩

private def frac (n : ℕ) : R →ₗ[R] Loc where
  toFun x := mk' _ x (pp p n)
  map_add' x y := by rw [mk'_eq_iff_eq_mul, add_mul, mk'_spec, mk'_spec, map_add]
  map_smul' r x := by
    change _ = r • _
    rw [mk'_eq_iff_eq_mul, smul_eq_mul, map_mul, smul_mul_assoc, mk'_spec, Algebra.smul_def]

def cls (n : ℕ) : R →ₗ[R] Val p R :=
  (VR).mkQ ∘ₗ frac p n

lemma exists_cls (x : Val p R) : ∃ n y, cls p n y = x := by
  obtain ⟨x,rfl⟩ := (VR).mkQ_surjective x
  obtain ⟨⟨y,a,n,rfl⟩,rfl⟩ := mk'_surjective (Submonoid.powers (p : R)) x
  exact ⟨n,y,rfl⟩

lemma cls_step (m n : ℕ) (x : R) :
    cls p (m+n) ((p:R)^n * x) = cls p m x := by
  change (VR).mkQ (mk' _ _ _) = (VR).mkQ (mk' _ _ _)
  apply congrArg (VR).mkQ
  rw [mk'_eq_iff_eq_mul]
  change _ = _ * (algebraMap _ _) ((p:R)^(m+n))
  rw [pow_add,map_mul _ ((p:R)^m), ← mul_assoc]
  erw [mk'_spec]
  rw [map_mul,mul_comm]

lemma cls_step_smul (m n : ℕ) (x : R) :
    p.val^n • cls p (m+n) x = cls p m x := by
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow, cls_step]

lemma cls_mul (m : ℕ) (a b : R) :
    cls p m (a*b) = a • cls p m b :=
  map_smul _ a b

variable [Regular p R]

lemma cls_zero (m : ℕ) (x : R) :
    cls p m x = 0 ↔ (p:R)^m ∣ x := by
  have hinj := IsLocalization.injective (Localization.Away (p : R))
    (Submonoid.powers_le.mpr (Regular.isRegular p R).mem_nonZeroDivisors)
  change Submodule.Quotient.mk (p := VR) (mk' _ x (pp p m)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ y, algebraMap R Loc y = _) ↔ ∃ y, x = (p:R)^m * y
  apply exists_congr
  intro y
  rw [eq_comm, mk'_eq_iff_eq_mul, mul_comm, ← map_mul, hinj.eq_iff]
  rfl

lemma cls_eq (m : ℕ) (x y : R) :
    cls p m x = cls p m y ↔ (p:R)^m ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, cls_zero]

lemma exists_rep (x : Val p R) (n : ℕ) (hx : p.val^n • x = 0) :
    ∃ y, cls p n y = x := by
  obtain ⟨m,z,rfl⟩ := exists_cls p x
  rw [← cls_step p m n] at hx ⊢
  rw [cls_step_smul, cls_zero] at hx
  obtain ⟨y,hy⟩ := hx
  rw [hy,add_comm,cls_step]
  exact ⟨_,rfl⟩

variable [Regular p S]

section
variable {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)

omit [Regular p R] [Regular p S] in
lemma app_smul (n : ℕ) (x : R) :
    f ((p:R)^n * x) = (p:S)^n * f x := by
  simpa only [nsmul_eq_mul, Nat.cast_pow] using map_nsmul f (p.val^n) x

lemma congr_cls {m n : ℕ} {x y : R} (h : cls p m x = cls p n y) :
    cls p m (f x) = cls p n (f y) := by
  rw [← cls_step p m n, ← cls_step p n m, add_comm n m, cls_eq] at h ⊢
  obtain ⟨z,h⟩ := h
  exact ⟨f z, by simpa only [map_sub,app_smul] using congrArg f h⟩

private def mapFun (x : Val p R) : Val p S :=
  cls p (exists_cls p x).choose (f (exists_cls p x).choose_spec.choose)

private lemma mapFun_cls (n : ℕ) (x : R) :
    mapFun p f (cls p n x) = cls p n (f x) :=
  congr_cls p f (exists_cls p _).choose_spec.choose_spec

def map : Val p R →+ Val p S where
  toFun := mapFun p f
  map_zero' := by rw [← map_zero (cls p (R := R) 0), mapFun_cls, map_zero, map_zero]
  map_add' x y := by
    obtain ⟨m,x,rfl⟩ := exists_cls p x
    obtain ⟨n,y,rfl⟩ := exists_cls p y
    rw [← cls_step p m n, ← cls_step p n m, add_comm n m, ← map_add,
      mapFun_cls, mapFun_cls, mapFun_cls, map_add, map_add]

@[simp] lemma map_cls (n : ℕ) (x : R) :
    map p f (cls p n x) = cls p n (f x) :=
  mapFun_cls ..

lemma map_smul (r : R) (s : S) (h : ∀ x, f (r*x) = s * f x) (v : Val p R) :
    map p f (r • v) = s • map p f v := by
  obtain ⟨_,_,rfl⟩ := exists_cls p v
  rw [← cls_mul, map_cls, map_cls, h, cls_mul]

end

lemma map_ring_smul (f : R →+* S) (r : R) (v : Val p R) :
    map p f (r • v) = f r • map p f v :=
  map_smul p f r _ (map_mul f r) v

@[simp] lemma map_ring_id (v : Val p R) :
    map p (RingHom.id R) v = v := by
  obtain ⟨_,_,rfl⟩ := exists_cls p v
  rw [map_cls, RingHom.id_apply]

end Val

abbrev pIdeal (p : Nat.Primes) (R : Type*) [CommRing R] : Ideal R :=
  Ideal.span {(p:R)}

abbrev Complete (p : Nat.Primes) (R : Type*) [CommRing R] :=
  IsAdicComplete (pIdeal p R) R

lemma smod_iff (x y : R) (n : ℕ) :
    x ≡ y [SMOD pIdeal p R ^ n • (⊤ : Ideal R)] ↔ (p:R)^n ∣ x-y := by
  simp [pIdeal, Ideal.span_singleton_pow, SModEq.sub_mem, Ideal.mem_span_singleton]

lemma ext_complete [Complete p R] {x y : R}
    (h : ∀ n : ℕ, (p:R)^n ∣ x-y) : x = y :=
  IsHausdorff.eq_iff_smodEq.mpr fun n => (smod_iff p x y n).mpr (h n)

lemma limit [Complete p R] (x : ℕ → R)
    (h : ∀ m n, m ≤ n → (p:R)^m ∣ x m-x n) :
    ∃ y, ∀ n : ℕ, (p:R)^n ∣ x n-y :=
  let ⟨y,hy⟩ := IsPrecomplete.prec' x (fun e => (smod_iff ..).mpr (h _ _ e))
  ⟨y,fun n => (smod_iff ..).mp (hy n)⟩

namespace Val
variable [Regular p R] [Complete p R]

lemma ext_cls {x y : R} (h : ∀ n, cls p n x = cls p n y) : x = y :=
  ext_complete p (fun n => (cls_eq ..).mp (h n))

lemma exists_limit (x : ℕ → Val p R) (h0 : x 0 = 0)
    (h : ∀ n, p.val • x (n+1) = x n) : ∃ y, ∀ n, cls p n y = x n := by
  have step (m n : ℕ) : p.val^n • x (m+n) = x m := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ← Nat.add_assoc, h]; exact ih
  choose z hz using fun n => exists_rep p (x n) n (by simpa [h0] using step 0 n)
  obtain ⟨y,hy⟩ := limit p z (by
    rintro m n h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← cls_eq, hz, ← cls_step_smul p m n, hz, step])
  exact ⟨y,fun n => ((cls_eq ..).mpr (hy n)).symm.trans (hz n)⟩

end Val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
