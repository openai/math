module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog

/-!
# Localization for crystalline period rings

* B_cris^+ = A_cris[1/p]
* B_cris = B_cris^+[1/t] = A_cris[1/t]
* B_st generated over B_cris by λ (polynomial structure later)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

namespace BDR

section

variable {R : Type*} [CommRing R] (S : Subring R) (d : R) (hd : d ∈ S)

def away : Subring R where
  carrier := {x | ∃ n : ℕ, x * d^n ∈ S}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨m+n,?_⟩
    rw [add_mul, pow_add, ← mul_assoc, mul_comm (d^m), ← mul_assoc]
    exact S.add_mem (S.mul_mem hx (S.pow_mem hd _)) (S.mul_mem hy (S.pow_mem hd _))
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n, by rw [neg_mul]; exact S.neg_mem h⟩
  mul_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨m+n, by rw [pow_add, mul_mul_mul_comm]; exact S.mul_mem hx hy⟩

lemma le_away : S ≤ away S d hd :=
  fun _ h => ⟨0,by rwa [pow_zero, mul_one]⟩

end

section

variable (S : Subring (BDR p)) (hS : ∀ z : ℤ_[p], algebraMap _ (BDR p) z ∈ S)

/-- Invert p in a subring containing ℤ_p. -/
def rat : Subalgebra ℚ_[p] (BDR p) where
  __ := away S (p : BDR p) (natCast_mem S _)
  algebraMap_mem' x := by
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj (p : ℤ_[p]) x
    refine ⟨n, ?_⟩
    rw [map_natCast] at h
    rw [← map_natCast (algebraMap ℚ_[p] _), ← map_pow, ← map_mul, h,
      ← IsScalarTower.algebraMap_apply]
    exact hS a

lemma mem_rat (x : BDR p) :
    x ∈ rat S hS ↔ ∃ n : ℕ, x * (p : BDR p)^n ∈ S := Iff.rfl

lemma subset_rat : (S : Set (BDR p)) ⊆ rat S hS :=
  le_away S _ (natCast_mem S _)

lemma rat_le {A : Subalgebra ℚ_[p] (BDR p)} (h : (S : Set (BDR p)) ⊆ A) :
    rat S hS ≤ A := by
  rintro x ⟨n,hx⟩
  have hx' : (p : ℚ_[p])^n • x ∈ A := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
    exact h hx
  rw [← inv_smul_smul₀ (pow_ne_zero n
    (Nat.cast_ne_zero.mpr p.2.ne_zero : (p : ℚ_[p]) ≠ 0)) x]
  exact A.smul_mem hx' _

end

lemma mem_crisPlus (x : BDR p) :
    x ∈ crisPlus p ↔ ∃ n : ℕ, x * (p : BDR p)^n ∈ acris p := by
  have he : crisPlus p = rat (acris p).toSubring
      ((acris p).restrictScalars ℤ_[p]).algebraMap_mem :=
    le_antisymm (Algebra.adjoin_le (subset_rat (acris p).toSubring _)) (rat_le _ _ (fun _ => acris_crisPlus p))
  rw [he]
  exact Iff.rfl

lemma mem_cris_via_plus (x : BDR p) :
    x ∈ cris p ↔ ∃ n : ℕ, x * t p ^ n ∈ crisPlus p := by
  constructor
  · let A : Subalgebra ℚ_[p] (BDR p) := {
      __ := away (crisPlus p).toSubring (t p) (t_mem_crisPlus p)
      algebraMap_mem' x := le_away _ _ (t_mem_crisPlus p) ((crisPlus p).algebraMap_mem x) }
    have h : cris p ≤ A := by
      refine sup_le (le_away (crisPlus p).toSubring _ (t_mem_crisPlus p)) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
      exact ⟨1, by rw [pow_one, inv_mul_cancel₀ (t_ne_zero p)]; exact (crisPlus p).one_mem⟩
    exact fun hx => h hx
  · rintro ⟨n,hn⟩
    rw [← mul_inv_cancel_right₀ (pow_ne_zero n (t_ne_zero p)) x, ← inv_pow]
    exact (cris p).mul_mem (crisPlus_le_cris p hn)
      ((cris p).pow_mem (t_inv_mem_cris p) _)

lemma mem_cris (x : BDR p) :
    x ∈ cris p ↔ ∃ n : ℕ, x * t p ^ n ∈ acris p := by
  rw [mem_cris_via_plus]
  refine ⟨?_, fun ⟨n,h⟩ => ⟨n, acris_crisPlus p h⟩⟩
  rintro ⟨n,hx⟩
  obtain ⟨m,h⟩ := (mem_crisPlus _).mp hx
  obtain ⟨y,hy⟩ := ACris.dvd_pow (x := ACris.t p) (by rw [ACris.θ_t]; exact dvd_zero _)
  have he := congrArg (algebraMap _ (BDR p)) hy
  rw [map_pow, ACris.algebraMap_t, map_mul, map_natCast] at he
  refine ⟨n+(p : ℕ)*m,?_⟩
  rw [pow_add, pow_mul, he, mul_pow, ← mul_assoc, ← mul_assoc]
  exact (acris p).mul_mem h ((acris p).pow_mem (ACris.mem p y) _)

end BDR

lemma InRing.localization {B : Type} [CommRing B] (R S : InRing B)
    [Algebra R.R S.R] [IsScalarTower R.R S.R B]
    (d : R.R) (hu : IsUnit (algebraMap _ S.R d))
    (h : ∀ x ∈ S.range, ∃ n : ℕ, x * algebraMap _ B d ^ n ∈ R.range) :
    IsLocalization.Away d S.R := by
  refine IsLocalization.Away.mk d hu (fun x => ?_) (fun _ _ e =>
    ⟨0, by rw [FaithfulSMul.algebraMap_injective _ _ e]⟩)
  obtain ⟨n,y,hy⟩ := h _ (S.algebraMap_mem_range x)
  refine ⟨n,y,S.inj ?_⟩
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, hy]

variable (p)

namespace BCrisPlus

def t : BCrisPlus p := algebraMap _ _ (ACris.t p)

lemma algebraMap_t : algebraMap _ (BDR p) (t p) = BDR.t p := by
  rw [t, ← IsScalarTower.algebraMap_apply, ACris.algebraMap_t]

lemma plus_t : algebraMap _ (BDRPlus p) (t p) = BDRPlus.t p := by
  rw [t, ← IsScalarTower.algebraMap_apply, ACris.plus_t]

instance : IsLocalization.Away (p : ACris p) (BCrisPlus p) := by
  apply InRing.localization
  · rw [map_natCast]; exact natUnits ℚ_[p] _ p.2.ne_zero
  · rw [acrisRing_range, crisPlusRing_range, map_natCast]
    exact fun x => (BDR.mem_crisPlus x).mp

end BCrisPlus

namespace BCris

def t : BCris p := algebraMap _ _ (ACris.t p)

lemma algebraMap_t : algebraMap _ (BDR p) (t p) = BDR.t p := by
  rw [t, ← IsScalarTower.algebraMap_apply, ACris.algebraMap_t]

lemma of_plus_t : algebraMap _ (BCris p) (BCrisPlus.t p) = t p := by
  rw [t, BCrisPlus.t, ← IsScalarTower.algebraMap_apply]

lemma isUnit_t : IsUnit (t p) := by
  obtain ⟨y,hy⟩ := (BDR.mem_cris_iff p _).mp (BDR.t_inv_mem_cris p)
  exact isUnit_iff_exists_inv.mpr ⟨y, inj p (by
    rw [map_mul, algebraMap_t, hy, map_one, mul_inv_cancel₀ (BDR.t_ne_zero p)])⟩

instance : IsLocalization.Away (ACris.t p) (BCris p) := by
  apply InRing.localization _ _ _ (isUnit_t p)
  rw [acrisRing_range, crisRing_range, ACris.algebraMap_t]
  exact fun x => (BDR.mem_cris x).mp

instance : IsLocalization.Away (BCrisPlus.t p) (BCris p) := by
  apply InRing.localization
  · rw [of_plus_t]; exact isUnit_t p
  rw [crisPlusRing_range, crisRing_range, BCrisPlus.algebraMap_t]
  exact fun x => (BDR.mem_cris_via_plus x).mp


variable {p} {R : Type*} [CommRing R]

lemma hom_ext (f g : BCris p →+* R)
    (h : ∀ x : ACris p, f (algebraMap _ _ x) = g (algebraMap _ _ x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (ACris.t p)) (RingHom.ext h)

@[no_expose] def lift (f : ACris p →+* R) (ht : IsUnit (f (ACris.t p))) : BCris p →+* R :=
  IsLocalization.Away.lift (ACris.t p) ht

lemma lift_acris (f : ACris p →+* R) (ht : IsUnit (f (ACris.t p))) (x : ACris p) :
    lift f ht (algebraMap _ _ x) = f x :=
  IsLocalization.Away.lift_eq _ _ _

lemma lift_qp [Algebra ℤ_[p] R] [Algebra ℚ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
    (f : ACris p →+* R) (ht : IsUnit (f (ACris.t p)))
    (hf : ∀ a : ℤ_[p], f (algebraMap _ _ a) = algebraMap _ _ a) (x : ℚ_[p]) :
    lift f ht (algebraMap _ _ x) = algebraMap _ _ x :=
  commutes_qp p _ (fun a => by rw [IsScalarTower.algebraMap_apply _ (ACris p), lift_acris, hf]) x

end BCris

namespace BDR

lemma mem_st (x : BDR p) :
    x ∈ st p ↔ x ∈ Algebra.adjoin (BCris p) {lambda p} := by
  let A := Algebra.adjoin (BCris p) {lambda p}
  have hl : lambda p ∈ A := Algebra.subset_adjoin rfl
  constructor
  · have hc : cris p ≤ A.restrictScalars ℚ_[p] := by
      intro y hy
      obtain ⟨y,rfl⟩ := (mem_cris_iff p _).mp hy
      exact A.algebraMap_mem y
    have : st p ≤ A.restrictScalars ℚ_[p] :=
      sup_le hc (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hl))
    exact fun h => this h
  · let B : Subalgebra (BCris p) (BDR p) := {
      __ := (st p).toSubring
      algebraMap_mem' x := cris_le_st p (BCris.mem p x) }
    have : A ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (lambda_mem_st p))
    exact fun h => this h

lemma st_induction {P : BDR p → Prop} (cris : ∀ x ∈ cris p, P x)
    (lambda : P (lambda p)) (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) {x} (hx : x ∈ st p) : P x :=
  Algebra.adjoin_induction (by rintro _ rfl; exact lambda)
    (fun x => cris _ (BCris.mem p x)) (fun x y _ _ => add x y) (fun x y _ _ => mul x y)
    ((mem_st p x).mp hx)

end BDR

namespace BST

@[no_expose] def lambda : BST p :=
  ((BDR.mem_st_iff p _).mp (BDR.lambda_mem_st p)).choose

lemma algebraMap_lambda : algebraMap _ (BDR p) (lambda p) = BDR.lambda p :=
  ((BDR.mem_st_iff p _).mp (BDR.lambda_mem_st p)).choose_spec

lemma mem_adjoin (x : BST p) : x ∈ Algebra.adjoin (BCris p) {lambda p} := by
  let f := IsScalarTower.toAlgHom (BCris p) (BST p) (BDR p)
  have hx : f x ∈ (Algebra.adjoin (BCris p) {lambda p}).map f := by
    rw [AlgHom.map_adjoin, Set.image_singleton, show f _ = _ from algebraMap_lambda p,
      ← BDR.mem_st]
    exact mem p x
  obtain ⟨y,hy,h⟩ := hx
  rwa [inj p h] at hy

lemma aeval_surjective :
    Function.Surjective (Polynomial.aeval (R := BCris p) (lambda p)) := by
  intro x
  have := mem_adjoin p x
  rwa [Algebra.adjoin_singleton_eq_range_aeval] at this

lemma induction {P : BST p → Prop}
    (cris : ∀ x : BCris p, P (algebraMap _ _ x))
    (lambda : P (lambda p)) (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) (x) : P x :=
  Algebra.adjoin_induction (by rintro _ rfl; exact lambda) cris
    (fun x y _ _ => add x y) (fun x y _ _ => mul x y) (mem_adjoin p x)

variable {p} {R : Type*} [CommRing R]

lemma hom_ext_cris (f g : BST p →+* R)
    (hc : ∀ x : BCris p, f (algebraMap _ _ x) = g (algebraMap _ _ x))
    (hl : f (lambda p) = g (lambda p)) : f = g := by
  apply RingHom.ext
  refine induction p hc hl ?_ ?_
  · intro x y hx hy; rw [map_add, map_add, hx, hy]
  · intro x y hx hy; rw [map_mul, map_mul, hx, hy]

lemma hom_ext (f g : BST p →+* R)
    (hc : ∀ x : ACris p, f (algebraMap _ _ x) = g (algebraMap _ _ x))
    (hl : f (lambda p) = g (lambda p)) : f = g :=
  hom_ext_cris f g (DFunLike.congr_fun
    (BCris.hom_ext (f.comp (algebraMap _ _)) (g.comp (algebraMap _ _))
      (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply, hc]))) hl

end BST
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
