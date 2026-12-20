module
public import OAI.NumberTheory.BSD.AG.Air.Basic

/-!
# Čech linear algebra of 2Θ

The overlap ring has basis x^i and x^i y for integral i, over any base ring.
Left-chart sections have i ≥ 0; after the transition (factor x) from the
right chart they have i ≤ 1 resp. i ≤ -1. Thus the sections span the overlap
and the intersection is exactly the free span of 1, x.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Air
open RankCircuits.EC (Geo)
open Module

variable {A : Type*} [CommRing A] {E : Geo}

/-- Ring of the intersection above x ≠ 0,∞. -/
abbrev Overlap (E : Geo) (A : Type*) [CommRing A] :=
  Localization.Away (x : Air E A false)

namespace Overlap

local notation "O" => Overlap E A
local notation "L" => Air E A false
local notation "R" => Air E A true

abbrev left : Air E A false →+* Overlap E A := algebraMap _ _

def X : (Overlap E A)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (x : Air E A false) (S := Overlap E A)).unit

local notation "X₀" => X (E := E) (A := A)

lemma coe_X : (X₀ : O) = left x := rfl

lemma left_injective : Function.Injective (left (E := E) (A := A)) := by
  refine IsLocalization.injective _ (M := Submonoid.powers (x : L)) ?_
  rintro _ ⟨n, rfl⟩
  exact isRegular_iff_mem_nonZeroDivisors.mp (regular_x.pow n)

lemma left_algebraMap (a : A) :
    left (algebraMap A L a) = algebraMap A O a :=
  (IsScalarTower.algebraMap_apply A L O a).symm

lemma left_smul (a : A) (s : L) : left (a • s) = a • left s := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, left_algebraMap]

def mon (i : ℤ × Bool) : O :=
  (↑(X₀^i.1) : O) * left y ^ i.2.toNat

lemma left_basis (n : ℕ) (j : Bool) :
    left (Air.basis (n,j) : L) = mon (n,j) := by
  rw [basis_apply]
  simp [mon, coe_X]

lemma shift (z n : ℤ) (j : Bool) :
    (↑(X₀^z) : O) * mon (n,j) = mon (z+n,j) := by
  simp only [mon, zpow_add, Units.val_mul, mul_assoc]

lemma mon_span : ⊤ ≤ Submodule.span A (Set.range (mon : _ → O)) := by
  intro t _
  obtain ⟨n,s,hs⟩ := IsLocalization.Away.surj (x : L) t
  have : t = (↑(X₀^(-(n:ℤ))) : O) * left s := by
    rw [show left s = t * ↑(X₀^n) from (by simpa [coe_X] using hs.symm),
        mul_comm t, ← mul_assoc, zpow_neg, zpow_natCast, Units.inv_mul, one_mul]
  rw [this]
  clear hs this
  induction s using mon_induction with
  | mon i j =>
    rw [show x^i * y^j.toNat = (Air.basis (i,j) : L) from (basis_apply (i,j)).symm,
      left_basis, shift]
    exact Submodule.subset_span ⟨_, rfl⟩
  | add a b ha hb =>
    rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
  | smul a b hb =>
    rw [left_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hb

lemma mon_indep : LinearIndependent A (mon : _ → O) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let z : ℤ := s.sup' ⟨i,hi⟩ (fun i => -i.1)
  let f (j : ℤ × Bool) : ℕ × Bool := ((z+j.1).toNat, j.2)
  have hz (j) (hj : j ∈ s) : ((f j).1 : ℤ) = z+j.1 := by
    have h : -j.1 ≤ z := Finset.le_sup' (f := fun j => -j.1) hj
    exact Int.toNat_of_nonneg (by omega)
  have he : (∑ j ∈ s, g j • (Air.basis (f j) : L)) = 0 := by
    apply left_injective
    rw [map_zero, map_sum]
    have he' := congrArg (fun t : O => (↑(X₀^z) : O) * t) hg
    simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at he'
    rw [← he']
    refine Finset.sum_congr rfl ?_
    rintro ⟨j,b⟩ hj
    rw [left_smul, shift, left_basis, hz (j,b) hj]
  have he' := DFunLike.congr_fun (congrArg Air.basis.repr he) (f i)
  simp only [map_sum, map_smul, Basis.repr_self, map_zero,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero,
    Pi.zero_apply] at he'
  rw [Finset.sum_eq_single_of_mem i hi] at he'
  · simpa using he'
  · intro j hj hn
    have : f j ≠ f i := by
      intro h
      apply hn
      refine Prod.ext ?_ (show (f j).2 = (f i).2 from congrArg Prod.snd h)
      exact add_left_cancel ((hz j hj).symm.trans (by rw [h, hz i hi]))
    rw [ite_eq_right this, smul_zero]

def basis : Basis (ℤ × Bool) A O := Basis.mk mon_indep mon_span

lemma basis_mon (i : ℤ × Bool) : basis i = (mon i : O) :=
  Basis.mk_apply _ _ _

lemma coeff_mon (i j : ℤ × Bool) :
    basis.repr (mon i : O) j = if i = j then 1 else 0 := by
  rw [← basis_mon, Basis.repr_self, Finsupp.single_apply]

def u : O := ↑(X₀⁻¹)
def v : O := u^2 * left y

lemma eq_right : (v : O)^2 = curve E true u := by
  have h : (u : O) * left x = 1 := Units.inv_mul X₀
  rw [v, mul_pow, ← map_pow, equation, map_curve]
  simp only [curve]
  linear_combination
    (u * ((u * left x)^2 + u * left x + 1) + (E.a : O)*u^3) * h

/-- Restriction from the right chart, sending its coordinates to `1/x, y/x²`. -/
def right : R →+* O :=
  Air.eval (algebraMap A O) u v eq_right

lemma right_algebraMap (a : A) : right (algebraMap A R a) = algebraMap A _ a :=
  eval_algebraMap ..

lemma right_x : right (x : R) = u := eval_x ..
lemma right_y : right (y : R) = v := eval_y ..

lemma right_smul (a : A) (s : R) : right (a • s) = a • right s := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, right_algebraMap]

lemma right_basis (n : ℕ) (j : Bool) :
    right (Air.basis (n,j) : R) = mon (-(n:ℤ)-2*j.toNat,j) := by
  rw [Air.basis_apply, map_mul, map_pow, map_pow, right_x, right_y]
  cases j <;> simp [mon, v, u, sub_eq_add_neg, zpow_add, ← inv_pow, mul_assoc]

lemma right_basis_trans (n : ℕ) (j : Bool) :
    left x * right (Air.basis (n,j) : R) = mon (1-2*j.toNat-n,j) := by
  rw [right_basis, show (left x : O) = ↑(X₀^(1:ℤ)) by simp [coe_X], shift,
    show 1 + (-(n:ℤ)-2*j.toNat) = 1-2*(j.toNat:ℤ)-n by ring]

lemma coeff_left_vanish (s : L) (n : ℤ) (j : Bool) (hn : n < 0) :
    basis.repr (left s) (n,j) = 0 := by
  induction s using mon_induction with
  | mon m b =>
    rw [show x^m * y^b.toNat = (Air.basis (m,b) : L) from (Air.basis_apply (m,b)).symm,
      left_basis, coeff_mon, ite_eq_right]
    intro h
    have : (m:ℤ) = n := (Prod.mk.inj h).1
    omega
  | add a b ha hb =>
    rw [map_add, map_add, Finsupp.add_apply, ha, hb, add_zero]
  | smul a b hb =>
    rw [left_smul, map_smul, Finsupp.smul_apply, hb, smul_zero]

lemma coeff_right_vanish (s : R) (n : ℤ) (j : Bool) (hn : 1-2*j.toNat < n) :
    basis.repr (left x * right s) (n,j) = 0 := by
  induction s using mon_induction with
  | mon m b =>
    rw [show x^m * y^b.toNat = (Air.basis (m,b) : R) from (Air.basis_apply (m,b)).symm,
      right_basis_trans, coeff_mon, ite_eq_right]
    intro h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    omega
  | add a b ha hb =>
    rw [map_add, mul_add, map_add, Finsupp.add_apply, ha, hb, add_zero]
  | smul a b hb =>
    rw [right_smul, mul_smul_comm, map_smul, Finsupp.smul_apply, hb, smul_zero]

lemma coeff_right (s : R) (n : ℕ) (j : Bool) :
    basis.repr (right s) (-(n:ℤ)-2*j.toNat,j) = Air.basis.repr s (n,j) := by
  induction s using mon_induction with
  | mon m b =>
    rw [show x^m * y^b.toNat = (Air.basis (m,b) : R) from (Air.basis_apply (m,b)).symm,
      right_basis, coeff_mon, Basis.repr_self, Finsupp.single_apply]
    by_cases h : (m,b) = (n,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro e
      obtain ⟨e,rfl⟩ := Prod.mk.inj e
      apply h; congr 1; omega
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | smul a b hb =>
    rw [right_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hb]

lemma right_injective : Function.Injective (right : R →+* O) := by
  intro s t h
  apply Air.basis.repr.injective
  ext ⟨n,j⟩
  rw [← coeff_right, ← coeff_right, h]

lemma two_coker (t : O) : ∃ (a : L) (b : R), left a - left x * right b = t := by
  refine Submodule.span_induction
    (p := fun t _ => ∃ (a : L) (b : R), left a - left x * right b = t)
    ?_ ?_ ?_ ?_ (mon_span (show t ∈ (⊤ : Submodule A O) from trivial))
  · rintro _ ⟨⟨n,j⟩,rfl⟩
    by_cases hn : 0 ≤ n
    · exact ⟨Air.basis (n.toNat,j), 0,
        by rw [map_zero, mul_zero, sub_zero, left_basis, Int.toNat_of_nonneg hn]⟩
    let m := (1-2*(j.toNat:ℤ)-n).toNat
    have hm : 1-2*(j.toNat:ℤ)-m = n := by
      have hj : j.toNat ≤ 1 := by cases j <;> decide
      dsimp [m]
      omega
    exact ⟨0, -Air.basis (m,j),
      by rw [map_zero, map_neg, mul_neg, right_basis_trans, hm, zero_sub, neg_neg]⟩
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c, b+d, by rw [map_add, map_add, mul_add]; abel⟩
  · rintro k _ _ ⟨a,b,rfl⟩
    exact ⟨k • a, k • b, by rw [left_smul, right_smul, smul_sub, mul_smul_comm]⟩

lemma two_patch (a b : A) :
    left (a • (1:L) + b • x) = left x * right (a • x + b • (1:R)) := by
  have h : left x * right (x:R) = 1 := by rw [right_x]; exact Units.mul_inv X₀
  rw [map_add, map_add, left_smul, left_smul, right_smul, right_smul, map_one, map_one,
    mul_add, mul_smul_comm, mul_smul_comm, h, mul_one]

lemma two_coeff (a b : A) (i : ℤ × Bool) :
    basis.repr (left (a • (1:L) + b • x)) i =
    a • (if (0, false) = i then 1 else (0:A)) + b • (if (1, false) = i then 1 else (0:A)) := by
  have h : left (1:L) = mon (0,false) := by simp [mon]
  have k : left (x:L) = mon (1,false) := by simp [mon, coe_X]
  rw [map_add, left_smul, left_smul, h, k, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, coeff_mon, coeff_mon]

lemma two_indep {a b : A} (h : a • (1:L) + b • x = 0) : a = 0 ∧ b = 0 := by
  constructor
  · simpa [h] using (two_coeff (E := E) a b (0,false)).symm
  · simpa [h] using (two_coeff (E := E) a b (1,false)).symm

lemma two_ker (s : L) (t : R) (h : left s = left x * right t) :
    ∃ a b : A, a • 1 + b • x = s ∧ a • x + b • 1 = t := by
  let a := basis.repr (left s) (0,false)
  let b := basis.repr (left s) (1,false)
  have hs : a • 1 + b • x = s := by
    apply left_injective
    apply basis.repr.injective
    rw [Finsupp.ext_iff]
    rintro ⟨n,j⟩
    rw [two_coeff]
    by_cases hz : ((0:ℤ),false) = (n,j)
    · rw [← hz]
      simp [a]
    by_cases ho : ((1:ℤ),false) = (n,j)
    · rw [← ho]
      simp [b]
    rw [ite_eq_right hz, ite_eq_right ho, smul_zero, smul_zero, add_zero]
    by_cases hn : n < 0
    · rw [coeff_left_vanish _ _ _ hn]
    · rw [h, coeff_right_vanish]
      cases j <;> simp at hz ho ⊢ <;> omega
  refine ⟨a, b, hs, right_injective ?_⟩
  apply (X₀).mul_right_inj.mp
  rw [coe_X, ← two_patch, hs, h]

end Overlap

section Domain
open Polynomial

variable [IsDomain A]

lemma natDegree_curve : natDegree (curve E false (X : A[X])) = 3 := by
  suffices natDegree (X^3 + C (E.a : A)*X + C (E.b : A)) = 3 by simpa [curve] using this
  compute_degree!

lemma nonsquare_left {p q : A[X]} (h : p^2 = curve E false X * q^2) :
    p = 0 ∧ q = 0 := by
  have hc : curve E false (X : A[X]) ≠ 0 := by
    intro hz
    have hh := natDegree_curve (E := E) (A := A)
    rw [hz, natDegree_zero] at hh
    contradiction
  by_cases hq : q = 0
  · rw [hq] at h
    exact ⟨by simpa using h, hq⟩
  have hh := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul hc (pow_ne_zero _ hq),
      natDegree_curve, natDegree_pow] at hh
  omega

private lemma domain_left : IsDomain (Air E A false) := by
  let N (s : Air E A false) : A[X] := s.re^2 - curve E false X * s.im^2
  have h (s : Air E A false) (hs : N s = 0) : s = 0 := by
    obtain ⟨hr, hi⟩ := nonsquare_left (sub_eq_zero.mp hs)
    exact Air.ext hr hi
  have : NoZeroDivisors (Air E A false) :=
    ⟨fun {s t} hst => by
      have he : N s * N t = N (s*t) := by
        dsimp only [N]; rw [re_mul, im_mul]; ring
      rw [hst, show N 0 = 0 by simp [N]] at he
      exact (mul_eq_zero.mp he).imp (h s) (h t)⟩
  exact NoZeroDivisors.to_isDomain _

lemma Overlap.domain : IsDomain (Overlap E A) := by
  let : IsDomain (Air E A false) := domain_left
  refine IsLocalization.isDomain_of_le_nonZeroDivisors _
    (M := Submonoid.powers (x : Air E A false)) ?_
  rintro _ ⟨n,rfl⟩
  exact isRegular_iff_mem_nonZeroDivisors.mp (regular_x.pow n)

instance {r : Bool} : IsDomain (Air E A r) := by
  cases r
  · exact domain_left
  · let : IsDomain (Overlap E A) := Overlap.domain
    exact Function.Injective.isDomain Overlap.right Overlap.right_injective

end Domain

end OAI.NumberTheory.BSD.AG.Air
