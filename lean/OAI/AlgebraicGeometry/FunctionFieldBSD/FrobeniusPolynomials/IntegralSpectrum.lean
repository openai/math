module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Rat
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.SpectralAux
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Roots are units on ℓ-adic cohomology

A left eigenvector is bounded on the lattice image and attains a maximum.
Iterate an endomorphism until it acts as identity mod ℓ.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open Module Function OAI.NumberTheory.Transcendence Deep

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : ATower ℓ}

local notation "L" => PadicAlgCl ℓ


private lemma max_norm {V : Type*} [AddCommGroup V] [Module ℤ_[ℓ] V]
    [Module.Finite ℤ_[ℓ] V] (f : V →ₗ[ℤ_[ℓ]] L) :
    ∃ x, ∀ y, ‖f y‖ ≤ ‖f x‖ := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := V)
  obtain ⟨x,_,hx⟩ := (insert (0 : V) s).exists_max_image (fun x => ‖f x‖)
    (Finset.insert_nonempty ..)
  refine ⟨x,fun y => ?_⟩
  have hy : y ∈ Submodule.span ℤ_[ℓ] (s : Set V) := hs.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact hx _ (Finset.mem_insert_of_mem hy)
  | zero => simp
  | add _ _ _ _ h g =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h g)
  | smul a _ _ h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul ℚ_[ℓ], norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans h

@[expose] public def PeriodicUnit (z : L) : Prop :=
  (∀ n : ℕ, ‖1 - z^n‖ ≤ 1) ∧ ∃ n : ℕ, 0 < n ∧ ‖1 - z^n‖ < 1

public lemma periodic_unit [Finite (A 1)] [Module.Finite ℚ_[ℓ] A.Rat]
    (f : A.Hom A) (hf : Bijective (f.f 1)) (hA : A.Strict)
    {z : L} (hz : (f.rat.charpoly.map (algebraMap _ L)).IsRoot z) : PeriodicUnit z := by
  have := hA.finite
  obtain ⟨u,⟨y,hy⟩,hu⟩ := Spectral.left hz
  let v := u.restrictScalars ℤ_[ℓ] ∘ₗ A.toRat
  obtain ⟨x,hx⟩ := max_norm v
  have hpos : 0 < ‖v x‖ := by
    obtain ⟨r,y,rfl⟩ := A.exists_smul_toRat y
    rw [map_smul, smul_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (show v y ≠ 0 from hy.2)).trans_le (hx y)
  let σ : Equiv.Perm (A 1) := Equiv.ofBijective _ hf
  have aux (n : ℕ) : ∃ y : A.Lim, v y = z^n * v x ∧ y 1 = (σ ^ n) (x 1) := by
    induction n with
    | zero => exact ⟨x,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨y,h1,h2⟩ := ih
      refine ⟨f.lim y, ?_, ?_⟩
      · rw [pow_succ',mul_assoc, ← h1]
        change u (A.toRat _) = _
        rw [← ATower.Hom.rat_toRat, hu]
        rfl
      · rw [pow_succ', Equiv.Perm.mul_apply,← h2]
        rfl
  constructor
  · intro n
    obtain ⟨y,h1,_⟩ := aux n
    rw [← mul_le_mul_iff_left₀ hpos,← norm_mul,sub_mul,one_mul,
      ← h1,← map_sub,one_mul]
    exact hx _
  · refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    obtain ⟨y,h1,h2⟩ := aux (orderOf σ)
    obtain ⟨b,hb⟩ := hA 1 (x-y) (by rw [ATower.Lim.sub_apply,h2,pow_orderOf_eq_one]; exact sub_self _)
    rw [← mul_lt_mul_iff_left₀ hpos, ← norm_mul,sub_mul,one_mul,
      ← h1, ← map_sub, ← hb, pow_one, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], norm_smul]
    exact (mul_le_mul_of_nonneg_left (hx b) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right Padic.norm_p_lt_one hpos)

private noncomputable def factors (s : Multiset L) (n : ℕ) := (s.map fun z => 1 - z^n).prod

private lemma factors_le (s : Multiset L) (hs : ∀ z ∈ s, PeriodicUnit z) (n : ℕ) :
    ‖factors s n‖ ≤ 1 := by
  unfold factors
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨hz,hs⟩ := Multiset.forall_mem_cons.mp hs
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact (mul_le_mul_of_nonneg_right (hz.1 n) (norm_nonneg _)).trans
      (by simpa only [one_mul] using ih hs)

public lemma no_extras {s t : Multiset L} (h : s ≤ t) (ht : ∀ z ∈ t, PeriodicUnit z)
    (cmp : ∀ n : ℕ, 0 < n →
      (t.map fun z => 1 - z^n).prod ≠ 0 ∧
        ‖(s.map fun z => 1 - z^n).prod‖ ≤ ‖(t.map fun z => 1 - z^n).prod‖) : s = t := by
  obtain ⟨w,rfl⟩ := Multiset.le_iff_exists_add.mp h
  induction w using Multiset.induction_on with
  | empty => rw [add_zero]
  | cons z w _ =>
    have hz := ht z (by simp)
    obtain ⟨n,hn,e⟩ := hz.2
    have hlt : ‖(1-z^n) * factors w n‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (factors_le w (fun x hx => ht _ (by simp [hx])) n)).trans_lt e
    specialize cmp n hn
    rw [Multiset.map_add,Multiset.prod_add,Multiset.map_cons,Multiset.prod_cons,norm_mul] at cmp
    exact (cmp.2.not_gt (mul_lt_of_lt_one_right
      (norm_pos_iff.mpr (left_ne_zero_of_mul cmp.1)) hlt)).elim

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
