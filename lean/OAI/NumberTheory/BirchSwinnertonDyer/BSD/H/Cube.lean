module
public import Mathlib.NumberTheory.NumberField.Basic

/-! Half-open boxes of integral coordinates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open NumberField

variable {K ι : Type*} [Field K]
variable (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ)

def InCube (x : 𝓞 K) : Prop := ∀ i, b.repr x i ∈ Set.Ico 0 (n:ℤ)

namespace InCube

lemma zero (hn : 0 < n) : InCube b n 0 := fun _ => by simp [hn]

variable {b n}

lemma mono {x} (h : InCube b n x) {m} (hn : n ≤ m) : InCube b m x :=
  fun i => ⟨(h i).1,(h i).2.trans_le (by exact_mod_cast hn)⟩

lemma unique {x y} (hx : InCube b n x) (hy : InCube b n y)
    (h : (n:𝓞 K) ∣ x-y) : x = y := by
  obtain ⟨z,hz⟩ := h
  rw [← nsmul_eq_mul] at hz
  apply b.repr.injective
  ext i
  have hi := congrArg (fun z => b.repr z i) hz
  simp only [map_sub,map_nsmul,Finsupp.sub_apply,Finsupp.smul_apply] at hi
  rw [nsmul_eq_mul] at hi
  have d : (n:ℤ) ∣ b.repr x i - b.repr y i := ⟨_,hi⟩
  rcases hx i with ⟨_,_⟩
  rcases hy i with ⟨_,_⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega))

variable [NumberField K] (b n)

lemma exists_mod (hn : 0 < n) (x : 𝓞 K) :
    ∃ y, InCube b n y ∧ (n:𝓞 K) ∣ x-y := by
  have := Module.Finite.finite_basis b
  let z := b.equivFun.symm (fun i => b.equivFun x i / (n:ℤ))
  refine ⟨x - n • z, fun i => ?_, z, by rw [sub_sub_cancel, nsmul_eq_mul]⟩
  change b.equivFun _ i ∈ _
  rw [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,b.equivFun.apply_symm_apply,
    nsmul_eq_mul,← Int.emod_def]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

def equiv : {x // InCube b n x} ≃ (ι → Fin n) := by
  haveI := Module.Finite.finite_basis b
  exact {
    toFun x i := ⟨(b.equivFun x.val i).toNat,by
      obtain ⟨h₁,h₂⟩ : b.equivFun x.val i ∈ Set.Ico 0 (n:ℤ) := x.prop i
      omega⟩
    invFun y := ⟨b.equivFun.symm (fun i => (y i).val),fun i => by
      change b.equivFun _ i ∈ _
      rw [b.equivFun.apply_symm_apply]
      exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (y i).isLt⟩⟩
    left_inv x := by
      refine Subtype.ext (b.equivFun.injective ?_)
      ext i
      simp only [LinearEquiv.apply_symm_apply]
      exact Int.toNat_of_nonneg (x.prop i).1
    right_inv y := by
      ext
      simp }

lemma finite : {x | InCube b n x}.Finite := by
  have := Module.Finite.finite_basis b
  exact Finite.of_equiv _ (equiv b n).symm

lemma card : Nat.card {x // InCube b n x} = n ^ Module.finrank ℚ K := by
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  rw [Nat.card_congr (equiv b n),Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,
    ← Module.finrank_eq_card_basis b, RingOfIntegers.rank]

variable {n}

lemma bound {κ : Type*} [Finite κ] (f : 𝓞 K →+ κ → ℤ) :
    ∃ C : ℤ, ∀ n x, InCube b n x → ∀ j, |f x j| ≤ C * n := by
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let c j := ∑ i, |f (b i) j|
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, fun n x h j => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self j)) (by omega))
  unfold c
  rw [← b.sum_repr x,map_sum,Finset.sum_apply,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (h i).1]; exact (h i).2.le) (abs_nonneg _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.InCube
