module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.IsPoly.Poly
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
Polynomial interpolation of quasi-unipotent monodromy.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Matrix ι ι ℂ} {e : ℕ}

lemma nil_index_power {R : Type*} [Ring R] {x : R} {d : ℕ}
    (h : (x - 1) ^ d = 0) (n : ℕ) : (x ^ n - 1) ^ d = 0 := by
  have hc : Commute (x - 1) (∑ i ∈ Finset.range n, x ^ i) :=
    (mul_geom_sum x n).trans (geom_sum_mul x n).symm
  rw [← mul_geom_sum, hc.mul_pow, h, zero_mul]

lemma UnipTurn.pos (he : UnipTurn M e) : 0 < e := he.1
lemma UnipTurn.quasi (he : UnipTurn M e) : Quasi M := ⟨e,he⟩

lemma UnipTurn.multiple (he : UnipTurn M e) {e' : ℕ} (he' : 0 < e') (h : e ∣ e') :
    UnipTurn M e' := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨d,hd⟩ := he.2
  exact ⟨he', d, by rw [pow_mul]; exact nil_index_power hd k⟩

/-- Binomial interpolation of powers of `x`, assuming `(x - 1)^d = 0`. -/
@[expose] def binTwist {R : Type*} [Ring R] [Algebra ℂ R] (d : ℕ) (x : R) (z : ℂ) : R :=
  ∑ i ∈ Finset.range d, ((descPochhammer ℂ i).eval z / i.factorial) • (x - 1) ^ i

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

lemma binTwist_poly (d : ℕ) (x : R) : IsPoly (binTwist d x) :=
  IsPoly.sum _ fun _ _ => ((IsPoly.polynomial _).div_const _).smul (IsPoly.const _)

lemma binTwist_nat {x : R} {d : ℕ} (h : (x - 1) ^ d = 0) (n : ℕ) :
    binTwist d x n = x ^ n := by
  have hp := (Commute.one_right (x - 1)).add_pow n
  rw [sub_add_cancel] at hp
  simp only [binTwist, hp, ← Nat.cast_choose_eq_descPochhammer_div, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul', one_pow, mul_one]
  rcases le_total d (n+1) with hd|hd
  · apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) h, zero_mul]
  · symm; apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (le_of_not_gt (mt Finset.mem_range.mpr hi))]

end

/-- The interpolation condition on one step size. -/
@[expose] def Fits (M : Matrix ι ι ℂ) (e : ℕ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  IsPoly f ∧ ∀ n : ℕ, f (e * n) = M ^ (e * n)

lemma fits_binTwist {d : ℕ} (he : 0 < e) (hd : (M ^ e - 1) ^ d = 0) :
    Fits M e (fun z => binTwist d (M ^ e) (z / e)) := by
  refine ⟨(binTwist_poly ..).comp (IsPoly.id.div_const _), fun n => ?_⟩
  dsimp
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast he.ne'), binTwist_nat hd, pow_mul]

lemma UnipTurn.exists_fits (he : UnipTurn M e) : ∃ f, Fits M e f := by
  obtain ⟨d,hd⟩ := he.2
  exact ⟨_, fits_binTwist he.pos hd⟩

lemma Fits.multiple {f : ℂ → Matrix ι ι ℂ} (hf : Fits M e f)
    {e' : ℕ} (h : e ∣ e') : Fits M e' f := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨hf.1,fun n => ?_⟩
  simpa [mul_assoc] using hf.2 (k * n)

lemma Fits.unique {f g : ℂ → Matrix ι ι ℂ} {e' : ℕ}
    (hf : Fits M e f) (hg : Fits M e' g)
    (he : 0 < e) (he' : 0 < e') : f = g := by
  refine funext <| hf.1.unique_steps hg.1 (Nat.mul_pos he he') (fun n => ?_)
  rw [(hf.multiple (dvd_mul_right ..)).2, (hg.multiple (dvd_mul_left ..)).2]

lemma Quasi.spec (h : Quasi M) :
    IsPoly (twist M) ∧ ∀ e, UnipTurn M e → ∀ n : ℕ, twist M (e * n) = M ^ (e * n) := by
  apply Classical.epsilon_spec (p := fun T =>
    IsPoly T ∧ ∀ e, UnipTurn M e → ∀ n : ℕ, T (e * n) = M ^ (e * n))
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := he.exists_fits
  refine ⟨f,hf.1,fun e' he' => ?_⟩
  obtain ⟨g,hg⟩ := he'.exists_fits
  rw [hf.unique hg he.pos he'.pos]
  exact hg.2

lemma Quasi.poly (h : Quasi M) : IsPoly (twist M) := h.spec.1

lemma UnipTurn.step (he : UnipTurn M e) (n : ℕ) :
    twist M (e * n) = M ^ (e * n) :=
  he.quasi.spec.2 e he n

lemma UnipTurn.turn (he : UnipTurn M e) :
    twist M e = M ^ e := by simpa using he.step 1

lemma Quasi.twist_zero (h : Quasi M) : twist M 0 = 1 := by
  obtain ⟨e,he⟩ := h
  simpa using he.step 0

lemma twist_binTwist {d : ℕ} (he : 0 < e) (hd : (M ^ e - 1) ^ d = 0) (z : ℂ) :
    twist M z = binTwist d (M ^ e) (z / e) := by
  have h : UnipTurn M e := ⟨he,d,hd⟩
  exact congrFun ((fits_binTwist he hd).unique ⟨h.quasi.poly, h.step⟩ he he).symm z

namespace Quasi
variable (h : Quasi M)
include h

lemma twist_add (z z' : ℂ) : twist M (z + z') = twist M z * twist M z' := by
  obtain ⟨e,he⟩ := h
  have hp := he.quasi.poly
  refine (hp.comp (IsPoly.id.add (IsPoly.const z'))).unique_steps
    (hp.mul (IsPoly.const _)) he.pos (fun n => ?_) z
  refine (hp.comp ((IsPoly.const _).add IsPoly.id)).unique_steps
    ((IsPoly.const _).mul hp) he.pos (fun m => ?_) z'
  rw [he.step, he.step, ← pow_add, ← Nat.left_distrib]
  simpa only [Nat.cast_add, mul_add] using he.step (n+m)

lemma twist_commute (z z' : ℂ) : Commute (twist M z) (twist M z') := by
  unfold Commute SemiconjBy
  rw [← h.twist_add, ← h.twist_add, add_comm]

lemma twist_unit (z : ℂ) : IsUnit (twist M z) :=
  IsUnit.of_mul_eq_one (twist M (-z)) (by rw [← h.twist_add, add_neg_cancel, h.twist_zero])

lemma twist_neg (z : ℂ) : twist M (-z) = (twist M z)⁻¹ :=
  ((twist M z).inv_eq_right_inv (by rw [← h.twist_add, add_neg_cancel, h.twist_zero])).symm

lemma unit : IsUnit M := by
  obtain ⟨e,he⟩ := h
  rw [← isUnit_pow_iff he.pos.ne', ← he.turn]
  exact he.quasi.twist_unit _

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {N : Matrix κ κ ℂ}

lemma common_turn (hN : Quasi N) : ∃ e, UnipTurn M e ∧ UnipTurn N e := by
  obtain ⟨e,he⟩ := h
  obtain ⟨e',he'⟩ := hN
  have hp := Nat.mul_pos he.pos he'.pos
  exact ⟨_,he.multiple hp (dvd_mul_right ..),he'.multiple hp (dvd_mul_left ..)⟩

lemma intertwine (hN : Quasi N) {L : Matrix κ ι ℂ} (hL : L * M = N * L) (z : ℂ) :
    L * twist M z = twist N z * L := by
  have hp (n : ℕ) : L * M ^ n = N ^ n * L := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hL, ← Matrix.mul_assoc]
  obtain ⟨e,he,he'⟩ := h.common_turn hN
  refine ((IsPoly.const L).mat_mul h.poly).unique_steps (hN.poly.mat_mul (IsPoly.const _))
    he.pos (fun n => ?_) z
  rw [he.step,he'.step,hp]

lemma commute (z : ℂ) : Commute M (twist M z) :=
  h.intertwine h rfl z

lemma fixed {x : ι → ℂ} (hx : M *ᵥ x = x) (z : ℂ) :
    twist M z *ᵥ x = x := by
  have hp (n : ℕ) : M ^ n *ᵥ x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hx, ih]
  obtain ⟨e,he⟩ := h
  refine (he.quasi.poly.mulVec (IsPoly.const x)).unique_steps (IsPoly.const _) he.pos
    (fun n => ?_) z
  rw [he.step,hp]

lemma stable {U : Submodule ℂ (ι → ℂ)} (hU : ∀ v ∈ U, M *ᵥ v ∈ U)
    (z : ℂ) (x : ι → ℂ) (hx : x ∈ U) :
    twist M z *ᵥ x ∈ U := by
  have hp (n : ℕ) : M ^ n *ᵥ x ∈ U := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact hU _ ih
  obtain ⟨e,he⟩ := h
  refine (he.quasi.poly.mulVec (IsPoly.const x)).mem_steps U he.pos (fun n => ?_) z
  rw [he.step]
  exact hp _

lemma pairing {B : Matrix ι ι ℂ} (hB : Mᵀ * B * M = B) (z : ℂ) :
    (twist M z)ᵀ * B * twist M z = B := by
  have hp (n : ℕ) : (M ^ n)ᵀ * B * M ^ n = B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, transpose_mul]
      calc
        _ = Mᵀ * ((M ^ n)ᵀ * B * M ^ n) * M := by simp [mul_assoc]
        _ = B := by rw [ih,hB]
  obtain ⟨e,he⟩ := h
  have H := he.quasi.poly
  refine ((H.transpose.mul (IsPoly.const B)).mul H).unique_steps (IsPoly.const _)
    he.pos (fun n => ?_) z
  rw [he.step,hp]

lemma fixed_linear {V : Type*} [AddCommGroup V] [Module ℂ V]
    {l : (ι → ℂ) →ₗ[ℂ] V} (hl : ∀ v, l (M *ᵥ v) = l v)
    (z : ℂ) (v : ι → ℂ) :
    l (twist M z *ᵥ v) = l v := by
  have hp (n : ℕ) : l (M ^ n *ᵥ v) = l v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, hl, ih]
  obtain ⟨e,he⟩ := h
  refine ((he.quasi.poly.mulVec (IsPoly.const v)).linear l).unique_steps
    (IsPoly.const (l v)) he.pos (fun n => ?_) z
  rw [he.step,hp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Quasi
