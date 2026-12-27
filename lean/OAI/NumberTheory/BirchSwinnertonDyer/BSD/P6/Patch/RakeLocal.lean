module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Guard

/-!
Conjugating the Frobenius relations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


variable {R M H : Type} [CommRing R] [Group H] [AddCommGroup M] [Module R M]
variable {σ : RepMat H ι R} {z : H → ι → M} {t f : H} {a : R}

lemma det_conj (σ : RepMat H ι R) (u f : H) :
    (1 - σ (MulAut.conj u f)).det = (1 - σ f).det := by
  rw [MulAut.conj_apply, map_mul, Matrix.det_one_sub_mul_comm, ← map_mul]
  simp

lemma scalar_conj (ht : σ t = a • 1) (u) : σ (MulAut.conj u t) = a • 1 := by
  rw [MulAut.conj_apply, map_mul, map_mul, ht, mul_smul_comm, smul_mul_assoc, mul_one,
    ← map_mul, mul_inv_cancel, map_one]

lemma Law.conj_eq (h : Law σ z) {s t} (e : z s = z t) (r : σ s = σ t) (u) :
    z (MulAut.conj u s) = z (MulAut.conj u t) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, h, h u s, map_mul, e, r, h _ _, h u t, map_mul]

lemma Law.conj_local (h : Law σ z) (ht : σ t = a • 1) (n : ℕ) (hn : a^n = a)
    (he : z (f*t) = z (t^n*f)) (u) :
    let T := MulAut.conj u t
    let F := MulAut.conj u f
    z (F*T) = z (T^n*F) := by
  dsimp only
  rw [← map_pow, ← map_mul, ← map_mul]
  refine h.conj_eq he ?_ u
  rw [map_mul, map_mul, map_pow, ht, smul_pow, one_pow, hn, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]

lemma Law.pow_eq (h : Law σ z) (ht : σ t = a • 1) (n : ℕ) (hn : a^n = a)
    {v} (hz : z t = (a - 1) • v) : z (t^n) = z t := by
  suffices s : ∀ m : ℕ, z (t^m) = (a^m - 1) • v by rw [s, hn, hz]
  intro m
  induction m with
  | zero => simp [h.one]
  | succ m ih =>
    rw [pow_succ,h,ih,hz,map_pow,ht,smul_pow,one_pow,smul_act,one_act,
      ← mul_smul, ← add_smul,pow_succ]
    congr 1
    ring

lemma Law.ft_scalar (h : Law σ z) (ht : σ t = a • 1) (n : ℕ) (hn : a^n = a)
    (he : z (f*t) = z (t^n*f)) (u) (hz : z (MulAut.conj u t ^ n) = z (MulAut.conj u t)) :
    (a - 1) • z (MulAut.conj u f) =
      act (σ (MulAut.conj u f) - 1) (z (MulAut.conj u t)) := by
  have e := h.conj_local ht n hn he u
  dsimp only at e
  rw [h,h _ _,hz,map_pow,scalar_conj ht,smul_pow,one_pow,hn,smul_act,one_act] at e
  rw [sub_smul,one_smul,sub_act,one_act,sub_eq_sub_iff_add_eq_add]
  rw [add_comm, ← e, add_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
