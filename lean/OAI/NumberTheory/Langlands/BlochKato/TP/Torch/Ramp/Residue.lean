module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Poly

/-!
# Reblocking by exponents modulo m
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Polynomial

variable {K : Type*} [Field K] {p q : K[X]} {d k l : ℕ} {x y : K}

variable {m : ℕ}

theorem exists_res (r : Fin m) (p : K[X]) :
    ∃ q : K[X], ∀ n, q.coeff n = p.coeff (r + m*n) := by
  refine ⟨pack (p.natDegree+1) (fun n => p.coeff (r + m*n)), fun n => ?_⟩
  rw [coeff_pack]
  split
  · rfl
  · have le := Nat.mul_le_mul_right n (show 1 ≤ m from r.pos)
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def res (r : Fin m) : K[X] →+ K[X] where
  toFun p := (exists_res r p).choose
  map_zero' := by ext; rw [(exists_res _ _).choose_spec]; simp
  map_add' p q := by
    ext
    rw [(exists_res _ _).choose_spec, coeff_add, coeff_add, (exists_res _ _).choose_spec,
      (exists_res _ _).choose_spec]

@[simp]
theorem coeff_res (r : Fin m) (p : K[X]) (n) :
    (res r p).coeff n = p.coeff (r + m*n) :=
  (exists_res r p).choose_spec n

theorem res_ext (hm : 0 < m) (h : ∀ r : Fin m, res r p = res r q) : p = q := by
  ext n
  simpa [Nat.mod_add_div] using congrArg (fun z => z.coeff (n/m)) (h ⟨n%m, Nat.mod_lt n hm⟩)

theorem res_lt (r : Fin m) (n d : ℕ) :
    r + m*n < m*d ↔ n < d := by
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge ((Nat.mul_le_mul_left m h').trans (Nat.le_add_left ..))
  · intro h
    have := Nat.mul_le_mul_left m (show n+1 ≤ d from h)
    rw [Nat.mul_add] at this
    omega

theorem res_surjective (hm : 0 < m) (f : Fin m → K[X]) :
    ∃ p, ∀ r, res r p = f r := by
  let d := (Finset.univ.sup (fun r => (f r).natDegree))+1
  let ix n : Fin m := ⟨n%m,Nat.mod_lt n hm⟩
  refine ⟨pack (m*d) (fun n => (f (ix n)).coeff (n/m)), fun r => ?_⟩
  ext n
  simp only [coeff_res, coeff_pack, res_lt, Nat.add_mul_div_left (r : ℕ) n hm,
    Nat.div_eq_of_lt r.isLt, zero_add]
  split
  · rw [show ix (r + m*n) = r from
      Fin.ext ((Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt r.isLt))]
  · rename_i hn
    exact (coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (show (f r).natDegree < d from Nat.lt_add_one_of_le <|
        Finset.le_sup (f := fun r => (f r).natDegree) (Finset.mem_univ r)) (not_lt.mp hn))).symm

theorem res_shift (r : Fin m) (p : K[X]) :
    res r (X^m * p) = X * res r p := by
  ext (_|n)
  · rw [coeff_X_mul_zero, coeff_res, coeff_X_pow_mul', mul_zero, add_zero, ite_eq_right r.isLt.not_ge]
  · rw [coeff_res, coeff_X_mul, coeff_res, mul_add, mul_one, ← add_assoc, coeff_X_pow_mul]

theorem res_factor (r : Fin m) (p : K[X]) (x : K) (k) :
    res r ((X^m-C x)^k * p) = (X-C x)^k * res r p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h (q : K[X]) : res r (C x * q) = C x * res r q := by ext; simp
    rw [pow_succ', mul_assoc, sub_mul, map_sub, res_shift, h, ih, ← sub_mul, ← mul_assoc,
      ← pow_succ']

theorem res_dvd (hm : 0 < m) :
    (X^m-C x)^k ∣ p ↔ ∀ r : Fin m, Vanish x k (res r p) := by
  constructor
  · rintro ⟨q,rfl⟩ r
    exact ⟨_, res_factor ..⟩
  · intro h
    obtain ⟨q,hq⟩ := res_surjective hm (fun r => (h r).choose)
    refine ⟨q,res_ext hm (fun r => ?_)⟩
    rw [res_factor, hq]
    exact (h r).choose_spec

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
