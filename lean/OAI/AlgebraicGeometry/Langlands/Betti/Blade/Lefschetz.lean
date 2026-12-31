module

public import OAI.AlgebraicGeometry.Langlands.Betti.Bruhat
public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Weyl

/-!
Bruhat factorization on standard blades.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
variable {n : ℕ}

def L : Module.End ℂ (Blade n) := LinearMap.mulLeft ℂ (euclid n)
lemma L_apply (a : Blade n) : L a = euclid n * a := rfl

lemma L_pow_apply (i : ℕ) (a : Blade n) : (L^i) a = euclid n ^ i * a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, L_apply, pow_succ', mul_assoc]

def up (t : ℂ) : Module.End ℂ (Blade n) := Bruhat.run n L t

open Bruhat

private def u (n : ℕ) (t : ℂ) : Blade n :=
  ∑ i ∈ Finset.range (n+2), c t i • euclid n ^ i

private lemma up_apply (t) (a : Blade n) : up t a = u n t * a := by
  simp [up, run_apply, L_pow_apply, u, Finset.sum_mul]

lemma up_zero (t) (a : Blade 0) : up t a = a := by
  simp [up_apply, u, Finset.sum_range_succ, euclid]

private lemma c_succ (i : ℕ) (t) :
    c t (i+1) * ((i : ℂ)+1) = t * c t i := by
  have h : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [c, c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
  field_simp

private lemma u_succ (t) :
    u (n+1) t = shift (u n t) + t • (vol 0 * shift (u n t)) := by
  let r := Finset.range (n+1+2)
  have he : shift (u n t) = ∑ i ∈ r, c t i • shift (euclid n ^ i) := by
    dsimp [u, r]
    rw [show n+1+2 = n+2+1 by omega, Finset.sum_range_succ _ (n+2),
      euclid_pow_zero (n := n) (k := n+2) (by omega)]
    simp
  conv_rhs => lhs; rw [he]
  unfold u r
  rw [show n+1+2 = n+2+1 by omega, Finset.sum_range_succ', Finset.sum_range_succ' _ (n+2)]
  simp_rw [euclid_pow_succ, smul_add, smul_smul, c_succ, Finset.sum_add_distrib]
  simp only [pow_zero, map_one, map_sum, map_smul, Finset.mul_sum, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  exact add_right_comm ..

private lemma u_comm (t) (a : Blade n) : u n t * a = a * u n t := by
  rw [u, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Commute (euclid n) a := euclid_mul a
  rw [smul_mul_assoc, mul_smul_comm, (h.pow_left i).eq]

lemma up_put (t) (l : Letter) (a : Blade n) :
    up t (put l a) = put l (up t a) +
      if l = .e then t • put .v (up t a) else 0 := by
  rw [up_apply, put_apply, ← mul_assoc, u_comm, u_succ, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc (slot 0 l) (vol _),
    mul_assoc, mul_assoc (_ * vol _), ← map_mul, ← up_apply, ← put_apply]
  congr 1
  cases l <;> simp [slot, put_apply, dz_vol, db_vol, vol_sq]

lemma up_cancel (t) (a : Blade n) : up t (up (-t) a) = a := by
  induction n with
  | zero => simp [up_zero]
  | succ n ih =>
    induction a using induction_put with
    | add _ _ h g => rw [map_add, map_add, h, g]
    | put l a => cases l <;> simp [up_put, ih]

lemma up_braid (a : Blade n) :
    up 1 (W (up 1 a)) = W (up (-1) (W a)) := by
  induction n with
  | zero => simp [up_zero, W_zero]
  | succ n ih =>
    induction a using induction_put with
    | add _ _ h g => simp only [map_add, h, g]
    | put l a =>
      cases l <;> simp [up_put, W_put, Letter.turn, Letter.sign, ih]
      abel

def gradeZ (n : ℕ) (i : ℤ) := band n fun p q => (p : ℤ) + q = i

lemma W_grade {i} {a : Blade n} (ha : a ∈ gradeZ n i) :
    W a ∈ gradeZ n (2*n-i) :=
  W_band ha (by intros; omega)

lemma Wi_grade {i} {a : Blade n} (ha : a ∈ gradeZ n i) :
    Wi a ∈ gradeZ n (2*n-i) := by
  rw [Wi_apply, flip_eq]
  exact Submodule.smul_mem _ _ (paint_mem_band (W_grade ha) (by intros; assumption))

def action (n : ℕ) : Action n (Blade n) where
  gr := gradeZ n
  proj i := paint fun p q => if (p : ℤ) + q = i then 1 else 0
  spot k i x hx := by
    rw [paint_eq_of_mem_band (r := if i = k then 1 else 0) hx]
    · split <;> simp
    · intro p q he; rw [he]
  ext_gr {A B} h := by
    apply LinearMap.ext
    intro a
    induction a using induction_word with
    | word w => exact h ((w.p : ℤ) + w.q) _ (word_mem_band w rfl)
    | add _ _ ih jh => rw [map_add, map_add, ih, jh]
    | smul _ _ ih => rw [map_smul, map_smul, ih]
  L := L
  W := W
  I := Wi
  raise hx := mul_mem_band (euclid_positive n).mixed hx (by intros; omega)
  turn := W_grade
  back := Wi_grade
  WI := W_Wi
  IW := Wi_W
  cancel := up_cancel
  braid := up_braid

lemma W_pull {F : V n →L[ℂ] V n} (h : cPull F (euclid n) = euclid n) (a) :
    W (cPull F a) = cPull F (W a) := by
  let T := (cPull F).toLinearMap
  refine (action n).turn_commute (T := T) ?_ ?_ a
  · apply LinearMap.ext
    intro x
    change cPull F (euclid n * x) = euclid n * cPull F x
    rw [map_mul, h]
  · intro i x hx
    rw [add_zero]
    change x ∈ gradeZ n i at hx
    exact pull_mem_band hx F

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
