module
public import OAI.NumberTheory.EllipticRank.Apex.Spirit

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Roll
variable {k : ℕ}

def read (x : Bits k) (j : Fin k) : Dig :=
  finFunctionFinEquiv.symm ⟨x.val,x.val_lt⟩ j

lemma sum_read (x : Bits k) :
    ∑ j, ((read x j).val : Bits k) * 2 ^ j.val = x := by
  convert congrArg (fun n : ℕ => (n : Bits k)) (finFunctionFinEquiv_apply
    (finFunctionFinEquiv.symm (⟨x.val,x.val_lt⟩ : Fin (2^k)))).symm using 1
  · push_cast; rfl
  · simp

lemma ext {x y : Bits k} (h : ∀ j, read x j = read y j) : x = y := by
  rw [← sum_read x, ← sum_read y]
  simp_rw [h]

lemma vanish {n : ℕ} (e : k ≤ n) : (2 : Bits k)^n = 0 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff (2^n) (2^k)).mpr (pow_dvd_pow 2 e)

lemma two_dies : (2 : Bits k)^(k-1) + (2 : Bits k)^(k-1) = 0 := by
  rw [← mul_two, ← pow_succ]
  exact vanish (by omega)

lemma cases (x : Dig) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

def lift (_j : Fin k) : Dig →+ Bits k where
  toFun x := (x.val : Bits k) * 2^(k-1)
  map_zero' := by simp
  map_add' x y := by
    rcases cases x with rfl|rfl
    · simp
    rcases cases y with rfl|rfl
    · simp
    change (↑(0:ℕ):Bits k) * _ = (↑(1:ℕ):Bits k) * _ + (↑(1:ℕ):Bits k) * _
    simp [two_dies (k := k)]

lemma inj (j : Fin k) : Function.Injective (lift j) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  rcases cases x with rfl|rfl
  · rfl
  change (↑(1:ℕ):Bits k) * _ = _ at e
  rw [Nat.cast_one, one_mul] at e
  have := j.pos
  have : (2:ℕ)^(k-1) < 2^k := pow_lt_pow_right₀ (by decide) (by omega)
  exact (this.not_ge (Nat.le_of_dvd (by positivity)
    ((ZMod.natCast_eq_zero_iff ..).mp (by push_cast;exact e)))).elim

lemma link (j : Fin k) (x y : Dig) :
    lift j (x*y) = lift j x * y.val := by
  rcases cases y with rfl|rfl
  · simp
  rw [mul_one,show (1:Dig).val=1 from rfl,Nat.cast_one,mul_one]

def scale (j : Fin k) : Bits k := 2^(k-1-j.val)

def low (j : Fin k) (x : Bits k) : Bits k :=
  ∑ i, if i < j then ((read x i).val : Bits k) * 2 ^ i.val * scale j else 0

/-- Shift to move digit `j` to the high bit. Isolate the corresponding
embedded Dig term, plus `low` (which doesn't depend on the bit). -/
lemma peel (j : Fin k) (x : Bits k) :
    scale j * x = low j x + lift j (read x j) := by
  nth_rw 1 [mul_comm, ← sum_read x]

  rw [Finset.sum_mul,low,
    show lift j (read x j) = ∑ i, if i = j then lift j (read x j) else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy i j with l|rfl|l
  · rw [ite_eq_left l,ite_eq_right l.ne,add_zero]
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,zero_add,scale,mul_assoc,
      ← pow_add,show i.val+_ = k-1 by omega]
    rfl
  · rw [ite_eq_right (not_lt.mpr l.le),ite_eq_right l.ne',zero_add,scale,mul_assoc,
      ← pow_add,vanish (by omega),mul_zero]

end Roll
end OAI.NumberTheory.EllipticRank.Apex
