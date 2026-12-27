module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table.Data
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The triangle and T₂ relations
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table

noncomputable def samples (M : ℚ → ℂ) (i : Slot) : ℂ := M (1/((i.val+1 : ℕ) : ℚ))

namespace System

section
variable {A : Type*} [Zero A] [Neg A] [Add A] (w : Slot → A)

/-- Rows indexed to allow kernel-efficient computations. -/
def row (i : ℕ) : A :=
  if i == 0 then token w 8 else
  if i == 1 then token w 1 else
  if i == 2 then token w 2 else
  if i.ble 196 then
    let x := (i-3)+1
    token w x + -link w 1 x
  else if i.ble 390 then
    let x := (i-197)+1
    token w x + -token w (x+1) + -link w x (x+1)
  else
    let n := i-391
    let x := 2*n+1
    let u := n+1
    let v := token w x
    link w x u + token w u + token w (2*x) + link w x 2 + v + v

end


variable {M : ℚ → ℂ} (h : Symbols M)
include h

lemma zero : M 0 = 0 := by
  have e := h.odd 0
  rw [neg_zero] at e
  linear_combination e / 2

lemma integral (a : ℤ) : M a = 0 := by
  simpa [zero h] using h.periodic.int_mul a 0

lemma half : M (1/2) = 0 := by
  have e := h.periodic (-(1/2))
  rw [show -(1/2:ℚ)+1 = 1/2 by norm_num, h.odd] at e
  linear_combination e / 2

local notation "k" => ZMod 389

private lemma edge (a b : ℤ) (c d r : ℕ) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a*d-b*c=1) (hr : (c : k) = r*d) :
    token (samples M) r = M (a/c) - M (b/d) := by
  let t := r%389
  have ht : t < 389 := Nat.mod_lt _ (by decide)
  have key (s : ℤ) (hs : s ≠ 0) (hs' : (s : k) = t) :
      M (1/s) = M (a/c) - M (b/d) := by
    simpa using (h.edge a b c d s hs (by simpa) (by simpa) he
      ((ZMod.intCast_eq_intCast_iff _ _ 389).mp
        (by push_cast; rw [hr, hs', ZMod.natCast_mod]))).symm
  dsimp only [token]
  simp only [beq_iff_eq, Nat.ble_eq]
  split_ifs with ht0 ht'

  · change t = 0 at ht0
    have u := key 389 (by decide) (by rw [ht0]; decide)
    have v := key (-389) (by decide) (by rw [ht0]; decide)
    rw [Int.cast_neg, div_neg, h.odd] at v
    linear_combination (u+v) / 2
  · rw [samples, Fin.val_ofNat, show (t-1)%194 + 1 = t by omega]
    simpa using key t (by omega) (by simp)
  · rw [samples, Fin.val_ofNat, show (388-t)%194 + 1 = 389-t by omega]
    have v := key (-((389-t:ℕ):ℤ)) (by omega)
      (by simp [Nat.cast_sub ht.le, show (389:k) = 0 by decide])
    rwa [Int.cast_neg, div_neg, h.odd, Int.cast_natCast] at v

lemma link_samples (a b : ℤ) (c d : ℕ) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a*d-b*c=1) :
    link (samples M) c d = M (a/c) - M (b/d) := by
  rw [link]
  by_cases hd' : (d : k) = 0
  · -- reversed edge
    have e := edge h (-b) (-a) d c (c * (d%389)^387) hd hc (by linear_combination he)
      (by simp [ZMod.natCast_mod,hd'])
    rwa [Int.cast_neg, Int.cast_neg, neg_div, neg_div, h.odd, h.odd, neg_sub_neg] at e
  · have : Fact (Nat.Prime 389) := ⟨by decide +kernel⟩
    exact edge h a b c d _ hc hd he (by
      push_cast
      rw [ZMod.natCast_mod, mul_assoc, ← pow_succ, ZMod.pow_card_sub_one_eq_one hd', mul_one])

private lemma atomic (x : ℕ) (hx : x ≠ 0) :
    token (samples M) x = M (1/x) := by
  simpa [zero h] using edge h 1 0 x 1 x hx (by decide) (by simp) (by simp)

lemma rows (i : ℕ) : row (samples M) i = if i = 0 then M (1/8) else 0 := by
  unfold row
  simp only [beq_iff_eq]
  split_ifs
  · simpa using atomic h 8 (by decide)
  · rw [atomic h 1 (by decide)]
    simpa using integral h 1
  · rw [atomic h 2 (by decide)]
    simpa using half h
  · set x := i-3+1
    rw [atomic h x (by omega), link_samples h 0 (-1) 1 x (by decide) (by omega) (by omega)]
    simp [neg_div,h.odd,zero h]
  · set x := i-197+1
    rw [atomic h x (by omega), atomic h _ (by omega),
      link_samples h 1 1 x (x+1) (by omega) (by omega) (by omega), Int.cast_one]
    abel
  · set n := i-391
    set x := 2*n+1
    set u := n+1
    have hx : x ≠ 0 := by omega
    rw [atomic h u (by omega), atomic h (2*x) (by omega), atomic h x hx,
      link_samples h 2 1 x u hx (by omega) (by omega),
      link_samples h u 1 x 2 hx (by decide) (by omega)]
    push_cast
    rw [sub_add_cancel, half h,
      show (2:ℚ)/x = 2*(1/x) by ring,
      show (1:ℚ)/(2*x) = 1/x/2 by field_simp,
      show (u:ℚ)/x = (1/x+1)/2 by field_simp; dsimp [u,x]; push_cast; ring]
    linear_combination h.hecke (1/x)

lemma run_samples (a b : ℤ) (i c d : ℕ) (hi : c ≤ i) (hd : d < c)
    (he : a*d-b*c=1) :
    run (samples M) i c d = M (a/c) := by
  induction i generalizing a b c d with
  | zero => omega
  | succ i ih =>
    change (if d == 0 then 0 else link (samples M) c d +
      -run (samples M) i d (c%d)) = _
    simp only [beq_iff_eq]
    split_ifs with hd'
    · simp only [hd', Nat.cast_zero, mul_zero] at he
      have hdiv : (c : ℤ) ∣ 1 := he ▸ dvd_sub (dvd_zero _) (dvd_mul_left _ _)
      obtain rfl : c = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast hdiv)
      simp [integral h]
    · have next : -b * ((c%d:ℕ):ℤ) - (b*((c/d:ℕ):ℤ)-a)*d = 1 := by
        have eq := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div c d)
        simp only [Nat.cast_add, Nat.cast_mul] at eq
        linear_combination he - b * eq
      rw [link_samples h a b c d (by omega) hd' he,
          ih (-b) _ d (c%d) (by omega) (Nat.mod_lt _ (by omega)) next,
          Int.cast_neg, neg_div, h.odd, neg_neg, sub_add_cancel]

end System
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table
