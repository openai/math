module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Pulse

/-! Arithmetic of shifts at square-zero scale and critical point count. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

/-- Factorization q=R·S with R ∣ S; shift by S. -/
structure Tilt (q : ℕ) where
  R : ℕ
  S : ℕ
  mul : R*S = q
  dvd : R ∣ S

namespace Tilt
variable {q : ℕ} (g : Tilt q)

instance [NeZero q] : NeZero g.R := ⟨left_ne_zero_of_mul (by rw [g.mul]; exact NeZero.ne _)⟩

def red : ZMod q →+* ZMod g.R := ZMod.castHom ⟨_, g.mul.symm⟩ _

/-- Phase slope mod R. -/
def slope (N n : ℕ) (t : ZMod q) (a : (ZMod q)ˣ) : ZMod g.R :=
  g.red (n * a⁻¹.val - N*t*a.val)

def critical (N n : ℕ) (t : ZMod q) [NeZero q] : Finset (ZMod q)ˣ :=
  Finset.univ.filter fun a => g.slope N n t a = 0

lemma sq_dvd : q ∣ g.S^2 :=
  (dvd_of_eq g.mul.symm).trans (by rw [sq]; exact mul_dvd_mul g.dvd dvd_rfl)

def tiltUnit (N : ℕ) (u : ℤ) : (ZMod q)ˣ :=
  Units.mkOfMulEqOne (1 + N*g.S*u) (1 - N*g.S*u) (by
    have e : (g.S : ZMod q)^2 = 0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact g.sq_dvd
    linear_combination -(N*u)^2*e)

variable {N n : ℕ} [NeZero q] {t : ZMod q}

private lemma sq_at {a : (ZMod q)ˣ} (ha : a ∈ g.critical N n t) :
    g.red (N*t*a.val^2) = n := by
  have h := (Finset.mem_filter.mp ha).2
  unfold slope at h
  rw [map_sub, sub_eq_zero] at h
  rw [sq, ← mul_assoc, map_mul, ← h, ← map_mul, mul_assoc, Units.inv_mul, mul_one, map_natCast]

private lemma sq_eq (ht : IsUnit t) {a b : (ZMod q)ˣ}
    (ha : a ∈ g.critical N n t) (hb : b ∈ g.critical N n t) :
    ((N*a.val.val : ℕ) : ZMod g.R)^2 = ((N*b.val.val : ℕ) : ZMod g.R)^2 := by
  apply (ht.map g.red).mul_left_cancel
  rw [← map_natCast g.red, ← map_natCast g.red (N*b.val.val), ← map_pow,
    ← map_pow, ← map_mul, ← map_mul]
  simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
  have h (x : ZMod q) : t * (N*x)^2 = N * (N*t*x^2) := by ring
  rw [h,h,map_mul,g.sq_at ha,map_mul g.red _ (_*_),g.sq_at hb]

private lemma split {p : ℤ} (hp : Prime p) (j k : ℕ) {a b : ℤ} (h : p^(j+k) ∣ a*b) :
    p^j ∣ a ∨ p^k ∣ b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rcases prime_pow_succ_dvd_mul hp h with h|⟨b,rfl⟩
    · exact Or.inl ((pow_dvd_pow p (by omega : j ≤ j+(k+1))).trans h)
    rw [mul_left_comm, show p^(j+(k+1)) = p*p^(j+k) from pow_succ' ..,
      mul_dvd_mul_iff_left hp.ne_zero] at h
    rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero]
    exact ih h

omit [NeZero q] in
private lemma close {p : ℕ} (hp : p.Prime) (k : ℕ) (hR : g.R = (p^k)^2)
    {x y : ℕ} (e : (x : ZMod g.R)^2 = y^2) :
    (x : ZMod (p^k)) = y ∨ (x : ZMod (p^k)) = -y := by
  have h : (g.R : ℤ) ∣ ((x:ℤ)-y) * (x+y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination e
  rw [hR,sq, ← pow_add, Nat.cast_pow] at h
  rcases split (Nat.prime_iff_prime_int.mp hp) k k h with hx|hx
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    push_cast at hx
    exact Or.inl (sub_eq_zero.mp hx)
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    push_cast at hx
    exact Or.inr (eq_neg_of_add_eq_zero_left hx)

lemma card_critical [NeZero N] (ht : IsUnit t)
    {p : ℕ} (hp : p.Prime) (k : ℕ) (hR : g.R = (p^k)^2) :
    (g.critical N n t).card * p^k ≤ 2*N*q := by
  let T := p^k
  have hT : 0 < T := pow_pos hp.pos _
  have e : q = T*T*g.S := g.mul.symm.trans (by rw [hR,sq])
  rcases (g.critical N n t).eq_empty_or_nonempty with h0|⟨a,ha⟩
  · simp [h0]
  have hN := NeZero.pos N
  let w (b : (ZMod q)ˣ) := N*b.val.val
  let r (b : (ZMod q)ˣ) : ZMod T := w b
  let s := ({r a, -r a} : Finset _) ×ˢ Finset.range (N*T*g.S)
  have le : (g.critical N n t).card ≤ s.card := by
    refine Finset.card_le_card_of_injOn (fun b => (r b, w b / T)) ?_ ?_
    · intro b hb
      apply Finset.mem_product.mpr
      constructor
      · simp only [Finset.mem_insert,Finset.mem_singleton]
        exact g.close hp k hR (g.sq_eq ht hb ha)
      · apply Finset.mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul hT, show N*T*g.S*T = N*q by linear_combination N*e.symm]
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hN
    · intro b _ c _ he
      obtain ⟨hm,hd⟩ := Prod.mk.inj he
      unfold r at hm
      rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq] at hm
      have hw : w b = w c := by
        conv_lhs => rw [← Nat.mod_add_div (w b) T, hm, hd, Nat.mod_add_div]
      exact Units.ext (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hN hw))
  calc
    _ ≤ s.card * T := Nat.mul_le_mul_right T le
    _ ≤ 2 * (N*T*g.S) * T := by
      unfold s
      rw [Finset.card_product, Finset.card_range]
      gcongr
      exact Finset.card_le_two
    _ = _ := by linear_combination 2*N*e.symm

open Finset

lemma stationary {F : (ZMod q)ˣ → ℂ} [NeZero N] (ht : IsUnit t)
    {p : ℕ} (hp : p.Prime) (k : ℕ) (hR : g.R = (p^k)^2)
    {w : ℕ → ℝ} {B : ℝ} (hs : HasSum w B)
    (expand : ∀ a, ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ w n) ∧
      ∀ u : ℤ, HasSum (fun n => ZMod.stdAddChar ((u : ZMod g.R) * g.slope N n t a) * b n)
        (F (a * g.tiltUnit N u))) :
    ‖(q:ℂ)⁻¹ * ∑ a, F a‖ ≤ 2 * N / (p:ℝ)^k * B := by
  choose b bd hb using expand
  have hv (u : ZMod g.R) : HasSum
      (fun n => ∑ a, ZMod.stdAddChar (u * g.slope N n t a) * b a n) (∑ a, F a) := by
    have ha (a) := hb a u.val
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at ha
    rw [← Equiv.sum_comp (Equiv.mulRight (g.tiltUnit N u.val)) F]
    exact hasSum_sum (fun a _ => ha a)
  have hstat : HasSum (fun n => ∑ a ∈ g.critical N n t, b a n) (∑ a, F a) := by
    have h := (hasSum_sum (s:=univ) (fun u _ => hv u)).mul_left (g.R:ℂ)⁻¹
    rw [sum_const, card_univ,ZMod.card,nsmul_eq_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne _)] at h
    convert! h using 1
    funext n
    rw [sum_comm, mul_sum, critical,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
    split
    · rw [inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne _)]
    · simp
  apply (hstat.mul_left _).norm_le_of_bounded (hs.mul_left _)
  intro i
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun a _ => bd a i))
    (by positivity))
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans (bd 1 i))
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [le_div_iff₀ (by positivity), mul_assoc, inv_mul_le_iff₀ hq, mul_comm (q:ℝ)]
  exact_mod_cast g.card_critical ht hp k hR

end Tilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
