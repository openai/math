module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
## Regular pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {R : Type*} [CommRing R]

lemma reg_of_zero {a : R} (h : ∀ x, a * x = 0 → x = 0) : IsRegular a :=
  have l : IsLeftRegular a := fun _ _ he => sub_eq_zero.mp (h _ (by dsimp at he; rw [mul_sub, he, sub_self]))
  ⟨l, fun _ _ he => l (by dsimp at he ⊢; rw [mul_comm, he, mul_comm])⟩

lemma reg_of_dvd {a b : R} (h : IsRegular a) (d : b ∣ a) : IsRegular b := by
  obtain ⟨_, rfl⟩ := d
  exact h.of_mul_left

lemma dvd_cancel {a x y : R} (h : IsRegular a) (d : a * x ∣ a * y) : x ∣ y := by
  obtain ⟨b, hb⟩ := d
  exact ⟨b, h.left (by dsimp; rw [hb, mul_assoc])⟩

def Separated (a : R) := ∀ x, (∀ n : ℕ, a ^ n ∣ x) → x = 0

lemma separated_of_mem {I : Ideal R} [IsHausdorff I R] {a : R} (ha : a ∈ I) :
    Separated a := by
  intro x hx
  refine IsHausdorff.haus' (I := I) x fun n => ?_
  rw [SModEq.zero]
  change x ∈ I ^ n * ⊤
  rw [Ideal.mul_top]
  obtain ⟨b, rfl⟩ := hx n
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ha n)

structure Pair (a b : R) : Prop where
  fst : IsRegular a
  snd : IsRegular b
  cancel : ∀ {x}, a ∣ b * x → a ∣ x

namespace Pair

variable {a b c : R}

lemma symm (h : Pair a b) : Pair b a := by
  refine ⟨h.snd, h.fst, fun {x} ⟨y, e⟩ => ?_⟩
  obtain ⟨z, rfl⟩ := h.cancel (x := y) (by rw [← e]; exact dvd_mul_right ..)
  exact ⟨z, h.fst.left (by dsimp; rw [e, mul_left_comm])⟩

lemma one_right (ha : IsRegular a) : Pair a 1 :=
  ⟨ha, reg_of_dvd ha (one_dvd _), by simp⟩

lemma mul_right (h : Pair a b) (g : Pair a c) : Pair a (b * c) :=
  ⟨h.fst, h.snd.mul g.snd, fun d => g.cancel (h.cancel (by rwa [← mul_assoc]))⟩

lemma of_dvd_right (h : Pair a b) (d : c ∣ b) : Pair a c :=
  ⟨h.fst, reg_of_dvd h.snd d, fun hc => h.cancel (hc.trans (mul_dvd_mul_right d _))⟩

lemma pow_right (h : Pair a b) (n : ℕ) : Pair a (b ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_right h.fst
  | succ n ih => rw [pow_succ]; exact ih.mul_right h

lemma pow_left (h : Pair a b) (n : ℕ) : Pair (a ^ n) b := (h.symm.pow_right n).symm

lemma mul_dvd (h : Pair a b) {x} (u : a ∣ x) (v : b ∣ x) : a * b ∣ x := by
  obtain ⟨_, rfl⟩ := u
  exact mul_dvd_mul_left _ (h.symm.cancel v)

lemma of_sep (ha : IsRegular a) (sep : Separated a) (h : ∀ x, a ∣ b * x → a ∣ x) :
    Pair a b := by
  refine ⟨ha, reg_of_zero fun x hx => sep _ fun n => ?_, h _⟩
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := h x (by rw [hx]; exact dvd_zero _)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih y (ha.left ?_))
    dsimp; rw [mul_left_comm, hx, mul_zero]

lemma of_mod (h : Pair a b) (sep : Separated a) (u v : R) (e : b = c * u + a * v) :
    Pair a c := by
  apply of_sep h.fst sep
  intro x hx
  apply h.cancel
  rw [e, add_mul, mul_right_comm c]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

end Pair

section Localization

variable (S : Type*) [CommRing S] [Algebra R S] {b : R} [IsLocalization.Away b S]

lemma away_inj (hb : IsRegular b) : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (M := Submonoid.powers b) (fun _ ⟨n, hn⟩ =>
    hn ▸ isRegular_iff_mem_nonZeroDivisors.mp (hb.pow n))

lemma Pair.dvd_of_away {a x} (h : Pair a b)
    (d : algebraMap R S a ∣ algebraMap R S x) : a ∣ x := by
  obtain ⟨u, hu⟩ := d
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj b u
  refine (h.pow_right n).cancel ⟨y, away_inj S h.snd ?_⟩
  rw [mul_comm _ x, map_mul, map_pow, hu, map_mul, ← hy, mul_assoc]

lemma reg_away {a} (ha : IsRegular a) (hb : IsRegular b) :
    IsRegular (algebraMap R S a) := by
  apply reg_of_zero
  intro x hx
  obtain ⟨n, y, e⟩ := IsLocalization.Away.surj b x
  have : y = 0 := ha.left (away_inj S hb (by dsimp; rw [mul_zero, map_zero, map_mul, ← e, ← mul_assoc, hx, zero_mul]))
  exact ((IsLocalization.Away.algebraMap_isUnit b).pow n).mul_right_cancel
    (by rw [e, this, map_zero, zero_mul])

lemma Pair.sep_away {a} (h : Pair a b) (sep : Separated a) :
    Separated (algebraMap R S a) := by
  intro x hx
  obtain ⟨n, y, e⟩ := IsLocalization.Away.surj b x
  have : y = 0 := by
    refine sep _ fun m => (h.pow_left m).dvd_of_away S ?_
    rw [← e, map_pow]
    exact dvd_mul_of_dvd_left (hx m) _
  exact ((IsLocalization.Away.algebraMap_isUnit b).pow n).mul_right_cancel
    (by rw [e, this, map_zero, zero_mul])

end Localization

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
