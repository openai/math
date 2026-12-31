module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Surface
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test.Mask

/-!
## Uniform color-localized congruences

The test's mask closeness improves after taking high Frobenius
powers and passes to general Witt vectors. The improved estimate
still applies to *all powers*, needed in algebraic matching because
there is no uniform bound for the cost of the mask produced.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open TopologicalSpace _root_.WittVector WittVector

variable {R : Type*} [CommRing R]

def Tight (I : Ideal R) (a x : R) := ∀ k : ℕ, a * x ^ k ∈ I ^ k

namespace Tight
variable {I : Ideal R} {a b x y : R}

lemma exact (hx : x ∈ I) (a : R) : Tight I a x :=
  fun _ => Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx _)

lemma mul (hx : Tight I a x) (t : R) : Tight I a (x * t) := by
  intro k; rw [mul_pow, ← mul_assoc]
  exact Ideal.mul_mem_right _ _ (hx k)

lemma add (hx : Tight I a x) (hy : Tight I b y) : Tight I (a * b) (x + y) := by
  intro k; rw [add_pow, Finset.mul_sum]
  refine sum_mem fun i hi => ?_
  have : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_assoc, mul_mul_mul_comm a b]
  apply Ideal.mul_mem_right
  simpa [← pow_add, Nat.add_sub_of_le this] using Ideal.mul_mem_mul (hx i) (hy (k - i))

end Tight

private lemma frob_improve {p : ℕ} (hp : p.Prime) (x y : R) (h : (p : R) ∣ x - y) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ x ^ p ^ k - y ^ p ^ k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ p, pow_mul, pow_mul, ← sub_add_cancel (x ^ p ^ k) (y ^ p ^ k)]
    apply hp.dvd_add_pow_sub_pow_of_dvd
    · refine (pow_dvd_pow _ (show _ ≤ (k + 1) * p from ?_)).trans ?_
      swap
      · rw [pow_mul]; exact pow_dvd_pow_of_dvd ih p
      have := Nat.mul_le_mul_left (k + 1) hp.two_le
      omega
    · rw [pow_succ']; exact mul_dvd_mul_left _ ih

lemma Tight.power_up {p : ℕ} (hp : p.Prime) {I J : Ideal R} {a x y : R}
    (h : Tight I a (x - y)) {H D : ℕ}
    (hpJ : (p : R) ^ H ∈ J) (hd : I ^ (p ^ D) ≤ J) :
    Tight J a (x ^ p ^ (D + H) - y ^ p ^ (D + H)) := by
  let z := (x - y) ^ p ^ D + y ^ p ^ D
  have hv : (p : R) ∣ x ^ p ^ D - z := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp (x - y) y D
    rw [sub_add_cancel] at e
    rw [e, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have hx : Tight J a ((x - y) ^ p ^ D) := fun k => by
    rw [← pow_mul]
    exact Ideal.pow_right_mono hd k (by rw [← pow_mul]; exact h _)
  have hy : Tight J 1 ((x ^ p ^ D) ^ p ^ H - z ^ p ^ H) := Tight.exact
    (J.mem_of_dvd ((pow_dvd_pow _ (Nat.le_succ H)).trans (frob_improve hp _ _ hv H)) hpJ) _
  obtain ⟨t, e⟩ := sub_dvd_pow_sub_pow z (y ^ p ^ D) (p ^ H)
  rw [pow_add, pow_mul, pow_mul, ← sub_add_sub_cancel _ (z ^ p ^ H), e, add_sub_cancel_right, ← one_mul a]
  exact hy.add (hx.mul t)

variable {p : ℕ} [Fact p.Prime] {T : Test p R}

namespace Test

def Token (T : Test p R) (g : Gp p) (a : R) :=
  ∃ U : Clopens (Gp p), g ∈ U ∧ ∃ L : ℕ, T.loc a = T.mask U * T.loc (T.Z ^ L)

abbrev cloud (T : Test p R) := Ideal.span {(p : R), T.Z}

def error (T : Test p R) (g : Gp p) (x : AinfC p) := T.y x - T.x (ga p g x)

namespace Sound

open Langlands

variable (h : T.Sound) (g : Gp p)
include h

lemma token_one : T.Token g 1 := ⟨⊤, trivial, 0, by simp [h.mask_top]⟩

variable {g}

lemma token_mul {a b : R} (ha : T.Token g a) (hb : T.Token g b) : T.Token g (a * b) := by
  obtain ⟨U, u, k, e⟩ := ha
  obtain ⟨V, v, l, f⟩ := hb
  exact ⟨U ⊓ V, ⟨u, v⟩, k + l, by rw [map_mul, e, f, h.mask_inf, pow_add, map_mul, mul_mul_mul_comm]⟩

variable (g)

lemma paid_teich (α : unitBall (Tilt p (Cp p))) :
    ∃ a, T.Token g a ∧ Tight T.cloud a (T.error g (teichmuller p α)) := by
  obtain ⟨β, w, e⟩ : ∃ β : unitBall (Tilt p (Cp p)), β.val = g • α.val ∧
      ga p g (teichmuller p α) = teichmuller p β :=
    ⟨_, by rfl, Ainf.map_teichmuller ..⟩
  obtain ⟨U, hg, L, H⟩ := h.close α β g w
  obtain ⟨a, -, ha⟩ := H 0
  rw [pow_zero, mul_one] at ha
  refine ⟨a, ⟨U, hg, L, ha⟩, fun n => ?_⟩
  rw [error, e]
  obtain ⟨r, hr, er⟩ := H n
  convert hr using 1
  refine h.loc_inj ?_
  rw [map_mul, ha, er, mul_assoc, ← map_mul]

variable {I : ℕ → Ideal R} {H D : ℕ} (hp : ∀ j, (p : R) ^ H ∈ I j)
    (hi : ∀ j, T.cloud ^ (p ^ j * D) ≤ I j)
include hp hi

lemma deep_teich (α : unitBall (Tilt p (Cp p))) :
    ∃ a, T.Token g a ∧ ∀ j : ℕ, Tight (I j) a (T.error g (phi p j (teichmuller p α))) := by
  obtain ⟨β, rfl⟩ : ∃ β, α = β ^ p ^ (D + H) :=
    ⟨_, by rw [← Witt.pfrobEquiv_pow_apply]; exact (RingEquiv.apply_symm_apply _ _).symm⟩
  obtain ⟨a, ha, hb⟩ := h.paid_teich g β
  refine ⟨a, ha, fun j => ?_⟩
  rw [phi, Witt.frob_zpow_teichmuller, zpow_natCast, Witt.pfrobEquiv_pow_apply, ← pow_mul, mul_comm _ (p ^ j),
    ← pow_add, ← add_assoc, map_pow, error, map_pow, map_pow, map_pow]
  refine hb.power_up Fact.out (hp j) ((Ideal.pow_le_pow_right ?_).trans (hi j))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

lemma deep (x : AinfC p) :
    ∃ a, T.Token g a ∧ ∀ j : ℕ, Tight (I j) a (T.error g (phi p j x)) := by
  let P x := ∃ a, T.Token g a ∧ ∀ j : ℕ, Tight (I j) a (T.error g (phi p j x))
  have add {x y} : P x → P y → P (x + y) := by
    rintro ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, h.token_mul ha hb, fun j => ?_⟩
    rw [map_add, error, map_add, map_add, map_add, add_sub_add_comm]
    exact (hx j).add (hy j)
  obtain ⟨u, e⟩ := dvd_sub_sum x H
  rw [sub_eq_iff_eq_add.mp e]
  apply add
  · refine ⟨1, h.token_one g, fun j => ?_⟩
    simp only [map_mul, map_pow, map_natCast, error, ← mul_sub]
    exact Tight.exact (Ideal.mul_mem_right _ _ (hp j)) _
  generalize H = k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨1, h.token_one g, fun _ => Tight.exact (by simp [error]) _⟩
  | succ k ih =>
    rw [Finset.sum_range_succ]; apply add ih
    obtain ⟨a, ha, t⟩ := h.deep_teich g hp hi (x.digit k)
    refine ⟨a, ha, fun j => ?_⟩
    simp only [error, map_mul, map_pow, map_natCast, ← sub_mul]
    exact (t j).mul _

end Sound
end Test
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

