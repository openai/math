module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Tate-normal cards (4 or 5)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

structure TCard where
  r : ℕ
  ok : r = 4 ∨ r = 5

namespace TCard
open WeierstrassCurve

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]

def four : TCard := ⟨4, .inl rfl⟩
def five : TCard := ⟨5, .inr rfl⟩

variable (s : TCard)

lemma pos : 0 < s.r := by rcases s.ok with h|h <;> omega
instance : NeZero s.r := ⟨s.pos.ne'⟩

def c (x : R) : R := if s.r = 4 then 0 else x

def W (x : R) : WeierstrassCurve R := ⟨1-s.c x, -x, -x, 0, 0⟩

def δ (x : R) : R := if s.r = 4 then x^4*(16*x+1) else x^5*(x^2-11*x-1)

def c₄ (x : R) : R :=
  if s.r = 4 then 16*x^2 + 16*x + 1
  else x^4 - 12*x^3 + 14*x^2 + 12*x + 1

lemma Δ_W (x : R) : (s.W x).Δ = s.δ x := by
  simp only [Δ,b₂,b₄,b₆,b₈,W,c,δ]
  split <;> ring

lemma c₄_W (x : R) : (s.W x).c₄ = s.c₄ x := by
  simp only [WeierstrassCurve.c₄,b₂,b₄,W,c,c₄]
  split <;> ring

variable {F : Type} [FunLike F R S] [RingHomClass F R S]

lemma map_c (f : F) (x : R) : f (s.c x) = s.c (f x) := by
  unfold c; split <;> simp

lemma map_δ (f : F) (x : R) : f (s.δ x) = s.δ (f x) := by
  unfold δ; split <;> simp [map_ofNat]

lemma map_c₄ (f : F) (x : R) : f (s.c₄ x) = s.c₄ (f x) := by
  unfold c₄; split <;> simp [map_ofNat]

lemma map_W (f : R →+* S) (x : R) : (s.W x).map f = s.W (f x) := by
  simp [W, map, map_c]

@[simp] lemma isElliptic_W (x : R) :
    (s.W x).IsElliptic ↔ IsUnit (s.δ x) := by rw [isElliptic_iff, Δ_W]

@[simp] lemma δ_zero : s.δ (0 : R) = 0 := by simp [δ]
@[simp] lemma c₄_zero : s.c₄ (0 : R) = 1 := by simp [c₄]

lemma isUnit_of_δ (x : R) (h : IsUnit (s.δ x)) : IsUnit x := by
  unfold δ at h
  split at h <;> rw [pow_succ] at h <;> exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).1).2

/-- No common zero in characteristic prime to `r`. -/
lemma c₄_ne (hr : (s.r : k) ≠ 0) (x : k) (hd : s.δ x = 0) : s.c₄ x ≠ 0 := by
  obtain rfl | hn := eq_or_ne x 0
  · simp
  simp only [δ,c₄] at hd ⊢
  intro he
  split at hd <;> rename_i h <;> simp_all
  · apply one_ne_zero (α := k)
    linear_combination 16*he + (-16*x - 15)*hd
  · apply hr
    rw [s.ok.resolve_left h]
    push_cast
    linear_combination (122 - 11*x)*he + (11*x^3 - 133*x^2 + 166*x + 117)*hd

variable (q : Nat.Primes)

def atPrime : TCard := if q.val = 2 then five else four

def mult : ℤ := if q.val = 2 then -((q.val : ℤ)^2) else (q.val : ℤ)^2

lemma mult_eq : mult q = (q.val : ℤ)^2 ∨ mult q = -((q.val : ℤ)^2) := by
  unfold mult; split <;> simp

lemma dvd_mult_sub : ((atPrime q).r : ℤ) ∣ mult q - 1 := by
  unfold atPrime mult
  split
  · rename_i h; rw [h]; decide
  rename_i h
  obtain ⟨k,hk⟩ := q.prop.odd_of_ne_two h
  use k^2 + (k:ℤ)
  rw [hk]
  change _ = ((4:ℕ) : ℤ) * _
  push_cast
  ring

lemma not_dvd : ¬ q.val ∣ (atPrime q).r := by
  unfold atPrime
  split
  · rename_i h; rw [h]; decide
  rename_i h
  exact fun hd => h <| (Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two).mp <|
    q.prop.dvd_of_dvd_pow (n := 2) hd

lemma r_ne_zero (k : Type) [Field k] [CharP k q.val] :
    ((atPrime q).r : k) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff k q.val]; exact not_dvd q

end TCard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
