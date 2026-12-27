module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite groups supported at primes in S
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function

/-- No prime factors outside S. -/
def SupportedOn (S : Finset Nat.Primes) (n : ℕ) :=
  ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ S

/-- An order supported on S. Used for finite coefficient groups. -/
def Admissible (S : Finset Nat.Primes) (X : Type*) :=
  SupportedOn S (Nat.card X)

/-- Every element killed by n. -/
def KilledBy (n : ℕ) (X : Type*) [AddCommGroup X] :=
  ∀ x : X, n • x = 0

variable {S T : Finset Nat.Primes} {p : Nat.Primes} {m n : ℕ}
    {X Y Z : Type*}

namespace SupportedOn

lemma mono (h : SupportedOn S n) (le : S ⊆ T) : SupportedOn T n :=
  fun p hp => le (h p hp)

lemma of_dvd (h : SupportedOn S n) (hd : m ∣ n) : SupportedOn S m :=
  fun p hp => h p (hp.trans hd)

lemma one : SupportedOn S 1 :=
  fun p hp => (p.2.not_dvd_one hp).elim

lemma prime (h : p ∈ S) : SupportedOn S p :=
  fun q hd => (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hd) : q = p) ▸ h

lemma mul (h : SupportedOn S m) (h' : SupportedOn S n) : SupportedOn S (m*n) :=
  fun p hd => (p.2.dvd_mul.mp hd).elim (h p) (h' p)

lemma pow (h : SupportedOn S m) (n : ℕ) : SupportedOn S (m^n) :=
  fun p hp => h p (p.2.dvd_of_dvd_pow hp)

lemma ne_zero (h : SupportedOn S n) : n ≠ 0 := by
  rintro rfl
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset S
  exact hp (h p (dvd_zero _))

lemma coprime (h : SupportedOn S n) (hp : p ∉ S) : Nat.Coprime p n :=
  p.2.coprime_iff_not_dvd.mpr (mt (h p) hp)

/-- Induction by adding a prime factor. -/
lemma induction {P : ℕ → Prop} (h1 : P 1)
    (hmul : ∀ (q : Nat.Primes) k, q ∈ S → SupportedOn S k → P k → P (q * k))
    (h : SupportedOn S n) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · exact hn.symm ▸ h1
    obtain ⟨q,hq,k,rfl⟩ := Nat.exists_prime_and_dvd hn
    have hk := h.of_dvd (dvd_mul_left k q)
    have hlt : k < q*k :=
      lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk.ne_zero) hq.one_lt
    exact hmul ⟨q,hq⟩ k (h ⟨q,hq⟩ (dvd_mul_right q k)) hk (ih k hlt hk)

lemma singleton (h : SupportedOn {p} n) : ∃ k, n = (p : ℕ)^k := by
  refine induction (P := fun n => ∃ k, n = (p : ℕ)^k) ⟨0,by simp⟩ ?_ h
  rintro q _ hq - ⟨k,rfl⟩
  rw [Finset.mem_singleton.mp hq]
  exact ⟨k+1, (pow_succ' _ _).symm⟩

end SupportedOn

section Groups
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]
    {G : Type*} [FunLike G Y Z] [AddMonoidHomClass G Y Z]

namespace KilledBy

lemma of_dvd (h : KilledBy m X) (hd : m ∣ n) : KilledBy n X := by
  obtain ⟨k,rfl⟩ := hd
  intro x
  rw [mul_comm, mul_smul, h, smul_zero]

lemma of_injective (h : KilledBy n Y) (f : F) (hf : Injective f) : KilledBy n X :=
  fun x => hf (by rw [map_nsmul, map_zero, h])

lemma of_surjective (h : KilledBy n X) (f : F) (hf : Surjective f) : KilledBy n Y := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [← map_nsmul, h, map_zero]

lemma of_exact (h : KilledBy m X) (k : KilledBy n Z)
    (f : F) (g : G) (he : Function.Exact f g) : KilledBy (m*n) Y := by
  intro y
  obtain ⟨x,hx⟩ := (he (n • y)).mp (by rw [map_nsmul, k])
  rw [mul_smul, ← hx, ← map_nsmul, h, map_zero]

variable (X) in
lemma card : KilledBy (Nat.card X) X :=
  fun _ => addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)

lemma admissible [Finite X] (h : KilledBy m X) (hs : SupportedOn S m) : Admissible S X := by
  intro p hp
  let : Fact p.val.Prime := ⟨p.2⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hp

  apply hs
  rw [← hx]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h x)

lemma subsingleton (h : KilledBy 1 X) : Subsingleton X :=
  ⟨fun x y => by simpa using (h x).trans (h y).symm⟩

end KilledBy
end Groups

namespace Admissible

lemma supported (h : Admissible S X) : SupportedOn S (Nat.card X) := h

lemma finite (h : Admissible S X) : Finite X :=
  (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h.supported.ne_zero)).2

lemma mono (h : Admissible S X) (le : S ⊆ T) : Admissible T X :=
  h.supported.mono le

lemma of_equiv (h : Admissible S X) (e : X ≃ Y) : Admissible S Y := by
  unfold Admissible
  rw [← Nat.card_congr e]
  exact h

lemma fun_space [Finite X] (h : Admissible S Y) : Admissible S (X → Y) := by
  unfold Admissible
  rw [Nat.card_fun]
  exact h.supported.pow _

lemma prod (h : Admissible S X) (k : Admissible S Y) : Admissible S (X × Y) := by
  unfold Admissible
  rw [Nat.card_prod]
  exact h.supported.mul k.supported

lemma coprime (h : Admissible S X) (hp : p ∉ S) : Nat.Coprime p (Nat.card X) :=
  h.supported.coprime hp

variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]
    {G : Type*} [FunLike G Y Z] [AddMonoidHomClass G Y Z]

lemma of_injective (h : Admissible S Y) (f : F) (hf : Injective f) : Admissible S X := by
  have := h.finite
  have := Finite.of_injective f hf
  exact ((KilledBy.card Y).of_injective f hf).admissible h.supported

lemma of_surjective (h : Admissible S X) (f : F) (hf : Surjective f) : Admissible S Y := by
  have := h.finite
  have := Finite.of_surjective f hf
  exact ((KilledBy.card X).of_surjective f hf).admissible h.supported

lemma of_exact (h : Admissible S X) (k : Admissible S Z)
    (f : F) (g : G) (he : Function.Exact f g) : Admissible S Y := by
  have := h.finite
  have := k.finite
  have : Finite Y := by
    let s := invFun g
    apply Finite.of_surjective (fun a : X × Z => f a.1 + s a.2)
    intro y
    obtain ⟨x,hx⟩ := (he (y - s (g y))).mp (by rw [map_sub, sub_eq_zero]; exact (invFun_eq ⟨y,rfl⟩).symm)
    exact ⟨(x,g y), (eq_sub_iff_add_eq.mp hx)⟩
  exact ((KilledBy.card X).of_exact (KilledBy.card Z) f g he).admissible
    (h.supported.mul k.supported)

lemma killedBy_prime_pow (h : Admissible {p} X) : ∃ n, KilledBy ((p : ℕ)^n) X := by
  obtain ⟨n,hn⟩ := h.supported.singleton
  exact ⟨n, hn ▸ KilledBy.card X⟩

end Admissible

open Filter

lemma eventually_supportedOn (hn : n ≠ 0) :
    ∀ᶠ S in atTop, SupportedOn S n := by
  let S₀ : Finset Nat.Primes := n.primeFactors.subtype _
  filter_upwards [eventually_ge_atTop S₀] with S hS
  exact fun p hp => hS (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2,hp,hn⟩))

lemma eventually_admissible (X : Type*) [Finite X] [Nonempty X] :
    ∀ᶠ S in atTop, Admissible S X :=
  eventually_supportedOn Nat.card_pos.ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
