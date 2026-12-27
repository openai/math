module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# From moments to relative cocycles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

local notation "J" => refE.cofShape

open Finset

section
omit [Palette]

def primes (t : ℕ) : Finset Primes :=
  t.primeFactors.preimage Subtype.val Subtype.val_injective.injOn

def arena (p : Primes) (t : ℕ) := insert p (primes t)

theorem arena_self (p : Primes) (t : ℕ) : p ∈ arena p t := mem_insert_self ..

theorem mem_primes {t : ℕ} [NeZero t] (q : Primes) : q ∈ primes t ↔ q.val ∣ t := by
  simp [primes, Nat.mem_primeFactors, q.prop, NeZero.ne t]

theorem mem_arena {p : Primes} {t : ℕ} [NeZero t] {q} :
    q ∈ arena p t ↔ q = p ∨ q.val ∣ t := by
  rw [arena, mem_insert, mem_primes]

theorem arena_mul (p : Primes) (t : ℕ) [NeZero t] (q : Primes) :
    arena p (q.val * t) = insert q (arena p t) := by
  ext r
  rw [mem_arena, mem_insert, mem_arena, r.prop.dvd_mul,
    Nat.prime_dvd_prime_iff_eq r.prop q.prop, ← Subtype.ext_iff, or_left_comm]

end

/-- The corestriction: sector plus conjugate. -/
def echo (s : ℤ) (Q : Gauss R) (N : Γ → Gauss R) (g : Γ) : J → R :=
  cross R (Q * N g + s * star (Q * N (flip g)))

theorem map_echo (f : R →+* S) (s : ℤ) (Q : Gauss R) (N : Γ → Gauss R) (g : Γ) :
    f ∘ echo s Q N g = echo s (gMap f Q) (gMap f ∘ N) g := by
  rw [echo, echo, ← cross_map]
  simp only [map_add, map_mul, map_intCast, gMap_star, Function.comp_apply]

theorem echo_scale (s : ℤ) (Q : Gauss R) (x : R) (N : Γ → Gauss R) :
    echo s Q (x • N) = x • echo s Q N := by
  funext g
  rw [Pi.smul_apply, echo, echo, Pi.smul_apply, Pi.smul_apply,
    mul_smul_comm, mul_smul_comm]
  rw [← skew_conj (_ • _), skew_smul, skew_conj, mul_smul_comm, ← smul_add, map_smul]

def band (s : ℤ) (Q : Gauss R) : Gauss R := Q - s * star Q

theorem map_band (f : R →+* S) (s : ℤ) (Q : Gauss R) :
    gMap f (band s Q) = band s (gMap f Q) := by
  simp [band]

theorem minus_band {s : ℤ} (hs : s = 1 ∨ s = -1) (Q : Gauss R) :
    (s : Gauss R) * star (band s Q) = -band s Q := by
  rcases hs with rfl | rfl <;> simp [band, sub_eq_add_neg]
  ring

theorem band_gUnit {s : ℤ} (hs : s = 1 ∨ s = -1) (Q : Gauss R) :
    band s Q * gUnit s = (Q * gUnit s).im • gDelta := by
  rw [smul_gDelta, star_mul', star_gUnit hs, zsmul_eq_mul, band]
  ring

def mouth (s : ℤ) : Gauss ℤ := (gUnit_primitive s).choose

lemma mouth_spec (s : ℤ) : (gCast R (mouth s) * gUnit s).im = 1 := by
  have h : (mouth s * gUnit s).im = 1 :=
    (gUnit_primitive (R := ℤ) s).choose_spec
  rw [← gCast_gUnit, ← map_mul, im_gCast, h, Int.cast_one]

def Mirror (N : Γ → Gauss R) : Prop := ∀ g, N (flip g) = -star (N g)

theorem Mirror.move {N : Γ → Gauss R} (h : Mirror N) (f : R →+* S) :
    Mirror (gMap f ∘ N) :=
  fun g => by simp [h g]

theorem Mirror.echo_eq {N : Γ → Gauss R} (h : Mirror N) (s : ℤ) (Q : Gauss R) (g : Γ) :
    echo s Q N g = cross R (band s Q * N g) := by
  rw [echo, h, star_mul', star_neg, star_star, band, sub_mul, mul_neg,
    mul_neg, ← mul_assoc, sub_eq_add_neg]

variable [TopologicalSpace R] [TopologicalSpace S] (p : Primes) [Algebra ℤ_[p] R]
local notation "ι" => algebraMap ℤ_[p] R

structure Music (T : Tint R) (t : ℕ) (N : Γ → Gauss R) : Prop where
  mul : ∀ {g}, g ∈ gSub → ∀ h,
    N (g * h) = N g + up ι (κ p g) * T.val g * N h
  vic (g) : N (c * g) = -star (N g)
  continuous : Continuous N
  quiet : ∀ q ∉ arena p t, ∀ g ∈ (ratPlace q).inertia, N g = 0
  arch : N c = 0

variable {p} {t : ℕ} {T : Tint R} {N : Γ → Gauss R}

theorem Music.mirror (h : Music p T t N) : Mirror N := by
  intro g
  rw [flip]
  rcases gSub_cases g with hg|hg
  · rw [mul_assoc, h.vic, h.mul hg, h.arch, mul_zero, add_zero]
  · rw [h.mul hg, h.arch, mul_zero, add_zero, h.vic]

variable [Tight R]

theorem Music.solo (h : Music p T t N) (V : Gauss R) (hV : T.val c * star V = V) :
    Relative (arena p t) (rep p T) (fun g => cross R (V * N g)) where
  law := by
    apply two_parts
    · intro g hg j
      rw [h.mul hg, rep_at, smul_act, mat_act, skew_pos hg, mul_add,
        map_add, ← map_smul, Algebra.smul_def (A := Gauss R)]
      congr 2
      change _ * (up ι (κ p g) * _ * _) = up ι (κ p g) * _
      ring
    · intro j
      have k : κ p c = -1 := congrArg Units.val (cyc_qbarConj p)
      rw [h.vic, rep_at, smul_act, mat_act, skew_conj, star_mul',
        ← mul_assoc (T.val c), hV, k, map_neg, map_one, neg_one_smul,
        mul_neg, map_neg]
  continuous := cross_cont.comp (continuous_const.mul h.continuous)
  quiet _ hn _ hg := by simp only [h.quiet _ hn _ hg, mul_zero, map_zero]
  arch := by rw [h.arch, mul_zero, map_zero]

theorem Music.relative (h : Music p T t N) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hc : T.val c = -s) (Q : Gauss R) :
    Relative (arena p t) (rep p T) (echo s Q N) := by
  rw [funext (h.mirror.echo_eq s Q)]
  apply h.solo
  rw [hc, neg_mul, minus_band hs, neg_neg]

variable (o : Gauge) [NeZero t]

theorem music_int (ht : Sight p T t) {d : ℤ} (ha : Fits p d t) :
    Music p T t (moment ι o T d t) where
  mul := moment_mul ι o ht ha
  vic g := by rw [moment_vic ι o ht ha, star_intCast]
  continuous := continuous_moment ι o ht ha
  quiet q h _ hg := by
    rw [mem_arena, not_or] at h
    exact moment_quiet ι o ht ha h.1 h.2 hg
  arch := moment_conj ι o ht ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
