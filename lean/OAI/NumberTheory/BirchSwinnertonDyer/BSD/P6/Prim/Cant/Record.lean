module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Echo

/-!
# Recording the desmoothed Kummer class
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

variable [TopologicalSpace R] [TopologicalSpace S]
variable (p : Primes) [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] (o : Gauge)
local notation "ι" => algebraMap ℤ_[p] R

/-- Accounting for the Kummer gauge factor and every smoothing
at base level (no auxiliaries): N should stand for h times the
unmodified Kummer class of the unsmoothed unit. -/
structure Record (T : Tint R) (h : R) (N : Γ → Gauss R) : Prop where
  mirror : Mirror N
  reads : ∀ {a}, Cleans p a → ∀ g,
    factor T o • (toll T a * N g) = h • moment ι o T a gConductor g

/-- Pair two smoothings to desmooth. -/
def chord (T : Tint R) (a w : Gauss ℤ) (t : ℕ) (g : Γ) : Gauss R :=
  gCast R w * moment ι o T a t g + star (gCast R w) * moment ι o T (star a) t g

variable {p o} {T : Tint R} {h : R} {N : Γ → Gauss R}

theorem Record.scale (hN : Record p o T h N) (x : R) :
    Record p o T (x * h) (x • N) where
  mirror g := by
    rw [Pi.smul_apply, Pi.smul_apply, hN.mirror, ← skew_conj (_ • _),
      skew_smul, skew_conj, smul_neg]
  reads ha g := by
    rw [Pi.smul_apply, mul_smul_comm, smul_comm, hN.reads ha, mul_smul]

variable [Tight R] [Tight S]

variable (p) in
omit [Palette] in
theorem honors (f : R →+* S) (x : ℤ_[p]) : f (ι x) = algebraMap ℤ_[p] S x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((Tight.continuous f).comp (Tight.continuous ι))
      (Tight.continuous (algebraMap ℤ_[p] S))) ?_
  intro n
  simp

theorem Record.move (hN : Record p o T h N) (f : R →+* S) :
    Record p o (T.move f) (f h) (gMap f ∘ N) where
  mirror := hN.mirror.move f
  reads ha g := by
    have e := congrArg (gMap f) (hN.reads ha g)
    rw [gMap_smul, gMap_smul, map_factor, map_mul, map_toll, map_moment ι o _ (honors p f)] at e
    exact e

variable (p o)

theorem move_rep (T : Tint R) (f : R →+* S) : pushM f (rep p T) = rep p (T.move f) :=
  MonoidHom.ext fun g => by rw [rep_map_at, honors, rep_at]; rfl

theorem move_chord (f : R →+* S) (a w : Gauss ℤ) (t : ℕ) [NeZero t] :
    gMap f ∘ chord p o T a w t = chord p o (T.move f) a w t := by
  funext g
  simp [chord, map_moment ι o _ (honors p f)]

variable {p} {a : Gauss ℤ}

theorem music_chord {t : ℕ} [NeZero t] (ht : Sight p T t)
    (ha : Fits p a t) (w : Gauss ℤ) :
    Music p T t (chord p o T a w t) where
  mul hg _ := by
    simp only [chord, moment_mul ι o ht ha hg, moment_mul ι o ht ha.starred hg]
    ring
  vic _ := by
    simp only [chord, moment_vic ι o ht ha, moment_vic ι o ht ha.starred,
      star_add, star_mul', star_star]
    ring
  continuous :=
    (continuous_const.mul (continuous_moment ι o ht ha)).add
      (continuous_const.mul (continuous_moment ι o ht ha.starred))
  quiet q h _ hg := by
    rw [mem_arena, not_or] at h
    rw [chord, moment_quiet ι o ht ha h.1 h.2 hg,
      moment_quiet ι o ht ha.starred h.1 h.2 hg, mul_zero, mul_zero, add_zero]
  arch := by
    rw [chord, moment_conj ι o ht ha, moment_conj ι o ht ha.starred,
      mul_zero, mul_zero, add_zero]

def rent (T : Tint R) (a w : Gauss ℤ) : R :=
  factor T o * gTrace (gCast R w * toll T a)

omit [TopologicalSpace R] [TopologicalSpace S] [Tight R] [Tight S] in
theorem move_rent (f : R →+* S) (a w : Gauss ℤ) :
    f (rent o T a w) = rent o (T.move f) a w := by
  rw [rent, map_mul, map_factor, ← gTrace_gMap, map_mul, map_toll, gMap_cast, rent]

theorem record_chord (ht : Sight p T gConductor)
    (ha : Cleans p a) (w : Gauss ℤ) :
    Record p o T (rent o T a w) (chord p o T a w gConductor) where
  mirror := (music_chord o ht (fit ha) w).mirror
  reads {b} hb g := by
    rw [rent, mul_smul]
    congr 1
    rw [Algebra.smul_def, gTrace_in, star_mul', ← ht.toll_star (fit ha), chord]
    linear_combination gCast R w * moment_smooth ι o ht (fit ha) (fit hb) g
      + star (gCast R w) * moment_smooth ι o ht (fit ha).starred (fit hb) g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
