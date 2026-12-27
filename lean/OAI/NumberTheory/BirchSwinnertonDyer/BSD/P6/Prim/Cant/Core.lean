module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear

/-!
# The cyclotomic specialization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Brand
open scoped PowerSeries.WithPiTopology

variable (p : Primes)

def blue : Tint ℤ_[p] where
  val g := (gChar g).val * (beta p g)⁻¹.val
  mul g h := by
    rw [map_mul, Units.val_mul, Int.cast_mul, beta_mul, mul_inv,
      ← map_inv, Units.val_mul, val_skewU, map_mul, map_intCast]
    ring
  one := by simp

theorem blue_val (g : Γ) :
    (blue p).val g = (gChar g).val * (beta p g)⁻¹.val := rfl

theorem blue_pos {g : Γ} (hg : g ∈ gSub) :
    (blue p).val g = (beta p g)⁻¹.val := by
  simp [blue_val, (gChar_eq_one g).mpr hg]

theorem blue_seed : Seed p (blue p) where
  real := by simp [blue_val]
  continuous := by
    apply Continuous.mul _
      (Units.continuous_val.comp (continuous_beta p).inv)
    exact (gChar_isLocallyConstant.comp (fun x => (x.val : Gauss ℤ_[p]))).continuous
  factors hg hh hb := by rw [blue_pos p hg, blue_pos p hh, hb]

theorem blue_rep : rep p (blue p) = refE.cof.act p :=
  MonoidHom.ext fun g => same (fun z => by
    erw [rep_at, Algebra.algebraMap_self_apply, smul_act, mat_act,
      blue_val, act_eq, cross_act p g z, show κ p g = (cyc ℚ p g).val from rfl,
      ← det_beta]
    rcases Int.units_eq_one_or (gChar g) with e|e <;> simp [e])

variable {p} (τ : Branch p)
local notation "ι" => algebraMap ℤ_[p] (Λ p)

/-- Cyclotomic multiplier after Tate twist stripped off. -/
def cyclic := bias (blue p) (wind τ)

theorem cyclic_pos {g : Γ} (hg : g ∈ gSub) :
    (cyclic τ).val g =
      algebraMap (Λ p) _ (wind τ g) * gMap ι (beta p g)⁻¹.val := by
  rw [cyclic, bias_val, blue_pos p hg]

theorem cyclic_real : (cyclic τ).val c = -(sign τ : Gauss (Λ p)) := by
  simp [cyclic, bias_val, wind_conj, (blue_seed p).real]

theorem cyclic_sight (t : ℕ) : Sight p (cyclic τ) t :=
  (blue_seed p).sight_wind τ t

theorem cyclic_rep : rep p (cyclic τ) = refE.gear p (wind τ) := by
  rw [cyclic, rep_bias, blue_rep]
  rfl

/-! ## Plain integer smoothing -/

def plain (o : Gauge) (d : ℤ) (t : ℕ) (g : Γ) : refE.cofShape → Λ p :=
  cross (Λ p) (gDelta * gUnit (sign τ) * moment ι o (cyclic τ) d t g)

theorem plain_relative (o : Gauge) {t : ℕ} [NeZero t] {d : ℤ} (hd : Fits p d t) :
    Relative (arena p t) (refE.gear p (wind τ)) (plain τ o d t) := by
  rw [← cyclic_rep]
  exact (music_int o (cyclic_sight τ t) hd).solo _
    (by rw [cyclic_real]; rcases sign_cases τ with h|h <;> simp [h, star_mul'])

/-- The square of the vane coordinate (pure real or pure imaginary). -/
def sqr (s : ℤ) : ℤ := s * (gUnit (R := ℤ) s).norm

theorem sqr_eq {s : ℤ} (hs : s = 1 ∨ s = -1) : (sqr s : Gauss R) = gUnit s ^ 2 := by
  -- reduce to integers
  have e : (sqr s : Gauss ℤ) = gUnit s ^ 2 := by
    change algebraMap ℤ _ (sqr s) = _
    rw [sqr, map_mul, gN_in]
    rcases hs with rfl | rfl <;> simp [sq]
  simpa using congrArg (gCast R) e

theorem sqr_ne {s : ℤ} (hs : s = 1 ∨ s = -1) : sqr s ≠ 0 := by
  intro h
  have e := sqr_eq (R := ℤ) hs
  simp [h, eq_comm] at e

/-- Explicit integer smoothing multiplier; `wind` here evaluated at
a stamp inverse of cyclotomic value (d^{-2}). -/
def interval (d : ℤ) : Λ p := d ^ 2 - wind τ (frank d)⁻¹ * d

theorem cyc_frank {a} (ha : Cleans p a) :
    (cyc ℚ p (frank a)).val = gNorm a := by
  have h := stamp_frank ha.main
  rw [← gN_beta p h.mem, val_gN, h.beta p ha.coprime, norm_gCast_eq]

theorem toll_cyclic {a} (ha : Cleans p a) :
    toll (cyclic τ) a = gNorm a -
      algebraMap (Λ p) _ (wind τ (frank a)⁻¹) * gCast (Λ p) a := by
  have h := stamp_frank ha.main
  have e : (beta p (frank a)⁻¹)⁻¹ = beta p (frank a) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← skewU_pos h.mem (beta p (frank a)⁻¹),
      ← beta_mul, mul_inv_cancel, beta_one]
  rw [toll, cyclic_pos τ (inv_mem h.mem), e, h.beta p ha.coprime, gMap_cast]

theorem gNorm_int (d : ℤ) : (gNorm d : R) = (d : R) ^ 2 := by
  rw [← norm_gCast_eq, map_intCast, gN_formula]
  simp

theorem interval_eq {d : ℤ} (hd : Cleans p d) :
    algebraMap _ _ (interval τ d) = toll (cyclic τ) d := by
  rw [toll_cyclic τ hd, interval, map_sub, map_pow, map_mul,
    map_intCast, gNorm_int, map_intCast (gCast (Λ p))]

theorem cyclic_σ (o : Gauge) :
    (cyclic τ).val o.σ = gMap ι ((blue p).val o.σ) := by
  have e : wind τ o.σ = 1 := by rw [wind_apply, o.kills, Units.val_one]
  rw [cyclic, bias_val, e, map_one, one_mul]

theorem cyclic_factor (o : Gauge) :
    factor (cyclic τ) o = ι (factor (blue p) o) := by
  rw [map_factor, factor, factor, cyclic_σ]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
