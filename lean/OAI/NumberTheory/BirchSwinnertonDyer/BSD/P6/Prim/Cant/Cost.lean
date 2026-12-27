module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Pearl

/-!
# Two weight computations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L

variable (τ : Branch p) {o : Gauge}
local notation "ι" => algebraMap Z L

private theorem trace_ratio (a : Gauss ℤ) (W : R) :
    gTrace (gCast R (a - star a) *
      ((gNorm a : Gauss R) - algebraMap R _ W * gCast R a)) =
      gNorm (a - star a) * W := by
  let f := algebraMap R (Gauss R)
  have inj : Function.Injective f :=
    Function.LeftInverse.injective (g := QuadraticAlgebra.re) (by intro; simp [f])
  apply inj
  dsimp only [f]
  rw [gTrace_in]
  conv_rhs => rw [map_mul, ← norm_gCast_eq, gN_in]
  simp only [map_sub, gCast_star, star_mul, star_sub, star_natCast, star_star, star_scalar]
  ring

theorem Axis.nonzero (ho : Axis p o) :
    ∃ b : Z, b ≠ 0 ∧ ∃ h : YL, constantCoeff h = ι b ∧
      Nonempty (Gift τ (Cant.pearl p) o h) := by
  obtain ⟨a,ha,hn⟩ := exists_cleans p
  refine ⟨factor (blue p) o * gNorm (a - star a),
    mul_ne_zero ho.light.factor_ne (by simp [gNorm_eq_zero,sub_eq_zero,Ne.symm hn]),
    _, ?_, ⟨sing τ (pearl_seed p) ho.pearl ha (a - star a) (C (wind τ (frank a)))⟩⟩
  rw [map_mul,constantCoeff_C,rent_slice,rent,toll_cyclic τ ha,trace_ratio,cyclic_factor,map_mul,map_natCast]
  conv_lhs => rw [← mul_assoc _ (gNorm (a - star a) : L), mul_left_comm, ← map_mul (wind τ),
    mul_inv_cancel, map_one, mul_one]

omit [Palette] in
theorem reduce_eq (hp : p.val ≠ 2) {u v : Zˣ}
    (h : PadicInt.toZMod u.val = PadicInt.toZMod v.val) :
    reduce p u = reduce p v := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p] at h
  apply Units.ext
  rw [reduce, val_ρ, val_ρ, ← sub_eq_zero, ← map_sub, red, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow]
  simpa [rad,hp]

theorem interval_unit (hp : Free p) {d : ℤ} (hd : Cleans p d) (he : (d : ZMod p) = -1) :
    IsUnit (interval τ d) := by
  have e : reduce p (cyc ℚ p (frank d)) = 1 := by
    rw [← map_one (reduce p)]
    exact reduce_eq hp.2 (by rw [cyc_frank hd,gNorm_int,map_pow,map_intCast,he]; simp)
  rw [interval, PowerSeries.isUnit_iff_constantCoeff, map_sub, map_pow, map_intCast,
    map_mul, wind_apply, gal_apply, char_constant, map_inv, map_inv, e, inv_one, map_one,
    Units.val_one, one_mul, map_intCast]
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    map_sub,map_pow,map_intCast,he]
  simpa [one_add_one_eq_two,map_ofNat] using (hp.two.map PadicInt.toZMod).ne_zero

theorem sing_unit {T : Tint YZ} (h : Seed p T) (l : Light (point T none) o)
    {a} (ha : Cleans p a) {w} (hu : IsUnit (rent o (duo τ T) a w)) :
    Nonempty (Gift τ T o 1) := by

  rw [← Ring.inverse_mul_cancel _ hu]
  exact ⟨sing τ h l ha w _⟩

theorem High.unit_gift (hp : Free p) (h : High p o) :
    Nonempty (Gift τ (Cant.pearl p) o 1) := by
  obtain ⟨d,hd,he⟩ := depth_neg hp.1
  refine sing_unit τ (pearl_seed p) h.axis.pearl hd.2 (w := 1) ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, rent_slice, rent, cyclic_factor,
    map_one, one_mul, ← interval_eq τ hd.2]
  have t : IsUnit (2 : L) := by simpa only [map_ofNat] using hp.two.map ι
  exact (h.gate.map _).mul (by simpa [gTrace_apply] using t.mul (interval_unit τ hp hd.2 he))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
