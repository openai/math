module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauss

/-!
# Saturated ideals are direct summands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate]

open Polynomial

theorem dvd_of_integral {d : ℕ} (hd : d ≠ 0) {x : Gauss ℤ}
    (ht : (d : ℤ) ∣ gTrace x) (hn : (d : ℤ) ^ 2 ∣ x.norm) :
    (d : Gauss ℤ) ∣ x := by
  have e : gEmbed x ^ 2 - ↑(gTrace x : ℤ) * gEmbed x + x.norm = 0 := by
    apply sub_add_eq_add_sub _ _ _ |>.trans
    suffices gEmbed (x ^ 2 + algebraMap ℤ _ x.norm - algebraMap ℤ _ (gTrace x) * x) = 0 by
      simpa using this
    rw [gTrace_in,gN_in]
    convert map_zero gEmbed
    ring
  obtain ⟨t,ht⟩ := ht
  obtain ⟨m,hm⟩ := hn
  rw [ht,hm] at e
  push_cast at e
  have dne : (d : Qa) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h : IsIntegral ℤ (gEmbed x / d) := by
    refine ⟨X ^ 2 - C t * X + C m, ?_, ?_⟩
    · monicity <;> decide
    rw [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, eval₂_C]
    simp
    field_simp
    linear_combination e
  obtain ⟨y,hy⟩ := (gEmbed_order _ (div_mem (gEmbed_mem x) (natCast_mem ..))).mp h
  exact ⟨y, gEmbed_injective (by rw [map_mul,map_natCast,hy,mul_div_cancel₀ _ dne])⟩

variable (p : Primes)
local notation "R" => ℤ_[p]
local notation "O" => Gauss R
local notation "ι" => algebraMap R O

private lemma trace_unit {x : Gauss ℤ_[p]} (hx : gRedOne p x ≠ 0) (hn : x.norm = 0) :
    IsUnit (gTrace x) := by
  obtain ⟨z,h⟩ := gCast_mod_surjective _ (gRed p 2 x)
  have h1 : gCast (ZMod p) z = gRedOne p x := by
    rw [← gMod_red_one p (dvd_pow_self _ two_ne_zero), ← h, gMod_cast]
  by_contra ht
  apply hx
  rw [← h1, gCast_mod_eq_zero]
  refine dvd_of_integral p.prop.ne_zero ?_ ?_
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have t : PadicInt.toZMod (gTrace x) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact ht
    rw [← gTrace_gMap] at t
    replace t : gTrace (gRedOne p x) = 0 := t
    rw [← h1] at t
    simpa [gTrace_apply] using t
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← norm_gCast, h, gRed, norm_gMap, hn, map_zero]

theorem ideal_carve (I : Ideal O)
    (hs : ∀ y : O, ↑p.val * y ∈ I → y ∈ I) :
    ∃ e : O, e * e = e ∧ ∀ x : O, x ∈ I ↔ e * x = x := by
  by_cases h : 1 ∈ I
  · exact ⟨1, by simp, fun x => by
      simpa using iff_true_intro (show x ∈ I from by simpa using I.mul_mem_left x h)⟩
  have raw : ∀ c : R, ι c ∈ I → c = 0 := by
    intro c hc
    by_contra hc0
    obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc0 PadicInt.irreducible_p
    have hpow := I.mem_of_dvd (map_dvd ι hn.dvd) hc
    rw [map_pow, map_natCast] at hpow
    exact h (by
      clear hn
      induction n with
      | zero => simpa using hpow
      | succ n ih => exact ih (hs _ (by rwa [← pow_succ'])))
  by_cases h : ∀ x : O, x ∈ I → gRedOne p x = 0
  · refine ⟨0, by simp, fun x => ?_⟩
    rw [zero_mul, eq_comm]
    refine ⟨fun hx => gRed_ext p (fun n => ?_), by rintro rfl; exact I.zero_mem⟩
    have : (p.val : O)^n ∣ x := by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
        have eq := h x hx
        have dv (c : R) (hc : PadicInt.toZMod c = 0) : ↑p.val ∣ c := by
          rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
            ← PadicInt.ker_toZMod, RingHom.mem_ker]
        obtain ⟨r,er⟩ := dv x.re (congrArg QuadraticAlgebra.re eq)
        obtain ⟨s,es⟩ := dv x.im (congrArg QuadraticAlgebra.im eq)
        have : x = ↑p.val * (⟨r,s⟩ : O) := by ext <;> simp [er,es]
        rw [this] at hx
        rw [this,pow_succ']
        exact mul_dvd_mul_left _ (ih _ (hs _ hx))
    have := map_dvd (gRed p n) this
    rw [map_zero]
    rwa [map_pow, map_natCast, ← Nat.cast_pow,
      ← map_natCast (algebraMap (ZMod (p.val ^ n)) _), ZMod.natCast_self, map_zero, zero_dvd_iff] at this
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  have null : x.norm = 0 := raw _ (by rw [gN_in]; exact I.mul_mem_right _ hx)
  obtain ⟨a,ha⟩ := trace_unit p hn null
  let e : O := ι ↑a⁻¹ * x
  have he : e ∈ I := I.mul_mem_left _ hx
  have tr : e + star e = 1 := by
    unfold e
    rw [← gTrace_in, ← Algebra.smul_def, map_smul, smul_eq_mul,← ha,
      Units.inv_mul,map_one]
  have orth : e * star e = 0 := by
    have zn : e.norm = 0 := raw _ (by rw [gN_in]; exact I.mul_mem_right _ he)
    rw [← gN_in,zn,map_zero]
  refine ⟨e, ?_, fun y => ⟨fun hy => ?_, fun ey => ey ▸ I.mul_mem_right y he⟩⟩
  · calc
      e * e = e * (e + star e) := by rw [mul_add,orth,add_zero]
      _ = _ := by rw [tr,mul_one]
  · have hy' : gTrace (star e * y) = 0 := raw _ (by
      rw [gTrace_in,star_mul _ y,star_star]
      exact I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ he))
    have hp : star e * y = 0 := by
      have t := gTrace_in (star e * y)
      rw [hy', map_zero, star_mul _ y, star_star] at t
      linear_combination -(star e)*t - star y * orth + y * orth - star e * y * tr
    calc
      e * y = (e + star e) * y := by rw [add_mul, hp, add_zero]
      _ = y := by rw [tr,one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
