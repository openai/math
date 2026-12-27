module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Flat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt

noncomputable section
@[expose] public section

/-!
# Valuation estimates for tilt coordinates
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Cyc

open Topology Filter
open Common.Hodge

variable {p : Nat.Primes}

/-- Valuation in the tilt valuation ring. -/
def v : AddValuation (TiltInt p) (WithTop ℝ) :=
  Tilt.v.comap (localSubring _).subtype

variable {x y z : TiltInt p} {r s : ℝ}

lemma v_eq (x : TiltInt p) : v x = Tilt.v x.val := rfl

lemma v_nonneg (x : TiltInt p) : 0 ≤ v x := (valp_nonneg p).mpr x.property

lemma v_le_iff : v x ≤ v y ↔ ‖y.val‖ ≤ ‖x.val‖ := valp_le_valp_iff p

lemma v_lt_top : v x < ⊤ ↔ x ≠ 0 :=
  (valp_lt_top p).trans (not_congr (show x.val = (0 : TiltInt p).val ↔ x = 0 from Subtype.ext_iff.symm))

@[simp] lemma v_eq_top : v x = ⊤ ↔ x = 0 := not_iff_not.mp
  (lt_top_iff_ne_top.symm.trans v_lt_top)

lemma v_real (hx : x ≠ 0) : ∃ r : ℝ, v x = ↑r := by
  exact ⟨_, (WithTop.coe_untop _ (v_lt_top.mpr hx).ne).symm⟩

lemma ne_zero_of_v (hx : v x = ↑r) : x ≠ 0 := fun h => by simp [v_eq_top.mpr h] at hx

@[simp] lemma v_smul (g : Gp p) (x : TiltInt p) : v (g • x) = v x := by
  apply (valp_eq_valp_iff p).mpr
  simpa [TiltInt.coe_smul] using dist_smul g x.val 0

@[simp] lemma v_pFlat : v (pFlat p) = 1 := Common.Hodge.v_pFlat p

@[simp] lemma v_pFlatPow (r : ℚ≥0) : v (pFlatPow p r) = ↑(r : ℝ) := Common.Hodge.v_pFlatPow p _

lemma le_v_mul (hx : ↑r ≤ v x) (hy : ↑s ≤ v y) : ↑(r+s) ≤ v (x*y) := by
  rw [v.map_mul, WithTop.coe_add]; exact add_le_add hx hy

lemma v_mul (hx : v x = ↑r) (hy : v y = ↑s) : v (x*y) = ↑(r+s) := by
  rw [v.map_mul, hx, hy, WithTop.coe_add]

lemma le_v_of_mul (h : ↑(r+s) ≤ v (x*y)) (hx : v x ≤ ↑r) : ↑s ≤ v y := by
  rw [v.map_mul, WithTop.coe_add] at h
  exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp
    (h.trans (add_le_add hx le_rfl))

lemma v_pow (hx : v x = ↑r) (n : ℕ) : v (x ^ n) = ↑(n*r) := by
  rw [v.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

lemma v_prod {ι : Type*} (s : Finset ι) (f : ι → TiltInt p) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]

lemma le_v_sub_trans {c : WithTop ℝ} (h : c ≤ v (x-y)) (h' : c ≤ v (y-z)) :
    c ≤ v (x-z) := by
  simpa using (le_min h h').trans (v.map_add (x-y) (y-z))

lemma v_eq_of_lt_sub (h : v x < v (x-y)) : v y = v x := by
  simpa using v.map_sub_eq_of_lt_left h

lemma v_le_iff_dvd : v x ≤ v y ↔ x ∣ y := valp_le_iff_dvd p x y

lemma v_eq_zero : v x = 0 ↔ IsUnit x := valp_eq_zero_iff_isUnit p x

section Generic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Truncation ideal. -/
def vIdeal (p : Nat.Primes) (r : ℝ) : Ideal (LocalInt K) where
  carrier := {x | ↑r ≤ valp p x.val}
  zero_mem' := by simp
  add_mem' hx hy := (le_min hx hy).trans ((valp p).map_add _ _)
  smul_mem' z x hx := by
    change ↑r ≤ valp p (z.val * x.val)
    rw [(valp p).map_mul]
    exact hx.trans (le_add_of_nonneg_left ((valp_nonneg p).mpr z.property))

abbrev trunc (p : Nat.Primes) (r : ℝ) :=
  Ideal.Quotient.mk (vIdeal (K := K) p r)

lemma trunc_eq_zero {x : LocalInt K} :
    trunc p r x = 0 ↔ ↑r ≤ valp p x.val := Ideal.Quotient.eq_zero_iff_mem

lemma trunc_eq {x y : LocalInt K} :
    trunc p r x = trunc p r y ↔ ↑r ≤ valp p (x.val-y.val) :=
  Ideal.Quotient.eq

end Generic

lemma trunc_zero :
    trunc p r x = 0 ↔ ↑r ≤ v x := trunc_eq_zero

lemma trunc_eq_iff :
    trunc p r x = trunc p r y ↔ ↑r ≤ v (x-y) := trunc_eq

lemma eq_of_trunc_eq (h : ∀ r, trunc p r x = trunc p r y) : x = y := by
  by_contra hn
  obtain ⟨r,hr⟩ := v_real (sub_ne_zero.mpr hn)
  have := trunc_eq_iff.mp (h (r+1))
  rw [hr, WithTop.coe_le_coe] at this
  linarith

lemma v_le_of_dvd_trunc (h : ∀ r, trunc p r x ∣ trunc p r y) : v x ≤ v y := by
  by_contra! hn
  obtain ⟨r, hl, hr⟩ := WithTop.lt_iff_exists_coe_btwn.mp hn
  have hy := h r
  rw [trunc_zero.mpr hr.le, zero_dvd_iff, trunc_zero] at hy
  exact hl.not_ge hy

section Kills

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Vanishes on some valuation ideal. -/
def Kills (f : TiltInt p →+* R) : Prop :=
  ∃ r : ℝ, ∀ x, ↑r ≤ v x → f x = 0

namespace Kills
variable {f : TiltInt p →+* R}

lemma of_eq_zero (hx : x ≠ 0) (hz : f x = 0) : Kills f := by
  obtain ⟨r, hr⟩ := v_real hx
  refine ⟨r, fun y hy => ?_⟩
  rw [← hr, v_le_iff_dvd] at hy
  exact zero_dvd_iff.mp (hz ▸ map_dvd f hy)

lemma of_nil (hx : x ≠ 0) (hz : IsNilpotent (f x)) : Kills f := by
  obtain ⟨n, hn⟩ := hz
  exact of_eq_zero (pow_ne_zero n hx) (by rwa [map_pow])

lemma nil (hf : Kills f) (hx : 0 < v x) : IsNilpotent (f x) := by
  by_cases he : x = 0
  · simp [he]
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := v_real he
  obtain ⟨n, hn⟩ := exists_nat_gt (r/s)
  use n
  rw [← map_pow]
  apply hr
  rw [v_pow hs, WithTop.coe_le_coe]
  exact ((div_lt_iff₀ (by simpa [hs] using hx : 0 < s)).mp hn).le

lemma comp (hf : Kills f) (g : R →+* R') : Kills (g.comp f) := by
  obtain ⟨r, hr⟩ := hf
  exact ⟨r, fun x hx => by rw [RingHom.comp_apply, hr x hx, map_zero]⟩

lemma pre (hf : Kills f) (g : TiltInt p →+* TiltInt p)
    (hx : x ≠ 0) (hg : 0 < v (g x)) : Kills (f.comp g) :=
  of_nil hx (hf.nil hg)

lemma pre_equiv (hf : Kills f) (g : TiltInt p ≃+* TiltInt p) :
    Kills (f.comp g.toRingHom) := by
  have hx : pFlat p ≠ 0 := ne_zero_of_v (r := 1) v_pFlat
  apply hf.pre _ hx
  by_contra! hn
  have hu := v_eq_zero.mp (le_antisymm hn (v_nonneg _))
  have hu' : IsUnit (pFlat p) := by simpa using hu.map g.symm
  simpa using v_eq_zero.mpr hu'

end Kills

lemma trunc_kills : Kills (trunc (K := Tilt p) p r) :=
  ⟨r, fun _ => trunc_zero.mpr⟩

end Kills

lemma eventually_v_sub (r : ℝ) (x : TiltInt p) :
    ∀ᶠ y in 𝓝 x, ↑r ≤ v (y-x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  let a := pFlat p ^ n
  have ha : v a = ↑(n : ℝ) := by simp [a]
  have ha0 : a.val ≠ 0 := fun h => ne_zero_of_v ha (Subtype.ext h)
  filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.mpr ha0)] with y hy
  have hv : ↑r ≤ v a := by rw [ha, WithTop.coe_le_coe]; exact hn.le
  exact hv.trans (v_le_iff.mpr (show ‖y.val - x.val‖ ≤ ‖a.val‖ by
    rw [← dist_eq_norm]; exact hy.le))

end BSD.P3.Cyc

/-!
# Comparing truncated rings through deeper coordinates
-/

namespace BSD.P3.Cyc

open Common.Hodge

variable {p : Nat.Primes}

/-- The coordinate integral element. -/
def slice (n : ℕ) (x : TiltInt p) : CpInt p :=
  ⟨Tilt.coord n x.val, (Tilt.coord_int_iff _ _).mpr x.property⟩

lemma slice_zero (x : TiltInt p) : slice 0 x = TiltInt.sharp x := rfl

lemma slice_pow (x : TiltInt p) (n : ℕ) :
    slice n (x ^ ((p : ℕ)^n)) = TiltInt.sharp x :=
  Subtype.ext (show Tilt.coord n (x.val^_) = Tilt.sharp x.val by
    rw [map_pow, Tilt.coord_pow])

lemma slice_pow_coord (x : TiltInt p) (n : ℕ) :
    (slice n x).val ^ ((p : ℕ)^n) = Tilt.sharp x.val := Tilt.coord_pow _ _

lemma slice_smul (g : Gp p) (n) (x : TiltInt p) : slice n (g • x) = g • slice n x :=
  Subtype.ext (Tilt.coord_smul _ _ _)

lemma slice_epsPow (n) (a : ℤ_[p]) :
    (slice n (epsPow p a)).val = algebraMap _ (Cp p) (zetaPow p n a) := epsPow_coord ..

variable {r : ℝ}

/-- The truncated coordinate is additive for precision up to one. -/
def sliceCut (n : ℕ) (hr : r ≤ 1) :
    TiltInt p →+* (CpInt p ⧸ vIdeal p r) where
  toFun x := trunc p r (slice n x)
  map_zero' := by rw [show slice n 0 = (0 : CpInt p) from Subtype.ext (map_zero _), map_zero]
  map_one' := by rw [show slice n 1 = (1 : CpInt p) from Subtype.ext (map_one _), map_one]
  map_mul' x y := by
    rw [← map_mul]
    exact congrArg _ (Subtype.ext (map_mul (Tilt.coord n) x.val y.val))
  map_add' x y := by
    obtain ⟨x,rfl⟩ := (iterateFrobeniusEquiv _ (p : ℕ) n).surjective x
    obtain ⟨y,rfl⟩ := (iterateFrobeniusEquiv _ (p : ℕ) n).surjective y
    rw [← map_add]
    change trunc p r (slice n ((x+y)^((p:ℕ)^n))) =
      trunc p r (slice n (x^((p:ℕ)^n))) + trunc p r (slice n (y^((p:ℕ)^n)))
    rw [slice_pow, slice_pow, slice_pow, ← map_add, trunc_eq]
    apply le_trans (WithTop.coe_le_coe.mpr hr)
    have h := (valp_le_iff_dvd p _ _).mpr (TiltInt.sharp_add_mod x y)
    simpa using h

lemma sliceCut_apply (n : ℕ) (hr : r ≤ 1) (x : TiltInt p) :
    sliceCut n hr x = trunc p r (slice n x) := rfl

lemma sliceCut_zero (n : ℕ) (hr : r ≤ 1) (x : TiltInt p) :
    sliceCut n hr x = 0 ↔ ↑((p : ℕ)^n*r) ≤ v x := by
  have hm : StrictMono (fun a : WithTop ℝ => ((p:ℕ)^n) • a) :=
    Monotone.strictMono_of_injective (fun _ _ h => nsmul_le_nsmul_right h _)
      (nsmul_right_injective (pow_ne_zero _ p.2.ne_zero))
  rw [sliceCut_apply, trunc_eq_zero, ← hm.le_iff_le]
  rw [← AddValuation.map_pow, slice_pow_coord, Tilt.valp_sharp, ← WithTop.coe_nsmul,
    nsmul_eq_mul, Nat.cast_pow]; rfl

lemma slice_diff (n : ℕ) (hr : r ≤ 1) (x y : TiltInt p) :
    ↑r ≤ Cp.v ((slice n x).val - (slice n y).val) ↔
      ↑((p : ℕ)^n*r) ≤ v (x-y) := by
  rw [← sliceCut_zero n hr, map_sub _ x y, sub_eq_zero, sliceCut_apply, sliceCut_apply, trunc_eq]

end BSD.P3.Cyc

end OAI.NumberTheory.BirchSwinnertonDyer
