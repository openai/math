module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ArithmeticTransfer
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction

/-!
# Number field theory: validation

Proof of the raw number field laws, as model events. Reuses in
particular:
* elementary place theory and absolute heights from
  `Transcendence.Arith`, with `Gauge.mean` on places the weighted sum;
* the ramification estimate in `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification`;
* `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.ticks_fin` (value groups) and
  `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.abs_log_sum` (height formula).
-/

public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

/-! ## Some of the facts before transfer -/

namespace Transfer.RealWorld

open OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

lemma logAbs_prime : ∀ v : Place K,
    Real.log (v.abv (prime v)) = -Real.log (prime v)
  | .inf _ => by simp [Option.elim, prime]
  | .fin v => by
    change Real.log (v.abv v.resPrime.val) = _
    rw [v.abv_resPrime, Real.log_inv]
    rfl

lemma logAbs_natCast_of_lt (v : Place K) (n : ℕ) (h : n < prime v) :
    Real.log (v.abv n) = 0 := by
  cases v with
  | inf _ => exact (Nat.not_lt_zero _ h).elim
  | fin v =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hv := v.abv_eq_one_iff (n : 𝓞 K)
    rw [v.natCast_mem] at hv
    have he := hv.mpr fun hdiv => h.not_ge (Nat.le_of_dvd hn hdiv)
    simpa using congrArg Real.log he

private lemma abs_logAbs_bound (v : Place K) (x : K) :
    |Real.log (v.abv x)| ≤ (minpoly ℚ x).natDegree * height x := by
  obtain ⟨σ, rfl⟩ := Emb.place_surjective v
  rw [σ.place_abv]
  exact σ.abs_log_abv_le x

lemma abs_logAbs_le (v : Place K) (x : K) :
    |Real.log (v.abv x)| ≤ Module.finrank ℚ K * height x :=
  (abs_logAbs_bound v x).trans <|
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| minpoly.natDegree_le ..) (height_nonneg x)

lemma abs_logAbs_natCast_le (v : Place K) (n : ℕ) :
    |Real.log (v.abv n)| ≤ height (n : K) := by
  have hd : (minpoly ℚ (n : K)).natDegree = 1 := by
    rw [← map_natCast (algebraMap ℚ K), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
  simpa only [hd, Nat.cast_one, one_mul] using abs_logAbs_bound v (n : K)

lemma logP_le (v : Place K) :
    Real.log (prime v) ≤ Module.finrank ℚ K * OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v := by
  cases v with
  | inf _ => simp [Option.elim, prime, OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step]
  | fin v =>
    have h : v.e ≤ Module.finrank ℚ K :=
      le_trans (Nat.le_mul_of_pos_right _ v.f_pos) v.place.deg_le_finrank
    change Real.log v.resPrime.val ≤ _
    rw [← v.step_pow_e, Real.log_pow, ← OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_nonneg _)

lemma step_le (v : Place K) (x : K) (h : Real.log (v.abv x) ≠ 0) :
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v ≤ |Real.log (v.abv x)| := by
  have hx : 0 < v.abv x :=
    lt_of_le_of_ne (v.abv.nonneg x) fun e => h (by rw [← e, Real.log_zero])
  have hx' : v.abv x ≠ 1 := fun e => h (by rw [e, Real.log_one])
  cases v with
  | inf _ => exact abs_nonneg _
  | fin v => exact (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.ticks_fin v x).le_abs_log hx hx'

private lemma light (f : Cost K) : Gauge.Light f := f.hasFiniteSupport

lemma mean_abs_logAbs (x : K) : mean |logAbs x| = 2 * height x :=
  OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.abs_log_sum x

lemma mean_add (a b : Cost K) : mean (a + b) = mean a + mean b :=
  Gauge.mean_add (light a) (light b)

lemma mean_smul (r : ℝ) (a : Cost K) : mean (r • a) = r * mean a :=
  Gauge.mean_mul r (light a)

lemma mean_mono {a b : Cost K} (h : a ≤ b) : mean a ≤ mean b :=
  Gauge.mean_mono (light a) (light b) h

lemma mean_arch (r) : mean (arch K r) = r :=
  Gauge.mean_arch (P := Place K) _

end Transfer.RealWorld

/-! ## Transfer -/

namespace ManySortedModel

open Transfer
open OAI.NumberTheory.Transcendence

universe u
variable {C : Type u}
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

@[expose] def costLaws : Event fun M : ManySortedModel C => M.CostLaws K := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  case ext => exact Finsupp.ext
  case lt_iff => exact lt_iff_le_not_ge
  all_goals intros; rfl

open scoped Classical in
@[expose] def meanLaws : Event fun M : ManySortedModel C => M.MeanLaws K := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact RealWorld.mean_add
  · exact RealWorld.mean_smul
  · exact RealWorld.mean_mono
  · exact Arith.Place.product_formula
  · exact RealWorld.mean_arch (K := K c)
  · exact fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact fun a b => ⟨_, fun _ => Iff.rfl⟩

@[expose] def valueLaws : Event fun M : ManySortedModel C => M.ValueLaws K := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact fun v => v.abv.nonneg
  · exact fun v _ => v.abv.eq_zero
  · exact fun v => map_mul v.abv
  · exact fun v => v.abv.add_le
  · exact fun v h => v.isNonarchimedean h
  · intros; rfl

@[expose] def primeLaws : Event fun M : ManySortedModel C => M.PrimeLaws K := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · rintro (_ | v)
    · exact iff_of_true rfl rfl
    · exact iff_of_false v.resPrime.prop.ne_zero (Arith.Place.not_isInf_fin v)
  · rintro (_ | v) h
    · exact (h rfl).elim
    · exact v.resPrime.prop.two_le
  · exact RealWorld.logAbs_prime
  · rintro (v | v) h
    · exact v.map_natCast
    · exact (Arith.Place.not_isInf_fin v h).elim
  · exact RealWorld.logAbs_natCast_of_lt
  · exact RealWorld.abs_logAbs_natCast_le

@[expose] def chargeLaws : Event fun M : ManySortedModel C => M.ChargeLaws K := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_nonneg
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_sum_le
  · rintro (_ | v)
    · change 0 + 0 = Real.log (0 : ℕ)
      simp
    · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_add_step v
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_nonneg
  · exact RealWorld.logP_le
  · exact RealWorld.step_le
  · exact fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

@[expose] def heightLaws : Event fun M : ManySortedModel C => M.HeightLaws K := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact Module.finrank_self ℚ
  · exact RealWorld.abs_logAbs_le
  · exact Module.finrank_pos
  · intro; rfl
  · exact RealWorld.mean_abs_logAbs
  · exact Arith.height_nonneg
  · exact Arith.height_zero
  · exact Arith.height_one
  · exact Arith.height_neg
  · exact Arith.height_inv
  · exact Arith.height_mul_le
  · exact Arith.height_add_le

/-- Acquire the number field laws as a model event. -/
@[expose] def nf : Event fun M : ManySortedModel C => M.NumberFieldTheory K := by
  at_generic M =>
  have := here% (fieldLaws K)
  have := here% (costLaws K)
  have := here% (meanLaws K)
  have := here% (valueLaws K)
  have := here% (primeLaws K)
  have := here% (chargeLaws K)
  have := here% (heightLaws K)
  constructor

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

/-- Acquire the change-of-field laws as a model event. -/
@[expose] def nfHom : Event fun M : ManySortedModel C => M.NFHom K L := by
  at_generic M =>
  constructor <;> transfer <;> intro c f
  · exact map_zero f
  · exact map_one f
  · exact map_add f
  · exact map_mul f
  · exact Arith.Place.abv_comap f
  · intro; simp only [RealWorld.prime, Arith.Place.base_comap]
  · intros; rfl
  · exact fun d => Arith.Place.weighted_comap f d.hasFiniteSupport
  · exact Arith.height_map f

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
