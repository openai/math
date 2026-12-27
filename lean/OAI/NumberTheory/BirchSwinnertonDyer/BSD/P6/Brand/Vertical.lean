module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Branch
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Vertical tests

A nonconstant character value in the mod-p weight ring is
transcendental over its coefficient field. In particular
primitive polynomials at it remain vertically regular.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Function Multiplicative PowerSeries

variable (p : Nat.Primes)

/-- Vertical reduction, retaining the variable. -/
def vertical : Λ p →+* PowerSeries (ZMod p.val) :=
  map PadicInt.toZMod

@[simp] lemma vertical_C (a) : vertical p (C a) = C (PadicInt.toZMod a) :=
  map_C _ _

@[simp] lemma vertical_X : vertical p X = X :=
  map_X _

@[simp] lemma coeff_vertical (n) (a) :
    coeff n (vertical p a) = PadicInt.toZMod (coeff n a) :=
  coeff_map _ _ _

@[simp] lemma constant_vertical (a) :
    constantCoeff (vertical p a) = PadicInt.toZMod (constantCoeff a) := by
  simpa only [coeff_zero_eq_constantCoeff] using coeff_vertical p 0 a

lemma vertical_surjective : Surjective (vertical p) :=
  map_surjective _ (fun x => ⟨x.val,by simp⟩)

lemma vertical_unit (a) : IsUnit (vertical p a) ↔ IsUnit a :=
  letI := IsLocalHom.of_surjective _ (vertical_surjective p)
  isUnit_map_iff _ _

lemma mod_zero (a : ℤ_[p.val]) :
    PadicInt.toZMod a = 0 ↔ (p.val : ℤ_[p.val]) ∣ a := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma C_dvd (b) (a : Λ p) : C b ∣ a ↔ ∀ n, b ∣ coeff n a := by
  constructor
  · rintro ⟨c,rfl⟩ n; simp
  · intro h
    choose f hf using h
    exact ⟨mk f, by ext n; rw [coeff_C_mul, coeff_mk,hf]⟩

lemma vertical_zero (a) : vertical p a = 0 ↔ (p.val : Λ p) ∣ a := by
  rw [← map_natCast (C (R:=ℤ_[p.val])) p.val,C_dvd]
  simp [PowerSeries.ext_iff,mod_zero]

instance : CharZero (Λ p) where
  cast_injective _ _ h := by simpa using congrArg constantCoeff h

lemma vertical_prime : Prime (p.val : Λ p) := by
  refine ⟨Nat.cast_ne_zero.mpr p.prop.ne_zero,fun u => ?_,?_⟩
  · exact ((vertical_unit p _).mpr u).ne_zero ((vertical_zero p _).mpr dvd_rfl)
  · simp [← vertical_zero,map_mul]

local instance : CharP (PowerSeries (ZMod p.val)) p.val where
  cast_eq_zero_iff n := by
    rw [← map_natCast (C (R:=ZMod p.val)),← map_zero (C (R:=ZMod p.val)),
      C_injective.eq_iff, CharP.cast_eq_zero_iff _ p.val]

lemma vertical_groupLike {x} (hx : x ≠ 1) :
    vertical p (groupLike p x).val ≠ 1 := by
  intro e
  have ne : x.toAdd ≠ 0 := fun h => hx (toAdd.injective h)
  let u := PadicInt.unitCoeff ne
  let i := x.toAdd.valuation
  have d := map_dvd (vertical p) (groupLike_dvd p x.toAdd u⁻¹.val)
  have k : u⁻¹.val * x.toAdd = ((p.val ^ i : ℕ) : ℤ_[p.val]) := by
    rw [Nat.cast_pow,Units.inv_mul_eq_iff_eq_mul]
    exact PadicInt.unitCoeff_spec ne
  rw [map_sub,map_one,ofAdd_toAdd,e,sub_self,zero_dvd_iff,k,groupLike_nat,
    map_sub,map_pow,map_add,map_one,vertical_X,add_pow_char_pow,one_pow,
    add_sub_cancel_left] at d
  exact pow_ne_zero _ X_ne_zero d

/-- Vertical nonconstancy. -/
def Rich (x : Λ p) : Prop :=
  vertical p x ≠ C (constantCoeff (vertical p x))

lemma rich_groupLike {x} (hx : x ≠ 1) :
    Rich p (groupLike p x).val := by
  simpa [Rich] using vertical_groupLike p hx

variable {p}

lemma Rich.scale {x} (hx : Rich p x) (u : ℤ_[p.val]ˣ) :
    Rich p (C u.val * x) := by
  unfold Rich
  rw [map_mul,vertical_C,map_mul,constantCoeff_C,map_mul]
  exact fun e => hx (((u.isUnit.map _).map _).mul_right_inj.mp e)

lemma rich_char (τ : Branch p) {x} (hx : index p x ≠ 1) :
    Rich p (char τ x).val := by
  rw [val_char]
  exact (rich_groupLike p hx).scale _

lemma rich_char_nat (τ : Branch p) (n : ℕ) (hn : 1 < n)
    (x : ℤ_[p.val]ˣ) (hx : x.val = n) :
    Rich p (char τ x).val := by
  apply rich_char _ (index_ne_one _ _)
  intro k
  have : n ^ period p = 1 :=
    Nat.cast_injective (R:=ℤ_[p.val]) (by rw [Nat.cast_pow, ← hx,
      ← Units.val_pow_eq_pow_val,k,Units.val_one,Nat.cast_one])
  exact (one_lt_pow₀ hn (period_pos p).ne').ne' this

lemma Rich.inv {u : (Λ p)ˣ} (hu : Rich p u.val) :
    Rich p u⁻¹.val := by
  intro h
  apply hu
  apply ((u⁻¹.isUnit.map (vertical p)).mul_right_inj).mp
  rw [← map_mul,Units.inv_mul,map_one]
  nth_rw 1 [h]
  rw [← map_mul,← map_mul,← map_mul,Units.inv_mul]
  simp

lemma Rich.trans {x} (hx : Rich p x) {P : Polynomial (ZMod p.val)}
    (hne : P ≠ 0) : P.eval₂ C (vertical p x) ≠ 0 := by
  obtain ⟨Q,e,h⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne
    (constantCoeff (vertical p x))
  nth_rw 1 [e]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_X,Polynomial.eval₂_C]
  apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hx))
  intro hz
  apply h
  rw [Polynomial.dvd_iff_isRoot]
  have z := congrArg constantCoeff hz
  rw [Polynomial.hom_eval₂,map_zero,show constantCoeff.comp C =
    RingHom.id (ZMod p.val) from RingHom.ext fun _ => constantCoeff_C _] at z
  exact z

lemma Rich.eval₂ {x} (hx : Rich p x) {P : Polynomial ℤ_[p.val]}
    (h : ¬ (p.val : Polynomial ℤ_[p.val]) ∣ P) :
    ¬ (p.val : Λ p) ∣ P.eval₂ C x := by
  rw [← vertical_zero,Polynomial.hom_eval₂,
    show (vertical p).comp C = C.comp PadicInt.toZMod from RingHom.ext (vertical_C p),
    ← Polynomial.eval₂_map]
  apply hx.trans
  intro e
  apply h
  rw [← map_natCast (Polynomial.C (R:=ℤ_[p.val])), Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [← mod_zero,← Polynomial.coeff_map,e,Polynomial.coeff_zero]

lemma Rich.eval₂_of_coeff {x} (hx : Rich p x) {P : Polynomial ℤ_[p.val]}
    {i} (h : IsUnit (P.coeff i)) :
    ¬ (p.val : Λ p) ∣ P.eval₂ C x := by
  apply hx.eval₂
  intro d
  rw [← map_natCast (Polynomial.C (R:=ℤ_[p.val] )), Polynomial.C_dvd_iff_dvd_coeff] at d
  exact (h.map PadicInt.toZMod).ne_zero ((mod_zero p _).mpr (d i))

lemma Rich.aeval {x} (hx : Rich p x) {P : Polynomial ℤ_[p.val]}
    (h : ¬ (p.val : Polynomial ℤ_[p.val]) ∣ P) :
    ¬ (p.val : Λ p) ∣ Polynomial.aeval x P :=
  hx.eval₂ h

variable (p)

lemma vertical_separated {a : Λ p}
    (h : ∀ i : ℕ, (p.val : Λ p)^i ∣ a) : a = 0 := by
  ext n
  rw [map_zero]
  by_contra ne
  have m : {y | y ≠ coeff n a} ∈ nhds 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm ne)
  obtain ⟨i,_,k⟩ := (red_basis p 0).mem_iff.mp m
  have d := h i
  rw [← map_natCast (C (R:=ℤ_[p.val])), ← map_pow,C_dvd] at d
  apply k (show red p i (coeff n a) = red p i 0 from ?_) rfl
  rw [map_zero,red,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact d n

lemma vertical_factor {a : Λ p} (hne : a ≠ 0) :
    ∃ (i : ℕ) (b : Λ p), ¬ (p.val : Λ p) ∣ b ∧ a = (p.val : Λ p)^i * b := by
  classical
  obtain ⟨j,hj⟩ := not_forall.mp (mt (vertical_separated p (a:=a)) hne)
  induction j with
  | zero => simp at hj
  | succ j ih =>
    by_cases hd : (p.val : Λ p)^j ∣ a
    · obtain ⟨b,e⟩ := hd
      refine ⟨j,b,?_,e⟩
      rintro ⟨c,hc⟩
      exact hj ⟨c,by rw [e,hc,pow_succ,mul_assoc]⟩
    · exact ih hd

lemma vertical_initial {a : Λ p} (h : ¬ (p.val : Λ p) ∣ a) :
    ∃ (d : ℕ) (u : (Λ p)ˣ), (p.val : Λ p) ∣ a - X^d * u.val := by
  rw [← vertical_zero] at h
  obtain ⟨b,e⟩ := vertical_surjective p (vertical p a).divXPowOrder
  obtain ⟨u,rfl⟩ : IsUnit b := (vertical_unit p b).mp (by
    rw [e]; exact isUnit_divided_by_X_pow_order h)
  refine ⟨(vertical p a).order.toNat,u,?_⟩
  rw [← vertical_zero,map_sub,map_mul,map_pow, vertical_X,e,
    X_pow_order_mul_divXPowOrder,sub_self]

open Filter

universe u

private lemma high (d : ℕ) :
    ∀ᶠ j : ℕ in atTop, d*j+1 < p.val^j := by
  have sq (j : ℕ) (hj : 4 ≤ j) : j*j ≤ p.val^j := by
    induction j, hj using Nat.le_induction with
    | base => exact (Nat.pow_le_pow_left p.prop.two_le 4)
    | succ j hj ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith) (Nat.mul_le_mul ih p.prop.two_le)
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (d+1)] with j hj k
  exact lt_of_lt_of_le (by nlinarith) (sq j hj)

lemma detect_vertical (a : Λ p) :
    ∀ᶠ j : ℕ in atTop, ∀ {R : Type u} [CommRing R] [IsDomain R],
      ¬ IsUnit (p.val : R) → ∀ f : Λ p →+* R,
      IsPrimitiveRoot (f (1+X)) (p.val^j) →
      (p.val : R) ∣ f a → (p.val : Λ p) ∣ a := by
  by_cases ha : (p.val : Λ p) ∣ a
  · exact Eventually.of_forall (by intros; exact ha)
  obtain ⟨d,v,h⟩ := vertical_initial p ha
  filter_upwards [high p d] with j hj
  intro R _ _ hp f hz hd
  exfalso
  have e := map_dvd f h
  rw [map_natCast,map_sub,map_mul,map_pow, dvd_sub_right hd,
    (v.isUnit.map f).dvd_mul_right] at e
  rw [map_add,map_one] at hz
  have ne : f X ≠ 0 := by
    intro k
    exact hz.ne_one (by omega) (by rw [k,add_zero])

  obtain ⟨z,_,hz⟩ := hz.self_sub_one_pow_dvd_order hj
  rw [Nat.cast_pow,add_sub_cancel_left] at hz
  have ord : f X ^ (d*j+1) ∣ f X ^ (d*j) :=
    dvd_trans (show _ ∣ (p.val : R)^j from ⟨z,hz.trans (mul_comm ..)⟩)
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd e _)
  obtain ⟨b,hb⟩ := ord
  rw [pow_succ,mul_assoc] at hb
  have u : IsUnit (f X) := isUnit_iff_dvd_one.mpr
    ⟨b,mul_left_cancel₀ (pow_ne_zero _ ne) ((mul_one _).trans hb)⟩
  exact hp (isUnit_of_dvd_unit e (u.pow d))

private lemma detect_zero' (a : Λ p) :
    ∀ᶠ j : ℕ in atTop, ∀ {R : Type u} [CommRing R] [IsDomain R],
      ¬ IsUnit (p.val : R) → (p.val : R) ≠ 0 → ∀ f : Λ p →+* R,
      IsPrimitiveRoot (f (1+X)) (p.val^j) →
      f a = 0 → a = 0 := by
  by_cases ha : a = 0
  · exact Eventually.of_forall (by intros; exact ha)
  obtain ⟨i,b,hb,rfl⟩ := vertical_factor p ha
  filter_upwards [detect_vertical.{u} p b] with j hj
  intro R _ _ hp hne f hz e
  rw [map_mul,map_pow,map_natCast] at e
  exact (hb (hj hp f hz (by rw [(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hne)]; exact dvd_zero _))).elim

lemma detect_zero (a : Λ p) :
    ∀ᶠ j : ℕ in atTop, ∀ {R : Type u} [CommRing R] [IsDomain R],
      (p.val : R) ≠ 0 → ∀ f : Λ p →+* R,
      IsPrimitiveRoot (f (1+X)) (p.val^j) →
      f a = 0 → a = 0 := by
  filter_upwards [detect_zero'.{u} p a] with j hj
  intro R _ _ hp f hz e
  let := IsLocalHom.of_surjective _ f.rangeRestrict_surjective
  have hu : ¬ IsUnit (p.val : f.range) := by
    rw [← map_natCast f.rangeRestrict,isUnit_map_iff]
    exact (vertical_prime p).not_isUnit
  refine hj hu ?_ f.rangeRestrict
    (IsPrimitiveRoot.of_map_of_injective (f:=f.range.subtype) hz Subtype.val_injective)
    (Subtype.ext e)
  intro k
  exact hp (by simpa using congrArg f.range.subtype k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
