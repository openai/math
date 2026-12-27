module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Octic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Arith.Frame.Small
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Class and unit calculations in the octic field
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Five.Arith.Frame

set_option autoImplicit false

open NumberField
open scoped nonZeroDivisors

variable {L : Type} [Field L] [NumberField L] (s : Frame L)
  {I J : Ideal (𝓞 L)}

private def Stable (I : Ideal (𝓞 L)) : Prop :=
  ∃ a b : 𝓞 L, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * s.turn (s.turn I)

private lemma stable_self (h : s.turn (s.turn I) = I) : s.Stable I :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h]⟩

private lemma mul_stable (hi : s.Stable I) (hj : s.Stable J) : s.Stable (I * J) := by
  obtain ⟨a, b, ha, hb, e⟩ := hi
  obtain ⟨c, d, hc, hd, f⟩ := hj
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    mul_mul_mul_comm, e, f, mul_mul_mul_comm, s.turn_mul, s.turn_mul]

private lemma principal (hj : s.Stable J) {x : 𝓞 L}
    (hx : x ≠ 0) (h : J * I = Ideal.span {x}) :
    s.Stable I := by
  obtain ⟨a, b, ha, hb, e⟩ := hj
  refine ⟨b * s.r (s.r x), a * x, mul_ne_zero hb (by simp [hx]), mul_ne_zero ha hx, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    ← s.turn_span, ← s.turn_span, ← h, s.turn_mul, s.turn_mul, ← mul_assoc, ← e]
  ac_rfl

private lemma factors
    (h : ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → 10 ∉ P → P.absNorm ∣ I.absNorm → s.Stable P) :
    s.Stable I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    apply s.stable_self
    simp
  | h₂ I hu =>
    apply s.stable_self
    have e : I.absNorm = 1 := Nat.isUnit_iff.mp (hu.map Ideal.absNorm)
    simp [Ideal.absNorm_eq_one_iff.mp e]
  | h₃ I P _ hp ih =>
    rw [map_mul] at h
    apply s.mul_stable
    · have hn := hp.ne_zero
      have hp' := (Ideal.prime_iff_isPrime hn).mp hp
      by_cases hm : 10 ∈ P
      · exact s.stable_self (s.fixed hp' hn hm)
      exact h P hp' hn hm (dvd_mul_right ..)
    · exact ih fun Q hq hn hm hd => h Q hq hn hm (dvd_trans hd (dvd_mul_left ..))

private lemma small_stable {P : Ideal (𝓞 L)} (hp : P.IsPrime) (hn : P ≠ ⊥) (h : 10 ∉ P)
    (hq : P.absNorm < 91) :
    s.Stable P := by
  induction he : P.absNorm using Nat.strong_induction_on generalizing P with
  | _ k ih =>
    subst k
    obtain ⟨x, hx, c, hc, e⟩ := s.small hp hn h hq
    have nz : P.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hn
    obtain ⟨J, hJ⟩ : P ∣ Ideal.span {x} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    apply s.principal _ _ ((mul_comm J P).trans hJ.symm)
    swap
    · intro z
      have nz' : c ≠ 0 := by rcases hc with h|h|h|h <;> omega
      exact mul_ne_zero nz nz' (by rw [← e, ← absNorm, z];simp)
    · rw [← absNorm, hJ, map_mul] at e
      apply s.factors
      intro Q hQ hn' hm hd
      rw [mul_left_cancel₀ nz e] at hd
      have lt := s.lower hQ hm hc hd
      exact ih _ lt hQ hn' hm (lt.trans hq) rfl

open InfinitePlace

include s in
lemma real : nrRealPlaces L = 0 := by
  have ei : (s.i : L) ^ 2 = -1 := by exact_mod_cast s.sq
  have e : orderOf (s.i:L) = 4 := by
    change _ = 2 ^ (1+1:ℕ)
    exact orderOf_eq_prime_pow (by grind) (by grind)
  apply IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide : 2 < 4)
  exact e ▸ IsPrimitiveRoot.orderOf (s.i:L)

include s in
lemma complex : nrComplexPlaces L = 4 := by
  have := card_add_two_mul_card_eq_rank L
  rw [s.real, s.degree] at this
  omega

private lemma stable (hi : I ≠ 0) : s.Stable I := by
  obtain ⟨J, he, h⟩ := exists_ideal_in_class_of_norm_le
    (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩)⁻¹
  obtain ⟨x, hx, e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
  apply s.principal (s.factors ?_) hx e
  intro P hp hn hm hd
  apply s.small_stable hp hn hm
  apply lt_of_le_of_lt (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J) hd)
  rw [← Nat.cast_lt (α := ℝ)]
  rw [s.degree, s.complex] at h
  have root : Real.sqrt |(discr L : ℝ)| ≤ 14320 := by
    rw [Real.sqrt_le_left (by norm_num),
      ← show ((discr L).natAbs : ℝ) = |(discr L : ℝ)| from by simp]
    exact_mod_cast le_trans (Nat.le_of_dvd (by decide) s.disc) (by decide)
  apply lt_of_le_of_lt h
  calc
    _ ≤ ((4:ℝ)/3.14) ^ 4 * ((Nat.factorial 8)/(8:ℝ) ^ 8 * 14320) := by
      push_cast
      gcongr
      exact Real.pi_gt_d2.le
    _ < _ := by norm_num [Nat.factorial]

open IsDedekindDomain FractionalIdeal

private def ord (v : HeightOneSpectrum (𝓞 L)) (x : L) : ℤ :=
  count L v (spanSingleton (𝓞 L)⁰ x)

variable (v : HeightOneSpectrum (𝓞 L))

private lemma ord_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x * y) = ord v x + ord v y := by
  rw [ord, ← spanSingleton_mul_spanSingleton, count_mul]
  · rfl
  · exact spanSingleton_eq_zero_iff.not.mpr hx
  · exact spanSingleton_eq_zero_iff.not.mpr hy

private lemma ord_pow (x : L) (n : ℕ) :
    ord v (x ^ n) = n * ord v x := by
  rw [ord, ← spanSingleton_pow, count_pow]
  rfl

private lemma ord_int {x : 𝓞 L} (hx : x ≠ 0) :
    ord v x = multiplicity v.asIdeal (Ideal.span {x}) := by
  have hn : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  change count L v (spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L x)) = _
  rw [← coeIdeal_span_singleton, count_coe L v hn]
  congr 1
  have e := congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hn)
  rw [HeightOneSpectrum.maxPowDividing, map_pow, map_pow] at e
  exact pow_right_strictMono₀ (by
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
    omega) |>.injective e

private lemma ord_turn {x : 𝓞 L} (hx : x ≠ 0) (h : 10 ∈ v.asIdeal) :
    ord v (s.τ (s.τ x)) = ord v x := by
  rw [← s.val_r, ← s.val_r, ord_int v hx, ord_int v (by simp [hx])]
  conv_lhs => rw [← s.turn_span, ← s.turn_span, ← s.fixed v.isPrime v.ne_bot h]
  let e : Ideal (𝓞 L) ≃* Ideal (𝓞 L) := { s.turn with map_mul' := s.turn_mul }
  congr 1
  exact multiplicity_map_eq (e.trans e)

private lemma fifth (hi : I ≠ ⊥)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), 5 ∣ multiplicity v.asIdeal I) :
    ∃ J : Ideal (𝓞 L), J ^ 5 = I := by
  choose n hn using h
  refine ⟨∏ᶠ v, v.asIdeal ^ n v, ?_⟩
  rw [finprod_pow]
  · simpa only [← pow_mul', ← hn] using Ideal.finprod_heightOneSpectrum_pow_multiplicity hi
  exact (Ideal.finite_factors hi).subset fun v hv => by
    by_contra nd
    have : multiplicity v.asIdeal I = 0 := multiplicity_eq_zero_of_not_dvd nd
    have := hn v
    exact hv (by dsimp only; rw [show n v = 0 by omega, pow_zero])

private lemma turn_pow (I) (n : ℕ) : s.turn (I ^ n) = s.turn I ^ n := Ideal.map_pow ..

private lemma associate {x : 𝓞 L} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), 5 ∣ ord v x) :
    ∃ (a b : 𝓞 L) (u : (𝓞 L)ˣ), a ≠ 0 ∧ b ≠ 0 ∧
      a ^ 5 * x * u = b ^ 5 * s.r (s.r x) := by
  have nz := Ideal.span_singleton_eq_bot.not.mpr hx
  obtain ⟨J, hJ⟩ := fifth nz (fun v => by
    specialize h v
    rw [ord_int v hx] at h
    exact_mod_cast h)
  obtain ⟨a, b, ha, hb, e⟩ := s.stable (I := J) (by intro z; exact nz (by rw [← hJ, z];simp))
  have : Ideal.span {a ^ 5 * x} = Ideal.span {b ^ 5 * s.r (s.r x)} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
      ← s.turn_span, ← s.turn_span, ← hJ, s.turn_pow, s.turn_pow,
      ← mul_pow, ← mul_pow, e]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp this
  exact ⟨a, b, u, ha, hb, hu⟩

def inc : (𝓞 L)ˣ →* L :=
  (algebraMap (𝓞 L) L).toMonoidHom.comp (Units.coeHom _)

private lemma integral {x : 𝓞 L} (hx : (x:L) ≠ 0)
    {y : L} (hy : s.τ (s.τ x) = (x:L) ^ 4 * y ^ 5)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), 10 ∉ v.asIdeal → 5 ∣ ord v x) :
    ∃ (u : (𝓞 L)ˣ) (z : L), (x:L) = inc u * z ^ 5 := by
  have hn := RingOfIntegers.coe_ne_zero_iff.mp hx
  have ny : y ≠ 0 := by intro e; simp [e, hn] at hy
  have allv (v : HeightOneSpectrum (𝓞 L)) : 5 ∣ ord v x := by
    by_cases hv : 10 ∈ v.asIdeal
    · have he := s.ord_turn v hn hv
      rw [hy, ord_mul _ (pow_ne_zero _ hx) (pow_ne_zero _ ny), ord_pow, ord_pow] at he
      omega
    exact h v hv
  obtain ⟨a, b, u, -, hb, e⟩ := s.associate hn allv
  have eq : (a:L) ^ 5 * x * inc u = (b:L) ^ 5 * s.τ (s.τ x) :=
    congrArg (fun z : 𝓞 L => (z:L)) e
  rw [hy] at eq
  have nb : (b:L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  have cube : (x:L) ^ 3 = inc u * ((a:L)/(b * y)) ^ 5 := by
    field_simp
    apply mul_left_cancel₀ hx
    linear_combination -eq
  refine ⟨u ^ 2, ((a:L)/(b * y)) ^ 2/x, ?_⟩
  rw [map_pow, div_pow, pow_right_comm _ 2 5, ← mul_div_assoc, ← mul_pow, ← cube]
  field_simp

lemma unit {x : L} (hx : x ≠ 0)
    {y : L} (hy : s.τ x = x ^ 2 * y ^ 5)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), 10 ∉ v.asIdeal →
      5 ∣ count L v (spanSingleton (𝓞 L)⁰ x)) :
    ∃ (u : (𝓞 L)ˣ) (z : L), x = inc u * z ^ 5 := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (𝓞 L) x
  have nb : (b:L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  let X := a * b ^ 4
  have eq : (X:L) = x * b ^ 5 := by
    change (a:L) * (b:L) ^ 4 = _
    rw [show (a:L) = x * b from (div_eq_iff nb).mp e]
    ring
  have f : s.τ (s.τ X) = (X:L) ^ 4 *
      (y ^ 2 * s.τ y * s.τ (s.τ b)/(b:L) ^ 4) ^ 5 := by
    simp only [eq, map_mul, map_pow, hy]
    field_simp
  obtain ⟨u, z, g⟩ := s.integral (by rw [eq]; exact mul_ne_zero hx (pow_ne_zero _ nb)) f
    (fun v hv => by
      rw [eq, ord_mul _ hx (pow_ne_zero _ nb), ord_pow]
      exact dvd_add (h v hv) (dvd_mul_right ..))
  refine ⟨u, z/b, ?_⟩
  rw [div_pow, ← mul_div_assoc, ← g, eq, mul_div_cancel_right₀ _ (pow_ne_zero _ nb)]

abbrev KummerSpace (L : Type) [Field L] := Lˣ ⧸ (powMonoidHom 5).range

def μ : Lˣ →* KummerSpace L := QuotientGroup.mk' _

omit [NumberField L] in
lemma class_eq (a b : Lˣ) :
    μ a = μ b ↔ ∃ z : L, (a:L) = (b:L) * z ^ 5 := by
  rw [eq_comm]
  unfold μ
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, e⟩
    exact ⟨z, congrArg Units.val e.symm⟩
  · rintro ⟨z, e⟩
    have nz : z ≠ 0 := by rintro rfl; simp at e
    exact ⟨_, ⟨Units.mk0 z nz, rfl⟩, Units.ext e.symm⟩

def emb : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom

def T (s : Frame L) : (𝓞 L)ˣ →* (𝓞 L)ˣ := Units.map (s.r : 𝓞 L →+* 𝓞 L).toMonoidHom

def τu (s : Frame L) : Lˣ →* Lˣ := Units.map (s.τ : L →+* L).toMonoidHom

lemma emb_T (x) : emb (s.T x) = s.τu (emb x) := Units.ext rfl

omit [NumberField L] in
lemma μ_pow (a : Lˣ) : μ a ^ 5 = 1 := by
  rw [← map_pow, ← μ.map_one, class_eq]
  exact ⟨a, by simp⟩

private lemma map_τ {a b : Lˣ} (h : μ a = μ b) :
    μ (s.τu a) = μ (s.τu b) := by
  rw [class_eq] at h ⊢
  obtain ⟨z, e⟩ := h
  use s.τ z
  change s.τ a = s.τ b * _
  rw [e, map_mul, map_pow]

structure Lift (s : Frame L) (x : Lˣ) (u : (𝓞 L)ˣ) : Prop where
  anti : s.T (s.T u) = u⁻¹
  base : μ (emb u) = μ x
  turn : μ (emb (s.T u)) = μ x ^ 2

lemma lift {x : Lˣ}
    {y : L} (hy : s.τ x = (x:L) ^ 2 * y ^ 5)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), 10 ∉ v.asIdeal →
      5 ∣ count L v (spanSingleton (𝓞 L)⁰ (x:L))) :
    ∃ u, s.Lift x u := by
  obtain ⟨u, z, e⟩ := s.unit x.ne_zero hy h
  have eu : μ (emb u) = μ x := ((class_eq ..).mpr ⟨z, e⟩).symm
  have ex : μ (s.τu x) = μ (x ^ 2) := (class_eq ..).mpr ⟨y, hy⟩
  have e1 : μ (emb (s.T u)) = μ (x ^ 2) := by rw [s.emb_T, s.map_τ eu, ex]
  have e2 : μ (emb (s.T (s.T u))) = (μ x)⁻¹ := by
    rw [s.emb_T, s.map_τ e1, map_pow, map_pow, ex, map_pow, ← pow_mul, eq_inv_iff_mul_eq_one,
      ← pow_succ]
    exact μ_pow x
  let w := (u/s.T (s.T u)) ^ 3
  have hw : μ (emb w) = μ x := by
    simp only [w, map_pow, map_div, eu, e2]
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    change _ ^ (5+1:ℕ) = _
    rw [pow_succ, μ_pow]
    exact one_mul (μ x)
  refine ⟨w, ?_, hw, by rw [s.emb_T, s.map_τ hw, ex, map_pow]⟩
  have h4 : s.T (s.T (s.T (s.T u))) = u := Units.ext (s.rperiod _)
  simp [w, h4, ← inv_pow]

end BSD.P6.Five.Arith.Frame

/-!
## The eigenspace calculation on units
-/

namespace BSD.P6.Five.Arith.Frame

set_option autoImplicit false

open NumberField

variable {L : Type} [Field L] [NumberField L] (s : Frame L)

private def length (a b : ℤ) : ℕ := (a ^ 2+b ^ 2).toNat

/-- On the anti-part, division by 2-τ. -/
private lemma divide {a b : ℤ} (h : 5 ∣ a + 2 * b) :
    ∃ a' b' : ℤ, 2 * a-b = 5 * a' ∧ a + 2 * b = 5 * b' ∧
      length a b = 5 * length a' b' := by
  obtain ⟨b', h⟩ := h
  have e : a = 5 * b' - 2 * b := by omega
  subst a
  refine ⟨2 * b'-b, b', by ring, h, ?_⟩
  unfold length
  rw [show (5 * b'-2 * b) ^ 2+b ^ 2 = 5 * ((2 * b'-b) ^ 2+b'^2) by ring,
    Int.toNat_mul (by decide) (by positivity)]
  rfl

private def mono (u : (𝓞 L)ˣ) (a b : ℤ) := u ^ a * s.T u ^ b

private def Rel (u v : (𝓞 L)ˣ) (n : ℕ) : Prop :=
  ∃ a b c d, length a b + length c d = n ∧ s.mono u a b * s.mono v c d = 1

private lemma relation (u v : (𝓞 L)ˣ) : ∃ n, 0 < n ∧ s.Rel u v n := by
  let f : Fin 4 → Additive (𝓞 L)ˣ :=
    fun i => Additive.ofMul (![u, s.T u, v, s.T v] i)
  have nd : ¬LinearIndependent ℤ f := by
    intro lin
    have := lin.fintype_card_le_finrank
    rw [NumberField.Units.finrank_eq, NumberField.Units.rank,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      s.real, s.complex, Fintype.card_fin] at this
    contradiction
  obtain ⟨g, h, i, hi⟩ := Fintype.not_linearIndependent_iff.mp nd
  rw [Fin.sum_univ_four, add_assoc] at h
  refine ⟨_, ?_, g 0, g 1, g 2, g 3, rfl, congrArg Additive.toMul h⟩
  unfold length
  rw [← Int.toNat_add (by positivity) (by positivity), Int.lt_toNat, Nat.cast_zero]
  fin_cases i <;> simp at hi <;> positivity

private lemma scale_mono {u : (𝓞 L)ˣ} (hu : s.T (s.T u) = u⁻¹)
    {a b a' b' : ℤ} (ha : 2 * a-b = 5 * a') (hb : a+2 * b = 5 * b') :
    s.mono u a' b' ^ 5 = s.mono u a b ^ 2 * s.T (s.mono u a b) := by
  simp only [mono, map_mul, map_zpow, hu, mul_pow]
  change (u ^ a') ^ (5:ℤ) * (s.T u ^ b') ^ (5:ℤ) = _
  rw [← zpow_mul, ← zpow_mul]
  rw [mul_comm a', mul_comm b', ← ha, ← hb]
  rw [zpow_sub, zpow_add, zpow_mul', zpow_mul', inv_zpow]
  norm_cast
  ac_rfl

private lemma primitive {u v : (𝓞 L)ˣ}
    (hu : s.T (s.T u) = u⁻¹) (hv : s.T (s.T v) = v⁻¹) :
    ∃ a b c d, s.mono u a b * s.mono v c d = 1 ∧
      ¬ ((5 ∣ a+2 * b) ∧ (5 ∣ c+2 * d)) := by
  obtain ⟨n, hn, hr⟩ := s.relation u v
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨a, b, c, d, e, h⟩ := hr
    by_cases H : (5 ∣ a+2 * b) ∧ (5 ∣ c+2 * d)
    swap; · exact ⟨a, b, c, d, h, H⟩
    obtain ⟨a', b', ha, hb, hab⟩ := divide H.1
    obtain ⟨c', d', hc, hd, hcd⟩ := divide H.2
    apply ih (length a' b' + length c' d') (by omega) (by omega)
    refine ⟨a', b', c', d', rfl, ?_⟩
    have eq : (s.mono u a' b' * s.mono v c' d') ^ 5 = 1 := by
      rw [mul_pow, s.scale_mono hu ha hb, s.scale_mono hv hc hd, mul_mul_mul_comm,
        ← map_mul, ← mul_pow, h, map_one, one_pow, mul_one]
    exact Units.ext (Subtype.ext (s.no_mu _ (congrArg inc eq)))

private lemma μ_mono {x u} (hu : s.Lift x u) (a b : ℤ) :
    μ (emb (s.mono u a b)) = μ x ^ (a+2 * b) := by
  rw [mono, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, hu.base, hu.turn,
    zpow_add, zpow_mul (μ x)]
  rfl

private lemma dependent {x y u v} (hu : s.Lift x u) (hv : s.Lift y v) :
    ∃ a b : ℤ, μ x ^ a * μ y ^ b = 1 ∧ ¬ ((5 ∣ a) ∧ (5 ∣ b)) := by
  obtain ⟨a, b, c, d, h, H⟩ := s.primitive hu.anti hv.anti
  refine ⟨_, _, ?_, H⟩
  rw [← s.μ_mono hu, ← s.μ_mono hv, ← map_mul, ← map_mul, h, map_one, map_one]

private lemma solve {G : Type} [Group G] {x y : G} (hx : x ≠ 1)
    (h1 : x ^ 5 = 1) (h2 : y ^ 5 = 1)
    {a b : ℤ} (h : x ^ a * y ^ b = 1) (hn : ¬((5 ∣ a) ∧ (5 ∣ b))) :
    ∃ n : ℕ, y = x ^ n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hy : y ^ (5:ℤ) = 1 := by exact_mod_cast h2
  have ox : orderOf x = 5 := orderOf_eq_prime h1 hx
  have hb : ¬5 ∣ b := by
    rintro ⟨c, rfl⟩
    rw [zpow_mul, hy, one_zpow, mul_one] at h
    apply hn
    refine ⟨?_, dvd_mul_right ..⟩
    have := orderOf_dvd_iff_zpow_eq_one.mpr h
    simpa [ox] using this
  have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨c, d, e⟩ := p.coprime_iff_not_dvd.mpr hb
  have r : y ^ b = x ^ (-a) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right h
  let k := -a * d
  have z : y = x ^ k := by
    calc
      _ = y ^ (c * 5 + d * b) := by rw [e, zpow_one]
      _ = x ^ k := by rw [zpow_add, zpow_mul', hy, one_zpow, one_mul,
        zpow_mul', r, ← zpow_mul]
  rw [zpow_eq_zpow_emod' _ h1,
    ← Int.toNat_of_nonneg (Int.emod_nonneg k (by decide : (↑(5:ℕ):ℤ) ≠ 0)), zpow_natCast] at z
  exact ⟨_, z⟩

private lemma linear :
    ∃ x, ∀ y v, s.Lift y v → ∃ n : ℕ, μ y = μ x ^ n := by
  by_cases h : ∃ x u, s.Lift x u ∧ μ x ≠ 1
  · obtain ⟨x, u, hu, hx⟩ := h
    use x
    intro y v hv
    obtain ⟨a, b, e, hn⟩ := s.dependent hu hv
    exact solve hx (μ_pow _) (μ_pow _) e hn
  · push Not at h
    exact ⟨1, fun y v hv => ⟨0, (h y v hv).trans (pow_zero (μ (L:=L) 1)).symm⟩⟩

private def octic : Octic L where
  degree := s.degree
  i := s.i
  t := s.t
  τ := s.τ
  sq := by exact_mod_cast s.sq
  fourth := congrArg (fun x : 𝓞 L => (x:L)) s.fourth
  map_i := s.on_i
  map_t := s.on_t
  line := by
    obtain ⟨x, hx⟩ := s.linear
    refine ⟨x, x.ne_zero, ?_⟩
    rintro y hy ⟨z, e⟩ h
    obtain ⟨v, hv⟩ := s.lift (x := Units.mk0 y hy) e h
    obtain ⟨n, hn⟩ := hx _ v hv
    rw [← map_pow, class_eq] at hn
    exact ⟨n, hn⟩

end BSD.P6.Five.Arith.Frame

namespace BSD.P6.Five

public theorem existsOctic : ExistsOctic := by
  obtain ⟨L, _, _, ⟨s⟩⟩ := Arith.exists_frame
  exact ⟨L, _, _, ⟨s.octic⟩⟩

end BSD.P6.Five

end OAI.NumberTheory.BirchSwinnertonDyer
