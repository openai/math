module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Chime
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Finiteness of Frobenius relation kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Chime

open Function Polynomial NumberField

def Unison (A : AV ℚ) (v : Nat.Primes) : Prop :=
  ∀ p : Nat.Primes, p.val = 3 ∨ p.val = 5 →
    p ≠ v ∧ A.ρₙ p (ratPlace v).arithFrob = 1

variable {A : AV ℚ} {v : Nat.Primes} (c : Chime A v)

private lemma one {p} (e : c.Echo p)
    (h : A.ρₙ p (ratPlace v).arithFrob = 1) (i : Fin (2 * A.dim)) :
    e.note (some i) = 1 := by
  have he : (A.ρₙ p (ratPlace v).arithFrob).toLinearMap = 1 :=
    congrArg LinearEquiv.toLinearMap h
  have hy := e.audible_root i
  rw [GS.shortPoly, he, LinearMap.charpoly_one, Polynomial.map_pow, Polynomial.map_sub,
    map_X, Polynomial.map_one, IsRoot, eval_pow, eval_sub, eval_X, eval_one] at hy
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy)

lemma unsquared (hu : Unison A v) (i : Fin (2 * A.dim)) :
    c.t (some i) ^ 2 ≠ c.t none := by
  rw [c.bound]
  intro h
  let Q : Polynomial ℚ := X ^ 2 - C (v.val:ℚ)
  have hmin : Q = minpoly ℚ (c.t (some i)) := by
    apply minpoly.eq_of_irreducible_of_monic
    · refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
      have : IsSquare (v.val : ℚ) := ⟨b, by rw [← hb, sq]⟩
      exact v.prop.prime.not_isSquare (Rat.isSquare_natCast_iff.mp this)
    · simp [Q, h]
    · exact monic_X_pow_sub_C _ (by decide)
  obtain ⟨P, r⟩ := c.rational
  have pos := form_root c.t i
  have neg : (form c.t).IsRoot (-c.t (some i)) := by
    rw [r, IsRoot, eval_map] at pos ⊢
    change aeval (-c.t (some i)) P = 0
    apply zero_dvd_iff.mp
    have hQ : aeval (-c.t (some i)) Q = 0 := by simp [Q, h]
    rw [← hQ, hmin]
    exact map_dvd _ (minpoly.dvd ℚ _ pos)
  obtain ⟨j, hj⟩ := (form_root_iff ..).mp neg
  let p : Nat.Primes := ⟨3, by decide⟩
  obtain ⟨ne, h1⟩ := hu p (.inl rfl)
  obtain ⟨e⟩ := c.echo_exists ne
  have n : e.note (some j) = -e.note (some i) := by
    have : e.w (some j) = -e.w (some i) :=
      Subtype.ext (by rw [←e.lift] at hj; exact hj)
    rw [Echo.note, comp_apply, this, map_neg];rfl
  rw [one _ _ h1, one _ _ h1] at n
  have : p.val ∣ 2 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p.val _).mp (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
    exact n)
  exact absurd this (by decide)

lemma saturated (hu : Unison A v) (hd : 0 < 2 * A.dim)
    (x y) (n : ℕ) (hn : 0 < n)
    (h : play c.t x ^ n = play c.t y ^ n) :
    play c.t x = play c.t y := by
  let i : Fin (2 * A.dim) := ⟨0, hd⟩
  have step (p : Nat.Primes) (hp : p.val = 3 ∨ p.val = 5)
      (m n : ℕ) (nd : ¬ p.val ∣ n)
      (h : (play c.t x ^ m) ^ n = (play c.t y ^ m) ^ n) :
      play c.t x ^ m = play c.t y ^ m := by
    obtain ⟨ne, h1⟩ := hu p hp
    obtain ⟨e⟩ := c.echo_exists ne
    have key (j) : e.f (e.w j) = 1 := by
      cases j with
      | some j => exact one c e h1 j
      | none =>
        obtain ⟨j, hj⟩ := c.partner i
        have : e.w none = e.w (some i) * e.w (some j) :=
          Subtype.ext (by rw [←e.lift] at hj; exact hj.symm)
        rw [this, map_mul]
        change e.note _ * e.note _ = 1
        rw [one _ _ h1, one _ _ h1, one_mul]
    have good (x) : e.f (play e.w x) = 1 := by
      induction x using Multiset.induction with
      | empty => simp
      | cons j x ih =>
        rw [←Multiset.singleton_add, play_add, play_singleton, map_mul, key, ih, one_mul]
    let a := play e.w x ^ m
    let b := play e.w y ^ m
    have he := geom_sum₂_mul a b n
    rw [show a^n = b^n from Subtype.ext (by simpa [a, b, e.lift_play]), sub_self] at he
    rcases mul_eq_zero.mp he with z|z
    · exact (nd ((CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p.val n).mp
        (by simpa [a, b, good] using congrArg e.f z))).elim
    simpa [a, b, e.lift_play] using congrArg Subtype.val (sub_eq_zero.mp z)
  obtain ⟨d, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  rw [pow_mul, pow_mul] at h
  have eq := step ⟨3, by decide⟩ (.inl rfl) _ m nd h
  have five : Nat.Prime 5 := by decide
  have nd5 : ¬5 ∣ 3 ^ d := fun h => absurd (five.dvd_of_dvd_pow h) (by decide)
  simpa only [pow_one] using step ⟨5, five⟩ (.inr rfl) 1 _ nd5 (by simpa)

section Scores

open UniqueFactorizationMonoid Ideal
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

private def tick (I : Ideal (𝓞 K)) (z : 𝓞 K) : ℕ :=
  (normalizedFactors (span {z})).count I

private lemma tick_bound (I : Ideal (𝓞 K)) {z : 𝓞 K} (h : z ∣ (v.val : 𝓞 K)) :
    tick I z ≤ Module.finrank ℚ K := by
  let J : Ideal (𝓞 K) := span {(v.val : 𝓞 K)}
  have nz : J ≠ 0 := by simp [J, v.prop.ne_zero]
  apply le_trans (Ideal.count_le_of_ideal_ge ((span_singleton_le_span_singleton.mpr h)) nz I)
  let t := (normalizedFactors J).count I
  change t ≤ _
  by_cases hzero : t = 0
  · rw [hzero]; exact Nat.zero_le _
  have hI : Prime I := ((UniqueFactorizationMonoid.mem_normalizedFactors_iff nz).mp
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero hzero))).1
  have dvd : I ^ t ∣ J := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hI.ne_zero) nz,
      normalizedFactors_pow, normalizedFactors_irreducible hI.irreducible, normalize_eq,
      Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le]
  have hd := map_dvd absNorm dvd
  unfold J at hd
  rw [map_pow, absNorm_span_natCast, RingOfIntegers.rank] at hd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow v.prop).mp ((dvd_pow_self (absNorm I) hzero).trans hd)
  rw [hk, ←pow_mul] at hd
  have kp : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [pow_zero, absNorm_eq_one_iff] at hk
    exact hI.not_isUnit (by rw [hk, ←Ideal.one_eq_top];exact isUnit_one))
  exact (Nat.le_mul_of_pos_left _ kp).trans ((Nat.pow_dvd_pow_iff_le_right v.prop.one_lt).mp hd)

private def beats {n} (t : Key n → ℕ) (x : Bar n) := (x.map t).sum

private lemma scan {n : ℕ} (I : Ideal (𝓞 K)) (w : Key n → 𝓞 K)
    (h : ∀ i, w i ≠ 0) (x : Bar n) :
    play w x ≠ 0 ∧ tick I (play w x) = beats (tick I ∘ w) x := by
  induction x using Multiset.induction with
  | empty =>
      rw [play_zero, tick, span_singleton_one, ←one_eq_top, normalizedFactors_one]
      simp [beats]
  | cons i x ih =>
      rw [←Multiset.singleton_add, play_add, play_singleton]
      refine ⟨mul_ne_zero (h _) ih.1, ?_⟩
      have add : tick I (w i * play w x) = tick I (w i) + tick I (play w x) := by
        rw [tick, ←span_singleton_mul_span_singleton,
          normalizedFactors_mul (by simpa using h i) (by simpa using ih.1), Multiset.count_add]
        rfl
      rw [add, ih.2]
      simp [beats]

private lemma equal_by_ticks (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : ∀ I, tick I x = tick I y)
    (hn : ∀ f : K →+* ℂ, ‖f x‖ = ‖f y‖) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = y ^ n := by
  have dvd : x ∣ y := by
    apply mem_span_singleton.mp
    rw [←dvd_span_singleton, dvd_iff_normalizedFactors_le_normalizedFactors
      (by simpa) (by simpa)]
    exact (Multiset.ext.mpr ht).le
  obtain ⟨w, rfl⟩ := dvd
  have norm (f : K →+* ℂ) : ‖f w‖ = 1 := by
    have ne : ‖f x‖ ≠ 0 := by simpa
    apply mul_left_cancel₀ ne
    simpa using (hn f).symm
  obtain ⟨n, pos, h⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ w.2 norm
  exact ⟨n, pos, by rw [mul_pow, show w ^ n = 1 from Subtype.ext h, mul_one]⟩

private def table {n : ℕ} (s : Set (Key n → ℕ)) : Scale n :=
  {p | weight p.1 = weight p.2 ∧ ∀ b ∈ s, beats b p.1 = beats b p.2}

private def maxTick (n : ℕ) := Fintype.card (Equiv.Perm (Fin n))

private def tables (n : ℕ) : Set (Scale n) :=
  table '' Set.powerset (Set.Iic (fun _ => maxTick n))

private lemma via (hu : Unison A v) (hd : 0 < 2 * A.dim)
    (j : K →+* ℂ) (a : Key (2 * A.dim) → K)
    (ha : j ∘ a = c.t)
    (gen : ∀ f g : K →ₐ[ℚ] ℂ, f ∘ a = g ∘ a → f = g) :
    c.key ∈ tables (2 * A.dim) := by
  have none : a none = v.val := j.injective (by rw [map_natCast]; exact (congrFun ha _).trans c.bound)
  have perm (f : K →+* ℂ) :
      ∃ e : Equiv.Perm (Fin (2 * A.dim)), c.t ∘ Option.map e = f ∘ a := by
    obtain ⟨P, hP⟩ := c.rational
    have cast (f : K →+* ℂ) : f.comp (algebraMap ℚ K) = algebraMap ℚ ℂ :=
      Subsingleton.elim _ _
    have he : form a = P.map (algebraMap ℚ K) := by
      apply Polynomial.map_injective j j.injective
      rw [←form_map, ha, hP, Polynomial.map_map, cast]
    apply form_eq
    · rw [form_map, he, hP, Polynomial.map_map, cast]
    · rw [comp_apply, none, map_natCast, c.bound]
  have deg : Module.finrank ℚ K ≤ maxTick (2 * A.dim) := by
    choose e he using fun f : K →ₐ[ℚ] ℂ => perm f.toRingHom
    rw [← AlgHom.card ℚ K ℂ]
    exact Fintype.card_le_of_injective e (fun f g h =>
      gen _ _ ((he f).symm.trans (h ▸ he g)))
  let w i : 𝓞 K := ⟨a i, (isIntegral_algHom_iff j.toIntAlgHom j.injective).mp
    (by have h := c.key_int i; rw [←ha] at h; exact h)⟩
  have dvd (i) : w i ∣ (v.val:𝓞 K) := by
    cases i with
    | none =>
      exact dvd_of_eq (Subtype.ext (by simpa [w]))
    | some i =>
      obtain ⟨r, h⟩ := c.partner i
      refine ⟨w (some r), Subtype.ext (j.injective ?_)⟩
      rw [c.bound, ←ha] at h
      change j (v.val:K) = j (a (some i) * a (some r))
      rw [map_natCast, map_mul]
      exact h.symm
  have nz (i) : w i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast v.prop.ne_zero) (dvd i)
  have sine (f : K →+* ℂ) (x) :
      ‖f (play w x).val‖ = Real.sqrt v.val ^ weight x := by
    obtain ⟨e, h⟩ := perm f
    have k (i) : ‖f (w i)‖ = Real.sqrt v.val ^ meter i := by
      change ‖(f ∘ a) i‖ = _
      rw [←h, comp_apply, c.key_norm]
      cases i <;> rfl
    induction x using Multiset.induction with
    | empty => simp [weight]
    | cons i x ih =>
      rw [←Multiset.singleton_add, play_add, play_singleton]
      simp [k, ih, weight, pow_add]
  let g := j.comp (algebraMap (𝓞 K) K)
  have inj : Injective g := j.injective.comp Subtype.val_injective
  have play_w (x) : g (play w x) = play c.t x :=
    (play_map g w x).symm.trans (congrArg (fun t => play t x) ha)
  refine ⟨Set.range (fun I => tick I ∘ w), ?_, ?_⟩
  · rintro _ ⟨I, rfl⟩
    exact fun i => (tick_bound I (dvd i)).trans deg
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hw, ht⟩
    obtain ⟨n, hn, h⟩ := equal_by_ticks (play w x) (play w y)
      (scan ⊥ w nz x).1 (scan ⊥ w nz y).1
      (fun I => by rw [(scan I w nz x).2, (scan I w nz y).2]; exact ht _ ⟨I, rfl⟩)
      (fun f => by rw [sine, sine, hw])
    exact c.saturated hu hd x y n hn (by rw [←play_w, ←play_w, ←map_pow, ←map_pow, h])
  · intro h
    refine ⟨c.balanced _ _ h, ?_⟩
    rintro _ ⟨I, rfl⟩
    rw [←(scan I w nz x).2, ←(scan I w nz y).2]
    have eq : play w x = play w y := inj (by rw [play_w, play_w]; exact h)
    rw [eq]

end Scores

/-- As v varies, the chime keys range through a finite set. -/
lemma finite_key (A : AV ℚ) (hd : 0 < 2 * A.dim) :
    Set.Finite {l | ∃ v : Nat.Primes, Unison A v ∧ ∃ c : Chime A v, c.key = l} := by
  have hf : (tables (2 * A.dim)).Finite :=
    (Set.Finite.pi' (fun _ : Key (2 * A.dim) => Set.finite_Iic (maxTick (2 * A.dim)))).powerset.image table
  apply hf.subset
  rintro _ ⟨v, hu, c, rfl⟩
  let S := IntermediateField.adjoin ℚ (Set.range c.t)
  have : FiniteDimensional ℚ S :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i, rfl⟩
      exact (c.key_int _).tower_top)
  let : NumberField S := {}
  let a i : S := ⟨c.t i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)⟩
  refine c.via hu hd S.val.toRingHom a rfl ?_
  intro f g h
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨i, rfl⟩
  exact congrFun h i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Chime
