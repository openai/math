module
public import OAI.NumberTheory.Beal.Width.Shape

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real
open IsDedekindDomain

/-- Prime ideal factorization of the expansion step. -/
structure Low (K : Type) [Field K] [NumberField K] (D : ℕ) where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : Function.Injective v
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  factor : Ideal.span {(D : 𝓞 K)} = ∏ i, (v i).asIdeal ^ m i

attribute [instance] Low.fin

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

theorem low_exists (hD : 1 < D) : Nonempty (Low K D) := by
  classical
  let I := Ideal.span {(D : 𝓞 K)}
  have hI : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (by omega : D ≠ 0))
  let m (v : FinPlace K) := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let s := Set.Finite.toFinset (Ideal.hasFiniteMulSupport hI)
  refine ⟨⟨hD, s, Subtype.val, Subtype.val_injective, fun i => m i, ?_, ?_⟩⟩
  · intro i
    have h : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
    exact Nat.pos_of_ne_zero fun he => h (by rw [he, pow_zero])
  · have h := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport hI), ← Finset.prod_attach] at h
    exact h.symm

namespace Low
variable (L : Low K D)

abbrev prime (i : L.ι) : Ideal (𝓞 K) := (L.v i).asIdeal
abbrev k (i : L.ι) : Type := Res (L.v i)
abbrev red (i : L.ι) : 𝓞 K →+* L.k i := Res.red (L.v i)

theorem prime_inj : Function.Injective L.prime :=
  fun _ _ h => L.inj (HeightOneSpectrum.ext h)

theorem dvd_iff (x : 𝓞 K) : (D : 𝓞 K) ∣ x ↔ ∀ i, x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [prime]
  · exact fun _ _ _ _ h => (HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow

theorem mem (i : L.ι) : (D : 𝓞 K) ∈ L.prime i ^ L.m i :=
  (L.dvd_iff _).mp dvd_rfl i

theorem prod_card :
    ∏ i, Fintype.card (L.k i) ^ L.m i = D ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at h
  simpa only [k, Res.card, map_pow] using h.symm

theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 K) :
    ∃ y, ∀ i, y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal (s := Finset.univ) L.prime n
    (fun i _ => (L.v i).prime) (fun _ _ _ _ => L.prime_inj.ne) (fun i => x i)
  exact ⟨y, fun _ => h _ (Finset.mem_univ _)⟩

theorem exists_uniformizer : ∃ x, ∀ i, (L.v i).intValuation x = WithZero.exp (-1) := by
  choose x hx using fun i => (L.v i).intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := L.crt (fun _ => 2) x
  refine ⟨y, fun i => ?_⟩
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  rw [hx i]
  exact (((L.v i).intValuation_le_pow_iff_mem _ 2).mpr (hy i)).trans_lt
    (WithZero.exp_lt_exp.mpr (by decide))

/-- Wrap multiplier. -/
def δ : 𝓞 K := L.exists_uniformizer.choose

theorem val_delta_pow (i : L.ι) (b : ℕ) :
    (L.v i).intValuation (L.δ ^ b) = WithZero.exp (-(b : ℤ)) := by
  rw [δ, map_pow, L.exists_uniformizer.choose_spec]
  simp

theorem delta_pow_mem (i : L.ι) (b : ℕ) : L.δ ^ b ∈ L.prime i ^ b :=
  ((L.v i).intValuation_le_pow_iff_mem ..).mp (L.val_delta_pow i b).le

theorem dvd_delta_pow : ∃ b : ℕ, (D : 𝓞 K) ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  exact ⟨b, (L.dvd_iff _).mpr fun i => Ideal.pow_le_pow_right (h i) (L.delta_pow_mem i b)⟩

/-! ### Reading leading terms -/

/-- Precision for reading through place-value digit `b`. -/
def Prefix (i : L.ι) (b : ℕ) := 𝓞 K ⧸ (L.prime i ^ (b + 1))
deriving CommRing

instance (i : L.ι) (b : ℕ) : Finite (L.Prefix i b) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ (L.v i).ne_bot)

def clip (i : L.ι) (b : ℕ) : 𝓞 K →+* L.Prefix i b := Ideal.Quotient.mk _

theorem clip_zero {i : L.ι} {b : ℕ} {x : 𝓞 K} :
    L.clip i b x = 0 ↔ x ∈ L.prime i ^ (b + 1) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem prefix_char {i : L.ι} {b : ℕ} (hb : b < 2 * L.m i) :
    ((D ^ 2 : ℕ) : L.Prefix i b) = 0 := by
  rw [← map_natCast (L.clip i b), clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  exact Ideal.mul_mem_mul (L.mem i) (L.mem i)

theorem clip_shift_zero (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, prime, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, red, Res.red_eq_zero]

/-- Insert into last digit: here digit operations are additive. -/
def insertLast (i : L.ι) (b : ℕ) : L.k i →+ L.Prefix i b :=
  (L.red i).toAddMonoidHom.liftOfSurjective (Res.red_surjective _)
    ⟨(L.clip i b).toAddMonoidHom.comp (AddMonoidHom.mulLeft (L.δ ^ b)),
      fun _ => (L.clip_shift_zero i b _).mpr⟩

theorem insertLast_red (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.insertLast i b (L.red i x) = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertLast_inj (i : L.ι) (b : ℕ) : Function.Injective (L.insertLast i b) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := (Res.red_surjective (L.v i) : Function.Surjective (L.red i)) y
  rw [insertLast_red]
  exact (L.clip_shift_zero ..).mp

/-! ### Low signal -/

def rep (i : L.ι) (y : L.k i) : 𝓞 K := (Res.red_surjective _ y).choose
theorem red_rep (i : L.ι) (y : L.k i) : L.red i (L.rep i y) = y :=
  (Res.red_surjective _ y).choose_spec

def table (z : ∀ i, Fin (L.m i) → L.k i) : 𝓞 K :=
  (L.crt L.m (fun i => ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i k))).choose

/-- Length of low input for one prime residue. -/
abbrev len (q : ℕ) (i : L.ι) : ℕ := L.m i * q

/-- Low digits. -/
abbrev Digits (q : ℕ) := ∀ i, Fin (L.len q i) → L.k i

variable {q : ℕ}

def signal (z : L.Digits q) (j : Fin q) : 𝓞 K :=
  L.table (fun i k => z i (finProdFinEquiv (k, j)))

theorem signal_lead (z : L.Digits q) (j : Fin q) (i : L.ι) :
    L.signal z j -
        (∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i (finProdFinEquiv (k, j)))) ∈
      L.prime i ^ L.m i :=
  (L.crt _ _).choose_spec i

theorem bound_signal : ∃ B : ℝ, 0 ≤ B ∧ ∀ {q} (z : L.Digits q), Small B (L.signal z) := by
  obtain ⟨B, h⟩ := Finite.exists_le
    (fun (p : (K →+* ℂ) × (∀ i, Fin (L.m i) → L.k i)) => ‖embO p.1 (L.table p.2)‖)
  exact ⟨max 0 B, le_max_left .., fun z j σ => le_max_of_le_right (h (σ, _))⟩

theorem card_digits : Nat.card (L.Digits q) = (D ^ finrank ℚ K) ^ q := by
  classical
  rw [Digits, Nat.card_eq_fintype_card, Fintype.card_pi, ← L.prod_card, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.card_fun, Fintype.card_fin, len, pow_mul]

theorem log_sum :
    ∑ i, L.m i * log (Nat.card (L.k i)) = finrank ℚ K * log D := by
  have h := congrArg (fun n : ℕ => log (n : ℝ)) L.prod_card
  simp only [Nat.cast_prod, Nat.cast_pow] at h
  rw [Real.log_prod (by intros; positivity)] at h
  simpa only [Nat.card_eq_fintype_card, log_pow] using h

end Low

end OAI.NumberTheory.Beal.Width
