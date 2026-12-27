module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Product
public import Mathlib.NumberTheory.NumberField.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

namespace BSD.H.Model
open P2 P2.Count

variable {σ : Scale}

/-- Ordinary tape modulus, width in log units. -/
structure Radix (σ : Scale) where
  val : ℕ → ℕ
  pos : ∀ n, 0 < val n
  width : ℝ
  tendsto : Tendsto (fun n => Real.log (val n) / σ.k n) σ.f (𝓝 width)

namespace Radix

instance : CoeFun (Radix σ) (fun _ => ℕ → ℕ) := ⟨val⟩
instance (N : Radix σ) (n : ℕ) : NeZero (N n) := ⟨(N.pos n).ne'⟩

lemma nonneg (N : Radix σ) : 0 ≤ N.width :=
  ge_of_tendsto' N.tendsto fun n =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast N.pos n)) (Nat.cast_nonneg _)

lemma eventually_lt {M N : Radix σ} (h : M.width < N.width) :
    ∀ᶠ n in σ.f, M n < N n := by
  filter_upwards [M.tendsto.eventually_lt N.tendsto h] with n h
  by_contra! hn
  exact h.not_ge (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast N.pos n) (by exact_mod_cast hn)) (Nat.cast_nonneg _))

def standard (σ : Scale) (w : ℝ) : Radix σ :=
  ⟨fun n => modulus (σ.k n) w, fun _ => NeZero.pos _, w⁺, limit_modulus σ w⟩

lemma k_pos (σ : Scale) (n : ℕ) : (0:ℝ) < σ.k n := by
  exact_mod_cast σ.k_pos n

end Radix

open Radix

/-- Rounding precision in multiples of the scale (not log units). -/
def rounds (σ : Scale) (x : ℝ) (n : ℕ) : ℕ := ⌈σ.k n * x⌉₊

lemma rounds_mono {x y : ℝ} (h : x ≤ y) (n) : rounds σ x n ≤ rounds σ y n :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

lemma rounds_tendsto (σ : Scale) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (rounds σ x n : ℝ) / σ.k n) σ.f (𝓝 x) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop σ.k_real).const_add x
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h <;> intro n
  · rw [le_div_iff₀ (k_pos σ n), mul_comm]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ (k_pos σ n), add_mul, div_mul_cancel₀ _ (k_pos σ n).ne', mul_comm]
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-- p-digit modulus, width x⁺ log p. -/
def pRadix (σ : Scale) (p : Nat.Primes) (x : ℝ) : Radix σ where
  val n := (p:ℕ) ^ rounds σ x n
  pos _ := pow_pos p.property.pos _
  width := x⁺ * Real.log (p:ℕ)
  tendsto := ((rounds_tendsto σ (posPart_nonneg x)).mul_const _).congr fun n => by
    have hx : rounds σ x⁺ n = rounds σ x n := by
      rcases le_total 0 x with h | h
      · rw [posPart_of_nonneg h]
      · symm; simp [posPart_of_nonpos h, rounds, mul_nonpos_of_nonneg_of_nonpos
          (Nat.cast_nonneg (σ.k n)) h]
    rw [Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div, hx]

lemma pRadix_dvd (p : Nat.Primes) {x y : ℝ} (h : x ≤ y) (n : ℕ) :
    pRadix σ p x n ∣ pRadix σ p y n :=
  pow_dvd_pow _ (rounds_mono h n)

lemma log_pos (p : Nat.Primes) : 0 < Real.log (p:ℕ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-- Width-filling scalar powers for H's saving. -/
lemma exists_powers {M N : Radix σ} (h : M.width < N.width) (p : Nat.Primes) :
    ∃ e : ℕ → ℕ, Tendsto (fun n => e n * Real.log (p:ℕ) / σ.k n) σ.f
        (𝓝 (N.width - M.width)) ∧ ∀ᶠ n in σ.f, (p:ℕ) ^ e n * M n ≤ N n := by
  let P := Real.log (p:ℕ)
  have hp : 0 < P := log_pos p
  let x (n) := Real.log (N n) - Real.log (M n)
  have tx : Tendsto (fun n => x n / σ.k n) σ.f (𝓝 (N.width - M.width)) := by
    simp only [x,sub_div]
    exact N.tendsto.sub M.tendsto
  let e (n) := ⌊x n / P⌋₊
  have he : ∀ᶠ n in σ.f, e n * P ≤ x n := by
    filter_upwards [eventually_lt h] with n hn
    have hx : 0 ≤ x n := sub_nonneg.mpr
      (Real.log_le_log (by exact_mod_cast M.pos n) (by exact_mod_cast hn.le))
    exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
  refine ⟨e, ?_, ?_⟩
  · have l := tx.sub (tendsto_const_nhds (x := P) |>.div_atTop σ.k_real)
    rw [sub_zero] at l
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tx
    · filter_upwards with n
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by
        have h' := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x n / P)); linarith) (k_pos σ n).le
    · exact he.mono fun n hn => div_le_div_of_nonneg_right hn (k_pos σ n).le
  · have p0 : (0:ℝ) < (p:ℕ) := by exact_mod_cast p.property.pos
    filter_upwards [he] with n hn
    have m : (0:ℝ) < M n := by exact_mod_cast M.pos n
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow,
      ← Real.log_le_log_iff (by positivity) (by exact_mod_cast N.pos n),
      Real.log_mul (by positivity) m.ne', Real.log_pow]
    exact (le_sub_iff_add_le).mp hn

open NumberField
variable (K : Type) [Field K] [NumberField K]

/-- We use mathlib's integral basis everywhere (including subfields). -/
abbrev Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev coef : 𝓞 K ≃ₗ[ℤ] (Idx K → ℤ) :=
  (RingOfIntegers.basis K).equivFun

lemma card_idx : Fintype.card (Idx K) = Module.finrank ℚ K :=
  (Module.finrank_eq_card_basis (RingOfIntegers.basis K)).symm.trans (RingOfIntegers.rank K)

abbrev Letter (m : ℕ) := Idx K → ZMod m

/-- Encoding: reduce modulo m in integral basis coordinates. -/
def stamp (m : ℕ) : 𝓞 K →+ Letter K m where
  toFun x i := coef K x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Decoding by literal representatives. -/
def readLetter (m : ℕ) (x : Letter K m) : 𝓞 K :=
  (coef K).symm fun i => (x i).val

lemma stamp_apply (m : ℕ) (x) (i) : stamp K m x i = (coef K x i : ZMod m) := rfl

@[simp] lemma coef_readLetter (m : ℕ) (x) : coef K (readLetter K m x) = fun i => ((x i).val : ℤ) :=
  (coef K).apply_symm_apply _

@[simp] lemma stamp_readLetter (m : ℕ) [NeZero m] (x) : stamp K m (readLetter K m x) = x := by
  ext i
  simp only [stamp_apply,coef_readLetter,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma stamp_eq_zero (m : ℕ) (x) : stamp K m x = 0 ↔ ∃ y, x = m • y := by
  constructor
  · intro h
    have hdiv (i : Idx K) : (m:ℤ) ∣ coef K x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose y hy using hdiv
    refine ⟨(coef K).symm y, (coef K).injective ?_⟩
    rw [map_nsmul,LinearEquiv.apply_symm_apply]
    exact funext fun i => (hy i).trans (nsmul_eq_mul ..).symm
  · rintro ⟨y,rfl⟩
    ext i
    rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl

variable (I : Type)

abbrev Letters (m : ℕ) := I → Letter K m

def record (m : ℕ) : (I → 𝓞 K) →+ Letters K I m where
  toFun x i := stamp K m (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def recover (m : ℕ) (x : Letters K I m) : I → 𝓞 K :=
  fun i => readLetter K m (x i)

@[simp] lemma record_recover (m : ℕ) [NeZero m] (x) :
    record K I m (recover K I m x) = x :=
  funext fun _ => stamp_readLetter ..

lemma record_surj (m : ℕ) [NeZero m] : Function.Surjective (record K I m) :=
  fun _ => ⟨_,record_recover ..⟩

lemma record_eq_zero (m : ℕ) (x) : record K I m x = 0 ↔ ∃ y, x = m • y := by
  constructor
  · intro h
    choose y hy using fun i => (stamp_eq_zero K m (x i)).mp (congrFun h i)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    exact funext fun i => (stamp_eq_zero K _ _).mpr ⟨y i,rfl⟩

section
variable {K I} {L J : Type} [Field L] [NumberField L]
variable {m m' : ℕ} [NeZero m]
variable (h : m' ∣ m) (f : (I → 𝓞 K) →+ (J → 𝓞 L))

/-- Map induced by an integer matrix (also allowing reduction in precision). -/
def modMap (h : m' ∣ m) (f : (I → 𝓞 K) →+ (J → 𝓞 L)) :
    Letters K I m →+ Letters L J m' :=
  (record K I m).liftOfRightInverse _ (record_recover K I m) ⟨(record L J m').comp f, by
    rintro x hx
    obtain ⟨y,rfl⟩ := (record_eq_zero ..).mp hx
    apply (record_eq_zero ..).mpr
    obtain ⟨q,hq⟩ := h
    exact ⟨q • f y,by rw [map_nsmul,hq,mul_smul]⟩⟩

lemma modMap_apply (x) :
    modMap h f x = record L J m' (f (recover K I m x)) := rfl

@[simp] lemma modMap_record (x) :
    modMap h f (record K I m x) = record L J m' (f x) := by simp [modMap]

end

variable (c : Coords σ) (N : Radix σ)

def packet : Packet σ where
  word n := Letter K (N n)
  idx := Idx K
  radix := N
  radix_pos := N.pos
  equiv _ := ⟨AddEquiv.refl _⟩
  width := N.width
  width_nonneg := N.nonneg
  limit := N.tendsto

/-- Our main tapes. At standard width these coincide with P2 room labels. -/
def spool : CountCat σ :=
  (packet K N).tape c

lemma spool_weight :
    (spool K c N).weight = ENNReal.ofReal (c.volume * Module.finrank ℚ K * N.width) := by
  rw [← card_idx]
  exact (packet K N).weight_tape c

abbrev digits (p : Nat.Primes) (x : ℝ) : CountCat σ := spool K c (pRadix σ p x)

end BSD.H.Model

namespace BSD.H.Model
open P2 P2.Count

variable {σ : Scale}

open scoped NumberField
variable (K : Type) [Field K] [NumberField K] (c : Coords σ)

lemma coeff_recover (I : Type) (m : ℕ) [NeZero m] (x : Letters K I m) (i j) :
    |coef K (recover K I m x i) j| ≤ m := by
  simp only [recover, coef_readLetter, Int.abs_natCast, Int.ofNat_le]
  exact (ZMod.val_lt _).le

/-- Carry bound: lists growing at most a constant times the modulus.
The carry pattern per coordinate costs only O(1) bits. -/
lemma cost_carry {S : ℕ → Type} (M : Radix σ) (x : ∀ n, S n → c n → 𝓞 K) (C : ℤ)
    (hx : ∀ᶠ n in σ.f, ∀ a i j, |coef K (x n a i) j| ≤ C * M n) :
    cost σ (fun n a => recover K (c n) (M n) (record K (c n) (M n) (x n a)) - x n a) = 0 := by
  let T := Idx K → Set.Icc (-(1+C)) (1+C)
  let y (n) (w : c n → T) := (M n) • (fun i => (coef K).symm fun j => (w i j).val)
  have low : cost σ y ≤ rate σ (fun n => Nat.card T ^ c.card n) := by
    refine rate_mono (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← Nat.card_coe_set_eq]
    calc
      _ ≤ Nat.card (c n → T) := Nat.card_le_card_of_surjective _
        Set.rangeFactorization_surjective
      _ = _ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := c n)]; rfl
  have hr : rate σ (fun n => Nat.card T ^ c.card n) = 0 := by
    have h := c.small.mul_const (Real.log (Nat.card T))
    rw [zero_mul] at h
    rw [rate_of_tendsto (h.congr fun n => ?_), ENNReal.ofReal_zero]
    rw [Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div]
  refine le_antisymm ((cost_le_of_subset ?_).trans (low.trans hr.le)) zero_le
  filter_upwards [hx] with n hx
  rintro _ ⟨a,rfl⟩
  let z := record K (c n) (M n) (x n a)
  obtain ⟨e,he⟩ := (record_eq_zero ..).mp (show record K (c n) (M n)
      (recover K _ _ z - x n a) = 0 by rw [map_sub,record_recover]; exact sub_self z)
  have bnd (i j) : |coef K (e i) j| ≤ 1+C := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<M n by exact_mod_cast M.pos n)
    rw [← abs_of_nonneg (Int.natCast_nonneg (M n)), ← abs_mul]
    have B := (abs_sub (coef K (recover K _ _ z i) j) (coef K (x n a i) j)).trans
      (add_le_add (coeff_recover K _ _ z i j) (hx a i j))
    have hh := congrArg (fun t => coef K (t i) j) he
    simp only [Pi.sub_apply, map_sub, Pi.smul_apply, map_nsmul] at hh
    rw [nsmul_eq_mul] at hh
    rw [← hh, Int.abs_natCast]
    exact B.trans_eq (by ring)
  exact ⟨fun i j => ⟨_, abs_le.mp (bnd i j)⟩, by
    change (M n) • (fun i => (coef K).symm (coef K (e i))) = _
    simpa only [LinearEquiv.symm_apply_apply] using he.symm⟩

abbrev unpack (M : Radix σ) (n) : spool K c M n → c n → 𝓞 K :=
  recover K (c n) (M n)

abbrev pack (M : Radix σ) (n) : (c n → 𝓞 K) →+ spool K c M n :=
  record K (c n) (M n)

@[simp] lemma pack_unpack (M : Radix σ) (n) (x) :
    pack K c M n (unpack K c M n x) = x :=
  record_recover ..

lemma cost_unpack_add (M : Radix σ) :
    cost σ (fun n (x : spool K c M n × spool K c M n) =>
      unpack K c M n (x.1 + x.2) - (unpack K c M n x.1 + unpack K c M n x.2)) = 0 := by
  have h := cost_carry K c M (fun n (x : spool K c M n × spool K c M n) =>
    unpack K c M n x.1 + unpack K c M n x.2) 2 (Eventually.of_forall fun n x i j => by
      rw [Pi.add_apply,map_add,Pi.add_apply,two_mul]
      exact (abs_add_le ..).trans (add_le_add (coeff_recover ..) (coeff_recover ..)))
  simpa only [unpack, map_add, record_recover] using! h

lemma coeff_bound {L ι : Type} [Field L] [NumberField L] [Finite ι]
    (f : 𝓞 K →+ (ι → 𝓞 L)) :
    ∃ C : ℤ, ∀ (x : 𝓞 K) (b : ℕ), (∀ i, |coef K x i| ≤ b) →
      ∀ j k, |coef L (f x j) k| ≤ C * b := by
  let basis := NumberField.RingOfIntegers.basis K
  let key (jk : ι × Idx L) := ∑ i, |coef L (f (basis i) jk.1) jk.2|
  obtain ⟨C,hC⟩ := Set.finite_range key |>.bddAbove
  refine ⟨C, fun x b h j k => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self (j,k))) (Int.natCast_nonneg b))
  dsimp only [key]
  rw [Finset.sum_mul, ← basis.sum_repr x, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_zsmul, Pi.smul_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id,
    abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

open CountCat

def readRaw (M : Radix σ) (X : CountCat σ) (f : ∀ n, (c n → 𝓞 K) →+ X n) :
    spool K c M ⟶ X :=
  byRep _ _ (fun n x => f n (unpack K c M n x))

lemma readRaw_rep (M : Radix σ) (X : CountCat σ) (f : ∀ n, (c n → 𝓞 K) →+ X n) :
    Rep (readRaw K c M X f) (fun n x => f n (unpack K c M n x)) := by
  apply rep_byRep
  have h := (cost_map_le σ (fun n (x : spool K c M n × spool K c M n) =>
    unpack K c M n (x.1+x.2) - (unpack K c M n x.1 + unpack K c M n x.2))
    (fun n => f n)).trans (cost_unpack_add K c M).le
  exact le_antisymm (by simpa only [map_sub,map_add] using h) zero_le

/-- Extract p-digits to chosen precision (unrelated to ambient radix). -/
def digit (M : Radix σ) (p : Nat.Primes) (x : ℝ) :
    spool K c M ⟶ digits K c p x :=
  readRaw K c M _ (pack K c _)

lemma digit_rep (M : Radix σ) (p : Nat.Primes) (x : ℝ) :
    Rep (digit K c M p x)
      (fun n z => pack K c (pRadix σ p x) n (unpack K c M n z)) :=
  readRaw_rep ..

section
variable {K c} {L : Type} [Field L] [NumberField L] {d : Coords σ}

abbrev dMap (K : Type) [Field K] [NumberField K] (c : Coords σ)
    (L : Type) [Field L] [NumberField L] (d : Coords σ)
    (p : Nat.Primes) {x y : ℝ} (hxy : x ≤ y)
    (f : ∀ n, (c n → 𝓞 K) →+ (d n → 𝓞 L)) (n : ℕ) :
    digits K c p y n →+ digits L d p x n :=
  modMap (pRadix_dvd (σ := σ) p hxy n) (f n)

/-- Squares of induced maps with the digit arrows. This criterion only
requires checking a carry-cost bound; it is also convenient to pass to
smaller precisions. -/
lemma digit_natural {M N : Radix σ} {u : spool K c M ⟶ spool L d N} {r}
    (hr : Rep u r)
    (f : ∀ n, (c n → 𝓞 K) →+ (d n → 𝓞 L))
    (hf : cost σ (fun n z => unpack L d N n (r n z) - f n (unpack K c M n z)) = 0)
    (p : Nat.Primes) {x y : ℝ} (hxy : x ≤ y) :
    u ≫ digit L d N p x =
      digit K c M p y ≫ ofAdd _ _ (dMap K c L d p hxy f) := by
  apply ((hr.comp (digit_rep ..)).eq_iff ((digit_rep ..).comp (rep_ofAdd _))).mpr
  have h := le_antisymm ((cost_map_le σ _ (fun n => pack L d (pRadix σ p x) n)).trans hf.le) zero_le
  refine (cost_congr ?_).trans h
  filter_upwards with n
  funext z
  simp only [Pi.sub_apply, Function.comp_apply, map_sub, pack, dMap]
  erw [modMap_record]; rfl

end

lemma digit_down (M : Radix σ) (p : Nat.Primes) {x y : ℝ} (h : x ≤ y) :
    digit K c M p x =
      digit K c M p y ≫ ofAdd _ _ (dMap K c K c p h (fun _ => .id _)) :=
  (Category.id_comp _).symm.trans (digit_natural Rep.id _ (by
    simp only [AddMonoidHom.id_apply, sub_self]; exact cost_zero σ) p h)

lemma digit_self (p : Nat.Primes) (x : ℝ) :
    digit K c (pRadix σ p x) p x = 𝟙 _ :=
  (digit_rep ..).eq_of_eventually Rep.id
    (Eventually.of_forall fun _ _ => pack_unpack ..)

/-- Through a scalar by literal representatives. -/
def launch (M N : Radix σ) (q : ℕ → ℕ) : spool K c M ⟶ spool K c N :=
  readRaw K c M _ (fun n => (pack K c N n).comp (q n • (.id _)))

lemma launch_digit {M N : Radix σ} {q : ℕ → ℕ} (h : ∀ᶠ n in σ.f, q n * M n ≤ N n)
    (p : Nat.Primes) (x : ℝ) :
    launch K c M N q ≫ digit K c N p x =
      digit K c M p x ≫ ofAdd (digits K c p x) (digits K c p x)
        (dMap K c K c p le_rfl (fun n => q n • (.id _))) := by
  apply digit_natural (readRaw_rep ..)
  refine cost_carry K c N (fun n a => q n • unpack K c M n a) 1 ?_
  filter_upwards [h] with n hn a i j
  rw [Pi.smul_apply,map_nsmul, Pi.smul_apply,nsmul_eq_mul,abs_mul,Int.abs_natCast,one_mul]
  exact (mul_le_mul_of_nonneg_left (coeff_recover K _ _ a i j) (Int.natCast_nonneg _)).trans
    (by exact_mod_cast hn)

lemma digit_split (N : Radix σ) (p : Nat.Primes) (x : ℝ)
    (h : x⁺ * Real.log (p:ℕ) < N.width) :
    ∃ g, g ≫ digit K c N p x = 𝟙 _ := by
  refine ⟨launch K c (pRadix σ p x) N (fun _ => 1), ?_⟩
  rw [launch_digit, digit_self]
  · erw [Category.id_comp]
    apply (rep_ofAdd _).eq_of_eventually Rep.id
    filter_upwards with n z
    simp only [one_smul,dMap]
    exact record_recover ..
  · exact (Radix.eventually_lt (M := pRadix σ p x) (N := N) h).mono fun n hn => by
      simpa using hn.le

end BSD.H.Model

end OAI.NumberTheory.BirchSwinnertonDyer
