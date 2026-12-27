module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Beacon

/-!
# The spectral reading as a song on prime powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open BSD.Sonar

abbrev Place := Abelian.FinitePrime ℚ
def base (v : Place) : ℕ := Abelian.q v
def tick (v : Place) := Real.log (base v)

theorem base_prime (v : Place) : (base v).Prime := by
  obtain ⟨e,he⟩ := rational_primes
  obtain ⟨p,rfl⟩ := e.surjective v
  rw [base, he]
  exact p.2

theorem base_injective : Function.Injective base := by
  obtain ⟨e,he⟩ := rational_primes
  intro v w
  obtain ⟨p,rfl⟩ := e.surjective v
  obtain ⟨q,rfl⟩ := e.surjective w
  rw [base, base, he, he]
  exact fun h => congrArg e (Subtype.ext h)

theorem base_band : Band base := band ℚ

theorem tick_lower (v : Place) : 1/2 ≤ tick v := by
  have h : Real.log 2 ≤ tick v :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (base_prime v).two_le)
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

theorem tick_pos (v : Place) : 0 < tick v := by linarith [tick_lower v]

theorem tick_exp (v : Place) : Real.exp (tick v) = base v :=
  Real.exp_log (by exact_mod_cast (base_prime v).pos)

theorem time_tick (i : Place × ℕ) : time base i = ((i.2:ℝ)+1) * tick i.1 := time_eq _ _

theorem tick_le (i : Place × ℕ) : tick i.1 ≤ time base i := by
  rw [time_tick]
  exact le_mul_of_one_le_left (tick_pos _).le (le_add_of_nonneg_left (by positivity))


namespace Pitch
variable (q : Pitch)

def cap := 33*q.L/16

/-- All places up to the largest time. -/
@[ext]
structure Pool where
  val : Place
  small : tick val ≤ q.cap

theorem pool_injective : Function.Injective (Pool.val (q := q)) :=
  fun _ _ h => Pool.ext h

private def number (v : q.Pool) : Fin ⌊Real.exp q.cap⌋₊ :=
  ⟨base v.val - 1, by
    have := (base_prime v.val).pos
    exact (Nat.sub_lt this Nat.zero_lt_one).trans_le
      (Nat.le_floor ((tick_exp v.val).symm.le.trans (Real.exp_le_exp.mpr v.small)))⟩

private theorem number_injective : Function.Injective q.number := by
  intro v w h
  apply q.pool_injective
  apply base_injective
  have := (base_prime v.val).pos
  have := (base_prime w.val).pos
  have : base v.val - 1 = base w.val - 1 := congrArg Fin.val h
  omega

@[no_expose] instance : Fintype q.Pool := Fintype.ofInjective q.number q.number_injective

theorem pool_card : (Fintype.card q.Pool : ℝ) ≤ Real.exp q.cap := by
  have := Fintype.card_le_of_injective q.number q.number_injective
  rw [Fintype.card_fin] at this
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le (Real.exp_pos _).le)

/-- Up to and including this index (j = 0 means first power). -/
def last := ⌊5*q.L⌋₊

abbrev Slot := Fin (q.last + 1)
abbrev Key := q.Pool × q.Slot

def code (k : q.Key) : Place × ℕ := (k.1.1,k.2.val)
def freq (k : q.Key) := time base (q.code k)

theorem code_injective : Function.Injective q.code :=
  fun _ _ h => Prod.ext (Pool.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem code_range (i : Place × ℕ) (hi : time base i ≤ q.cap) : i ∈ Set.range q.code := by
  have : i.2 ≤ q.last := by
    apply Nat.le_floor
    have low := mul_le_mul_of_nonneg_left (tick_lower i.1)
      (by positivity : 0 ≤ (i.2:ℝ)+1)
    rw [time_tick, cap] at hi
    linarith
  exact ⟨(⟨i.1,(tick_le i).trans hi⟩,⟨_, Nat.lt_succ_of_le this⟩), rfl⟩

theorem freq_eq (v : q.Pool) (j : q.Slot) :
    q.freq (v,j) = ((j.val:ℝ)+1) * tick v.1 := time_tick (v.1,j.val)

theorem slot_card (hq : q.Valid) : (Fintype.card q.Slot : ℝ) ≤ 6*q.L := by
  rw [Fintype.card_fin, last, Nat.cast_add, Nat.cast_one]
  have := hq.L_pos
  linarith [hq.L, Nat.floor_le (by positivity : 0 ≤ 5*q.L)]

end Pitch

theorem finsum_on {ι κ M : Type*} [Fintype κ] [AddCommMonoid M]
    (f : ι → M) {e : κ → ι} (he : Function.Injective e)
    (hs : ∀ i, f i ≠ 0 → i ∈ Set.range e) :
    ∑ᶠ i, f i = ∑ k, f (e k) := by
  rw [finsum_eq_sum_of_support_subset f (s := Finset.univ.map ⟨e,he⟩), Finset.sum_map]
  · rfl
  · intro i hi
    obtain ⟨k,hk⟩ := hs i hi
    exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩

def wave (y t : ℝ) := Complex.exp ((-(Complex.I*y))*t)

/-- Our sum on (prime power) frequencies. -/
def song (q : Pitch) (a : q.Key → ℂ) (y : ℝ) : ℂ :=
  ∑ k, a k * wave y (q.freq k)

theorem song_continuous (q : Pitch) (a : q.Key → ℂ) : Continuous (song q a) := by
  unfold song wave
  fun_prop

variable (P : Profile) (q : Pitch)

/-- Coefficient at one key. -/
def note (U : Voice) (u : ℝ) (k : q.Key) : ℂ :=
  atom base (tones U.D) (q.code k) * psi P q (q.freq k - u) / Real.sqrt q.L


theorem note_support {u : ℝ} (hq : q.Valid) (hu : u ∈ q.range) (U : Voice)
    {k : q.Key} (hk : note P q U u k ≠ 0) :
    q.freq k ∈ Icc (15*q.L/16) q.cap :=
  psi_support P hq hu (by
    intro h
    exact hk (by simp [note,h]))

theorem Voice.beacon (U : Voice) : Beacon base (tones U.D) U.m :=
  beacon_proj U.av U.idem U.proj U.marks

section

open scoped ContDiff

variable (u y : ℝ)

private def test (t : ℝ) := wave y t * psi P q (t-u) / Real.sqrt q.L

private theorem lap_test (z : ℂ) :
    lap (test P q u y) z = K P q u (z - Complex.I * y) := by
  simp only [test, wave, lap, K, ← mul_div_assoc, integral_div, ← mul_assoc,
    ← Complex.exp_add, ← add_mul, ← sub_eq_add_neg]

variable {q u} (hq : q.Valid)
include hq

private theorem test_smooth : ContDiff ℝ ∞ (test P q u y) := by
  unfold test wave
  have s : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul s).cexp.mul
    (s.comp ((psi_smooth P hq).comp (contDiff_id.sub contDiff_const)))).div_const _

variable (hu : u ∈ q.range)
include hu

private theorem test_ne {t : ℝ} (h : test P q u y t ≠ 0) :
    t ∈ Icc (15*q.L/16) q.cap :=
  psi_support P hq hu (fun hz => h (by simp [test,hz]))

private theorem test_support :
    tsupport (test P q u y) ⊆ Icc (15*q.L/16) q.cap :=
  closure_minimal (fun _ => test_ne P y hq hu) isClosed_Icc

private theorem prime_eq (U : Voice) :
    (∑ᶠ i, atom base (tones U.D) i * test P q u y (time base i)) =
      song q (note P q U u) y := by
  rw [finsum_on _ q.code_injective, song]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [note, Pitch.freq, test]
    ring
  · intro i hi
    exact q.code_range _ (test_ne P y hq hu (right_ne_zero_of_mul hi)).2

private theorem pulse (U : Voice) :
    HasSum (fun z : ℂ => U.m z * K P q u (z - Complex.I*y))
      (song q (note P q U u) y) := by
  have hs := test_support P y hq hu
  have l := hq.L_pos
  have h := U.beacon.pulse _ (test_smooth P y hq (u := u))
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs)
    (fun _ ht => lt_of_lt_of_le (by positivity) (hs ht).1)
  simpa only [lap_test, prime_eq P y hq hu] using h

end


variable {I : Type} [Fintype I]

/-- Coefficients for a linear combination. -/
def combine {κ : Type} (a : I → ℂ) (b : I → κ → ℂ) (k : κ) : ℂ :=
  ∑ i, a i * b i k

theorem song_combine (a : I → ℂ) (b : I → q.Key → ℂ) (y : ℝ) :
    song q (combine a b) y = ∑ i, a i * song q (b i) y := by
  simp only [song, combine, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (X : I → Voice) (a : I → ℂ)

def notes (u : ℝ) : q.Key → ℂ :=
  combine a (fun i => note P q (X i) u)

theorem term_hasSum {u : ℝ} (hq : q.Valid) (hu : u ∈ q.range) (y : ℝ) :
    HasSum (term P q (mix X a) u y) (song q (notes P q X a u) y) := by
  rw [notes, song_combine]
  refine (hasSum_sum (s := Finset.univ)
    (fun i _ => (pulse P y hq hu (X i)).mul_left (a i))).congr_fun (fun z => ?_)
  simp [term, mix, Finset.sum_mul, mul_assoc]

/-- Explicit formula representation of the full reading. -/
theorem Z_eq {u : ℝ} (hq : q.Valid) (hu : u ∈ q.range) :
    Z P q (mix X a) u = song q (notes P q X a u) :=
  funext fun y => (term_hasSum P q X a hq hu y).tsum_eq

theorem Z_continuous {u : ℝ} (hq : q.Valid) (hu : u ∈ q.range) :
    Continuous (Z P q (mix X a) u) := by
  rw [Z_eq P q X a hq hu]
  exact song_continuous ..


theorem mix_ne {z : ℂ} (hz : mix X a z ≠ 0) : ∃ i, (X i).m z ≠ 0 := by
  by_contra! h
  simp [mix, h] at hz

theorem mix_cloud : Cloud (mix X a) where
  discrete E hE :=
    (finite_iUnion (fun i => (X i).beacon.finite E hE)).subset (fun _ hz =>
      let ⟨i,hi⟩ := mix_ne X a hz.2; mem_iUnion.mpr ⟨i,hz.1,hi⟩)
  left z hz :=
    let ⟨i,hi⟩ := mix_ne X a hz
    (X i).beacon.left z hi
  disk := by
    choose C hC c using fun i => (X i).beacon.disk
    refine ⟨∑ i, ‖a i‖ * C i, Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hC i).le),
      fun y R hR S hS => ?_⟩
    unfold mix
    refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (c i y R hR S hS) (norm_nonneg _)


section

def cut (ρ : ℂ → ℂ) (χ : ℂ → ℝ) (u y : ℝ) (z : ℂ) : ℂ :=
  χ (z - Complex.I*y) * term P q ρ u y z

variable {ρ : ℂ → ℂ} {q} {B : ℝ} {χ : ℂ → ℝ}

theorem cut_local (hc : Cloud ρ) (ht : q.Taper B χ) (a b : ℝ) :
    ∃ S : Finset ℂ, ∀ y ∈ Icc a b, ∀ u z, z ∉ S → cut P q ρ χ u y z = 0 := by
  obtain ⟨S,hS⟩ := hc.capture (B/q.L + q.w) a b
  refine ⟨S,fun y hy u z hz => ?_⟩
  by_cases he : ρ z = 0
  · simp [cut, term, he]
  have hl : (z - Complex.I*y).re ≤ 0 := by rw [re_move]; exact hc.left z he
  have hx : χ (z - Complex.I*y) = 0 := by
    by_contra hn
    apply hz
    obtain ⟨l,r⟩ := (ht _ hl).2.1 hn
    refine hS y hy z he ?_
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ r)
    rwa [abs_of_nonpos hl, neg_le]
  simp [cut, hx]

theorem read_hasSum (hc : Cloud ρ) (ht : q.Taper B χ) (u y : ℝ) :
    HasSum (cut P q ρ χ u y) (read P q ρ χ u y) := by
  obtain ⟨S,h⟩ := cut_local P hc ht y y
  exact (hasSum_sum_of_ne_finset_zero (h y ⟨le_rfl,le_rfl⟩ u)).summable.hasSum


theorem read_continuous (hc : Cloud ρ) (hq : q.Valid) (ht : q.Taper B χ)
    (hχ : Continuous χ) (u : ℝ) :
    Continuous (read P q ρ χ u) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  obtain ⟨S,h⟩ := cut_local P hc ht (x-1) (x+1)
  have k : Continuous (K P q u) :=
    continuous_iff_continuousAt.mpr (fun z => (K_analytic P hq u z).continuousAt)
  have c : Continuous (fun y => ∑ z ∈ S, cut P q ρ χ u y z) := by
    unfold cut term
    fun_prop
  exact c.continuousAt.congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds (sub_one_lt x) (lt_add_one x))
    (fun y hy => tsum_eq_sum (h y hy u)))

theorem norm_discard (hc : Cloud ρ) (ht : q.Taper B χ) (u y : ℝ) (z : ℂ) :
    ‖term P q ρ u y z - cut P q ρ χ u y z‖ =
      (1-χ (z-Complex.I*y)) * ‖term P q ρ u y z‖ := by
  by_cases hz : ρ z = 0
  · simp [cut,term,hz]
  rw [cut, ← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ht _ ?_).1.2)]
  rw [re_move]
  exact hc.left z hz

end

theorem localized : Localized P (mix X a) where
  discrete := (mix_cloud X a).discrete
  left := (mix_cloud X a).left
  estimate := localizes P (mix_cloud X a)
  full q hq _ hu :=
    ⟨fun y => (term_hasSum P q X a hq hu y).summable, Z_continuous P q X a hq hu⟩
  restricted _ hq u _ _ hB :=
    read_continuous P (mix_cloud X a) hq (taper_tent hq hB) tent_continuous u

theorem Z_hasSum {u : ℝ} (hq : q.Valid) (hu : u ∈ q.range) (y : ℝ) :
    HasSum (term P q (mix X a) u y) (Z P q (mix X a) u y) :=
  (term_hasSum P q X a hq hu y).summable.hasSum

theorem dist_Z_read {u B y : ℝ} {χ : ℂ → ℝ} (hq : q.Valid) (hu : u ∈ q.range) (ht : q.Taper B χ)
    {A : ℝ} (h : ∀ S : Finset ℂ,
      ∑ z ∈ S, (1-χ (z-Complex.I*y)) * ‖term P q (mix X a) u y z‖ ≤ A) :
    dist (Z P q (mix X a) u y) (read P q (mix X a) χ u y) ≤ A := by
  have c := mix_cloud X a
  rw [dist_eq_norm]
  refine le_of_tendsto' (Tendsto.norm ((Z_hasSum P q X a hq hu y).sub (read_hasSum P c ht u y)))
    (fun S => ?_)
  refine (norm_sum_le ..).trans ?_
  simpa only [Pi.sub_apply, norm_discard P c ht] using h S

def residue (z : ℂ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun b := mix X b z
  map_add' x y := by simp [mix, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mix, mul_assoc, Finset.mul_sum]

private theorem linear {f : (I → ℂ) → ℂ} {g : ℂ → ℂ}
    (h : ∀ b, HasSum (fun z => residue X z b * g z) (f b)) :
    IsLinearMap ℂ f := by
  refine ⟨fun x y => (h (x+y)).unique ?_, fun c x => (h (c • x)).unique ?_⟩
  · simpa only [map_add, add_mul] using (h x).add (h y)
  · simpa only [map_smul, smul_eq_mul, mul_assoc] using (h x).mul_left c

variable {q} {u B : ℝ} {χ : ℂ → ℝ}

theorem Z_linear (hq : q.Valid) (hu : u ∈ q.range) (y : ℝ) :
    IsLinearMap ℂ (fun b => Z P q (mix X b) u y) :=
  linear X (g := fun z => K P q u (z - Complex.I*y)) (fun b => Z_hasSum P q X b hq hu y)

theorem read_linear (ht : q.Taper B χ) (u y : ℝ) :
    IsLinearMap ℂ (fun b => read P q (mix X b) χ u y) :=
  linear X (g := fun z => χ (z - Complex.I*y) * K P q u (z - Complex.I*y))
    (fun b => (read_hasSum P (mix_cloud X b) ht u y).congr_fun (fun _ => mul_left_comm ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
