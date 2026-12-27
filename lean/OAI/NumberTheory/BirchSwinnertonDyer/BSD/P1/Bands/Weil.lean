module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Calendar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Spectral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open Filter Set

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Translates one-sided prime excess bounds to spectral lower bounds. -/
def Uniform [Places K] (R : ℝ) : Prop :=
  ∀ f : Gal(K/ℚ) → ℝ → ℝ, BVTest f → ∀ E, 0 ≤ E →
    dg K * pSum K (cut K) f f ≤ dg K * (mass f (1/2) * mass f (-1/2)) + E →
    -R * l2Sq f - E ≤ weil K f

lemma uniform [Places K] : ∃ R : ℝ, 0 < R ∧ Uniform K R := by
  obtain ⟨C, hC, y⟩ := yTerm_lower
  refine ⟨C + ∑' j : ↥((cut K)ᶜ), primeWeight j, add_pos_of_pos_of_nonneg hC
    (tsum_nonneg fun j => (primeWeight_pos _).le), fun f hf E nn le => ?_⟩
  have p : pSum K (cut K) f f ≤ mass f (1/2) * mass f (-1/2) + E := by
    apply (mul_le_mul_iff_right₀ (dg_pos (K := K))).mp
    rw [mul_add]
    exact le.trans (add_le_add le_rfl (le_mul_of_one_le_left nn one_le_dg))
  rw [hf.weil_eq]
  linarith only [p, y K f hf, hf.pTerm_le_pSum_add (tail K)]

variable {K}

lemma Uniform.result [Places K] {R A V : ℝ} (r : 0 < R) (u : Uniform K R)
    (nn : 0 ≤ A*V)
    {f : Gal(K/ℚ) → ℝ → ℝ} (bv : BVTest f) (l2 : l2Sq f ≤ 2 * V)
    (p : dg K * pSum K (cut K) f f ≤ dg K * (mass f (1/2) * mass f (-1/2)) + A * V) :
    -(2*R+A)*V ≤ weil K f := by
  linear_combination (u f bv _ nn p) + (mul_le_mul_of_nonneg_left l2 r.le)

lemma Plan.pole_le (L : Plan K) (S : Finset ℝ) :
    ∑ t ∈ S, (L t).pole (L.rate S) ≤
      dg K * (mass (L.test S) (1/2) * mass (L.test S) (-1/2)) := by
  rw [Plan.mass_plus, Plan.mass_minus, ← mul_assoc, mul_div_cancel₀ _ dg_pos.ne',
    mul_comm (∑ _ ∈ _, _), Finset.mul_sum]
  exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right
    (sub_le_self _ (div_nonneg (L t).μ_pos.le dg_pos.le)) (L t).ell_pos.le)

/-- Lower bound for Weil form, general list case. -/
public theorem Calendar.weil_bound [Places K] (c : Calendar K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℝ) (m : ℝ → ℕ), (∀ t ∈ s, Allowed c.T t (m t)) →
      Separate s → ∀ g : ℝ → Gal(K/ℚ),
        -C * (1 + ∑ t ∈ s, t * amplitude t (m t)^2) ≤
          weil K (unitBand 0 0 1 + ∑ t ∈ s, amplitude t (m t) • unitBand (c.θ t (m t)) t (g t)) := by
  obtain ⟨R, hR, u⟩ := uniform K
  have := c.pos
  refine ⟨2*R+(c.C+22), by positivity, fun s m later sep g => ?_⟩
  rw [← c.test later]
  apply u.result hR _ ((c.plan m g).bv _) (c.l2 later sep g)
  · exact (c.bound later sep g).trans (add_le_add (Plan.pole_le ..) le_rfl)
  · rw [← c.total later]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Window.cost_nn _)

namespace Two

variable [Places K] (c : Calendar K) {t : ℝ} {n : ℕ}
  (ht : Allowed c.T t n) (g : Gal(K/ℚ))

local notation "A" => (Window.anchor.slot (1 : Gal(K/ℚ)))
local notation "w" => (c.w t n)
local notation "B" => (Window.slot w g)
local notation "N" => (Window.slot (Window.narrow w) g)
local notation "V" => (1 + t * amplitude t n ^ 2)

include ht

omit [IsGalois ℚ K] in
lemma sep : (A).band.b ≤ (B).band.a :=
  Window.sep _ _ (by simpa [Window.anchor, (c.valid ht).1] using (c.T3.trans ht.1))

omit [IsGalois ℚ K] in
lemma sepN : (A).band.b ≤ (N).band.a :=
  Window.sep _ _ (by simpa [Window.narrow, Window.anchor, (c.valid ht).1] using (c.T3.trans ht.1))

lemma pair :
    dg K * pSum K (cut K) (A).test (B).test ≤
      ((B).μ * (A).ell + (A).μ * (B).ell) / dg K + (c.C+22)*V := by
  let m (_ : ℝ) := n
  have late : ∀ x ∈ ({t} : Finset ℝ), Allowed c.T x (m x) := by simpa using ht
  have h := c.bound late (by simp [Calendar.Separate]) (fun _ => g)
  dsimp only at h
  rw [Plan.test_insert _ (c.notin late), Plan.test_singleton, Plan.rate,
    Finset.sum_insert (c.notin late), Finset.sum_insert (c.notin late),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
    c.plan_zero, c.plan_later _ (late t (by simp))] at h
  rw [Slot.prime_two (sep c ht g), Slot.pole, Slot.pole] at h
  dsimp only [m] at h
  linear_combination h

omit ht [IsGalois ℚ K] in
lemma surplus :
    ((B).μ * (A).ell + (A).μ * (B).ell) / dg K ≤
      ((N).μ * (A).ell + (A).μ * (N).ell) / dg K + 6 := by
  rw [add_comm _ (6 : ℝ), ← sub_le_iff_le_add, ← sub_div]
  apply (div_le_iff₀ dg_pos).mpr
  have a1 : (A).ell ≤ 1 := by
    simpa [Window.anchor] using Window.ell Window.anchor (1 : Gal(K/ℚ))
  have a0 := (A).ell_pos
  have nn := (w).small.1
  have h : (w).m * (w).θ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left ((w).tiny.le.trans (Real.exp_le_exp.mpr
      (show -5 * (w).t ≤ -(w).t / 2 by linarith only [(w).nn]))) (w).mpos.le)
      (w).amp_le
  have hm := mul_le_mul ((w).narrow_μ g) a1 a0.le (by positivity)
  rw [Window.anchor_μ]
  linarith only [h, hm, (w).narrow_ell g, one_le_dg (K := K)]

lemma prime :
    dg K * pSum K (cut K) (A).test (N).test ≤
      ((N).μ * (A).ell + (A).μ * (N).ell) / dg K + (c.C+28) * V := by
  have le : pSum K (cut K) (A).test (N).test ≤ pSum K (cut K) (A).test (B).test := by
    have add := (A).bv.pSum_add_right ((B).bv.sub (N).bv) (N).bv (cut K)
    rw [sub_add_cancel] at add
    rw [add]
    exact le_add_of_nonneg_left (pSum_nonneg (A).nonneg
      (sub_nonneg.mpr ((w).narrow_test g)) _)
  refine ((mul_le_mul_of_nonneg_left le dg_pos.le).trans (pair c ht g)).trans ?_
  linarith only [surplus (t := t) (n := n) c g,
    mul_nonneg (c.Tpos.trans_le ht.1).le (sq_nonneg (amplitude t n))]

lemma bound :
    let f := (A).test + (N).test
    dg K * pSum K (cut K) f f ≤ dg K * (mass f (1/2) * mass f (-1/2)) + (c.C+28) * V := by
  dsimp only
  rw [Slot.prime_two (sepN c ht g)]
  refine (prime c ht g).trans (add_le_add ?_ le_rfl)
  rw [(A).bv.mass_add (N).bv, (A).bv.mass_add (N).bv,
    Slot.mass_plus, Slot.mass_plus, Slot.mass_minus, Slot.mass_minus]
  have := dg_pos (K := K)
  field_simp
  linear_combination mul_nonneg (N).ell_pos.le (N).μ_pos.le +
    mul_nonneg (A).ell_pos.le (A).μ_pos.le

lemma l2 : l2Sq ((A).test + (N).test) ≤ 2 * V := by
  rw [Slot.l2_two (sepN c ht g), Slot.l2, Slot.l2, mul_add, ← c.cost ht]
  apply add_le_add
  · have h := Window.anchor.l2 (1 : Gal(K/ℚ))
    rw [Window.anchor_cost] at h
    exact h
  exact (w).narrow.l2 g

lemma result {R} (hR : 0 < R) (u : Uniform K R) :
    -(2*R + (c.C+28)) * V ≤ weil K
      (unitBand 0 0 1 + amplitude t n • unitBand 0 t g) := by
  have eq : (A).test + (N).test = unitBand 0 0 1 + amplitude t n • unitBand 0 t g := by
    rw [Window.test, Window.test, Window.anchor_amp, one_smul, Window.narrow_amp,
      c.amp ht]
    simp [Window.anchor, Window.narrow, (c.valid ht).1]
  rw [← eq]
  have := c.pos
  have := c.Tpos.trans_le ht.1
  exact u.result hR (by positivity) ((A).bv.add (N).bv) (l2 c ht g)
    (bound c ht g)

end Two

/-- The two-band bound, shrinking the moving interval. -/
public theorem Calendar.weil_two [Places K] (c : Calendar K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t n, Allowed c.T t n → ∀ g : Gal(K/ℚ),
      -C * (1 + t * amplitude t n ^ 2) ≤
        weil K (unitBand 0 0 1 + amplitude t n • unitBand 0 t g) := by
  obtain ⟨R, hR, u⟩ := uniform K
  have := c.pos
  exact ⟨2*R+(c.C+28), by positivity, fun t n ht g => Two.result c ht g hR u⟩

open Real (exp)

private lemma next_pow {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ 2^k ∧ (2:ℝ)^k < 2*x := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near hx (show (1:ℝ)<2 by norm_num)
  rcases lo.eq_or_lt with eq|lt
  · exact ⟨k, eq.ge, by linarith⟩
  exact ⟨k+1, hi.le, by rw [pow_succ']; linarith⟩

lemma choose_band (T : ℝ) : ∀ᶠ t in atTop, ∀ r ∈ Icc 1 t,
    ∃ n : ℕ, Allowed T t n ∧ 1 ≤ r * amplitude t n ∧ r * amplitude t n < 2 := by
  have limit : Tendsto (fun t => exp (t/2) / (t/2)^4) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 4).comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop T, limit.eventually (eventually_ge_atTop 16)]
    with t ht big r hr
  have rp := zero_lt_one.trans_le hr.1
  have tp := rp.trans_le hr.2
  have le : t^3 ≤ exp (t/2) / r := by
    rw [le_div_iff₀ rp]
    rw [le_div_iff₀ (by positivity)] at big
    linear_combination big + mul_le_mul_of_nonneg_left hr.2 (pow_nonneg tp.le 3)
  obtain ⟨k, hi, lo⟩ := next_pow ((one_le_pow₀ (hr.1.trans hr.2)).trans le)
  let n := 2^k
  have cast : (n : ℝ) = 2^k := by simp [n]
  have amp : r * amplitude t n = 2^k / (exp (t/2) / r) := by
    rw [amplitude, cast, neg_div, Real.exp_neg]
    field_simp
  have up : r * amplitude t n < 2 := by
    rw [amp, div_lt_iff₀ (by positivity)]
    exact lo
  refine ⟨n, ⟨ht, ⟨k, rfl⟩, ?_, ?_⟩, ?_, up⟩
  · rw [cast]; exact le.trans hi
  · exact (le_mul_of_one_le_left (by unfold amplitude; positivity) hr.1).trans up.le
  · rw [amp, le_div_iff₀ (by positivity), one_mul]; exact hi

variable (K)

public theorem weil_two_band :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∃ b ∈ Ico (1:ℝ) 2, ∀ g : Gal(K/ℚ),
      -C * (1 + t) ≤ weil K (unitBand 0 0 1 + b • unitBand 0 t g) := by
  obtain ⟨_⟩ := Places.nonempty K
  obtain ⟨c⟩ := Calendar.exists_calendar K
  obtain ⟨C, pos, h⟩ := c.weil_two
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [choose_band c.T, eventually_ge_atTop 1] with t get ht
  obtain ⟨n, a, lo, hi⟩ := get 1 ⟨le_rfl, ht⟩
  rw [one_mul] at lo hi
  refine ⟨_, ⟨lo, hi⟩, fun g => le_trans ?_ (h t n a g)⟩
  have sq := pow_le_pow_left₀ (zero_le_one.trans lo) hi.le 2
  linarith only [mul_le_mul_of_nonneg_left sq
    (mul_nonneg pos.le (zero_le_one.trans ht)), pos]

public theorem weil_many_band :
    ∃ (C T : ℝ) (b θ : ℝ → ℝ), 0 < C ∧
      (∀ t, T ≤ t → 1 ≤ t * b t ∧ t * b t ≤ 2) ∧
      (∀ t, θ t ∈ Icc 0 (1/100)) ∧ Tendsto θ atTop (nhds 0) ∧
      ∀ s : Finset ℝ, (∀ t ∈ s, T ≤ t) →
        (s : Set ℝ).Pairwise (fun x y => 3 ≤ |x - y|) → ∀ g : ℝ → Gal(K/ℚ),
        -C * (1 + ∑ t ∈ s, t * b t ^ 2) ≤
          weil K (unitBand 0 0 1 + ∑ t ∈ s, b t • unitBand (θ t) t (g t)) := by
  obtain ⟨_⟩ := Places.nonempty K
  obtain ⟨c⟩ := Calendar.exists_calendar K
  obtain ⟨C, pos, h⟩ := c.weil_bound
  obtain ⟨T, get⟩ := eventually_atTop.1 ((choose_band c.T).and (eventually_ge_atTop 1))
  choose! m allowed lo hi using
    fun t ht => (get t ht).1 t ⟨(get t ht).2, le_rfl⟩
  exact ⟨C, T, (fun t => amplitude t (m t)), (fun t => c.θ t (m t)), pos,
    fun t ht => ⟨lo t ht, (hi t ht).le⟩, fun _ => Window.small _,
    c.narrow ((eventually_ge_atTop T).mono allowed),
    fun s late => h s m (fun t i => allowed t (late t i))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
