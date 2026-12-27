module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route.Dilation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.API
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A criterion for the frequencies and their uniform availability

This applies to both the square-root and shorter intervals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route

open Trace Set Real MeasureTheory
open scoped ContDiff

open Filter
open scoped Topology

open BSD

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- One frequency to test: a nonempty central set in a test field. -/
structure Test (S : Finset (FPlace K)) (d : ℕ) where
  L : Ext K
  ok : Family (standard K) S d L
  C : Set Gal(L/K)
  nonempty : C.Nonempty
  central : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C

variable {S : Finset (FPlace K)} {d : ℕ} {a b X η : ℝ}

instance : Finite (Test S d) := by
  let Fields := {L // Family (standard K) S d L}
  have : Finite Fields := finite_coe_iff.mpr ((town K).finite S d)
  let f : Test S d → Σ L : Fields, Set Gal(L.val/K) :=
    fun t => ⟨⟨t.L, t.ok⟩, t.C⟩
  exact Finite.of_injective f (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

/-- Places eligible for the sample. Degree one, half-open interval. -/
def routeSet (K : Type) [Field K] [NumberField K] [Places K] (a b : ℝ) : Set (FPlace K) :=
  {v | v.q = v.p.val ∧ (v.q : ℝ) ∈ Ioc a b}

private lemma goodQ : Sums.GoodQ (FPlace.q (K := K)) := standard_goodQ K

private lemma finite_q (b : ℝ) : {v : FPlace K | (v.q : ℝ) ≤ b}.Finite :=
  (goodQ.preimage (finite_Iic ⌊b⌋₊)).subset fun _ h => Nat.le_floor h

lemma finite_routeSet (a b : ℝ) : (routeSet K a b).Finite :=
  (finite_q b).subset fun _ h => h.2.2

namespace Test
variable (t : Test S d)

def ratio : ℝ := (t.C.ncard : ℝ) / Nat.card Gal(t.L/K)

lemma ratio_pos : 0 < t.ratio :=
  div_pos (by exact_mod_cast t.nonempty.ncard_pos) (by exact_mod_cast Nat.card_pos)

lemma ratio_le_one : t.ratio ≤ 1 := by
  unfold ratio
  have h : 0 < Nat.card Gal(t.L/K) := Nat.card_pos
  rw [div_le_one (by positivity)]
  exact_mod_cast t.C.ncard_le_card

lemma one_le_ratio : 1 ≤ t.ratio * d := by
  have h : (0:ℝ) < Nat.card Gal(t.L/K) := by exact_mod_cast Nat.card_pos
  calc
    1 ≤ (t.C.ncard : ℝ) := by exact_mod_cast t.nonempty.ncard_pos
    _ = t.ratio * Nat.card Gal(t.L/K) := (div_mul_cancel₀ _ h.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast t.ok.2) t.ratio_pos.le

def places (a b : ℝ) :=
  {v ∈ routeSet K a b | geo (standard K) t.L v ∈ t.C}

lemma finite_places (a b : ℝ) : (t.places a b).Finite :=
  (finite_routeSet a b).subset fun _ h => h.1

def seq := classSeq t.L t.C

lemma seq_nonneg (n : ℕ) : 0 ≤ (t.seq n).re := by simp [seq, classSeq]

def path := Sums.S t.seq 0 t.ratio

def counts (a b η : ℝ) : Prop :=
  |(t.path b - t.path a).re| ≤ η * (b-a)

private lemma path_re (hab : a ≤ b) :
    (t.path b - t.path a).re =
      (∑ v ∈ (t.finite_places a b).toFinset, log v.q) - t.ratio * (b-a) := by
  classical
  let s (r : ℝ) := {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ r}
  have fs (r : ℝ) : (s r).Finite := Sums.finite_initial r
  have fd : (s b \ s a).Finite := (fs b).subset sdiff_subset
  have sub : s a ⊆ s b := fun _ h => ⟨h.1, h.2.trans hab⟩
  have mem (n : ℕ) : n ∈ fd.toFinset ↔ 2 ≤ n ∧ (n : ℝ) ∈ Ioc a b := by
    simp [s]
    grind
  have eq (r : ℝ) : t.path r =
      ∑ᶠ n ∈ s r, (log n : ℂ) * t.seq n - t.ratio * (r : ℂ) := by
    simp [path, Sums.S, s]
  rw [eq, eq, sub_sub_sub_comm, ← sdiff_union_of_subset sub,
    finsum_mem_union disjoint_sdiff_left fd (fs a), add_sub_cancel_right,
    finsum_mem_eq_finite_toFinset_sum _ fd, Complex.sub_re, Complex.re_sum]
  congr 1
  case e_a =>
    let T := (t.finite_places a b).toFinset
    have maps : ∀ v ∈ T, v.q ∈ fd.toFinset := by
      intro v hv
      have h := (t.finite_places a b).mem_toFinset.mp hv
      exact (mem _).mpr ⟨goodQ.ge v, h.1.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_congr rfl fun n hn => ?_
    let fiber := T.filter (·.q = n)
    have es : t.seq n = fiber.card := by
      unfold seq classSeq
      have he : {v : FPlace K | v.q = n ∧ v.p.val = n ∧ geo (standard K) t.L v ∈ t.C} =
          (fiber : Set (FPlace K)) := by
        ext v
        simp only [_root_.Set.mem_ofPred, Finset.mem_coe, fiber, T, Finset.mem_filter, Finite.mem_toFinset,
          places, routeSet]
        have hw := ((mem _).mp hn).2
        grind
      rw [he, ncard_coe_finset]
    rw [es, Finset.sum_congr rfl (g := fun _ => log n), Finset.sum_const]
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, nsmul_eq_mul]
      simp [fiber, mul_comm]
    · exact fun v hv => by rw [(Finset.mem_filter.mp hv).2]
  simp [mul_sub]

private lemma weigh (hx : 0 < X) (ha : X ≤ a) (hab : a < b) (hb : b ≤ 2*X)
    (hc : t.counts a b η) :
    (t.places a b).ncard * log X ≤ (t.ratio + η) * (b-a) ∧
    (t.ratio - η) * (b-a) ≤ (t.places a b).ncard * log (2*X) := by
  rw [counts, t.path_re hab.le, abs_le] at hc
  let T := (t.finite_places a b).toFinset
  let C := ∑ v ∈ T, log v.q
  have bounds (v) (hv : v ∈ T) : log (v.q : ℝ) ∈ Icc (log X) (log (2*X)) := by
    have h := ((t.finite_places a b).mem_toFinset.mp hv).1.2
    exact ⟨log_le_log hx (ha.trans h.1.le),
      log_le_log ((hx.trans_le ha).trans h.1) (h.2.trans hb)⟩
  rw [ncard_eq_toFinset_card _ (t.finite_places a b)]
  constructor
  · refine le_trans (b := C) ?_ ?_
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => (bounds v hv).1
    · dsimp [C, T]; linarith
  · refine le_trans (b := C) ?_ ?_
    · dsimp [C, T]; linarith
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => (bounds v hv).2

private def total : Test S d :=
  ⟨t.L, t.ok, univ, univ_nonempty, fun _ _ _ _ => trivial⟩

private lemma ratio_total : t.total.ratio = 1 := by
  change ((univ : Set Gal(t.L/K)).ncard : ℝ) / Nat.card Gal(t.L/K) = 1
  rw [ncard_univ, div_self]
  exact_mod_cast Nat.card_pos.ne'

private lemma places_total (a b : ℝ) : t.total.places a b = routeSet K a b := by
  exact Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

end Test

def Frequent (S : Finset (FPlace K)) (d : ℕ) (r a b : ℝ) : Prop :=
  ∀ t : Test S d, r * t.ratio * (routeSet K a b).ncard < (t.places a b).ncard

lemma criterion (K : Type) [Field K] [NumberField K] [Places K]
    (d : ℕ) (r : ℝ) (hr : r ∈ Ico 0 1) :
    ∃ η > 0, ∀ᶠ X in atTop, ∀ S : Finset (FPlace K),
      ∀ a b : ℝ, X ≤ a → a < b → b ≤ 2*X →
      (∀ t : Test S d, t.counts a b η) →
      Frequent S d r a b := by
  have h : ∀ᶠ y : ℝ in 𝓝 0, r * (1+y)^2 < 1 - y*d :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hr.2)
  obtain ⟨η, hη, h⟩ := (((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin)).and
    (h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < η at hη
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (log 2 / η))] with X hx hl S a b ha hab hb hall t
  have ht := t.ratio_pos
  have hw := (t.total.weigh (by positivity) ha hab hb (hall _)).1
  rw [t.places_total, t.ratio_total] at hw
  have hr' := hr.1
  have hlt : r * t.ratio * (1+η)^2 < t.ratio - η := calc
    _ = t.ratio * (r * (1+η)^2) := by ring
    _ < t.ratio * (1 - η*d) := by gcongr
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left t.one_le_ratio hη.le]
  apply lt_of_mul_lt_mul_right _ (log_nonneg (show 1 ≤ 2*X by linarith))
  calc
    _ ≤ r * t.ratio * (routeSet K a b).ncard * ((1+η) * log X) := by
      gcongr
      rw [log_mul (by positivity) (by positivity)]
      linarith [(div_le_iff₀ hη).mp hl]
    _ = r * t.ratio * (1+η) * ((routeSet K a b).ncard * log X) := by ring
    _ ≤ r * t.ratio * (1+η) * ((1+η) * (b-a)) := by gcongr
    _ = r * t.ratio * (1+η)^2 * (b-a) := by ring
    _ < (t.ratio - η) * (b-a) := mul_lt_mul_of_pos_right hlt (by linarith)
    _ ≤ _ := (t.weigh (by positivity) ha hab hb (hall _)).2

/-! ### The full interval -/

def Low (S : Finset (FPlace K)) (X : ℝ) : Prop :=
  ∀ v ∈ S, (v.p.val : ℝ) ≤ log X

lemma eventually_low (S : Finset (FPlace K)) : ∀ᶠ X in atTop, Low S X := by
  unfold Low
  apply (eventually_all_finset _).mpr
  exact fun v _ => tendsto_log_atTop.eventually (eventually_ge_atTop _)

private lemma width :
    ∀ᶠ X : ℝ in atTop, ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ (log X)^2 / √X ≤ 2*D ∧
      X < X * exp D ∧ X * exp D ≤ 2*X ∧
      X * exp D = X + √X * (log X)^2 := by
  have h : Tendsto (fun X => (log X)^2 / √X) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 2 (s := 1/2) (by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 1, h.eventually (ge_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with X hx hu
  let u := (log X)^2 / √X
  change u ≤ 1 at hu
  have hp : 0 < u := div_pos (pow_pos (log_pos hx) _) (by positivity)
  refine ⟨log (1+u), log_pos (by linarith), ?_, ?_, ?_⟩
  · linarith [log_le_sub_one_of_pos (x := 1+u) (by positivity)]
  · change u ≤ _
    have h : (1+u)⁻¹ ≤ 1-u/2 := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      nlinarith
    linarith [one_sub_inv_le_log_of_pos (x := 1+u) (by positivity)]
  · rw [exp_log (by positivity)]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [mul_add, mul_one]
    congr 1
    unfold u
    field_simp
    rw [sq_sqrt (by positivity), mul_comm]

lemma frequent_full (K : Type) [Field K] [NumberField K] [Places K]
    (d : ℕ) (r : ℝ) (hr : r ∈ Ico 0 1) :
    ∀ᶠ X in atTop, ∀ S : Finset (FPlace K), Low S X →
      Frequent S d r X (X + √X * (log X)^2) := by
  obtain ⟨η, hη, hcrit⟩ := criterion K d r hr
  obtain ⟨f, hf, hs, h⟩ := dilation_estimate
  obtain ⟨c, hc, hu⟩ := (town K).class_uniform d f hf hs
  filter_upwards [width, hcrit, h c hc η hη, hu] with X hw ha hb he S hl
  obtain ⟨D, hD, h1, h2, hab, hb', eq⟩ := hw
  rw [← eq]
  refine ha S _ _ le_rfl hab hb' fun t => hb t.seq t.seq_nonneg t.ratio t.ratio_le_one ?_ _ hD h1 h2
  simpa [Test.seq, Test.ratio] using he S hl t.L t.ok t.C t.central

lemma Test.rate (t : Test S d) : Sums.Rate t.seq 0 0 t.ratio 0 := by
  simpa [Test.seq, Test.ratio] using (town K).class_rate S t.L t.ok.1 t.C t.central

lemma Low.disjoint (hx : 0 < X) (hl : Low S X) (ha : X ≤ a) :
    Disjoint (S : Set (FPlace K)) (routeSet K a b) := by
  rw [Set.disjoint_left]
  intro v hv hv'
  have h := hv'.2.1
  rw [hv'.1] at h
  linarith [hl v hv, log_le_sub_one_of_pos hx]


variable {k : ℕ}

def lo (X : ℝ) (i : Fin k) := X + i.val * (X / k)

def hi (X : ℝ) (i : Fin k) := X + (i.val+1 : ℝ) * (X / k)

lemma lo_ge (hx : 0 < X) (i : Fin k) : X ≤ lo X i :=
  le_add_of_nonneg_right (by positivity)

private lemma short_width (X : ℝ) (i : Fin k) : hi X i - lo X i = X / k := by
  unfold hi lo; ring

private lemma pair_lt (hx : 0 < X) (hk : 0 < k) (i : Fin k) : lo X i < hi X i := by
  rw [← sub_pos, short_width]
  positivity

private lemma hi_le (hx : 0 < X) (hk : 0 < k) (i : Fin k) : hi X i ≤ 2*X := by
  have h : (i.val + 1 : ℝ) ≤ k := by exact_mod_cast i.isLt
  calc
    _ ≤ X + k * (X / k) := by unfold hi; gcongr
    _ = _ := by field_simp; ring

private lemma apart (hx : 0 < X) (hk : 0 < k) :
    Sums.Apart (lo (k := k) X) (hi X) := by
  have h {i j : Fin k} (h : i < j) : hi X i ≤ lo X j := by
    have h' : (i.val + 1 : ℝ) ≤ j.val := by exact_mod_cast h
    unfold hi lo
    gcongr
  refine ⟨fun i => (pair_lt hx hk i).le, fun i j ne => ?_⟩
  rcases ne.lt_or_gt with hij | hji
  · exact Ioc_disjoint_Ioc_of_le (h hij)
  · exact (Ioc_disjoint_Ioc_of_le (h hji)).symm

private def err (t : Test S d) (X : ℝ) (i : Fin k) :=
  ‖t.path (hi X i) - t.path (lo X i)‖

private lemma rms (t : Test S d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ, 0 < k →
      (∑ i : Fin k, err t X i ^ 2) ≤ C * X^(1+δ) := by
  obtain ⟨C, hC, h⟩ := t.rate.sharp.variation 2 (by norm_num) (δ/2) (by positivity)
  refine ⟨C^2, fun X hx k hk => ?_⟩
  have hp : 0 < X := by positivity
  specialize h X hx k (lo X) (hi X) (apart hp hk) (lo_ge hp) (hi_le hp hk)
  have v : Sums.delta 0 (Sums.maxBeta 0) 2 = 1/2 := by
    norm_num [Sums.delta, Sums.maxBeta, Sums.U, Sums.P]
  rw [v, ← sqrt_eq_rpow] at h
  simp only [rpow_two] at h
  rw [sqrt_le_iff] at h
  apply h.2.trans
  rw [mul_pow, ← rpow_mul_natCast hp.le]
  exact le_of_eq (by ring_nf)

private lemma upper (S : Finset (FPlace K)) (d : ℕ)
    [Fintype (Test S d)] {ε δ η : ℝ} (he : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ k : ℕ, 0 < k → (k : ℝ) ≤ X^(1-ε) →
      (∑ i : Fin k, ∑ t : Test S d, err t X i ^ 2) ≤
        δ * k * (η * (X / k))^2 := by
  choose c hc using (fun t : Test S d => rms t (δ := ε/2) (by positivity))
  let C := ∑ t, c t
  have he' := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).eventually
    (eventually_ge_atTop (C / (δ * η^2)))
  filter_upwards [eventually_ge_atTop 2, he'] with X hx h k hk hk'
  have h' : C ≤ X^(ε/2) * (δ * η^2) := (div_le_iff₀ (by positivity)).mp h
  have hp : 0 < X := by positivity
  calc
    _ ≤ C * X^(1+ε/2) := by
      rw [Finset.sum_comm]
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ => hc t X hx k hk
    _ ≤ X^(ε/2) * (δ * η^2) * X^(1+ε/2) := by gcongr
    _ = δ * η^2 * X^2 / X^(1-ε) := by
      have : X^2 = X^(ε/2) * X^(1+ε/2) * X^(1-ε) := by
        rw [← rpow_add hp, ← rpow_add hp, show ε/2+(1+ε/2)+(1-ε) = 2 by ring, rpow_two]
      rw [eq_div_iff (by positivity), this]
      ring
    _ ≤ δ * η^2 * X^2 / k := by gcongr
    _ = _ := by field_simp

lemma frequent_shorter (S : Finset (FPlace K)) (d : ℕ) (r : ℝ) (hr : r ∈ Ico 0 1)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ X in atTop, ∀ k : ℕ, 0 < k → (k : ℝ) ≤ X^(1-ε) →
      ({i : Fin k | ¬ Frequent S d r (lo X i) (hi X i)}.ncard : ℝ) ≤ δ * k := by
  let := Fintype.ofFinite (Test S d)
  obtain ⟨η, hη, h⟩ := criterion K d r hr
  filter_upwards [eventually_gt_atTop 0, h, upper S d he hδ hη] with X hx hc hu k hk hk'
  let bad := {i : Fin k | ¬ Frequent S d r (lo X i) (hi X i)}
  apply le_of_mul_le_mul_right _ (show 0 < (η * (X/k))^2 by positivity)
  rw [ncard_eq_toFinset_card _ bad.toFinite, ← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (hu k hk hk')
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ bad.toFinite.toFinset) (fun _ _ _ => by positivity))
  refine Finset.sum_le_sum fun i hi' => ?_
  have hbad : ¬ Frequent S d r (lo X i) (hi X i) := bad.toFinite.mem_toFinset.mp hi'
  have hex := mt (hc S _ _ (lo_ge hx i) (pair_lt hx hk i) (hi_le hx hk i)) hbad
  obtain ⟨t, ht⟩ := not_forall.mp hex
  rw [Test.counts, short_width, not_le] at ht
  apply le_trans _ (Finset.single_le_sum (f := fun t : Test S d => err t X i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ t))
  gcongr
  exact ht.le.trans (Complex.abs_re_le_norm _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route
