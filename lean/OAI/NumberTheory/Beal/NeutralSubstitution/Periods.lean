module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

/-- Two phases agree to within `δ`, modulo `L`. -/
private def Close (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ

private lemma add_period (hpnt : PrimeEstimate.Result) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have herr : ∀ᶠ x : ℝ in atTop, exp (-c * √x) ≤ δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))).exists
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2])⟩

private lemma mesh {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩

private lemma tune {d δ L y t x D : ℝ} {n : ℕ}
    (hx : Close d L x (y - t)) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) :
    Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; ring
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

private lemma approx_crt (hpnt : PrimeEstimate.Result) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity),
      add_le_add hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune (hxy i) (hq' i) hδ hn'

/-- If finitely many translates cover a tail, we can find a period
(log of a large prime) for which every phase is approximated arbitrarily far out. -/
private lemma dense_period (hpnt : PrimeEstimate.Result) (R : ℝ) {N : ℕ} (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ B y : ℝ, ∃ t ≥ B, A t ∧ Close ε (log p.val) t y := by
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt hpnt R N hε
  by_contra! hbad
  choose B y hy using (fun i => hbad _ (hP i))
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f i := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - f i)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.and ht)
  obtain ⟨x, hx, hxy⟩ := hc (fun i => y i - f i - t)
  obtain ⟨⟨i, hi⟩, hb⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  apply hy i _ (hb i) hi
  obtain ⟨k, hk⟩ := hxy i
  exact ⟨k, by rw [show t+x+f i-y i = x - (y i - f i - t) by ring]; exact hk⟩

/-- Coverage of positive frequencies by shifts by powers of a prime. -/
def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^n * u ∈ D i

lemma Covers.scale {p : Nat.Primes} {ι : Type} {D : ι → Band}
    (h : Covers p D) {c : ℝ} (hc : 0 < c) :
    Covers p (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i, n, by simpa [Band.mem_scale, mul_div_assoc] using hn⟩

/-- Given a band predicate satisfied syndetically at infinity, for bands
of constant log-frequency width, select a cover by controlled number of
such bands. Their frequencies may be shifted above arbitrary thresholds,
even depending on the prime. -/
lemma covering (hpnt : PrimeEstimate.Result) {N : ℕ} (f : Fin N → ℝ)
    {g : ℝ} (hg : 0 < g) (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ A (t i)) ∧
        Covers p (fun i => logBand hg (t i)) := by
  let d := g / 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hc⟩ := dense_period hpnt (max R 1) f A h hd
  let L := log p.val
  have hL : 1 ≤ L := le_trans (le_max_right ..) hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul, one_div_mul_eq_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hL' hd).le) hL
  intro B
  choose t ht ha ht' using (fun i : Fin m => hc B ((i.val : ℝ) * d - g/2))
  refine ⟨t, fun i => ⟨ht i, ha i⟩, ?_⟩
  intro u hu
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hL' (log u) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n, Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨j, hj⟩ := ht' i
  refine ⟨i, k + j, ?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) (k+j)) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow, Int.cast_add]
  rw [abs_le, show i.val = n from rfl] at hj
  rw [abs_le] at hn'
  dsimp [d, L] at hj hn'
  constructor <;> linarith

end OAI.NumberTheory.Beal.NeutralSubstitution
