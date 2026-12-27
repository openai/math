module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Trigger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.NoKick


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open BSD.P7

variable {ℓ : Nat.Primes} {Γ E : Type}
  [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
  {T : Template ℓ Γ E}

variable (r : Run (standard ℚ) T)

lemma d_eq (n : ℕ) : r.d n = if h : n.Prime then r.atPlace (⟨n,h⟩ : Nat.Primes) else 0 := by
  change aggregate (fun p : Nat.Primes => (p : ℕ)) r.atPlace n = _
  rw [aggregate]
  split
  · rename_i h
    let q : Nat.Primes := ⟨n,h⟩
    have : {p : Nat.Primes | (p : ℕ) = n} = {q} := Set.ext fun p =>
      show p.val = q.val ↔ p = q from Subtype.ext_iff.symm
    rw [this]
    exact finsum_mem_singleton (f := fun p : Nat.Primes => r.atPlace p) (a := q)
  · rename_i h
    have : {p : Nat.Primes | (p : ℕ) = n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p (hp : (p : ℕ) = n) => h (hp ▸ p.2)
    rw [this, finsum_mem_empty]

lemma im_d (h : T.real) (n) : (r.d n).im = 0 := by
  rw [d_eq]
  split
  · exact T.im h _
  · rfl

lemma zero_d (h : T.c = 0) : r.d = 0 := by
  funext n
  rw [d_eq]
  split
  · exact r.atPlace_zero h _
  · rfl

lemma bound_d (n : ℕ) : ‖r.d n‖ ≤ (T.bound+1) * (n : ℝ) ^ T.weight := by
  have := T.bound_nonneg
  rw [d_eq]
  split
  · refine (r.atPlace_bound _).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [norm_zero]; positivity

lemma growth_d : Growth r.d T.weight :=
  ⟨_, by linarith [T.bound_nonneg], fun n _ => bound_d r n⟩

lemma test_prime (X : ℝ) : test r.d X = primeTest r.atPlace X := by
  funext ψ
  let g n := (weight n : ℂ) * r.d n * ψ (logAt X n)
  calc
    _ = ∑ᶠ n : ℕ, ∑ᶠ _ : n.Prime, g n := by
      unfold test
      refine finsum_congr fun n => ?_
      by_cases h : n.Prime
      · have h' : n ∈ Set.Ici 2 := h.two_le
        simp [h, h', g]
      · have : r.d n = 0 := (d_eq r n).trans (_root_.dite_eq_right h)
        simp [this, g]
    _ = ∑ᶠ p : Nat.Primes, g p := (finsum_subtype_eq_finsum_cond _).symm
    _ = _ := by
      unfold primeTest
      refine finsum_congr fun p => ?_
      have : r.d p = r.atPlace p := (d_eq r p).trans (_root_.dite_eq_left p.2)
      unfold g
      rw [this]
      rfl

end BSDSpec.Trace.Est

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

/-- Single-pivot wages. -/
def single {u : ℕ} (W : ℝ) (i j : Fin u) : ℝ := if i = j then W else 0

lemma solo (α Z : ℝ) {d : ℝ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℕ, ∃ W a b : ℝ, 0 < u ∧ 0 < b ∧
    ∀ i : Fin u, Budget α Z d a b (single W i) (fun _ => α - 1/2 + ε) := by
  obtain ⟨W,hW,h⟩ := exists_between (show (0:ℝ) < min (ε/2) (1/d) by positivity)
  have hdW : d*W < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hd]
    exact (lt_min_iff.mp h).2
  obtain ⟨a,ha,h'⟩ := exists_between
    (show (0:ℝ) < min (min ε 1) (d*W/(|Z|+1)) by positivity)
  obtain ⟨⟨haε,ha1⟩,haW⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp h'
  have hZa : Z*a < d*W := by
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity : 0 < |Z|+1)).mp haW)
    rw [mul_comm]
    gcongr
    linarith [le_abs_self Z]
  obtain ⟨b,hb,gap⟩ := exists_between ha
  obtain ⟨u,hu,depth⟩ := exists_depth (sub_pos.mpr gap) 0
  refine ⟨u,W,a,b,hu,hb,fun i => ⟨hu,hb,gap,ha1,depth,hZa.trans hdW,
    fun j => ?_, fun j => ?_, ?_, fun j _ => ?_⟩⟩
  · unfold single; split <;> positivity
  · unfold single; split <;> simp [hdW]
  · simpa [single] using hZa
  · unfold single; split <;> linarith [(lt_min_iff.mp h).1]

/-- If single hits are forbidden in all slots, one big response is impossible.
Pick the biggest jet as pivot; its size dominates that of the constant coefficient,
which is the response. No conditioning issue here: just one active slot. -/
lemma small_of_single {u : ℕ} {W a b C s X : ℝ} {c : ℕ → ℂ}
    {real : Prop} {ψ : ℝ → ℂ} (hu : 0 < u)
    (hn : ∀ i : Fin u, ¬ Hits c real X a b (single W i) (fun _ => s) C)
    (h : Ready real u C (X ^ b) ψ) :
    ‖test c X ψ‖ < X ^ s := by
  let o : Fin u := ⟨0, hu⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin u => ‖jet c X a ψ j.val‖) ⟨o, Finset.mem_univ _⟩
  rw [← jet_zero _ _ a]
  apply lt_of_le_of_lt (hi o (Finset.mem_univ _))
  by_contra! big
  apply hn i
  intro j hj
  have : i = j := by_contradiction fun ne => by simp [single, ne] at hj
  subst j
  refine ⟨ψ,h,big, fun j => hi j (Finset.mem_univ _), fun j hp ne => ?_⟩
  simp [single, ne] at hp

lemma unit_ready {K : Set ℝ} (hK : IsCompact K) (real : Prop) (u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 1 ≤ Y → ∀ ψ,
      ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      (real → ∀ t, (ψ t : ℂ).im = 0) →
      (∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ 1) →
      Ready real u C Y ψ := by
  obtain ⟨A,hA⟩ := hK.bddBelow
  obtain ⟨B,hB⟩ := hK.bddAbove
  refine ⟨max (max 1 √(volume.real K)) (max (-A) B), by positivity,
    fun Y hY ψ h hk him hb => ⟨h, hk.trans ?_, him, ?_, ?_⟩⟩
  · intro x hx
    refine ⟨le_trans ?_ (hA hx), (hB hx).trans ?_⟩
    · exact neg_le.mp (le_max_of_le_right (le_max_left ..))
    · exact le_max_of_le_right (le_max_right ..)
  · apply le_max_of_le_left
    apply le_max_of_le_right
    apply sqrt_le_sqrt
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
    · rw [← one_mul (volume.real K)]
      refine le_trans (le_abs_self _) ?_
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const
        hK.measure_lt_top fun t _ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (by simpa using hb 0 (Nat.zero_le _) t)
    · intro t ht; simp [show ψ t = 0 from by_contradiction fun ne => ht (hk ne)]
  · exact fun j hj t => (hb j hj t).trans (one_le_mul_of_one_le_of_one_le
      (le_max_of_le_left (le_max_left ..)) (one_le_rpow hY (by positivity)))

end BSDSpec.Trace.Est

namespace BSDSpec.Trace.Est

open scoped ContDiff Abelian
open Sums Real MeasureTheory Filter

/-- A response bound for unit tests implies the general bound, even if
we restricted to real-valued tests (for real coefficients). -/
private lemma unit_bound {real : Prop} {c : ℕ → ℂ} {X B : ℝ} {K : Set ℝ} {u : ℕ}
    (hc : real → ∀ n, (c n).im = 0) (hX : 0 < X) (hB : 0 ≤ B) (hk : IsCompact K)
    (h : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      (real → ∀ t, (ψ t).im = 0) →
      (∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ 1) → ‖test c X ψ‖ < B)
    {ψ : ℝ → ℂ} (hp : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ K)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) :
    ‖test c X ψ‖ ≤ B * R := by
  by_contra! big
  have hn : 0 < ‖test c X ψ‖ := lt_of_le_of_lt (by positivity) big
  let z := (B : ℂ) / test c X ψ
  let φ t := z * ψ t
  have hp' : ContDiff ℝ ∞ φ := contDiff_const.mul hp
  have hs' : Function.support φ ⊆ K :=
    fun _ ht => hs (right_ne_zero_of_mul ht)
  have ht : test c X φ = B := by
    rw [test_scale]; exact div_mul_cancel₀ _ (norm_pos_iff.mp hn)
  have hb' (j : ℕ) (hj : j ≤ u) (t) : ‖iteratedDeriv j φ t‖ ≤ 1 := by
    rw [iteratedDeriv_const_mul_field, norm_mul]
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB,
      div_mul_eq_mul_div, div_le_one hn]
    exact (mul_le_mul_of_nonneg_left (hb j hj t) hB).trans big.le
  have : ¬ ‖(B : ℂ)‖ < B := by rw [Complex.norm_real, Real.norm_of_nonneg hB]; exact lt_irrefl _
  by_cases r : real
  · let L := Complex.ofRealCLM.comp Complex.reCLM
    have ht' : test c X (L ∘ φ) = B := by
      rw [test_map L (hc r) hX hk hs', ht]
      rfl
    rw [← ht'] at this
    apply this
    refine h _ (L.contDiff.comp hp') (supp_map L hs') (fun _ _ => rfl)
      (fun j hj t => ?_)
    rw [D_map L hp']
    change ‖((iteratedDeriv j φ t).re : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hb' j hj t)
  · rw [← ht] at this
    exact this (h φ hp' hs' (fun hr => False.elim (r hr)) hb')

variable {ℓ : Nat.Primes} {Γ E : Type}
  [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
  {T : Template ℓ Γ E}

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]

lemma noHits_uniform (T : Template ℓ Γ E) {u : ℕ} {w s : Fin u → ℝ} {a b C : ℝ}
    (h : Budget T.weight T.Z T.d a b w s) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ X : ℝ in atTop, ∀ r : Run (standard ℚ) T, r.cost ≤ X ^ δ →
      ¬ Hits r.d T.real X a b w s C := by
  by_cases hc : T.c = 0
  · obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! hno
      have := lt_of_le_of_lt (mul_nonneg T.Z_nonneg h.apos.le) h.total
      exact this.not_ge (Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos T.d_pos.le (hno i))
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX r _ hh
    obtain ⟨ψ, _, big, _⟩ := hh i hi
    simp [zero_d r hc, jet, tilt, test] at big
    exact (rpow_pos_of_pos hX _).not_ge big
  obtain ⟨δ,hδ,hno⟩ := T.noKick hc h.many h.apos h.below h.za w s
    h.nonneg h.cap h.total h.target (fee_one_le u C)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hno,
    accurate h hC (T.bound+1) T.real] with X hX hn ha r hr hit
  apply hn r hr
  rw [← test_prime r]
  exact trigger hC.le hX h.many h.gap.le hit
    (ha r.d (fun n _ => bound_d r n) (im_d r))

/-- Uniform mild estimate. -/
theorem uniform (T : Template ℓ Γ E)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ X : ℝ in atTop, ∀ r : Run (standard ℚ) T, r.cost ≤ X ^ δ →
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) →
        ‖test r.d X ψ‖ ≤ X ^ (T.weight - 1/2 + ε) * R := by
  obtain ⟨u,W,a,b,hu,hb,hbudget⟩ := solo T.weight T.Z T.d_pos hε
  obtain ⟨C,hC,hready⟩ := unit_ready hK T.real u
  choose δ hδ hno using fun i => noHits_uniform T (hbudget i) hC
  let : Nonempty (Fin u) := ⟨⟨0,hu⟩⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨u,δ i,hδ i,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_all.mpr hno]
    with X hX hn r hc ψ hp hs R hR hr
  refine unit_bound (im_d r) (by positivity) (by positivity) hK ?_ hp hs hR hr
  intro φ hp' hs' him hr'
  have cost (j) : r.cost ≤ X ^ (δ j) :=
    hc.trans (rpow_le_rpow_of_exponent_le hX (hmin j (Finset.mem_univ _)))
  exact small_of_single hu (fun j => hn j r (cost j))
    (hready _ (one_le_rpow hX hb.le) φ hp' hs' him hr')

variable (r : Run (standard ℚ) T)

theorem mild : Mild r.d T.weight := by
  intro K hK ε hε
  obtain ⟨k,δ,hδ,hu⟩ := uniform T K hK ε hε
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hu.and
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop r.cost)))
  obtain ⟨D,hD,hl⟩ := test_local T.weight (T.bound+1) hK hε
  let C := max 1 (D * √A)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨k,C,by positivity,fun X hX ψ hp hs R hR hr => ?_⟩
  rcases le_total A X with hi | lo
  · refine ((hA X hi).1 r (hA X hi).2 ψ hp hs R hR hr).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) hC
  · have hh (t) : ‖ψ t‖ ≤ R := by simpa using hr 0 (Nat.zero_le _) t
    refine (hl X hX _ (fun n _ => bound_d r n) ψ hs R hR (fun t _ => hh t)).trans ?_
    have : D * √X ≤ C := le_max_of_le_right (by gcongr)
    rw [show T.weight + ε = 1/2 + (T.weight - 1/2 + ε) by ring,
      rpow_add (by positivity), ← sqrt_eq_rpow, ← mul_assoc D]
    gcongr

/-- Outputs for the band argument. -/
def data : Data where
  c := r.d
  α := T.weight
  Z := T.Z
  d := T.d
  real := T.real
  α_nonneg := T.weight_nonneg
  Z_nonneg := T.Z_nonneg
  d_one := T.d_one
  d_two := T.d_two
  im := im_d r
  growth := growth_d r
  mild := mild r
  noHits h hC := by
    obtain ⟨δ,hδ,hn⟩ := noHits_uniform T h hC
    filter_upwards [hn, (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop r.cost)]
      with X hx hc using hx r hc

end BSDSpec.Trace.Est

end OAI.NumberTheory.BirchSwinnertonDyer
