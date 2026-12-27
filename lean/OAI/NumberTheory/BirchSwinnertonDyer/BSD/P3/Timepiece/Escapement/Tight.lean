module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Price

/-!
# Tightening profiles

A coherent sequence of locally constant smoothings of a seam distribution.
For disjoint distributions we show the energies and potential budgets freeze
once the supports separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open Filter
variable {p : Nat.Primes}

/-- A branch of width `w`, presented as a coherent system `m n` of densities
at increasing ramification cutoffs (a tail suffices). -/
def Tight (m : ℕ → Prof p) (w : ℝ) : Prop :=
  ∀ᶠ n in atTop, 0 ≤ m n ∧ wd (m n) = w ∧ ∀ k ≥ n, avg n (m k) = m n

namespace Tight

variable {m m' : ℕ → Prof p} {w w' : ℝ}

lemma tail (h : Tight m w) :
    ∀ᶠ n in atTop, 0 ≤ m n ∧ wd (m n) = w ∧ ∀ k ≥ n, avg n (m k) = m n := h

lemma eventually_nonneg (h : Tight m w) : ∀ᶠ n in atTop, 0 ≤ m n :=
  h.tail.mono fun _ h => h.1

lemma nonneg (h : Tight m w) : 0 ≤ w := by
  obtain ⟨_, h₁, h₂, -⟩ := h.tail.exists
  exact h₂ ▸ wd_nonneg h₁

lemma congr (h : Tight m w) (e : m =ᶠ[atTop] m') : Tight m' w := by
  filter_upwards [h.tail, eventually_forall_ge_atTop.mpr e] with n hn eq
  rw [← eq n le_rfl]
  exact ⟨hn.1, hn.2.1, fun k hk => by rw [← eq k hk, hn.2.2 k hk]⟩

lemma const {f : Prof p} (hf : 0 ≤ f) : Tight (fun _ => f) (wd f) :=
  (tendsto_natCast_atTop_atTop.eventually (avg_eventually f)).mono fun _ h =>
    ⟨hf, rfl, fun _ _ => h⟩

lemma zero : Tight (p := p) 0 0 := by simpa using! const (le_refl (0 : Prof p))

lemma add (h : Tight m w) (h' : Tight m' w') : Tight (m + m') (w + w') := by
  filter_upwards [h.tail, h'.tail] with n hn hn'
  simp only [Pi.add_apply, map_add]
  exact ⟨add_nonneg hn.1 hn'.1, by rw [hn.2.1, hn'.2.1],
    fun k hk => by rw [hn.2.2 k hk, hn'.2.2 k hk]⟩

lemma smul (h : Tight m w) {c : ℝ} (hc : 0 ≤ c) : Tight (c • m) (c * w) := by
  filter_upwards [h.tail] with n hn
  simp only [Pi.smul_apply, map_smul, smul_eq_mul]
  exact ⟨smul_nonneg hc hn.1, by rw [hn.2.1], fun k hk => by rw [hn.2.2 k hk]⟩

lemma reverse (h : Tight m w) : Tight (fun n => reverseProf (m n)) w := by
  filter_upwards [h.tail] with n hn
  rw [wd_reverseProf]
  exact ⟨reverseProf_nonneg hn.1, hn.2.1, fun k hk => by rw [avg_reverseProf, hn.2.2 k hk]⟩

lemma sum {ι : Type*} {s : Finset ι} {m : ι → ℕ → Prof p} {w : ι → ℝ}
    (h : ∀ i ∈ s, Tight (m i) (w i)) : Tight (∑ i ∈ s, m i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma freezes (h : Tight m w) (u : ℝ) : ∃ f, ∀ᶠ n in atTop, avg u (m n) = f := by
  obtain ⟨n, hn, hu⟩ := (h.tail.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop u))).exists
  refine ⟨avg u (m n), (eventually_ge_atTop n).mono fun k hk => ?_⟩
  rw [← hn.2.2 k hk, avg_avg, min_eq_left hu]

end Tight

/-! ## Energy rigidity off the support -/

lemma vanishes_of_avg {u : ℝ} {f : Prof p} (hf : 0 ≤ f) {σ : inert p}
    (h : avg u f σ = 0) : f σ = 0 := by
  by_contra h'
  exact (avg_pos u hf ((hf σ).lt_of_ne (Ne.symm h'))).ne' h

open MeasureTheory in
lemma peek_avg {u : ℝ} {f : Prof p} (hf : 0 ≤ f) {σ : inert p} (h : avg u f σ = 0) :
    peek (avg u f) σ = peek f σ := by
  rw [peek_eq, peek_eq]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  rw [h, vanishes_of_avg hf h, avg_avg]
  rcases le_total v u with huv | huv
  · rw [min_eq_left huv]
  · have hv : avg v f σ = 0 :=
      vanishes_of_avg (u := u) (avg_nonneg v hf) (by rw [avg_avg, min_eq_left huv, h])
    rw [min_eq_right huv, h, hv]

lemma tip_avg {u : ℝ} {f g : Prof p} (hf : 0 ≤ f)
    (h : ∀ σ, g σ ≠ 0 → avg u f σ = 0) : tip (avg u f) g = tip f g := by
  rw [tip_comm, tip_comm f, tip_eq_wd, tip_eq_wd]
  congr 1
  ext σ
  change g σ * _ = g σ * _
  obtain e | e := eq_or_ne (g σ) 0
  · rw [e, zero_mul, zero_mul]
  · rw [peek_avg hf (h σ e)]

lemma Purse.of_avg {u M : ℝ} {f g : Prof p} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : Purse (avg u f) (avg u g) M) :
    Purse f g M ∧ tip f g = tip (avg u f) (avg u g) := by
  have sep {σ} (hσ : g σ ≠ 0) : avg u f σ = 0 :=
    (h.apart σ).resolve_right (fun e => hσ (vanishes_of_avg hg e))
  constructor
  · constructor
    · exact fun σ => (h.apart σ).imp (vanishes_of_avg hf) (vanishes_of_avg hg)
    · intro σ hσ
      rw [← peek_avg hf (sep hσ), ← wd_avg u f]
      exact h.left (fun e => hσ (vanishes_of_avg hg e))
    · intro σ hσ
      have ne : avg u f σ ≠ 0 := fun e => hσ (vanishes_of_avg hf e)
      rw [← peek_avg hg ((h.apart σ).resolve_left ne), ← wd_avg u g]
      exact h.right ne
  · rw [← tip_avg hf (fun _ e => sep e), tip_comm (avg u f) (avg u g),
      tip_avg hg (fun σ => (h.apart σ).resolve_left), tip_comm]

/-- Uniform price bound and frozen energy on two separated branches. -/
def Spare (m m' : ℕ → Prof p) (M E : ℝ) : Prop :=
  ∀ᶠ n in atTop, Purse (m n) (m' n) M ∧ tip (m n) (m' n) = E

namespace Spare

variable {m m' m'' : ℕ → Prof p} {w w' M E E' : ℝ}

lemma tail (h : Spare m m' M E) :
    ∀ᶠ n in atTop, Purse (m n) (m' n) M ∧ tip (m n) (m' n) = E := h

lemma symm (h : Spare m m' M E) : Spare m' m M E :=
  h.tail.mono fun _ hn => ⟨hn.1.symm, by rw [tip_comm]; exact hn.2⟩

lemma unique (h : Spare m m' M E) (h' : Spare m m' M E') : E = E' := by
  obtain ⟨_, a, b⟩ := (h.tail.and h'.tail).exists
  exact a.2.symm.trans b.2

lemma zero_right : Spare m 0 M 0 :=
  Eventually.of_forall fun _ => ⟨Purse.zero_right, map_zero _⟩

lemma add_right (h : Spare m m' M E) (h' : Spare m m'' M E') :
    Spare m (m' + m'') M (E + E') := by
  filter_upwards [h.tail, h'.tail] with n hn hn'
  exact ⟨hn.1.add_right hn'.1, by rw [Pi.add_apply, map_add, hn.2, hn'.2]⟩

lemma sum_right {ι : Type*} {s : Finset ι} {m' : ι → ℕ → Prof p} {E : ι → ℝ}
    (h : ∀ i ∈ s, Spare m (m' i) M (E i)) :
    Spare m (∑ i ∈ s, m' i) M (∑ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_right
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_right (h i (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma mono (h : Spare m m' M E) (hm : Tight m w) (hm' : Tight m' w')
    {M' : ℝ} (hM : M ≤ M') : Spare m m' M' E := by
  filter_upwards [h.tail, hm.eventually_nonneg, hm'.eventually_nonneg] with n hn ha hb
  exact ⟨hn.1.mono ha hb hM, hn.2⟩

/-- For all late stages, a disjointness test with known prices and energy there
already yields `Spare` with the same parameters. -/
lemma freezes (hm : Tight m w) (hm' : Tight m' w') :
    ∀ᶠ n in atTop, ∀ M, Purse (m n) (m' n) M → Spare m m' M (tip (m n) (m' n)) := by
  filter_upwards [hm.tail, hm'.tail] with n hn hn'
  intro M h
  filter_upwards [eventually_ge_atTop n, hm.eventually_nonneg, hm'.eventually_nonneg] with k hk ha hb
  rw [← hn.2.2 k hk, ← hn'.2.2 k hk] at h ⊢
  exact h.of_avg ha hb

lemma of_disjoint (hm : Tight m w) (hm' : Tight m' w')
    (h : ∃ᶠ n in atTop, ∀ σ, m n σ = 0 ∨ m' n σ = 0) :
    ∀ᶠ M in atTop, ∃ E, Spare m m' M E := by
  obtain ⟨n, sep, freeze, ha, hb⟩ := (h.and_eventually ((freezes hm hm').and
    (hm.eventually_nonneg.and hm'.eventually_nonneg))).exists
  obtain ⟨M, -, hM⟩ := exists_Purse ha hb sep
  exact (eventually_ge_atTop M).mono fun _ h => ⟨_, (freeze M hM).mono hm hm' h⟩

end Spare

/-- A family of separated branches. -/
structure Flurry {ι : Type*} (m : ι → ℕ → Prof p) (w : ι → ℝ) (M : ℝ)
    (E : ι → ι → ℝ) : Prop where
  tight (i) : Tight (m i) (w i)
  margin : 1 ≤ M
  spare {i j} : i ≠ j → Spare (m i) (m j) M (E i j)

namespace Flurry

variable {ι : Type*} {m : ι → ℕ → Prof p} {w : ι → ℝ} {M : ℝ} {E : ι → ι → ℝ}

lemma symm (h : Flurry m w M E) (i j : ι) : E i j = E j i := by
  obtain rfl | ne := eq_or_ne i j
  · rfl
  · exact (h.spare ne).symm.unique (h.spare ne.symm)

lemma of_disjoint [Finite ι] (t : ∀ i, Tight (m i) (w i))
    (h : ∀ i j, i ≠ j → ∃ᶠ n in atTop, ∀ σ, m i n σ = 0 ∨ m j n σ = 0) :
    ∀ᶠ M in atTop, ∃ E, Flurry m w M E := by
  have : ∀ᶠ M in atTop, ∀ i j, ∃ e, i ≠ j → Spare (m i) (m j) M e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i ≠ j
    · simpa [ne] using Spare.of_disjoint (t i) (t j) (h i j ne)
    · simp [ne]
  filter_upwards [eventually_ge_atTop 1, this] with M hM this
  choose E s using this
  exact ⟨E, t, hM, fun {i j} => s i j⟩

end Flurry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
