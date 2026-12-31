module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ordinary.Tents

/-!
# Response lemmas

Lex positivity test; joint price response; through potential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Ordinary

open Filter NumberField Thin Desk PF
open scoped Topology
open Real (log exp)

set_option autoImplicit false


/-- First nonzero coefficient positive. -/
def First (t : Clock) : Prop :=
  ∃ n, 0 < t.read (Scale.axis n) ∧ ∀ i < n, t.read (Scale.axis i) = 0

private lemma level_zero {t : Clock} (n)
    (h : ∀ i < n, t.read (Scale.axis i) = 0) :
    ∀ᶠ σ in (Scale.level n : Filter Scale), t.read σ = 0 := by
  induction n with
  | zero =>
    rw [Scale.level]
    exact t.val.map_zero
  | succ n ih =>
    rw [Scale.level]
    change ∀ᶠ k : ℕ in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level n : Filter Scale),
      t.read (σ + (k : ℝ) • Scale.axis n) = 0
    filter_upwards with k
    simpa [h n (Nat.lt_succ_self n)] using ih (fun i hi => h i (by omega))

lemma First.tendsto {t} (h : First t) : Tendsto t.read through atTop := by
  obtain ⟨n,hp,hz⟩ := h
  have a m (hm : n+1 ≤ m) (b : ℝ) :
      ∀ᶠ σ in (Scale.level m : Filter Scale), b ≤ t.read σ := by
    induction m,hm using Nat.le_induction generalizing b with
    | base =>
      rw [Scale.level]
      change ∀ᶠ k : ℕ in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level n : Filter Scale),
        b ≤ t.read (σ + (k : ℝ) • Scale.axis n)
      apply Scale.free_le_atTop
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (b / t.read (Scale.axis n)))] with k hk
      filter_upwards [level_zero n hz] with σ hσ
      simpa [hσ] using (div_le_iff₀ hp).mp hk
    | succ m _ ih =>
      rw [Scale.level]
      change ∀ᶠ k : ℕ in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level m : Filter Scale),
        b ≤ t.read (σ + (k : ℝ) • Scale.axis m)
      filter_upwards with k
      simp only [Clock.read_add, Clock.read_smul, ← sub_le_iff_le_add]
      exact ih _
  refine tendsto_atTop.2 fun b => ?_
  change ∀ᶠ k : ℕ in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level k : Filter Scale),
    b ≤ t.read σ
  apply Scale.free_le_atTop
  filter_upwards [eventually_ge_atTop (n+1)] with k hk using a k hk b

section
variable {I : Type} [Fintype I]

lemma response (f : Scale → (I → ℝ) → ℝ) (e : I → ℝ)
    (zero : ∀ σ, f σ 0 = 0)
    (mid : ∀ σ x y, 2 * f σ (x+y) ≤ f σ ((2:ℝ) • x) + f σ ((2:ℝ) • y))
    (separate : ∀ i d, (∀ j, j ≠ i → d j = 0) →
      Tendsto (fun σ => f σ d) through (𝓝 (d i * e i)))
    (d) :
    Tendsto (fun σ => f σ d) through (𝓝 (∑ i, d i * e i)) := by
  classical
  have h (s : Finset I) (x : I → ℝ) :
      Reaches through (fun σ => -f σ (∑ i ∈ s, Pi.single i (x i))) (-(∑ i ∈ s, x i * e i)) := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      simp only [Finset.sum_empty, zero, neg_zero]
      exact Reaches.const
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      intro ε he
      let y : I → ℝ := Pi.single i (x i)
      have k := separate i ((2:ℝ) • y) (fun j n => by simp [y,n])
      have ky : y i = x i := by simp [y]
      filter_upwards [ih ((2:ℝ) • x) ε he, Reaches.of_tendsto k.neg ε he] with σ h1 h2
      simp only [Pi.smul_apply, ky] at h2
      simp only [Pi.smul_apply,Pi.single_smul,← Finset.smul_sum] at h1
      simp only [smul_eq_mul,mul_assoc,← Finset.mul_sum] at h1 h2
      have m := mid σ y (∑ i ∈ s, Pi.single i (x i))
      linarith
  have k x := h Finset.univ x
  simp only [Finset.univ_sum_single] at k
  refine Reaches.tendsto ?_ (k d)
  have km := k (-d)
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg] at km
  apply km.mono
  filter_upwards with σ
  have m := mid σ ((1/2:ℝ) • d) (-((1/2:ℝ) • d))
  rw [add_neg_cancel,zero,smul_neg,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at m
  linarith

end

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

def deficit (A : Stack V L) (p : Nat.Primes) :=
  limUnder through fun σ => (A σ 0).loss p

def potential (A : Stack V L) (H : ℝ) :=
  H - ∑' p, deficit A p

variable {A : Stack V L} {r H c : ℝ} (h : Badge A r H c)
include h

lemma tends (p) :
    Tendsto (fun σ => (A σ 0).loss p) through (𝓝 (deficit A p)) := by
  apply tendsto_nhds_limUnder
  have k : ∀ᶠ σ in through, (A σ 0).loss p ∈ Set.Icc 0 (H+1) :=
    (h.loss p).mono fun σ hs => ⟨(h.base σ).loss_nonneg p,hs⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    (Scale.lex.map fun σ => (A σ 0).loss p) (le_principal_iff.mpr k)
  exact ⟨x,hx⟩

lemma bill (E) :
    Tendsto (fun σ => Desk.bill E (A σ 0)) through (𝓝 (∑ p ∈ E, deficit A p)) :=
  tendsto_finsetSum E fun p _ => tends h p

lemma nonneg (p) : 0 ≤ deficit A p :=
  ge_of_tendsto (tends h p) (Eventually.of_forall fun σ => (h.base σ).loss_nonneg p)

lemma sum_le (E) : ∑ p ∈ E, deficit A p ≤ H := by
  obtain ⟨F,k,m⟩ := (h.cap.and (eventually_ge_atTop E)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg m (fun p _ _ => nonneg h p)).trans
    (neg_le_neg_iff.mp (k.le (bill h F).neg))

lemma summable : Summable (deficit A) :=
  summable_of_sum_le (nonneg h) (sum_le h)

lemma potential_nonneg : 0 ≤ potential A H :=
  sub_nonneg.mpr (le_of_tendsto (summable h).hasSum (Eventually.of_forall (sum_le h)))

lemma potential_le : potential A H ≤ c :=
  sub_le_comm.mp (ge_of_tendsto (summable h).hasSum
    (h.paid.mono fun E k => k.le (bill h E)))

lemma potential_budget {ε : ℝ} (he : 0 < ε) : Budget A (potential A H + ε) := by
  refine ⟨r,H,{h with paid := ?_}⟩
  have lt : H - (potential A H + ε) < ∑' p, deficit A p := by
    unfold potential
    linarith
  exact ((summable h).hasSum.eventually (le_mem_nhds lt)).mono
    (fun E k => (Reaches.of_tendsto (bill h E)).lower k)

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
