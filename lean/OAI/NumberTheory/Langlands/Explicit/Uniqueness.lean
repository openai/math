module

public import OAI.NumberTheory.Langlands.Explicit.Uniqueness.UniquenessAPI
import OAI.NumberTheory.Langlands.Explicit.Atomic
import OAI.NumberTheory.Langlands.Explicit.PrimeSquare
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.PrimeCoeff
import OAI.NumberTheory.Langlands.Explicit.Diffuse
import OAI.NumberTheory.Langlands.Explicit.Recurrence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Prime comparison

P1 `uni:primes`.
-/

noncomputable section

open Complex Filter Set
open scoped Topology Classical

namespace OAI.NumberTheory.Langlands.Explicit

private abbrev M := Nat.Primes × ℕ+

def weighted (a : M → ℂ) (m : M) : ℂ := primeWeight m * a m

def masses (a : M → ℂ) : ℝ → ℂ :=
  Function.extend primeTime (weighted a) 0

variable {a b : M → ℂ}

lemma masses_time (m : M) : masses a (primeTime m) = weighted a m :=
  primeTime_injective.extend_apply _ _ _

lemma masses_out {x : ℝ} (hx : x ∉ range primeTime) : masses a x = 0 :=
  Function.extend_apply' _ _ _ hx

lemma atomic_masses (a : M → ℂ) (f : ℝ → ℂ) :
    atomic (masses a) f = ∑' m, primeWeight m * a m * f (primeTime m) := by
  rw [atomic, ← primeTime_injective.tsum_eq]
  · simp only [masses_time,weighted]
  · intro x hx
    by_contra hn
    exact hx (by simp [masses_out hn])

lemma summable_mass {K : Set ℝ} (hk : IsCompact K) :
    Summable (K.indicator (masses a)) := by
  obtain ⟨b,hb⟩ := hk.bddAbove
  refine summable_of_hasFiniteSupport (((finite_primeTime_le b).image primeTime).subset ?_)
  intro x hx
  have hm : x ∈ K := by
    by_contra hn; exact hx (indicator_of_notMem hn _)
  have hr : x ∈ range primeTime := by
    by_contra hn; exact hx (by simp [hm,masses_out hn])
  obtain ⟨m,rfl⟩ := hr
  exact ⟨m,hb hm,rfl⟩

lemma atomicMass_add {K : Set ℝ} (hk : IsCompact K) :
    atomicMass (masses (a+b)) K ≤ atomicMass (masses a) K + atomicMass (masses b) K := by
  unfold atomicMass
  rw [← (summable_mass hk).norm.tsum_add (summable_mass hk).norm]
  refine (summable_mass hk).norm.tsum_le_tsum (fun x ↦ ?_)
    ((summable_mass hk).norm.add (summable_mass hk).norm)
  by_cases hx : x ∈ K
  · simp only [indicator_of_mem hx]
    by_cases hr : x ∈ range primeTime
    · obtain ⟨m,rfl⟩ := hr
      simp only [masses_time,weighted,Pi.add_apply,mul_add]
      exact norm_add_le ..
    · simp [masses_out hr]
  · simp [hx]

lemma atomicMass_tendsto {α : ℝ → ℂ} (ha : Summable α) (r : ℝ) :
    Tendsto (fun y ↦ atomicMass α (Metric.closedBall y r)) atTop (𝓝 0) := by
  unfold atomicMass
  rw [show (0 : ℝ) = ∑' _ : ℝ, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence ha.norm (fun x ↦ ?_)
    (.of_forall fun _ _ ↦ by rw [norm_norm]; exact norm_indicator_le_norm_self ..)
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop (x+r)).mono fun y hy ↦ ?_)
  have hx : x ∉ Metric.closedBall y r := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    rintro ⟨h,-⟩
    linarith
  simp [hx]

lemma norm_weighted {C : ℝ} (hc : ∀ m, ‖a m‖ ≤ C) (m : M) :
    ‖weighted a m‖ ≤ primeWeight m * C := by
  rw [weighted,norm_mul,norm_real,Real.norm_of_nonneg (primeWeight_pos m).le]
  gcongr
  · exact (primeWeight_pos m).le
  · exact hc _

def squares : Set M := {m | m.2 = 2}

lemma summable_not_squares (hb : BddCoeffs a)
    (hf : Summable (fun p ↦ weighted a (p,1))) :
    Summable (masses (squaresᶜ.indicator a)) := by
  obtain ⟨C,hC⟩ := hb
  let T : Set M := {m | 3 ≤ (m.2 : ℕ)}
  let S : Set M := {m | m.2 = 1}
  have h1 : Summable (S.indicator (weighted a)) := by
    have hi : Function.Injective (fun p ↦ ((p,1) : M)) := fun _ _ h ↦ congrArg Prod.fst h
    rw [← hi.summable_iff]
    · simpa [Function.comp_def,S]
    · rintro ⟨p,j⟩ hn
      apply indicator_of_notMem
      intro (h : j=1); exact hn ⟨p,by simp [h]⟩
  have h2 : Summable (T.indicator (weighted a)) := by
    have hs : Summable (fun m : T ↦ primeWeight m) := by
      simpa using! summable_primeWeight_high 0
    exact summable_subtype_iff_indicator.mp ((hs.mul_right C).of_norm_bounded
      fun m ↦ norm_weighted hC m)
  rw [← primeTime_injective.summable_iff (fun _ h ↦ masses_out h)]
  refine (h1.add h2).congr (fun m ↦ ?_)
  have h : m.2 = 1 ∨ m.2 = 2 ∨ 3 ≤ (m.2:ℕ) := by
    simp only [← PNat.coe_inj]
    change (m.2:ℕ) = 1 ∨ (m.2:ℕ) = 2 ∨ _
    have := m.2.pos
    omega
  rcases h with h | h | h
  · norm_num [Function.comp,S,T,squares,h,masses_time,weighted]
  · norm_num [Function.comp,S,T,squares,h,masses_time,weighted]
  · have hn1 : m.2 ≠ 1 := by intro he; rw [he] at h; contradiction
    have hn2 : m.2 ≠ 2 := by intro he; rw [he] at h; contradiction
    simp [S,T,squares,h,hn1,hn2,masses_time,weighted]

lemma small_squares (hb : BddCoeffs a) : AtomicSmall (masses (squares.indicator a)) := by
  obtain ⟨C,hC⟩ := hb
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  intro ε hε
  obtain ⟨r,hr,h⟩ := primeWeight_two_small (ε/2/D) (by positivity)
  refine ⟨r,hr,h.mono fun y hy ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  let q (p) := primeTime (p,2)
  have hi : Function.Injective q := fun _ _ he ↦
    congrArg Prod.fst (primeTime_injective he)
  let K := Metric.closedBall y r
  let α := masses (squares.indicator a)
  have hs : Function.support (fun x ↦ ‖K.indicator α x‖) ⊆ range q := by
    intro x hx
    by_contra hn
    have : α x = 0 := by
      by_cases hx : x ∈ range primeTime
      · obtain ⟨⟨p,j⟩,rfl⟩ := hx
        have hj : j ≠ 2 := by rintro rfl; exact hn ⟨p,rfl⟩
        simp [α,masses_time,weighted,squares,hj]
      · exact masses_out hx
    exact hx (by simp [indicator,this])
  have hiK : Summable (fun p ↦ ‖K.indicator α (q p)‖) :=
    (summable_mass (isCompact_closedBall y r)).norm.comp_injective hi
  change atomicMass α K ≤ _
  rw [atomicMass, ← hi.tsum_eq hs]
  refine hiK.tsum_le_of_sum_le (fun s ↦ ?_)
  let t := s.filter fun p ↦ q p ∈ K
  have ht (p) (hp : p ∈ t) : q p ∈ K := (Finset.mem_filter.mp hp).2
  calc
    _ = ∑ p ∈ t, ‖α (q p)‖ := by simp [t, Finset.sum_filter,indicator,apply_ite norm]
    _ ≤ (∑ p ∈ t, primeWeight (p,2)) * D := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have e : α (q p) = weighted a (p,2) := by simp [α,q,masses_time,weighted,squares]
      rw [e]
      exact norm_weighted (fun m ↦ (hC m).trans (le_max_right ..)) _
    _ ≤ _ := ((lt_div_iff₀ hD).mp (hy _ ht)).le

lemma small_masses (hb : BddCoeffs a) (hf : Summable (fun p ↦ weighted a (p,1))) :
    AtomicSmall (masses a) := by
  intro ε hε
  obtain ⟨r,hr,h⟩ := small_squares hb (ε/2) (half_pos hε)
  refine ⟨r,hr,?_⟩
  filter_upwards [h,(atomicMass_tendsto (summable_not_squares hb hf) r).eventually
    (gt_mem_nhds (half_pos hε))] with y h1 h2
  rw [show a = squares.indicator a + squaresᶜ.indicator a by
    ext m; by_cases hm : m ∈ squares <;> simp [hm]]
  exact (atomicMass_add (isCompact_closedBall y r)).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves ε))

variable {E F : (ℝ → ℂ) → ℂ}

lemma HasPrimeCoeffs.diffuse (h : HasPrimeCoeffs E a) :
    Diffuse (fun f ↦ E f - atomic (masses a) f) := by
  simp_rw [atomic_masses]
  exact h

lemma discrepancy (h : HasPrimeCoeffs E a) (g : HasPrimeCoeffs F b)
    (ha : BddCoeffs a) (hb : BddCoeffs b)
    (hf : Summable (fun p ↦ weighted (a-b) (p,1))) :
    HasDiscrepancy (fun f ↦ E f - F f) (masses (a-b)) := by
  have hab : BddCoeffs (a-b) := by
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    exact ⟨A+B,fun m ↦ (norm_sub_le _ _).trans (add_le_add (hA m) (hB m))⟩
  have hs := small_masses hab hf
  have hl : AtomicLocal (masses (a-b)) := fun hk _ ↦ summable_mass hk
  refine ⟨hl, fun r _ ↦ hs.tail hl r, hs.diffuseLimits hl, ?_⟩
  change Diffuse (fun f ↦ E f - F f - atomic (masses (a-b)) f)
  refine (h.diffuse.sub g.diffuse).congr fun f _ hc _ ↦ ?_
  have hi (u : M → ℂ) : Summable (fun m ↦ primeWeight m * u m * f (primeTime m)) :=
    summable_of_hasFiniteSupport ((finite_support_comp_primeTime hc).subset
      fun m hm ↦ right_ne_zero_of_mul hm)
  simp only [atomic_masses,Pi.sub_apply,mul_sub,sub_mul,(hi a).tsum_sub (hi b)]
  ring

/-- P1 `uni:primes`. -/
public theorem uniqueness : Uniqueness where
  compare := by
    intro E b D hs hp hb ha hsh hd hf
    have h : Summable (fun p ↦ weighted (D.coeff - b) (p,1)) :=
      hf.neg.congr fun p ↦ by simp [weighted, mul_sub]
    let := recurrence
    obtain ⟨he,hz⟩ := Recurrence.eq hs ha
      (discrepancy (D.hasPrimeCoeffs hsh) hp hd hb h)
    refine ⟨fun f hd hc ↦ (he f hd hc).symm, funext fun m ↦ ?_⟩
    have := hz (primeTime m) (primeTime_pos m)
    rw [masses_time,weighted] at this
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
      (ofReal_ne_zero.mpr (primeWeight_pos m).ne'))).symm

end OAI.NumberTheory.Langlands.Explicit
