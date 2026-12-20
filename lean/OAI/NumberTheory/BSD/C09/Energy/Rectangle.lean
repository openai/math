module

public import OAI.NumberTheory.BSD.AnalyticInput

noncomputable section
namespace OAI.NumberTheory.BSD.C09.Energy

open Filter Real

/-- Overlap length of (a,b) with (c,d)-t. -/
@[expose] public def meetLen (a b c d t : ℝ) : ℝ :=
  max (min b (d - t) - max a (c - t)) 0

/-- Mixed second difference of a kernel at interval corners. -/
private def corners (a b c d : ℝ) (f : ℝ → ℝ) : ℝ :=
  f (d-a) - f (d-b) - f (c-a) + f (c-b)

section
variable {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d)

include ab cd

private lemma meet_ramp (t : ℝ) :
    meetLen a b c d t = corners a b c d (fun x => max (x-t) 0) := by
  unfold meetLen corners
  grind

private lemma meet_ramp_even {t : ℝ} (ht : 0 ≤ t) :
    meetLen a b c d t + meetLen c d a b t =
      corners a b c d (fun x => max (|x|-t) 0) := by
  have aux (v w : ℝ) :
      max (|v-w|-t) 0 = max (v-w-t) 0 + max (w-v-t) 0 := by grind
  rw [meet_ramp ab cd, meet_ramp cd ab]
  simp only [corners, aux]
  ring

private lemma corners_abs :
    |corners a b c d abs| ≤ 2 * min (b-a) (d-c) := by
  unfold corners
  grind

private lemma corners_bound {k C : ℝ} {f g : ℝ → ℝ}
    (had : |f (d-a) - (g (d-a) + k*|d-a|)| ≤ C)
    (hbd : |f (d-b) - (g (d-b) + k*|d-b|)| ≤ C)
    (hac : |f (c-a) - (g (c-a) + k*|c-a|)| ≤ C)
    (hbc : |f (c-b) - (g (c-b) + k*|c-b|)| ≤ C) :
    |corners a b c d f - corners a b c d g| ≤
      4 * C + 2 * |k| * min (b-a) (d-c) := by
  refine (abs_sub_le _ (corners a b c d g + k * corners a b c d abs) _).trans ?_
  rw [add_sub_cancel_left, abs_mul]
  apply add_le_add
  · unfold corners
    rw [abs_le] at had hbd hac hbc ⊢
    constructor <;> linarith
  · rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (corners_abs ab cd) (abs_nonneg _)
end

private lemma bound_len {L R k C : ℝ} (hl : 1 ≤ L) (hr : 1 ≤ R) :
    4 * C + 2 * |k| * min L R ≤
        (4*|C| + 2*|k|) * (√L * √R) := by
  have h : min L R ≤ √L * √R := by
    have hn : 0 ≤ min L R := by grind
    rw [← Real.mul_self_sqrt hn]
    gcongr <;> grind

  have h1 := (le_min hl hr).trans h
  rw [add_mul, ← mul_one (4*C)]
  gcongr
  grind

/-- The symmetrized bilinear interval estimate, in eventually-large finset
form; the sums here in fact have finite support for our applications. -/
private lemma ramp_rect {ι : Type*} {t w : ι → ℝ} (ht : ∀ i, 0 ≤ t i)
    {γ : Type*} {l : Filter γ} {u : γ → Finset ι}
    {k C : ℝ} {M : ℝ → ℝ} (hm : Function.Even M)
    (ramp : ∀ x, 0 ≤ x → ∀ᶠ s in l,
      |(∑ i ∈ u s, w i * max (x - t i) 0) - (M x + k*x)| ≤ C)
    {a b c d : ℝ} (ab : 1 ≤ b - a) (cd : 1 ≤ d - c) :
    ∀ᶠ s in l,
      |(∑ i ∈ u s, w i * (meetLen a b c d (t i) + meetLen c d a b (t i))) -
        corners a b c d M| ≤ (4*|C| + 2*|k|) * (√(b-a) * √(d-c)) := by
  have hab : a ≤ b := by linarith
  have hcd : c ≤ d := by linarith
  have r (x : ℝ) : ∀ᶠ s in l,
      |(∑ i ∈ u s, w i * max (|x| - t i) 0) - (M x + k*|x|)| ≤ C := by
    have h : M |x| = M x := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hm]
    simpa only [h] using ramp _ (abs_nonneg x)
  filter_upwards [r (d-a), r (d-b), r (c-a), r (c-b)] with s had hbd hac hbc
  have e :
      (∑ i ∈ u s, w i * (meetLen a b c d (t i) + meetLen c d a b (t i))) =
      corners a b c d (fun x => ∑ i ∈ u s, w i * max (|x| - t i) 0) := by
    simp only [meet_ramp_even hab hcd (ht _), corners, mul_add,
      mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e]
  exact (corners_bound hab hcd had hbd hac hbc).trans (bound_len ab cd)

/-- Elliptic central contribution. -/
private lemma corners_E (a b c d A : ℝ) :
    corners a b c d (fun x => -A*x^2/2) = -A*(b-a)*(d-c) := by
  unfold corners
  ring

/-- Pole contribution from zeta. -/
private lemma corners_Z (a b c d : ℝ) :
    corners a b c d (fun x => 4 * (exp (x/2) + exp (-x/2))) =
      (2 * (exp (-a/2) - exp (-b/2))) * (2 * (exp (d/2) - exp (c/2))) +
      (2 * (exp (-c/2) - exp (-d/2))) * (2 * (exp (b/2) - exp (a/2))) := by
  have e (x y : ℝ) :
      exp ((x-y)/2) = exp (x/2) * exp (-y/2) := by rw [← Real.exp_add]; congr 1; ring
  simp only [corners, neg_sub, e]
  ring

open RankCircuits.EC (Geo)

@[expose] public def bill (s : Finset Nat.Primes) (B : Nat.Primes → ℕ → ℝ)
    (a b c d : ℝ) : ℝ :=
  ∑ p ∈ s, ∑ j ∈ ({1,2} : Finset ℕ), ppWeight p j * B p j *
    (meetLen a b c d (ppTime p j) + meetLen c d a b (ppTime p j))

@[expose] public def pole (a b c d : ℝ) : ℝ :=
  (2 * (exp (-a/2) - exp (-b/2))) * (2 * (exp (d/2) - exp (c/2))) +
  (2 * (exp (-c/2) - exp (-d/2))) * (2 * (exp (b/2) - exp (a/2)))

/-- The two symmetrized interval estimates needed for wave energy.
The cut-off/exception choices are made once (in the proper filter l).
No dependence of K on the intervals. -/
@[expose] public def Estimates (E : Geo) (A : ℕ) (l : Filter (Finset Nat.Primes)) (K : ℝ) :
    Prop :=
  ∀ {a b c d : ℝ}, 1 ≤ b - a → 1 ≤ d - c → ∀ᶠ s in l,
    |bill s (frobPower E) a b c d + A*(b-a)*(d-c)| ≤ K * (√(b-a) * √(d-c)) ∧
    |bill s (fun _ _ => 1) a b c d - pole a b c d| ≤ K * (√(b-a) * √(d-c))

private lemma bill_ramp {B : Nat.Primes → ℕ → ℝ} {l : Filter (Finset Nat.Primes)}
    {k C : ℝ} {M : ℝ → ℝ} (hm : Function.Even M)
    (ramp : ∀ x, 0 ≤ x → ∀ᶠ s in l, |rampSum s B x - (M x + k*x)| ≤ C)
    {a b c d : ℝ} (ab : 1 ≤ b - a) (cd : 1 ≤ d - c)
    {K : ℝ} (hk : 4*|C| + 2*|k| ≤ K) :
    ∀ᶠ s in l, |bill s B a b c d - corners a b c d M| ≤ K * (√(b-a)*√(d-c)) := by
  let w (i : Nat.Primes × ℕ) := ppWeight i.1 i.2 * B i.1 i.2
  let t (i : Nat.Primes × ℕ) := ppTime i.1 i.2
  let u (s : Finset Nat.Primes) := s ×ˢ ({1,2} : Finset ℕ)
  have ht (i : Nat.Primes × ℕ) : 0 ≤ t i :=
    mul_nonneg (Nat.cast_nonneg _) (logp_pos _).le
  have r (x : ℝ) (hx : 0 ≤ x) : ∀ᶠ s in l,
      |(∑ i ∈ u s, w i * max (x - t i) 0) - (M x + k*x)| ≤ C := by
    simpa only [u, Finset.sum_product] using! ramp x hx
  filter_upwards [ramp_rect ht hm r ab cd] with s h
  have he := h.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  simpa only [u, Finset.sum_product] using! he

public lemma rectangle_estimates {E : Geo} {A : ℕ} (h : AnalyticInput E A)
    {S₀ : Set Nat.Primes} (hs : S₀ ∈ cofinite) :
    ∃ (l : Filter (Finset Nat.Primes)) (K : ℝ), l.NeBot ∧ 0 ≤ K ∧
      (∀ᶠ s : Finset Nat.Primes in l, (s : Set Nat.Primes) ⊆ S₀) ∧ Estimates E A l K := by
  classical
  obtain ⟨T, ht, hE⟩ := h.rampE
  let S := S₀ ∩ T
  let chop (y : ℝ) : Finset Nat.Primes := (primesLE y).filter (· ∈ S)
  let l := map chop atTop
  have hs' : S ∈ cofinite := inter_mem hs ht
  obtain ⟨k₁,C₁,h₁⟩ := hE S Set.inter_subset_right hs'
  obtain ⟨k₂,C₂,h₂⟩ := h.rampZ S hs'
  let K := max (4*|C₁| + 2*|k₁|) (4*|C₂| + 2*|k₂|)
  refine ⟨l, K, inferInstance, by unfold K; positivity, ?_, ?_⟩
  · apply eventually_map.mpr
    exact Eventually.of_forall fun y =>
      Set.Subset.trans (fun _ hp => (Finset.mem_filter.mp hp).2 : (chop y:Set Nat.Primes) ⊆ S)
        Set.inter_subset_left
  intro a b c d ab cd
  have mem (x : ℝ) : ∀ᶠ s in l, ∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S) := by
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop x] with y hy p hp
    simp [chop, hp.trans hy]
  have r₁ (x : ℝ) (hx : 0 ≤ x) := (mem x).mono (h₁ x hx)
  have r₂ (x : ℝ) (hx : 0 ≤ x) := (mem x).mono (h₂ x hx)
  have e₁ : Function.Even (fun x : ℝ => -(A:ℝ)*x^2/2) := by intro x; simp
  have e₂ : Function.Even (fun x => 4 * (exp (x/2) + exp (-x/2))) := by
    intro x
    simp only [neg_neg, add_comm]
  filter_upwards [
    bill_ramp e₁ r₁ ab cd (show _ ≤ K from le_max_left ..),
    bill_ramp e₂ r₂ ab cd (show _ ≤ K from le_max_right ..)] with s h₁ h₂
  rw [corners_E] at h₁
  rw [corners_Z] at h₂
  exact ⟨by simpa only [neg_mul, sub_neg_eq_add] using h₁, h₂⟩

end OAI.NumberTheory.BSD.C09.Energy
