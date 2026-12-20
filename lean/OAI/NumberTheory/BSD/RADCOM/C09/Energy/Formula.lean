module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Spectrum
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Ramps
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Table

/-!
# Integrated explicit formula

Laplace uniqueness yields the ramp law estimates given completed
functions with log-derivative formula and critical-line condition.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

open OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.DirSeries

/-- Full prime power ramp transform. -/
def transform (A : PP → ℝ) (x : ℝ) :=
  ∑' q, A q * max (x-q.y) 0

lemma transform_summable (A : PP → ℝ) (x : ℝ) :
    Summable (fun q => A q * max (x-q.y) 0) := by
  refine summable_of_ne_finset_zero (s := through x) fun q hq => ?_
  rw [max_eq_right (sub_nonpos.mpr (not_le.mp (mem_through.not.mp hq)).le), mul_zero]

lemma ampl_sum (T : Table) {s : ℝ} (h : Abs (diff T.coeff) ((s:ℂ)+1/2).re) :
    HasSum (fun q => T.ampl q * exp (-s*q.y)) (T.tone s).re := by
  refine (Complex.reCLM.hasSum h.hasSum).congr_fun fun q => ?_
  rw [← T.ampl_term, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

lemma transform_lap (T : Table) {s : ℝ} (hs : 1 < s) :
    Lap s (transform T.ampl) (T.tone s).re := by
  refine Lap.tsum hs (fun q =>
    (Lap.ramp (by linarith : 0 < s) q.y_pos.le).const_mul (T.ampl q))
    ((ampl_sum T (s := 1) (T.tone_abs (by norm_num))).summable.abs)
    ?_ (ampl_sum T (T.tone_abs (by simpa using (by linarith : 1/2 < s))))
  intro q x
  rw [abs_mul, abs_of_nonneg (le_max_right (x-q.y) 0), abs_mul,
    abs_of_pos (exp_pos (-1*q.y)), mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (exp_pos _).le) (abs_nonneg _)
  exact le_trans (by linarith [le_abs_self x]) (add_one_le_exp _)

def polar (x : ℝ) := 4 * (exp (x/2) + exp (-x/2))

def poles (s : ℝ) := 1/(s-1/2) + 1/(s+1/2)

lemma polar_abs (x : ℝ) : polar |x| = polar x := by
  rcases abs_choice x with e|e
  · rw [e]
  · rw [polar,e,neg_neg,add_comm]; rfl

lemma polar_lap {s : ℝ} (hs : 1 < s) :
    Lap s (fun x => polar x - 8) (poles s) := by
  have p : 0 < s := by linarith
  have p₁ : 0 < s-1/2 := by linarith
  have p₂ : 0 < s+1/2 := by linarith
  convert ((((Lap.exponential p (show 1/2 < s by linarith)).add
      (Lap.exponential p (show -(1/2) < s by linarith))).const_mul 4).sub
      ((Lap.one p).const_mul 8)) using 1
  · ext x
    unfold polar
    ring_nf
  · rw [poles, sub_neg_eq_add]
    have : 0 < s*2-1 := by linarith
    field_simp
    ring

lemma Coarse.add {f g : ℝ → ℝ} (hf : Coarse f) (hg : Coarse g) :
    Coarse (fun x => f x + g x) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,h'⟩ := hg
  refine ⟨C+D, by positivity, fun x y => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h x y) (h' x y))

lemma Coarse.of_bounded {f : ℝ → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : Coarse f := by
  have : 0 ≤ C := (abs_nonneg _).trans (h 0)
  refine ⟨C+C, by positivity, fun x y =>
    (abs_sub ..).trans ((add_le_add (h x) (h y)).trans ?_)⟩
  exact le_mul_of_one_le_right (by positivity) (by simp)

lemma coarse_linear_abs (b : ℝ) : Coarse (fun x => b * |x|) := by
  refine ⟨|b|, abs_nonneg _, fun x y => ?_⟩
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub ..).trans (by linarith)) (abs_nonneg _)

/-- Completed log-derivative input. At positive even integers only. -/
def Completion (T : Table) (η : ℝ) (m : ℕ) : Prop :=
  ∃ (X : ℂ → ℂ) (C c d : ℝ), Spectral X m ∧ 0 < c ∧ (d = 1 ∨ d = 2) ∧
    ∀ s, Grid s →
      (T.tone s).re = C + arch c d s + η * poles s - (logDeriv X s).re


theorem coarse_full {T : Table} {η : ℝ} {m : ℕ} (h : Completion T η m) :
    Coarse (fun x => transform T.ampl |x| - η * polar x + m*x^2/2) := by
  obtain ⟨X,C,c,d,hX,hc,hd,hdx⟩ := h
  obtain ⟨f,A,hf,hf'⟩ := arch_remainder hc hd
  obtain ⟨g,B,hg,hg'⟩ := hX.zeros_remainder
  let b := C + arch c d 0
  let F (x : ℝ) :=
    b*x + f x + η*(polar x - 8) - g x - m*(x^2/2)
  have lap (s) (hs : Grid s) : Lap s F (T.tone s).re := by
    convert (((((Lap.linear hs.pos).const_mul b).add (hf' s hs)).add
      ((polar_lap hs.gt_one).const_mul η)).sub (hg' s hs)).sub
      ((Lap.square hs.pos).const_mul m) using 1
    rw [hdx s hs]
    unfold b
    ring
  have eq (x : ℝ) : transform T.ampl |x| = F |x| := by
    refine sub_eq_zero.mp (Lap.zero_of_moments
      (f := fun t => transform T.ampl t - F t) (fun n => ?_) (abs_nonneg x))
    have hs : Grid (2*((n:ℝ)+1)) := ⟨n,rfl⟩
    simpa only [sub_self] using (transform_lap T hs.gt_one).sub (lap _ hs)

  have cst : Coarse (fun _ => -(η*8)) := Coarse.of_bounded (fun _ => le_rfl)
  have cf : Coarse (fun x => f |x|) := Coarse.of_bounded (fun x => hf _)
  have cg : Coarse (fun x => -g |x|) := Coarse.of_bounded (C := B) (by simpa using fun x => hg |x|)
  convert (((coarse_linear_abs b).add cst).add cf).add cg using 1
  ext x
  rw [eq]
  unfold F
  rw [polar_abs, sq_abs]
  ring

lemma transform_sub (A B : PP → ℝ) (x : ℝ) :
    transform (A-B) x = transform A x - transform B x := by
  simpa only [transform, Pi.sub_apply, sub_mul] using
    ((transform_summable A x).tsum_sub (transform_summable B x))

lemma coarse_summable {A : PP → ℝ} (h : Summable A) :
    Coarse (fun x => transform A |x|) := by
  refine ⟨∑' q, |A q|, tsum_nonneg (fun _ => abs_nonneg _), fun x y => ?_⟩
  dsimp only [transform]
  rw [← (transform_summable A _).tsum_sub (transform_summable A _),
    ← tsum_mul_right, ← Real.norm_eq_abs]
  have hs := ((transform_summable A |x|).sub (transform_summable A |y|)).norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_ (h.abs.mul_right _))
  intro q
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs ..).trans ?_) (abs_nonneg _)
  rw [sub_sub_sub_cancel_right]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans (by linarith)

/-- Amplitude with power cutoff 2. -/
def cut (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) : PP → ℝ :=
  {q : PP | q.p ∈ S ∧ q.k ≤ 2}.indicator
    (fun q => logPrime q.p * exp (-q.y/2) * b q.p q.k)


lemma transform_cut (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) :
    transform (cut S b) |x| = ramps S b x := by
  rw [transform, (transform_summable ..).tsum_prod, ramps]
  let f (p : Nat.Primes) (j : ℕ) :=
    logPrime p * exp (-(j*logPrime p)/2) * b p j * max (|x| - j*logPrime p) 0
  change _ = ∑' p : S, (fun p => ∑ j ∈ Finset.Icc 1 2, f p j) p
  rw [tsum_subtype S (fun p => ∑ j ∈ Finset.Icc 1 2, f p j)]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_sum (s := {1,2})]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, show Finset.Icc (1:ℕ) 2 = {1,2} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [cut, indicator_of_mem, indicator_of_mem]
      · rfl
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hp, by change 1 ≤ 2; decide⟩
    · rw [indicator_of_notMem hp, cut, indicator_of_notMem, indicator_of_notMem]
      · ring
      all_goals exact fun h => hp h.1
  · intro j hj
    rw [cut, indicator_of_notMem, zero_mul]
    intro h
    have h₁ : j.val ≤ 2 := h.2
    have h₂ : 0 < j.val := j.property
    apply hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (show j.val = 1 ∨ j.val = 2 by clear * - h₁ h₂; omega) with e|e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)

/-- Agreement outside finitely many primes, through exponent two. -/
def Agrees (T : Table) (b : Nat.Primes → ℕ → ℝ) : Prop :=
  ∀ᶠ p in cofinite, ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = b p j.val

lemma summable_correction {T : Table} {b : Nat.Primes → ℕ → ℝ} (h : Agrees T b)
    {S : Set Nat.Primes} (hS : Sᶜ.Finite) :
    Summable (cut S b - T.ampl) := by
  have hi := (ampl_sum (T.hi S) (s := 0) ((T.hi_abs S hS).diff (by norm_num))).summable
  simp only [neg_zero, zero_mul, exp_zero, mul_one] at hi
  refine hi.neg.congr_cofinite ?_
  let good := {p : Nat.Primes | ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = b p j.val}
  have hf : {q : PP | q.p ∉ good ∧ q.k ≤ 2}.Finite :=
    (show goodᶜ.Finite from h).prod ((finite_Iic 2).preimage Subtype.val_injective.injOn)
  filter_upwards [hf.compl_mem_cofinite] with q hq
  change -((T.hi S).ampl q) = cut S b q - T.ampl q
  by_cases hs : q.p ∈ S ∧ q.k ≤ 2
  · have e : T.a q = b q.p q.k :=
      (show q.p ∈ good from by_contra fun hn => hq ⟨hn, hs.2⟩) q.2 hs.2
    have e' : (T.hi S).a q = 0 :=
      indicator_of_notMem (show q ∉ {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ from not_not_intro hs) T.a
    rw [Table.ampl, e', cut, indicator_of_mem (by exact hs), Table.ampl, e]
    unfold logPrime OAI.NumberTheory.RankCircuits.Window.logp
    ring
  · have e : (T.hi S).a q = T.a q :=
      indicator_of_mem (show q ∈ {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ from hs) T.a
    rw [Table.ampl, e, cut, indicator_of_notMem (by exact hs), Table.ampl, zero_sub]

theorem coarse_ramps {T : Table} {η : ℝ} {m : ℕ} (h : Completion T η m)
    {b : Nat.Primes → ℕ → ℝ} (hb : Agrees T b)
    {S : Set Nat.Primes} (hS : Sᶜ.Finite) :
    Coarse (fun x => ramps S b x - η * polar x + m*x^2/2) := by
  convert (coarse_full h).add (coarse_summable (summable_correction hb hS)) using 1
  ext x
  rw [transform_sub, transform_cut]
  ring

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
