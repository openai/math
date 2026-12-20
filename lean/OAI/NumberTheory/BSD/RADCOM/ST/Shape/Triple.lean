module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
import OAI.NumberTheory.BSD.RADCOM.ST.QScalar
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Triple collisions by divergence of prime reciprocals
-/

noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST.Density



private lemma summable_dummy {ι κ : Type*} [Finite κ] {w : ι → ℝ} (hw : Summable w)
    (hw0 : 0 ≤ w) : Summable (fun p : ι × κ => w p.1) := by
  let := Fintype.ofFinite κ
  have hu : Summable (fun _ : κ => (1 : ℝ)) := (hasSum_fintype _).summable
  simpa using hw.mul_of_nonneg hu hw0 (fun _ => zero_le_one)

/-- Summability pigeonhole for triples. -/
private lemma collision {ι κ : Type*} [LinearOrder ι] {v : ι → ℝ} {w : κ → ℝ}
    (hv : ¬ Summable v) (hv0 : 0 ≤ v) (hw : Summable w) (hw0 : 0 ≤ w)
    (f : ι → κ) (h : ∀ i, v i ≤ w (f i)) :
    ∃ i j k, i < j ∧ j < k ∧ f i = f j ∧ f i = f k := by
  classical
  by_contra! hn
  let tag i := ∃ x, x < i ∧ f x = f i
  let g i := (f i, decide (tag i))
  have hne {i j} (hij : i < j) (e : g i = g j) : False := by
    simp only [g, Prod.mk.injEq, decide_eq_decide] at e
    obtain ⟨x,hx,ex⟩ := e.2.mpr ⟨i,hij,e.1⟩
    exact hn _ _ _ hx hij ex (ex.trans e.1)
  have hinj : Function.Injective g := by
    intro i j e
    by_contra hij
    rcases lt_or_gt_of_ne hij with p|p
    · exact hne p e
    · exact hne p e.symm
  exact hv (((summable_dummy hw hw0).comp_injective hinj).of_nonneg_of_le hv0 h)

open Real

private def intWeight (a : ℤ) : ℝ :=
  if a = 0 then 1 else (|(a : ℝ)| / 2) ^ (-(3/2 : ℝ))

private lemma summable_iw : Summable intWeight := by
  have h := Real.summable_abs_int_rpow (b := 3/2) (by norm_num)
  apply (h.div_const ((2 : ℝ) ^ (-(3/2 : ℝ)))).congr_cofinite
  filter_upwards [eventually_cofinite_ne 0] with a ha
  simp [intWeight, ha, div_rpow]

private lemma intWeight_bound {a : ℤ} {p : Nat.Primes}
    (ha : |(a : ℝ)| ≤ 2 * Real.sqrt p.val) :
    exp (-3/4 * logPrime p) ≤ intWeight a := by
  unfold intWeight
  split
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (logPrime_pos p).le)
  · rename_i h
    have hpos : 0 < |(a : ℝ)| / 2 :=
      div_pos (abs_pos.mpr (by exact_mod_cast h)) (by norm_num)
    apply le_trans _ (rpow_le_rpow_of_nonpos hpos
      (show _ ≤ Real.sqrt p.val by linarith) (by norm_num))
    rw [sqrt_eq_rpow, ← rpow_mul (by positivity),
      rpow_def_of_pos (by exact_mod_cast p.property.pos), logPrime]
    exact le_of_eq (by congr 1; ring)

private def wt (d : ℝ) (i : ℕ × ℤ) : ℝ :=
  exp (-d/4) ^ i.1 * intWeight i.2

private lemma intWeight_nonneg (a : ℤ) : 0 ≤ intWeight a := by
  unfold intWeight
  split <;> positivity

private lemma summable_wt {d : ℝ} (hd : 0 < d) : Summable (wt d) :=
  (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))).mul_of_nonneg
    summable_iw (fun _ => pow_nonneg (exp_pos _).le _) intWeight_nonneg

private lemma wt_bound {d : ℝ} (hd : 0 < d) {a : ℤ} {p : Nat.Primes}
    (ha : |(a : ℝ)| ≤ 2 * Real.sqrt p.val) :
    1 / (p.val : ℝ) ≤ wt d (⌊logPrime p / d⌋₊, a) := by
  have hw : exp (-logPrime p / 4) ≤ exp (-d/4) ^ ⌊logPrime p / d⌋₊ := by
    have hf := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (logPrime_pos p).le hd.le))
    rw [← exp_nat_mul, exp_le_exp]
    linarith
  apply le_trans _ (mul_le_mul hw (intWeight_bound ha) (exp_pos _).le (by positivity))
  rw [← exp_add, show _ + _ = -logPrime p by ring, exp_neg, logPrime,
    exp_log (by exact_mod_cast p.property.pos), one_div]

private lemma divergence {s : Set Nat.Primes} (h : s ∈ cofinite) :
    ¬ Summable (fun i : s => 1 / (i.val.val : ℝ)) := by
  intro hn
  apply Nat.Primes.not_summable_one_div
  apply ((summable_subtype_iff_indicator (f := fun p : Nat.Primes =>
    1 / (p.val : ℝ))).mp hn).congr_cofinite
  filter_upwards [h] with i hi using indicator_of_mem hi _

local instance : LinearOrder Nat.Primes :=
  inferInstanceAs (LinearOrder {n : ℕ // n.Prime})

private lemma log_strict : StrictMono logPrime :=
  fun p _ h => Real.log_lt_log (by exact_mod_cast p.property.pos)
    (Nat.cast_lt.mpr h)

private lemma log_dist {d : ℝ} (hd : 0 < d) {p q : Nat.Primes} (hpq : p < q)
    (h : ⌊logPrime p / d⌋₊ = ⌊logPrime q / d⌋₊) :
    dist (logPrime q) (logPrime p) < d := by
  have hf := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (logPrime_pos p).le hd.le))
  have hf' := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (logPrime q / d))
  rw [h] at hf
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (log_strict hpq))]
  linarith

variable {G : QGroup}

private lemma re_eq {p : Nat.Primes} {z : Z G} {a : ℤ} (ht : z.t = logPrime p)
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    (z.g : ℍ).re = (a/2 : ℝ) * exp (-z.t/2) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← ha, ht, neg_div, exp_neg, logPrime,
    show Real.log p.val / 2 = Real.log p.val * (1/2) by ring,
    ← rpow_def_of_pos hp, ← sqrt_eq_rpow]
  field_simp

private lemma trace_bound {p : Nat.Primes} {z : Z G} {a : ℤ}
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    |(a : ℝ)| ≤ 2 * Real.sqrt p.val := by
  rw [← ha, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt p.val)]
  exact mul_le_of_le_one_right (by positivity) (by simpa using qRe_le (z.g : ℍ))

/-- Three nearby points with equal rescaled real part and distinct times.
Pigeonhole the integral traces and a fixed grid on time‐phase; the resulting code space has
summable weights dominating the prime reciprocals, so some code is hit at least three times.
This avoids needing PNT in the joint-density argument. -/
public lemma triple {H : Subgroup (Z G)}
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a)
    {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, Z.t x < Z.t y ∧ Z.t y < Z.t z ∧
      dist y x < d ∧ dist z x < d ∧
      ∃ c : ℝ,
        (x.g : ℍ).re = c * exp (-x.t/2) ∧
        (y.g : ℍ).re = c * exp (-y.t/2) ∧
        (z.g : ℍ).re = c * exp (-z.t/2) := by
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp h
  choose z hz ht hh using (fun i : s => hs' i i.property)
  choose a ha using hh
  obtain ⟨t, -, htfin, htcover⟩ := (isCompact_univ (X := G)).finite_cover_balls (half_pos hd)
  have hcov (i : s) : ∃ g : t, dist (z i).g g.val < d/2 := by
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (htcover (mem_univ (z i).g))
    exact ⟨⟨g,hg⟩,hg'⟩
  choose g hg using hcov
  let f (i : s) := ((⌊logPrime i / d⌋₊, a i), g i)
  have := htfin.fintype
  have hw : 0 ≤ wt d := fun i => mul_nonneg (pow_nonneg (exp_pos _).le _) (intWeight_nonneg _)
  obtain ⟨i,j,k,hij,hjk,eij,eik⟩ := collision (divergence hs)
    (fun i => by simp only [Pi.zero_apply]; positivity)
    (summable_dummy (summable_wt hd) hw) (fun _ => hw _) f
    (fun i => wt_bound hd (trace_bound (ha i)))
  have htime : StrictMono (fun l => (z l).t) := by
    intro i j h
    dsimp only
    rw [ht, ht]
    exact log_strict h
  have hdist {i j} (h : i < j) (e : f i = f j) : dist (z j) (z i) < d := by
    simp only [f, Prod.mk.injEq] at e
    rw [Z.dist_eq, ht, ht, max_lt_iff]
    refine ⟨log_dist hd h e.1.1, (dist_triangle_right _ _ (g i).val).trans_lt ?_⟩
    have he := hg j
    rw [← e.2] at he
    linarith [hg i]
  refine ⟨_, hz i, _, hz j, _, hz k, htime hij, htime hjk, hdist hij eij,
    hdist (hij.trans hjk) eik, _, re_eq (ht i) (ha i), ?_, ?_⟩
  · rw [show a i = a j from congrArg (fun p => p.1.2) eij]
    exact re_eq (ht j) (ha j)
  · rw [show a i = a k from congrArg (fun p => p.1.2) eik]
    exact re_eq (ht k) (ha k)

end OAI.NumberTheory.BSD.RADCOM.ST.Density
