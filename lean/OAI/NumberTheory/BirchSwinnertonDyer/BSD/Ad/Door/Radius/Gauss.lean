module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Laurent
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# Nonarchimedean Gauss bounds on Laurent meromorphic germs

The absolute value is allowed on ℂ itself, so we can reason directly with germs.
We use logarithmic slope a (disk radius exp(−a)) and raw Gauss cap C.
`Fits v a C f` means meromorphic at 0 and Gauss norm ≤ C.
`Bounded v a f` means such a cap exists.

Also cancellation of Gauss bounds when the series are bounded on a larger disk.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
open Laurent Filter Topology Real

variable {f g : ℂ → ℂ} {a b C D : ℝ} {l m n : ℤ}
  {v : AbsoluteValue ℂ ℝ}

structure Fits (v : AbsoluteValue ℂ ℝ) (a C : ℝ) (f : ℂ → ℂ) : Prop where
  mero : MeromorphicAt f 0
  le (n : ℤ) : v (coeff n f) ≤ exp (a*n) * C

def Bounded (v : AbsoluteValue ℂ ℝ) (a : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C, Fits v a C f

lemma Fits.bounded (hf : Fits v a C f) : Bounded v a f := ⟨_,hf⟩

lemma Fits.nonneg (hf : Fits v a C f) : 0 ≤ C := by
  simpa using (v.nonneg _).trans (hf.le 0)

lemma Fits.weaken (hf : Fits v a C f) (h : C ≤ D) : Fits v a D f :=
  ⟨hf.mero, fun n => (hf.le n).trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)⟩

lemma Fits.congr (hf : Fits v a C f) (h : f =ᶠ[𝓝[≠] 0] g) : Fits v a C g :=
  ⟨hf.mero.congr h, fun n => by rw [← coeff_congr _ h]; exact hf.le _⟩

lemma Fits.mono (hf : Fits v a C f) (hs : Starts l f) (hab : a ≤ b) :
    Fits v b (exp ((a-b)*l) * C) f := by
  have hc := hf.nonneg
  refine ⟨hf.mero, fun n => ?_⟩
  rcases lt_or_ge n l with hn | hn
  · rw [hs.coeff_eq_zero hn, map_zero]
    positivity
  refine (hf.le n).trans ?_
  rw [← mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hc
  have : (l:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma Fits.mono_zero (hf : Fits v a C f) (hs : Starts 0 f) (hab : a ≤ b) :
    Fits v b C f := by simpa using hf.mono hs hab

lemma fits_zero (hc : 0 ≤ C) : Fits v a C 0 :=
  ⟨(starts_zero 0).meromorphicAt, fun n => by
    rw [map_zero, map_zero]; positivity⟩

lemma fits_const (c : ℂ) : Fits v a (v c) (fun _ => c) := by
  refine ⟨analyticAt_const.meromorphicAt, fun n => ?_⟩
  rw [coeff_const]
  split
  · subst n; simp
  · rw [map_zero]; exact mul_nonneg (exp_pos _).le (v.nonneg _)

lemma fits_one : Fits v a 1 1 := by simpa using! fits_const (v := v) (a := a) 1

lemma Fits.neg (hf : Fits v a C f) : Fits v a C (-f) :=
  ⟨hf.mero.neg, fun n => by rw [map_neg, map_neg_eq_map]; exact hf.le _⟩

lemma Fits.smul (hf : Fits v a C f) (c : ℂ) : Fits v a (v c * C) (c • f) := by
  refine ⟨hf.mero.const_smul _, fun n => ?_⟩
  rw [map_smul, smul_eq_mul, map_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.le n) (v.nonneg _)

lemma Fits.shift (hf : Fits v a C f) (m : ℤ) :
    Fits v a (exp (-(a*m)) * C) (shift m f) := by
  refine ⟨mero_shift hf.mero _, fun n => ?_⟩
  rw [coeff_shift', ← mul_assoc, ← exp_add, ← sub_eq_add_neg, ← mul_sub, ← Int.cast_sub]
  exact hf.le _

lemma Fits.comp_pow (hf : Fits v a C f) {q : ℕ} (hq : 0 < q) :
    Fits v (a/q) C (fun z => f (z^q)) := by
  have hc := hf.nonneg
  refine ⟨mero_pow hf.mero hq, fun n => ?_⟩
  rw [coeff_pow hf.mero hq]
  split
  · rename_i hn
    rcases hn with ⟨n,rfl⟩
    rw [Int.mul_ediv_cancel_left _ (by omega), Int.cast_mul, Int.cast_natCast, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    exact hf.le _
  · rw [map_zero]; positivity

section
variable (hv : IsNonarchimedean v)
include hv

lemma sum_le {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hc : 0 ≤ C) (hf : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction _ (fun x => v x ≤ C)
    (fun _ _ h h' => (hv _ _).trans (max_le h h')) (by simpa) hf

lemma Fits.add (hf : Fits v a C f) (hg : Fits v a C g) :
    Fits v a C (f+g) :=
  ⟨hf.mero.add hg.mero, fun n => by
    rw [map_add]; exact (hv _ _).trans (max_le (hf.le n) (hg.le n))⟩

lemma Fits.add_max (hf : Fits v a C f) (hg : Fits v a D g) :
    Fits v a (max C D) (f+g) :=
  (hf.weaken (le_max_left ..)).add hv (hg.weaken (le_max_right ..))

lemma Fits.sub (hf : Fits v a C f) (hg : Fits v a C g) :
    Fits v a C (f-g) := by rw [sub_eq_add_neg]; exact hf.add hv hg.neg

lemma fits_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (hc : 0 ≤ C) (hf : ∀ i ∈ s, Fits v a C (f i)) :
    Fits v a C (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Fits.add hv) (fits_zero hc) hf

omit hv in
lemma wt_mul (a C D : ℝ) (i j : ℤ) :
    (exp (a*i) * C) * (exp (a*j) * D) = exp (a * ((i+j:ℤ):ℝ)) * (C*D) := by
  rw [mul_mul_mul_comm, ← exp_add, ← mul_add, Int.cast_add]

lemma Fits.mul (hf : Fits v a C f) (hg : Fits v a D g) : Fits v a (C*D) (f*g) := by
  have hc := hf.nonneg
  have hd := hg.nonneg
  refine ⟨hf.mero.mul hg.mero, fun n => ?_⟩
  obtain ⟨l,hl⟩ := meromorphicAt_iff.mp hf.mero
  obtain ⟨m,hm⟩ := meromorphicAt_iff.mp hg.mero
  rw [conv hl hm]
  refine sum_le hv (by positivity) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hf.le _) (hg.le _) (v.nonneg _) (by positivity)).trans
    (by rw [wt_mul, sub_add_cancel])

lemma Fits.pow (hf : Fits v a C f) (n : ℕ) : Fits v a (C^n) (f^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (fits_one (v := v) (a := a))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hv hf

end

namespace Bounded

lemma mero (hf : Bounded v a f) : MeromorphicAt f 0 :=
  let ⟨_,h⟩ := hf; h.mero

lemma congr (hf : Bounded v a f) (he : f =ᶠ[𝓝[≠] 0] g) : Bounded v a g :=
  let ⟨_,h⟩ := hf; (h.congr he).bounded

lemma mono (hf : Bounded v a f) (hab : a ≤ b) : Bounded v b f :=
  let ⟨_,h⟩ := hf
  let ⟨_,hs⟩ := meromorphicAt_iff.mp h.mero
  (h.mono hs hab).bounded

lemma zero : Bounded v a 0 := (fits_zero le_rfl).bounded

lemma one : Bounded v a 1 := fits_one.bounded

lemma const (c : ℂ) : Bounded v a (fun _ => c) := (fits_const _).bounded

lemma neg (hf : Bounded v a f) : Bounded v a (-f) :=
  let ⟨_,h⟩ := hf; h.neg.bounded

lemma smul (hf : Bounded v a f) (c : ℂ) : Bounded v a (c • f) :=
  let ⟨_,h⟩ := hf; (h.smul c).bounded

lemma shift (hf : Bounded v a f) (m : ℤ) : Bounded v a (shift m f) :=
  let ⟨_,h⟩ := hf; (h.shift m).bounded

lemma comp_pow (hf : Bounded v a f) {q : ℕ} (hq : 0 < q) :
    Bounded v (a/q) (fun z => f (z^q)) :=
  let ⟨_,h⟩ := hf; (h.comp_pow hq).bounded

variable (hv : IsNonarchimedean v)
include hv

lemma add (hf : Bounded v a f) (hg : Bounded v a g) : Bounded v a (f+g) :=
  let ⟨_,h⟩ := hf; let ⟨_,k⟩ := hg; (h.add_max hv k).bounded

lemma sub (hf : Bounded v a f) (hg : Bounded v a g) : Bounded v a (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hv hg.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Bounded v a (f i)) : Bounded v a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add hv) zero hf

lemma mul (hf : Bounded v a f) (hg : Bounded v a g) : Bounded v a (f*g) :=
  let ⟨_,h⟩ := hf; let ⟨_,k⟩ := hg; (h.mul hv k).bounded

end Bounded

/-! ## Cancellation

For cancellation, attain maxima. For two series with peak terms, the product
has a peak term of product weight. We use it when the series are bounded
for some larger radius.
-/

/-- Gauss cap attained and positive. -/
structure Peak (v : AbsoluteValue ℂ ℝ) (a C : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < C
  fits : Fits v a C f
  attains : ∃ n : ℤ, v (coeff n f) = exp (a*n) * C

lemma Peak.le_of_fits (hp : Peak v a C f) (h : Fits v a D f) : C ≤ D := by
  obtain ⟨n,he⟩ := hp.attains
  exact le_of_mul_le_mul_left (he ▸ h.le n) (exp_pos (a*n))

lemma Peak.first (hp : Peak v a C f) (hs : Starts l f) :
    ∃ n ≥ l, v (coeff n f) = exp (a*n) * C ∧
      ∀ i < n, v (coeff i f) < exp (a*i) * C := by
  have h (i : ℤ) (he : v (coeff i f) = exp (a*i) * C) : l ≤ i := by
    by_contra! hn
    rw [hs.coeff_eq_zero hn, map_zero] at he
    exact (mul_pos (exp_pos _) hp.pos).ne he
  obtain ⟨n,he,hmin⟩ := Int.exists_least_of_bdd ⟨l,h⟩ hp.attains
  exact ⟨n,h n he,he, fun i hi => (hp.fits.le i).lt_of_ne fun e => hi.not_ge (hmin i e)⟩

lemma Peak.mul (hv : IsNonarchimedean v)
    (hf : Peak v a C f) (hg : Peak v a D g) :
    Peak v a (C*D) (f*g) := by
  obtain ⟨l,hl⟩ := meromorphicAt_iff.mp hf.fits.mero
  obtain ⟨m,hm⟩ := meromorphicAt_iff.mp hg.fits.mero
  obtain ⟨i,hi,ei,si⟩ := hf.first hl
  obtain ⟨j,hj,ej,sj⟩ := hg.first hm
  refine ⟨mul_pos hf.pos hg.pos, hf.fits.mul hv hg.fits, i+j, ?_⟩
  have E : v (coeff (i+j-j) f * coeff j g) = exp (a*((i+j:ℤ):ℝ)) * (C*D) := by
    rw [add_sub_cancel_right, map_mul, ei, ej, wt_mul]
  rw [conv hl hm, ←E]
  refine hv.apply_sum_eq_of_lt _ (by simp) (Finset.mem_Icc.mpr ⟨hj,by omega⟩) ?_
  intro k _ hk
  rw [E, map_mul]
  have h := wt_mul a C D (i+j-k) k
  rw [sub_add_cancel] at h
  rw [← h]
  rcases hk.lt_or_gt with h | h
  · exact mul_lt_mul_of_nonneg_of_pos' (hf.fits.le _) (sj k h) (v.nonneg _)
      (mul_pos (exp_pos _) hf.pos)
  · exact mul_lt_mul_of_nonneg_of_pos (si _ (by omega)) (hg.fits.le _) (v.nonneg _)
      (mul_pos (exp_pos _) hg.pos)

lemma Bounded.peak (hf : Bounded v a f) (hab : a < b)
    (hne : ¬ f =ᶠ[𝓝[≠] 0] 0) : ∃ C, Peak v b C f := by
  obtain ⟨D,hf⟩ := hf
  obtain ⟨l,g,hg,h0,he,hl⟩ := leading hf.mero hne
  have hs : Starts l f := ⟨_,hg,he⟩
  let w (i : ℤ) := v (coeff i f) / exp (b*i)
  have hw : 0 < w l := div_pos (v.pos (hl ▸ h0)) (exp_pos _)
  have ht : Tendsto (fun i : ℤ => exp ((a-b)*i) * D) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_intCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hab))).mul_const D
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hw))
  have hlm : l ∈ Finset.Icc l (max l r) := Finset.mem_Icc.mpr ⟨le_rfl,le_max_left ..⟩
  obtain ⟨n,_,hn⟩ := Finset.exists_max_image _ w ⟨l,hlm⟩
  have hw' := hw.trans_le (hn l hlm)
  refine ⟨w n, hw', ⟨hf.mero,fun i => ?_⟩, n, ?_⟩
  · rcases lt_or_ge i l with hi | hi
    · rw [hs.coeff_eq_zero hi, map_zero]; positivity
    rw [← div_le_iff₀' (exp_pos _)]
    rcases lt_or_ge i r with hir | hir
    · exact hn i (Finset.mem_Icc.mpr ⟨hi,by omega⟩)
    · refine le_trans ?_ ((hr i hir).le.trans (hn l hlm))
      rw [sub_mul, exp_sub, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hf.le _) (exp_pos _).le
  · simp [w, mul_div_cancel₀ _ (exp_pos _).ne']

lemma Peak.cancel (hv : IsNonarchimedean v) (hf : Peak v b C f)
    (hab : a < b) (hg : Bounded v a g) (h : Fits v b (C*D) (f*g)) :
    Fits v b D g := by
  by_cases he : g =ᶠ[𝓝[≠] 0] 0
  · exact (fits_zero (nonneg_of_mul_nonneg_right h.nonneg hf.pos)).congr he.symm
  obtain ⟨_,hp⟩ := hg.peak hab he
  exact hp.fits.weaken (le_of_mul_le_mul_left ((hf.mul hv hp).le_of_fits h) hf.pos)

lemma Fits.unsmul {c : ℂ} (hc : c ≠ 0) (h : Fits v a (v c * C) (c • f)) :
    Fits v a C f := by
  have h' := h.smul (c⁻¹)
  rwa [map_inv₀, inv_mul_cancel_left₀ (v.pos hc).ne', inv_smul_smul₀ hc] at h'

lemma fits_limit_right {d : ℝ} (h : ∀ b > a, Fits v (b+d) C f) :
    Fits v (a+d) C f := by
  refine ⟨(h (a+1) (by linarith)).mero, fun n => ?_⟩
  have hb : Tendsto (fun b => b) (𝓝[>] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ge_of_tendsto ((((hb.add_const d).mul_const (n:ℝ)).rexp).mul_const C)
    (eventually_mem_nhdsWithin.mono fun b hb => (h b hb).le n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
