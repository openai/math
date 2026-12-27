module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Ibis.Nib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import Mathlib.Algebra.Polynomial.BigOperators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Quill: weight estimates
-/

@[expose] public noncomputable section

/-!
## Scalarization through polynomial moments

An entry (or finite linear combination) of a quill, with a PM input,
will be encoded as follows: it is the limit of evaluating polynomial
moments. On the scalar side these polynomials converge uniformly
exponentially to the same test applied to a scalar exponential.

Thus scalar estimates lift to PM weight estimates. Degree needed for
any moderate precision is moderate; for the limit itself we allow
unbounded log degree, telescoping with geometric decay.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Polynomial Filter
open scoped Topology

section
variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

/-- Geometric-rate encoding by moments: `x` on input `f`, kernel `h`. -/
structure Colors (a b s : ℝ) (f : Series W W) (x : W ⟶ W)
    (h : ℝ → ℝ) (p : ℕ → ℝ[X]) : Prop where
  tendsto : Tendsto (fun d => moment f (p d)) atTop (𝓝 x)
  degree (d : ℕ) : (p d).natDegree ≤ d
  error (d : ℕ) (t : ℝ) : t ∈ Set.Icc a b → ‖(p d).eval t - h t‖ ≤ Real.exp (s - d)

namespace Colors

variable {a b s : ℝ} {f : Series W W} {x y : W ⟶ W} {h g : ℝ → ℝ} {p q : ℕ → ℝ[X]}

theorem mono (hc : Colors a b s f x h p) {s'} (hs : s ≤ s') : Colors a b s' f x h p :=
  ⟨hc.tendsto,hc.degree,fun d t ht => (hc.error d t ht).trans (by gcongr)⟩

theorem sub (hc : Colors a b s f x h p) (hd : Colors a b s f y g q) :
    Colors a b (s+1) f (x-y) (h-g) (p-q) where
  tendsto := by simp only [Pi.sub_apply,map_sub]; exact hc.tendsto.sub hd.tendsto
  degree d := (natDegree_sub_le ..).trans (max_le (hc.degree d) (hd.degree d))
  error d t ht := by
    rw [Pi.sub_apply,Pi.sub_apply,eval_sub,sub_sub_sub_comm]
    refine (norm_sub_le ..).trans ((add_le_add (hc.error d t ht) (hd.error d t ht)).trans ?_)
    rw [← mul_two, add_sub_right_comm, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 1]

theorem smul [CostLinear ℝ C] (hc : Colors a b s f x h p) {r : ℝ} (hr : ‖r‖ ≤ 1) :
    Colors a b s f (r • x) (r • h) (r • p) where
  tendsto := by simp only [Pi.smul_apply,map_smul]; exact hc.tendsto.const_smul _
  degree d := (natDegree_smul_le ..).trans (hc.degree d)
  error d t ht := by
    rw [Pi.smul_apply,Pi.smul_apply,eval_smul,← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hc.error d t ht)

theorem sum {ι : Type*} [Fintype ι] {x : ι → (W ⟶ W)} {h : ι → ℝ → ℝ} {p : ι → ℕ → ℝ[X]}
    (hc : ∀ i, Colors a b s f (x i) (h i) (p i)) :
    Colors a b (s+Fintype.card ι) f (∑ i, x i) (fun t => ∑ i, h i t) (fun d => ∑ i, p i d) where
  tendsto := by simp only [map_sum]; exact tendsto_finsetSum _ (fun i _ => (hc i).tendsto)
  degree d := natDegree_sum_le_of_forall_le _ _ fun i _ => (hc i).degree d
  error d t ht := by
    rw [eval_finsetSum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (fun i _ => (hc i).error d t ht)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      add_sub_right_comm, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Fintype.card ι)]) (by positivity)

lemma gap (hc : Colors a b s f x h p) (d : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    ‖(p (d+1) - p d).eval t‖ ≤ Real.exp (s+1-d) := by
  rw [eval_sub, ← sub_sub_sub_cancel_right (c := h t)]
  refine (norm_sub_le ..).trans ((add_le_add (hc.error (d+1) t ht) (hc.error d t ht)).trans ?_)
  rw [add_sub_right_comm s 1, Real.exp_add]
  calc
    _ ≤ Real.exp (s-d) * 2 := by rw [mul_two]; gcongr; simp
    _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp 1]

end Colors

end

namespace Colors

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  [∀ i, CostLinear ℝ (C i)] {W : ∀ i, C i}
  {u a b s w : I → ℝ}
  {f : ∀ i, Series (W i) (W i)}
  {x : ∀ i, W i ⟶ W i} {h : I → ℝ → ℝ} {p : I → ℕ → ℝ[X]}

variable (hc : ∀ i, Colors (a i) (b i) (s i) (f i) (x i) (h i) (p i))
  (hf : PMWeight u a b w f)
include hc hf

theorem tail {d : I → ℕ} (hd : Moderate u (fun i => d i)) :
    Weight u (fun i => s i + 1 - d i + w i)
      (fun i => x i - moment (f i) (p i (d i))) := by
  let F (i : I) (j : ℕ) := moment (f i) (p i (d i+j+1) - p i (d i+j))
  have hg : Weight (Grading.nat u).param
      ((Grading.nat u).decay (fun i => s i + 1 - d i + w i)) (fun z => F z.1 z.2) := by
    refine (((hf.reindex (fun z : Σ _ : I, ℕ => z.1)).mono (Grading.nat u).poly_base).test_bound
      (fun z t ht => (hc z.1).gap (d z.1 + z.2) t ht) ?_).of_le ?_
    · have hm : Moderate (Grading.nat u).param (fun z => (d z.1:ℝ)+z.2+1) := by
        change Moderate (fun z : Σ _ : I, ℕ => |u z.1| + ell z.2) _
        growth_bound
      refine hm.of_le' fun z => ?_
      rw [Nat.abs_cast, ← Nat.cast_add, ← Nat.cast_add_one, Nat.cast_le]
      exact (natDegree_sub_le ..).trans (max_le ((hc _).degree _) (((hc _).degree _).trans (Nat.le_succ _)))
    · intro z
      change _ ≤ s z.1 + 1 - d z.1 + w z.1 - z.2
      rw [Nat.cast_add]
      exact le_of_eq (by ring)
  refine (Weight.tsum (F := F) _ hg).congr fun i => ?_
  apply tendsto_nhds_unique (Weight.summable (F := F) _ hg i).hasSum.tendsto_sum_nat
  refine (((hc i).tendsto.comp ((show Tendsto (fun n => d i + n) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id))).sub_const _).congr
    (fun n => ?_)
  simpa [F, Function.comp_def, add_assoc] using
    (Finset.sum_range_sub (fun j => moment (f i) (p i (d i+j))) n).symm

theorem bound (hs : Moderate u s) {r : I → ℝ} (hr : Moderate u r)
    (hb : ∀ i t, t ∈ Set.Icc (a i) (b i) → ‖h i t‖ ≤ Real.exp (r i)) :
    Weight u (fun i => r i + w i) x := by
  let d i := ⌈|s i| + |r i| + 1⌉₊
  have hd : Moderate u (fun i => d i) := by
    have hm : Moderate u (fun i => |s i| + |r i| + 1 + 1) := by growth_bound
    apply hm.of_le'
    exact fun _ => by rw [Nat.abs_cast]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hl i : s i + 1 - d i ≤ r i := by
    linarith [Nat.le_ceil (|s i|+|r i|+1), le_abs_self (s i), neg_abs_le (r i)]
  have hp : Weight u (fun i => r i + w i) (fun i => moment (f i) (p i (d i))) := by
    refine (hf.test_bound (v := fun i => r i + 1) ?_ ?_).of_le_add (Poly.const u 1) (fun _ => by linarith)
    · intro i t ht
      rw [← Real.norm_eq_abs, ← sub_add_cancel ((p i (d i)).eval t) (h i t), Real.exp_add]
      refine (norm_add_le ..).trans ((add_le_add
        ((hc i).error _ t ht) (hb i t ht)).trans ?_)
      have := Real.exp_le_exp.mpr (show s i - d i ≤ r i by linarith [hl i])
      nlinarith [Real.add_one_le_exp 1, Real.exp_pos (r i)]
    · exact hd.of_le' (fun i => by rw [Nat.abs_cast, Nat.cast_le]; exact (hc i).degree _)
  exact (((tail hc hf hd).of_le (fun i => by gcongr; exact hl i)).add hp).congr
    (fun _ => sub_add_cancel ..)

end Colors
end BSD.P6.Motion.Ibis

/-!
## Encoding jets through polynomial moments
-/

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Polynomial Filter
open scoped Topology

variable {φ : ℂ → ℂ} {n : ℕ}

def edge (φ : ℂ → ℂ) (t : ℝ) (w : ℂ) := Complex.exp (-t * φ w)

lemma Hol.edge (hp : Hol φ) (t) : Hol (edge φ t) :=
  fun _ hw => (analyticAt_const.mul (hp hw)).cexp

def pigment (φ : ℂ → ℂ) (i j : JetIx n) (d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range d, (rune (φ^k) i j * ((-1)^k * k.factorial:ℝ)⁻¹) • X^k

lemma degree_pigment (φ) (i j : JetIx n) (d) : (pigment φ i j d).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_smul_le ..).trans (by rw [natDegree_X_pow]; exact (Finset.mem_range.mp hk).le)

private def chip (φ : ℂ → ℂ) (t : ℝ) (d : ℕ) : ℂ → ℂ :=
  ∑ k ∈ Finset.range d, fun w => Complex.ofReal ((-t)^k / k.factorial) * φ w ^ k

private lemma Hol.chip (hp : Hol φ) (t d) : Hol (chip φ t d) :=
  fun _ hw => Finset.analyticAt_sum _ (fun _ _ => analyticAt_const.mul ((hp hw).pow _))

private lemma rune_real (r : ℝ) (φ : ℂ → ℂ) (i j : JetIx n) :
    rune (fun w => (r:ℂ) * φ w) i j = r * rune φ i j := by
  unfold rune toe
  split
  · rw [stamp_scale]
    cases i.2 <;> cases j.2 <;> simp [digitPart]
  · simp

private lemma eval_pigment (hp : Hol φ) (i j : JetIx n) (t d) :
    (pigment φ i j d).eval t = rune (chip φ t d) i j := by
  rw [pigment, eval_finsetSum, chip, rune_sum]
  swap
  · exact fun _ _ => analyticAt_const.mul (hp.zero.pow _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_smul, eval_X_pow, smul_eq_mul, rune_real]
  change _ = _ * rune (φ^k) i j
  rw [neg_eq_neg_one_mul t, mul_pow, mul_inv, ← inv_pow, inv_neg, inv_one]
  ring

private lemma chip_error (φ : ℂ → ℂ) (t : ℝ) (d : ℕ) (w : ℂ) :
    ‖chip φ t d w - edge φ t w‖ ≤ Real.exp (Real.exp 1 * (|t| * ‖φ w‖) - d) := by
  let z := -t * φ w
  have eq : chip φ t d w = ∑ k ∈ Finset.range d, z^k / k.factorial := by
    rw [chip, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [z, -neg_mul, mul_pow, div_mul_eq_mul_div]
  rw [eq, norm_sub_rev, edge, Complex.exp_eq_exp_ℂ, Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  refine le_of_tendsto (tendsto_const_nhds.mul
    ((NormedSpace.expSeries_div_hasSum_exp z).sub_const _).norm) ?_
  filter_upwards [Filter.eventually_ge_atTop (Finset.range d)] with s hs
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le).trans ?_
  have hb := NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * ‖z‖)
  rw [show |t| * ‖φ w‖ = ‖z‖ by simp [z], Finset.mul_sum]
  rw [← Real.exp_eq_exp_ℝ] at hb
  refine le_trans ?_ (sum_le_hasSum (s \ Finset.range d) (fun _ _ => by positivity) hb)
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_div,norm_pow,Complex.norm_natCast,mul_pow,← Real.exp_nat_mul,mul_one,← mul_div_assoc]
  have : d ≤ k := by simpa using (Finset.mem_sdiff.mp hk).2
  gcongr


/-- Conservative log-cost of pigment approximation. -/
def price (n : ℕ) (a b M : ℝ) : ℝ :=
  Real.exp 1 * (max |a| |b| * M) + n

lemma pigment_error (hp : Hol φ) {M : ℝ}
    (hM : ∀ w, ‖w‖ ≤ 1/2 → ‖φ w‖ ≤ M)
    (i j : JetIx n) (d : ℕ) {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖(pigment φ i j d).eval t - rune (edge φ t) i j‖ ≤ Real.exp (price n a b M - d) := by
  rw [eval_pigment hp, ← rune_sub (hp.chip _ _).zero (hp.edge t).zero,
    price, add_sub_right_comm, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (2:ℝ)^n ≤ Real.exp n from ?_) (Real.exp_pos _).le)
  · apply ((hp.chip _ _).sub (hp.edge t)).rune_half
    intro w hw
    refine (chip_error ..).trans ?_
    have ht' : |t| ≤ max |a| |b| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans ht.1),
        ht.2.trans ((le_abs_self _).trans (le_max_right ..))⟩
    gcongr
    exact hM w hw
  · rw [← mul_one (n:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

lemma colors [CostLinear ℝ C] (hp : Hol φ) {M : ℝ}
    (hM : ∀ w, ‖w‖ ≤ 1/2 → ‖φ w‖ ≤ M)
    (i j : JetIx n) (a b : ℝ) {f : Series W W} (hf : IsEntire f) :
    Colors a b (price n a b M) f (quill φ n f i j) (fun t => rune (edge φ t) i j)
      (pigment φ i j) where
  tendsto := by
    have hs : HasSum (fun k => rune (φ^k) i j • f k) (quill φ n f i j) :=
      hasSum_quill hp hf i j
    refine hs.tendsto_sum_nat.congr fun d => ?_
    rw [pigment, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mul_smul, moment_to_coeff]
  degree _ := degree_pigment ..
  error _ _ ht := pigment_error hp hM _ _ _ ht

end BSD.P6.Motion.Ibis

/-!
## Weight and polynomial palette on the stylus
-/

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {a b : ℝ} {bend : Bool} (x : ℂ)

def bill (a b : ℝ) (x : ℂ) := max |a| |b| * (|x.re| + 3)

lemma edge_bill (hb : bend = true → 0 ≤ a) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (w : ℂ) (hw : ‖w‖ < 1) :
    ‖edge (traj x bend) t w‖ ≤ Real.exp (bill a b x) := by
  have ht' : |t| ≤ max |a| |b| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans ht.1),
      ht.2.trans ((le_abs_self _).trans (le_max_right ..))⟩
  simp only [edge, traj, Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, bill, neg_mul, ← mul_neg]
  split
  next h =>
    have hc : 0 ≤ ((1+w)/(1-w)).re := by
      rw [Chart.cayley_re]
      exact div_nonneg (by nlinarith [norm_nonneg w]) (by positivity)
    simp only [Chart.g, Complex.ofReal_one, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (c := |x.re| + 3)
      ?_ ((hb h).trans ht.1)) ?_
    · linarith [Chart.re_phi_lower ((1+w)/(1-w)), neg_abs_le x.re]
    · gcongr; exact (le_abs_self _).trans ht'
  next =>
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_neg]
    have he := (abs_add_le x.re w.re).trans (add_le_add le_rfl ((Complex.abs_re_le_norm _).trans hw.le))
    gcongr; linarith

lemma traj_half (bend : Bool) :
    ∃ B, ∀ x w : ℂ, ‖w‖ ≤ 1/2 → ‖traj x bend w‖ ≤ ‖x‖ + B := by
  obtain ⟨B,hB⟩ := (hol_traj 0 bend).halfBound
  exact ⟨B,fun x w hw => (norm_add_le ..).trans
    (add_le_add le_rfl (by simpa only [traj,zero_add] using hB w hw))⟩

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

variable {J : Type} {O : Stylus J} {u lo hi : J → ℝ}

theorem poly_bill (h : O.Tame u) (hl : Poly u lo) (hh : Poly u hi) :
    Poly u (fun j => bill (lo j) (hi j) (O.x j)) := by
  have := h.real
  unfold bill
  growth_bound

theorem moderate_price (h : O.Tame u) (hl : Poly u lo) (hh : Poly u hi) (B : ℝ) :
    Moderate u (fun j => price (O.order j) (lo j) (hi j) (‖O.x j‖ + B)) := by
  obtain ⟨-,_,_⟩ := h
  unfold price
  growth_bound

open Stylus
variable [CostLinear ℝ C]

theorem weight {w : J → ℝ} (h : O.Tame u)
    (hl : Poly u lo) (hh : Poly u hi) (hb : O.bend = true → ∀ j, 0 ≤ lo j)
    {F : J → Series W W} (ha : PMWeight u lo hi w F) (s t : ∀ j, O.Ix j) :
    Weight u w (fun j => O.block j (F j) (s j) (t j)) := by
  obtain ⟨B,hB⟩ := traj_half O.bend
  have hr := poly_bill h hl hh
  refine (Colors.bound
    (fun j => colors (hol_traj ..) (hB _) (s j) (t j) _ _ (ha.isEntire j))
    ha (moderate_price h hl hh _) hr.moderate ?_).of_le_add hr (fun _ => (add_comm ..).le)
  exact fun j _ ht => ((hol_traj ..).edge _).rune_unit (edge_bill _ (fun e => hb e j) ht) ..

theorem mem {n : ℕ} {a : End (Formal.of W)} (ha : IsEntire a)
    (S : Submodule ℝ (End W)) (hc : IsClosed (S : Set (End W)))
    (h : ∀ k, (show End W from a k) ∈ S) (s t) : twine x bend n a s t ∈ S :=
  hc.mem_of_tendsto (hasSum_quill (hol_traj ..) ha ..)
    (Filter.Eventually.of_forall fun _ => S.sum_mem fun _ _ => S.smul_mem _ (h _))

end BSD.P6.Motion.Ibis

end OAI.NumberTheory.BirchSwinnertonDyer
