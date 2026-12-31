module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Bow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import Mathlib.LinearAlgebra.Vandermonde
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Aperture jets: interpolation and estimates

This provides the `RootTheorem` of `Bow`. See there for the application
(ADS dann, F.D7).

* First we verify the algebra for the grid.
* Then, still without any regularity assumptions, we record how data
  estimates translate to interpolant and jet estimates.
* With analytic data we can reconstruct, even on finer scales than
  the node spacing, gaining according to how many of the jets are
  available and the width of analyticity.
* Apply to aperture cones. The Picard process is polynomial in
  the samples. The *cheap* Lipschitz estimate using just the samples
  chiefly concerns how that process propagates differences of two data.
  To verify that the resulting approximate root is close to the cone
  we can take advantage of analyticity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false

noncomputable section

section
open ZoomCalc Matrix
variable [Zoom] {μ a q : ℝ}

namespace Grid
open scoped RealArith
variable (g : Grid)

def nodesR : Matrix g.Index g.Index ℝ := vandermonde (fun i => ((i : ℕ) : ℝ))

theorem matrix_mul : g.matrix * g.nodesR = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr (fun _ _ h => Fin.ext (Nat.cast_injective h))))

theorem moment_raw (n k : g.Index) :
    ∑ i, g.unscaled n i * (i.val : K) ^ k.val = if n = k then 1 else 0 := by
  have h := congrArg K.real (congrFun (congrFun g.matrix_mul n) k)
  simpa [unscaled, nodesR, mul_apply, one_apply] using h

theorem weight_of_ge {n : ℕ} (hn : g.d ≤ n) (i : g.Index) : g.weight n i = 0 := by
  simp [weight, unscaled, not_lt.mpr hn]

theorem sample_of_ge {n : ℕ} (hn : g.d ≤ n) (f : K → KC) : g.sample f n = 0 := by
  simp [sample, g.weight_of_ge hn]

namespace Valid
variable {g} (hg : g.Valid μ)
include hg

theorem moment (n) {k} (hk : k < g.d) :
    ∑ i, g.weight n i * (g.node i) ^ k = if n = k then 1 else 0 := by
  rcases lt_or_ge n g.d with hn|hn
  · calc
      _ = g.shrink ^ k / g.shrink ^ n *
          ∑ i, g.unscaled n i * (i.val : K) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [weight, node, mul_pow, div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
      _ = _ := by
        have hm := g.moment_raw ⟨n,hn⟩ ⟨k,hk⟩
        simp only [Fin.mk.injEq] at hm
        rw [hm]
        split
        · subst k
          rw [div_self (pow_ne_zero _ hg.spacing.low.ne_zero), one_mul]
        · rw [mul_zero]
  · simp [g.weight_of_ge hn, (hk.trans_le hn).ne']

theorem moment' (i j : g.Index) :
    ∑ n ∈ Finset.range g.d, g.node i ^ n * g.weight n j = if i = j then 1 else 0 := by
  let A : Matrix g.Index g.Index K := .of fun n => g.weight n
  let B : Matrix g.Index g.Index K := .of fun i n => g.node i ^ n.val

  have h : A * B = 1 := by
    ext n k
    simpa [A, B, mul_apply, one_apply, Fin.val_inj] using hg.moment n k.isLt
  have h' : B * A = 1 := mul_eq_one_comm.mp h
  rw [← Fin.sum_univ_eq_sum_range]
  simpa [A, B, mul_apply, one_apply] using congrFun (congrFun h' i) j

theorem interp_node (f i) : g.interp f (g.node i) = f (g.node i) := by
  simp only [interp, sample, ← KC.ofK_pow, ← KC.smul_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hg.moment']
  simp

theorem interp_zero (f) : g.interp f 0 = f 0 := by
  simpa [node] using hg.interp_node f ⟨0,hg.num⟩

theorem sample_zero (f) : g.sample f 0 = f 0 := by
  rw [← hg.interp_zero f, interp, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hg.num)]
  · simp
  · intro _ _ hn
    rw [zero_pow hn, zero_mul]

theorem price_node (i) : Price μ (g.node i) := by
  simpa only [node, add_zero] using hg.spacing.price.mul (.natCast i.val)

omit hg in
theorem price_unscaled (n i) : Price 0 (g.unscaled n i) := by
  unfold unscaled
  split
  · exact .real _
  · exact .zero

theorem price_weight (n : ℕ) (i) : Price (-(n * μ)) (g.weight n i) := by
  simpa only [weight, zero_sub] using (price_unscaled n i).div (hg.spacing.low.pow n)

variable {f f' : K → KC}

theorem price_sample (h : ∀ i, Price a (f (g.node i))) (n : ℕ) :
    Price (a - n * μ) (g.sample f n) :=
  .sum fun i _ => ((hg.price_weight n i).smul (h i)).mono (by rarith)

theorem price_double {f : K → K → KC} (h : ∀ i j, Price a (f (g.node i) (g.node j)))
    (n m : ℕ) : Price (a - (n + m) * μ) (g.double f n m) :=
  (hg.price_sample (f := fun r => g.sample (f r) m)
    (fun i => hg.price_sample (h i) m) n).mono (by rarith)

theorem price_jet {f : K → K → KC} (h : ∀ i j, Price a (f (g.node i) (g.node j))) (n : ℕ) :
    Price (a - n * μ) (g.jet n f) := by
  intro p
  have hp : (p.i : ℝ) + p.j ≤ n := by exact_mod_cast p.prop
  exact (hg.price_double h p.i p.j).mono (by rarith [hp * hg.nonneg])

variable {x y : KC}

theorem price_interp (h : ∀ i, Price a (f (g.node i))) (hx : Price μ x) :
    Price a (g.interp f x) :=
  .sum fun n _ => ((hx.pow n).mul (hg.price_sample h n)).mono (by rarith)

theorem price_iterate (ha : μ ≤ a) (h : ∀ i, Price a (f (g.node i))) (l : ℕ) :
    Price a (g.iterate l f) := by
  induction l with
  | zero => rw [iterate_zero]; exact .zero
  | succ l ih =>
    rw [iterate_succ]
    exact hg.price_interp h (ih.mono ha)

end Valid

theorem interp_sub (f f' : K → KC) (x : KC) :
    g.interp (fun z => f z - f' z) x = g.interp f x - g.interp f' x := by
  simp only [interp, sample_sub, mul_sub, Finset.sum_sub_distrib]

-- Powers and Lipschitz estimate on any scale (`μ` needn't equal the grid scale).

theorem price_pow_sub {x y : KC} (hx : Price μ x) (hy : Price μ y) (hd : Price q (x - y))
    (n : ℕ) : Price (q - μ + n * μ) (x^n - y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    apply Price.sub_trans (b := y^n * x)
    · rw [← sub_mul]
      exact (ih.mul hx).mono (by rarith)
    · rw [← mul_sub]
      exact ((hy.pow n).mul hd).mono (by rarith)

variable {x y : KC} {f f' : K → KC}

theorem lip (h : ∀ n : ℕ, Price (a - n * μ) (g.sample f n)) (hx : Price μ x)
    (hy : Price μ y) (hd : Price q (x-y)) :
    Price (q + a - μ) (g.interp f x - g.interp f y) := by
  simp only [interp, ← Finset.sum_sub_distrib, ← sub_mul]
  exact .sum fun n _ => ((price_pow_sub hx hy hd n).mul (h n)).mono (by rarith)

namespace Valid
variable {g} (hg : g.Valid μ)
include hg

theorem price_iterate_sub (ha : μ ≤ a) (h : ∀ i, Price a (f (g.node i)))
    (h' : ∀ i, Price a (f' (g.node i)))
    (hd : ∀ i, Price q (f (g.node i) - f' (g.node i))) (l) :
    Price q (g.iterate l f - g.iterate l f') := by
  induction l with
  | zero => simp [iterate_zero]
  | succ l ih =>
    rw [iterate_succ, iterate_succ]
    have h₁ := (hg.price_iterate ha h l).mono ha
    have h₂ := (hg.price_iterate ha h' l).mono ha
    refine ((g.lip (hg.price_sample h) h₁ h₂ ih).mono (by rarith [ha])).sub_trans ?_
    rw [← interp_sub]
    exact hg.price_interp hd h₂

-- Here we apply Lipschitz also with `f-f'`, subtracting that interpolation
-- at zero, where the equality is exact.

theorem linear_iterate (ha : μ ≤ a) (h : ∀ i, Price a (f (g.node i)))
    (h' : ∀ i, Price a (f' (g.node i)))
    (hd : ∀ i, Price q (f (g.node i) - f' (g.node i))) {l : ℕ} (hl : 0 < l) :
    Price (q + a - μ) (g.iterate l f - g.iterate l f' - (f 0 - f' 0)) := by
  cases l with
  | zero => exact (lt_irrefl _ hl).elim
  | succ l =>
    rw [iterate_succ, iterate_succ]
    have h₁ := (hg.price_iterate ha h l).mono ha
    have h₂ := hg.price_iterate ha h' l
    rw [sub_sub]
    refine (g.lip (hg.price_sample h) h₁ (h₂.mono ha) (hg.price_iterate_sub ha h h' hd l)).sub_trans ?_
    rw [← sub_sub, ← interp_sub, ← hg.interp_zero (fun z => f z - f' z)]
    have h₂' : Price a (g.iterate l f' - 0) := by rwa [sub_zero]
    rw [add_comm q]
    exact g.lip (hg.price_sample hd) (h₂.mono ha) .zero h₂'

end Valid

theorem arc_sample {f : K → K → KC} (h : ∀ i, Arc (fun t => f t (g.node i))) (n) :
    Arc (fun t => g.sample (f t) n) :=
  .sum fun i _ => .smul (.const _) (h i)

theorem arc_iterate {f : K → K → KC} (h : ∀ i, Arc (fun t => f t (g.node i))) (l) :
    Arc (fun t => g.iterate l (f t)) := by
  induction l with
  | zero =>
    simp only [iterate_zero]
    exact .const _
  | succ l ih =>
    simp only [iterate_succ, interp]
    exact .sum fun n _ => (ih.pow n).mul (g.arc_sample h n)

theorem makeLaw (hg : g.Valid μ) : g.Law μ where
  price_node := hg.price_node
  price_unscaled := Valid.price_unscaled
  price_weight := hg.price_weight
  moment := hg.moment
  price_sample := hg.price_sample
  price_double := hg.price_double
  price_jet := hg.price_jet
  sample_zero := hg.sample_zero
  interp_zero := hg.interp_zero
  interp_node := hg.interp_node
  price_interp h _ hx := hg.price_interp h hx
  price_iterate := hg.price_iterate
  price_iterate_sub := hg.price_iterate_sub
  linear_iterate := hg.linear_iterate
  arc_iterate := g.arc_iterate

/-! ## Analytic sampling -/

-- Use the Taylor polynomial of a rescaled arc. Exactness on monomials
-- reduces all the estimation to that of the remainder.

def poly (c : ℕ → KC) (x : K) := ∑ n ∈ Finset.range g.d, x ^ n • c n

namespace Valid
variable {g} (hg : g.Valid μ)
include hg

theorem sample_poly (c) {n : ℕ} (hn : n < g.d) : g.sample (g.poly c) n = c n := by
  simp only [sample, poly, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [hg.moment _ hn, ite_eq_left rfl, one_smul]
  · intro k hk h
    rw [hg.moment _ (Finset.mem_range.mp hk), ite_eq_right (Ne.symm h), zero_smul]

theorem interp_poly (c) (z : K) : g.interp (g.poly c) z = g.poly c z := by
  rw [interp]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hg.sample_poly _ (Finset.mem_range.mp hn), KC.smul_def, KC.ofK_pow]

variable [ArcTheory] {w : ℝ}
variable (hw : w < μ)
  (h : Hol f {z | High w z}) (hp : ∀ z, High w z → Price a (f z))
include hw h hp

omit hg in
theorem exists_poly (g : Grid) :
    ∃ c : ℕ → KC, (∀ n : ℕ, Price (a - n * w) (c n)) ∧
      ∀ z, Price μ z → Price (a + g.d * (μ - w)) (f z - g.poly c z) := by
  have high {t} (ht : t ∈ delta) : High w (t * mon w) := by
    simpa only [zero_add] using High.mul_price ht (.mon w)
  let F : K → KC := fun t => f (t * mon w)
  have hf : Arc F := h (.mul .id (.const _)) fun _ ht => high ht
  have hp' (t) (ht : t ∈ delta) : Price a (F t) := hp _ (high ht)
  refine ⟨fun n => mon (-w) ^ n • coeffZ F n, fun n => ?_, fun z hz => ?_⟩
  · exact (((Price.mon _).pow n).smul (hf.price_coeffZ hp' n)).mono (by rarith)
  · have ht : Price (μ - w) (z * mon (-w)) := hz.mul (.mon _)
    have e := hf.price_sub_sum_range hp' (sub_pos.mpr hw) ht g.d
    have eq : F (z * mon (-w)) = f z := by
      simp only [F, mul_assoc, ← mon_add, neg_add_cancel, mon_zero, mul_one]
    rw [eq] at e
    simpa only [poly, smul_smul, mul_pow] using e

theorem sharp_sample (n : ℕ) : Price (a - n * w) (g.sample f n) := by
  rcases lt_or_ge n g.d with hn|hn
  · obtain ⟨c, hc, he⟩ := exists_poly hw h hp g
    have hcost := hg.price_sample (f := fun z => f z - g.poly c z)
      (fun i => he _ (hg.price_node i)) n
    rw [sample_sub, hg.sample_poly _ hn] at hcost
    rw [← sub_add_cancel (g.sample f n) (c n)]
    have hn' : (n : ℝ) ≤ g.d := by exact_mod_cast hn.le
    exact (hcost.mono (by rarith [hn' * hw])).add (hc n)
  · rw [g.sample_of_ge hn]
    exact .zero

theorem error_interp {x : K} (hx : Price μ x) :
    Price (a + g.d * (μ - w)) (f x - g.interp f x) := by
  obtain ⟨c, _, he⟩ := exists_poly hw h hp g
  refine (he _ hx).sub_trans ?_
  rw [← hg.interp_poly]
  apply Price.sub_symm
  rw [← interp_sub]
  exact hg.price_interp (fun i => he _ (hg.price_node i)) hx.ofK

end Valid

namespace Valid
variable [ArcTheory] {g} (hg : g.Valid μ)
variable {w : ℝ} {f : K → K → KC}
variable (hw : w < μ)
  (h : Hol (fun x => f x.1 x.2) ({r | High w r} ×ˢ {s | High w s}))
  (hp : ∀ r s, High w r → High w s → Price a (f r s))
include h

omit [ArcTheory] in
theorem hol_s {r} (hr : High w r) : Hol (f r) {s | High w s} :=
  fun _ hf hf' => h ((Arc.const r).pair hf) fun _ ht => ⟨hr, hf' ht⟩

include hg hw

omit [ArcTheory] in
theorem hol_sample (m : ℕ) : Hol (fun r => g.sample (f r) m) {r | High w r} :=
  fun _ hf hf' => g.arc_sample (fun i => h (hf.pair (.const (g.node i)))
    (fun _ ht => ⟨hf' ht, (hg.price_node i).high hw⟩)) _

include hp

theorem price_sample_s (m : ℕ) (r) (hr : High w r) :
    Price (a - m * w) (g.sample (f r) m) :=
  hg.sharp_sample hw (hol_s h hr) (fun _ => hp _ _ hr) _

theorem sharp_double (n m : ℕ) : Price (a - (n + m) * w) (g.double f n m) :=
  (hg.sharp_sample hw (hg.hol_sample hw h m) (hg.price_sample_s hw h hp m) n).mono (by rarith)

-- First show the appropriate estimate for `double` (even for degrees
-- we didn't assume jet control on). Then reconstruct in each variable
-- in turn.

theorem recover {n : ℕ} {ρ : ℝ}
    (hq : Price q (g.jet n f)) (hρ : μ ≤ ρ)
    {r s : K} (hr : Price ρ r) (hs : Price ρ s)
    (edge : q ≤ a + g.d * (μ - w)) (order : q ≤ a + (n + 1) * (ρ - w)) :
    Price q (f r s) := by
  have high := hw.trans_le hρ
  have hr' := hr.high high
  have point (i m : ℕ) : Price (q - (i + m) * ρ) (g.double f i m) := by
    rcases le_or_gt (i + m) n with hn|hn
    · have hv := hq (⟨(⟨i, by omega⟩, ⟨m, by omega⟩), hn⟩ : Spot n)
      exact hv.mono (sub_le_self _ (mul_nonneg (by positivity) (hg.nonneg.trans hρ)))
    · have hn' : (n : ℝ) + 1 ≤ i + m := by exact_mod_cast hn
      exact (hg.sharp_double hw h hp i m).mono (by rarith [hn' * high, order])
  have ps (m : ℕ) : Price (q - m * ρ) (g.sample (f r) m) := by
    let F := fun u => g.sample (f u) m
    have err := hg.error_interp hw (hg.hol_sample hw h m) (hg.price_sample_s hw h hp m)
      (hr.mono hρ)
    rw [← sub_add_cancel (g.sample (f r) m) (g.interp F r)]
    refine (err.mono (by rarith [edge, Nat.cast_nonneg (α := ℝ) m * high])).add ?_
    exact .sum fun i _ => ((hr.ofK.pow i).mul (point i m)).mono (by rarith)
  rw [← sub_add_cancel (f r s) (g.interp (f r) s)]
  exact ((hg.error_interp hw (hol_s h hr') (fun _ => hp _ _ hr') (hs.mono hρ)).mono edge).add
    (.sum fun m _ => ((hs.ofK.pow m).mul (ps m)).mono (by rarith))

end Valid

theorem makeAnalysis [ArcTheory] (hg : g.Valid μ) : g.Analysis μ where
  sharp_sample := hg.sharp_sample
  error_interp := hg.error_interp
  sharp_double := hg.sharp_double
  recover hw h hp hq hρ := hg.recover hw h hp hq hρ

/-! ## Approximate root -/

theorem ofK_re {z : KC} (hz : z.im = 0) : (z.re : KC) = z :=
  KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans hz.symm)

theorem real_iterate (h : ∀ i, (f (g.node i)).im = 0) (l) :
    (g.iterate l f).im = 0 := by
  induction l with
  | zero => rw [iterate_zero, KC.zero_im]
  | succ l ih =>
    rw [iterate_succ, ← ofK_re ih]
    simp only [interp, ← KC.ofK_pow, ← KC.smul_def, sample, KC.im_sum, KC.smul_im, h,
      mul_zero, Finset.sum_const_zero]

namespace Valid
variable [ArcTheory] {g} (hg : g.Valid μ)
variable {w : ℝ} (hw : w < μ) (ha : μ ≤ a)
  (h : Hol f {z | High w z}) (hp : ∀ z, High w z → Price a (f z))
include hg hw ha h hp

-- Contraction for these iterates follows by using the Lipschitz
-- estimate on the full slit width scale.

theorem root_error (hR : ∀ i, (f (g.node i)).im = 0) :
    Price (a + g.d * (μ - w)) (f (g.iterate g.d f).re - g.iterate g.d f) := by
  have pi := hg.price_iterate ha (fun i => hp _ ((hg.price_node i).high hw))
  have pw := fun l => (pi l).mono (hw.le.trans ha)
  have step (l : ℕ) : Price (a + l * (μ - w)) (g.iterate (l+1) f - g.iterate l f) := by
    induction l with
    | zero =>
      rw [iterate_zero, sub_zero, Nat.cast_zero, zero_mul, add_zero]
      exact pi _
    | succ l ih =>
      conv => rhs; lhs; rw [iterate_succ]
      conv => rhs; rhs; rw [iterate_succ]
      rw [Nat.cast_succ]
      exact (g.lip (hg.sharp_sample hw h hp) (pw _) (pw _) ih).mono (by rarith [ha])
  refine (hg.error_interp hw h hp ((pi _).re.mono ha)).sub_trans ?_
  rw [ofK_re (g.real_iterate hR _), ← iterate_succ]
  exact step _

end Valid

end Grid

namespace Bow
variable {b : Bow} (hg : b.grid.Valid μ)
variable {w : ℝ} {A : Square} (hw : w < μ) {r s : K}
include hg hw

theorem hol_root (h : b.Slit A w a) :
    Hol (fun x => b.root A x.1 x.2) ({r | High w r} ×ˢ {s | High w s}) := by
  intro x hx hx'
  exact b.grid.arc_iterate (f := fun t => b.pull A (x t).1 (x t).2)
    (fun i => h.hol (g := fun t => ((x t).1, (x t).2, b.grid.node i))
      (hx.fst.pair (hx.snd.pair (.const (b.grid.node i))))
      fun _ ht => ⟨(hx' ht).1, (hx' ht).2, (hg.price_node i).high hw⟩) _

theorem price_root (ha : μ ≤ a) (h : b.Slit A w a)
    (hr : High w r) (hs : High w s) : Price a (b.root A r s) :=
  hg.price_iterate ha (fun i => h.price _ _ _ hr hs ((hg.price_node i).high hw)) _

theorem real_root (h : b.Real A w) (hr : High w r) (hs : High w s) :
    (b.root A r s).im = 0 :=
  b.grid.real_iterate (fun i => h _ _ _ hr hs ((hg.price_node i).high hw)) _

omit hw

theorem makeAnalysis [ArcTheory] : b.Analysis μ where
  hol_root := hol_root hg
  price_root hw ha h _ _ := price_root hg hw ha h
  real_root hw h _ _ := real_root hg hw h
  shell := by
    intro w a A hw ha h hA r s hr hs
    have hhol : Hol (b.pull A r s) {z | High w z} :=
      fun z hz hz' => h.hol (g := fun t => (r, s, z t)) ((Arc.const r).pair ((Arc.const s).pair hz))
        fun _ ht => ⟨hr, hs, hz' ht⟩
    have e := hg.root_error hw ha hhol (fun _ => h.price _ _ _ hr hs)
      (fun i => hA _ _ _ hr hs ((hg.price_node i).high hw))
    change Price _ (b.pull A r s (b.root A r s).re - b.root A r s) at e
    rwa [pull, Grid.ofK_re (real_root hg hw hA hr hs), add_sub_cancel_left] at e
  recover := by
    intro w a q ρ n A B hw ha hA hB hq hρ r s
    unfold jet at hq
    rw [← Grid.jet_sub] at hq
    exact hg.recover (f := fun r s => b.root A r s - b.root B r s) hw
      ((hol_root hg hw hA).sub (hol_root hg hw hB))
      (fun _ _ hr hs => (price_root hg hw ha hA hr hs).sub (price_root hg hw ha hB hr hs))
      hq hρ

end Bow

end

public section

theorem makeRootTheorem [ZoomCalc.ArcTheory] : RootTheorem where
  grid_law := Grid.makeLaw _
  grid_analysis := Grid.makeAnalysis _
  bow_analysis _ _ h := Bow.makeAnalysis h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Ark.makeRootTheorem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
