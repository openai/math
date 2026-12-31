module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Score
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Division
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Tactic.Abel
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Mixing equations: releasing the critical modes

Variant of the finite-dimensional kernel calculation of A.9 in Paper II.
Our leading interaction will already be finite rank in the axial profile
(resonant impulses, in place of the eigenfunctions there). The algebra
to unlock this kernel is the same in spirit.

In each angular sector, the critical-mode equations (on positive-generator
temporal labels) have as a model matrix

```
               diag + chords.
```

The coefficients are from dispersion and interaction via the controllers,
respectively. The chord coefficients are Hermitian. This matrix does not
mix trios. On one trio the rows sum to zero, so that we can emit on each
trio independently; the left null vector has entry 1 at the root, and
`conj(diag)/diag` on the leaves (see `ratio`).

We want each trio to emit on its assigned sector (the angular mode of that
trio). While iterating, we must adjust the amplitudes *and* controllers to
absorb errors. This file solves the linearized mixing problem. Wide packets
have a kernel on both sectors (assigned mode and opposite mode); hence the
use of cross links. In the narrow solve the opposite mode cannot resonate,
so the cross controllers (not narrow) should not be used.

## Kernel algebra

Write `D` for diagonal, `H` for chords; baseline waves `w` are 1 in
assigned sector, 0 in opposite sector. Given an error input `x`,
bend the chords and adjust the waves to solve

    (D+H)(offset+x) + effect = D x,    effect := bend * w.

Given any `bend` solving the left-null compatibility, we can find
`offset` just by solving on leaves. For compatibility:

* Two edges, root of a to leaves of b: can attain two complex targets.
  (1) prescribed effect at root of a, sector b; (2) prescribed projection
  of effect onto the cokernel in b, from its leaves, sector a.
  Key: the two leaves have different multipliers in the left null vector.
* Across twin trios: this lets us attain compatibility at both crossover
  sectors independently.
* Within a trio: attain half the compatibility on root and half on leaves.

We first do this algebra alone on time fields; then incorporate the
startup factor (`Adjusting the waves` below).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning.Mix

open Analysis.AsymptoticField FrequencyGraph
open scoped FastPack

variable [Scale]

/-- Input in each sector (only two sectors of each line matter). -/
abbrev Source (r : FrequencyGraph) := r.Idx → ℤ → TrigonometricField timeTile

variable {r : FrequencyGraph}

def ratio (i : r.Idx) := star (r.diag i) / r.diag i

lemma norm_ratio (i : r.Idx) : ‖ratio i‖ = 1 := by
  rw [ratio, norm_div, norm_star, norm_diag, div_one]

lemma norm_gap (b : r.Blk) :
    ‖ratio (b, 1) - ratio (b, 2)‖ = ‖breaker‖ := by
  rw [ratio, ratio, div_sub_div _ _ (r.diag_ne _) (r.diag_ne _), norm_div, norm_mul,
    norm_diag, norm_diag, mul_one, div_one]
  have e : star (r.diag (b, 1)) * r.diag (b, 2) -
      r.diag (b, 1) * star (r.diag (b, 2)) = -(2 * 2 * cI * breaker) := by
    simp [diag]
    ring
  rw [e, norm_neg, norm_mul, norm_mul, norm_mul, norm_cI, norm_algebraMap']
  simp

lemma gap_ne (b : r.Blk) : ratio (b, 1) - ratio (b, 2) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_gap, norm_breaker]
  exact (Real.exp_pos _).ne'

/-- Distribute the desired effect onto the two root-to-leaf edges. -/
def first (b : r.Blk) (u v : TrigonometricField timeTile) : TrigonometricField timeTile :=
  star ((ratio (b, 1) - ratio (b, 2))⁻¹ • (v - ratio (b, 2) • star u))

def distribute (b : r.Blk) (u v : TrigonometricField timeTile)
    (k : Fin 3) : TrigonometricField timeTile :=
  if k = 1 then first b u v else u - first b u v

lemma distribute_add (b : r.Blk) (u v) :
    distribute b u v 1 + distribute b u v 2 = u := by simp [distribute]

lemma distribute_ratio (b : r.Blk) (u v) :
    ratio (b, 1) • star (distribute b u v 1) + ratio (b, 2) • star (distribute b u v 2) = v := by
  simp only [distribute, ite_eq_left, ite_eq_right (show (2 : Fin 3) ≠ 1 from by decide)]
  rw [star_sub, smul_sub, ← add_sub_assoc, ← sub_add_eq_add_sub, ← sub_smul, first, star_star,
    smul_inv_smul₀ (gap_ne _), sub_add_cancel]

variable (x : Source r)

/-- Desired effect on the cokernel. -/
def load (b : r.Blk) (n : ℤ) :=
  r.diag (b, 0) • x (b, 0) n -
    r.chord (b, 0) (b, 1) • x (b, 1) n - r.chord (b, 0) (b, 2) • x (b, 2) n

open Classical in
/-- Request that effect on edges with another trio.
Within a trio, request half at root and half at leaves. -/
def share (a b : r.Blk) : TrigonometricField timeTile :=
  if a = b then (2 : 𝓒)⁻¹ • load x a (r.m b) else load x a (r.m b)

def forward (a b : r.Blk) (k : Fin 3) : TrigonometricField timeTile :=
  distribute b (share x a b) (share x b a) k

/-- The perturbation of the chord matrix. Used on neighbor pairs only. -/
def bend (i j : r.Idx) : TrigonometricField timeTile :=
  if i.2 = 0 then forward x i.1 j.1 j.2 else star (forward x j.1 i.1 i.2)

lemma star_bend {i j} (h : r.Adj i j) : star (bend x i j) = bend x j i := by
  rcases h with h | h <;> simp [bend, h.root, h.leaf]

/-- Action on baseline wave. -/
def effect (i : r.Idx) (n : ℤ) : TrigonometricField timeTile :=
  ∑ j ∈ r.neighbors i, if n = r.m j.1 then bend x i j else 0

lemma effect_root {a} (hi : r.Spin (a, 0)) (n) :
    effect x (a, 0) n =
      (if n = r.m a then share x a a else 0) +
      (if a.2 = false ∧ n = -r.m a then share x a (r.twin a) else 0) := by
  have pair (b) :
      (if n = r.m b then bend x (a, 0) (b, 1) else 0) +
      (if n = r.m b then bend x (a, 0) (b, 2) else 0) =
        if n = r.m b then share x a b else 0 := by
    split
    · simpa only [bend, ite_eq_left, forward] using distribute_add b (share x a b) (share x b a)
    · exact add_zero _
  rw [effect, neighbors_sum_root hi rfl, pair, pair, m_twin]
  cases a.2 <;> simp

lemma effect_leaf {a k} (hi : r.Spin (a, k)) (hk : k ≠ 0) (n) :
    effect x (a, k) n =
      (if n = r.m a then star (forward x a a k) else 0) +
      (if a.2 = true ∧ n = -r.m a then star (forward x (r.twin a) a k) else 0) := by
  rw [effect, neighbors_sum_leaf hi hk]
  cases a.2 <;> simp [bend, hk]

/-- Target in the left null vector. -/
lemma compatibility {a n} (hi : r.Spin (a, 0)) (hn : |n| = |r.m a|) :
    effect x (a, 0) n +
      (ratio (a, 1) • effect x (a, 1) n + ratio (a, 2) • effect x (a, 2) n) = load x a n := by
  have half : share x a a + share x a a = load x a (r.m a) := by
    rw [share, ite_eq_left rfl, ← add_smul, ← two_mul, mul_inv_cancel₀, one_smul]
    exact two_ne_zero
  have cross : share x a (r.twin a) = load x a (-r.m a) := by
    rw [share, ite_eq_right (r.twin_ne _).symm, m_twin]
  have pair (b) : ratio (a, 1) • star (forward x b a 1) +
      ratio (a, 2) • star (forward x b a 2) = share x a b :=
    distribute_ratio ..
  have hm : r.m a ≠ -r.m a := by
    have h : r.m a ≠ 0 := hi.m_ne
    omega
  have hs (k) : r.Spin (a, k) := hi
  rw [effect_root x hi, effect_leaf x (hs 1) (by decide), effect_leaf x (hs 2) (by decide)]
  rcases abs_eq_abs.mp hn with rfl | rfl
  · simp only [ite_eq_left, hm, and_false, ite_false, add_zero, pair, half]
  · cases a.2 <;> simp only [Ne.symm hm, ite_false, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_true, ite_eq_left, zero_add, smul_zero, add_zero, pair, cross]

/-- The critical emission adjustment. -/
def offset (i : r.Idx) (n : ℤ) : TrigonometricField timeTile :=
  if i.2 = 0 then -x i n else - ((r.diag i)⁻¹ • effect x i n)

/-- Solution of the linearized mixing problem. -/
lemma linear {i n} (hi : r.Spin i) (hn : |n| = |r.m i.1|) :
    r.diag i • offset x i n +
      ∑ j ∈ r.neighbors i, r.chord i j • (offset x j n + x j n) +
      effect x i n = 0 := by
  rw [neighbors_sum_within hi _ (fun _ h => by rw [chord_zero h, zero_smul])]
  split
  · obtain ⟨a, rfl⟩ : ∃ a, i = (a, 0) := ⟨i.1, Prod.ext rfl ‹_›⟩
    have compat := compatibility x hi hn
    have leaf (k) (hk : k ≠ 0) :
        r.chord (a, 0) (a, k) • offset x (a, k) n = ratio (a, k) • effect x (a, k) n := by
      simp only [chord, ne_eq, not_true_eq_false, ite_false, ite_eq_left, offset, hk, ratio]
      rw [neg_smul, smul_neg, neg_neg, smul_smul, div_eq_mul_inv]
    rw [smul_add, smul_add, leaf 1 (by decide), leaf 2 (by decide), offset, ite_eq_left rfl, smul_neg]
    rw [eq_sub_iff_add_eq.mpr compat, load]
    abel
  · rw [offset, ite_eq_right ‹_›, smul_neg, smul_inv_smul₀ (r.diag_ne _), offset, ite_eq_left rfl,
      neg_add_cancel, smul_zero, add_zero, neg_add_cancel]

section Narrow

/-- No crossover. -/
def Narrow (x : Source r) := ∀ i n, n ≠ r.m i.1 → x i n = 0

variable {x}

lemma bend_narrow (hx : Narrow x) {i j} (h : r.m i.1 ≠ r.m j.1) : bend x i j = 0 := by
  have share0 (a b) (h : r.m b ≠ r.m a) : share x a b = 0 := by
    have x0 (k) := hx (a, k) (r.m b) h
    simp [share, load, x0]
  simp [bend, forward, share0 _ _ h, share0 _ _ h.symm, distribute, first]

lemma offset_narrow (hx : Narrow x) : Narrow (offset x) := by
  intro i n h
  have eff : effect x i n = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    split
    · exact bend_narrow hx (Ne.symm (‹n = _› ▸ h))
    · rfl
  simp [offset, eff, hx i n h]

end Narrow

/-! ### Bounds and regularity

The formulas are real linear combinations, with loss in dividing by
the ratio gap.
-/

variable {x}

def loss := Real.exp (0.02 * Ex.x)

omit [Scale] in
lemma one_le_loss : 1 ≤ loss := Real.one_le_exp_iff.mpr (by norm_num [Ex.x])

structure Stable (f : Source r → TrigonometricField timeTile) (c : ℝ) : Prop where
  norm {x M} (hM : 0 ≤ M) (hx : ∀ i n, ‖x i n‖ ≤ M) : ‖f x‖ ≤ c * M
  rate {x ρ} (hx : ∀ i n, TrigonometricField.Rate 1 ρ (x i n)) : TrigonometricField.Rate 1 ρ (f x)
  rig {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {s : Set E} {x : E → Source r} (hx : ∀ i n, RigOn (fun a => x a i n) s) :
    RigOn (fun a => f (x a)) s

namespace Stable

variable {f g : Source r → TrigonometricField timeTile} {c d : ℝ}

private lemma mono (h : Stable f c) (hle : c ≤ d) : Stable f d :=
  { h with norm := fun hM hx =>
      (h.norm hM hx).trans (mul_le_mul_of_nonneg_right hle hM) }

private lemma entry (i : r.Idx) (n) : Stable (fun x => x i n) 1 where
  norm _ hx := by rw [one_mul]; exact hx i n
  rate hx := hx i n
  rig hx := hx i n

private lemma neg (hf : Stable f c) : Stable (fun x => -f x) c where
  norm hM hx := by rw [norm_neg]; exact hf.norm hM hx
  rate hx := (hf.rate hx).neg
  rig hx := (hf.rig hx).neg

private lemma add (hf : Stable f c) (hg : Stable g c) : Stable (fun x => f x + g x) c where
  norm hM hx := um_add (hf.norm hM hx) (hg.norm hM hx)
  rate hx := (hf.rate hx).add (hg.rate hx)
  rig hx := (hf.rig hx).add (hg.rig hx)

private lemma sub (hf : Stable f c) (hg : Stable g c) : Stable (fun x => f x - g x) c := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

private lemma zero : Stable (fun _ : Source r => 0) loss where
  norm hM _ := by rw [norm_zero]; exact mul_nonneg (Real.exp_nonneg _) hM
  rate _ := .zero
  rig _ := RigOn.const _

private lemma sum {ι : Type} (s : Finset ι) {f : ι → Source r → TrigonometricField timeTile}
    (hf : ∀ i, Stable (f i) loss) : Stable (fun x => ∑ i ∈ s, f i x) loss := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i).add ih

private lemma conj (hf : Stable f c) : Stable (fun x => star (f x)) c where
  norm hM hx := by rw [norm_star]; exact hf.norm hM hx
  rate hx := (hf.rate hx).star
  rig hx := (hf.rig hx).star

private lemma smul_cost (hf : Stable f c) {a : 𝓒} (ha : ‖a‖ ≤ d) :
    Stable (fun x => a • f x) (d * c) where
  norm hM hx := by
    rw [mul_assoc]
    exact norm_smul_le_of_le ha (hf.norm hM hx)
  rate hx := (hf.rate hx).smul a
  rig hx := (RigOn.const a).smul (hf.rig hx)

private lemma smul (hf : Stable f c) {a : 𝓒} (ha : ‖a‖ ≤ 1) :
    Stable (fun x => a • f x) c := (hf.smul_cost ha).mono (one_mul c).le

private lemma ite (p : Prop) [Decidable p] (hf : Stable f c) (hg : Stable g c) :
    Stable (fun x => if p then f x else g x) c := by
  by_cases h : p
  · simpa only [ite_eq_left h] using hf
  · simpa only [ite_eq_right h] using hg

private lemma distribute (hf : Stable f 1) (hg : Stable g 1) (b : r.Blk) (k) :
    Stable (fun x => distribute b (f x) (g x) k) loss := by
  have hc : ‖(ratio (b, 1) - ratio (b, 2))⁻¹‖ ≤ loss := by
    rw [norm_inv, norm_gap, norm_breaker, ← Real.exp_neg, neg_mul, neg_neg]
    exact le_rfl
  have h : Stable (fun x => first b (f x) (g x)) loss :=
    ((hg.sub (hf.conj.smul (norm_ratio _).le)).smul_cost hc).conj.mono (mul_one _).le
  exact ite _ h ((hf.mono one_le_loss).sub h)

end Stable

open Stable (entry)

private lemma stable_load (b : r.Blk) (n) : Stable (fun x => load x b n) 1 :=
  (((entry ..).smul (r.norm_diag _).le).sub
    ((entry ..).smul (r.norm_chord ..))).sub ((entry ..).smul (r.norm_chord ..))

private lemma stable_share (a b : r.Blk) : Stable (fun x => share x a b) 1 := by
  classical
  exact Stable.ite _ ((stable_load ..).smul (a := 2⁻¹) (by simp)) (stable_load ..)

private lemma stable_forward (a b : r.Blk) (k) : Stable (fun x => forward x a b k) loss :=
  (stable_share ..).distribute (stable_share ..) ..

lemma stable_bend (i j : r.Idx) : Stable (fun x => bend x i j) loss :=
  Stable.ite _ (stable_forward ..) (stable_forward ..).conj

lemma stable_offset (i : r.Idx) (n) : Stable (fun x => offset x i n) loss := by
  have he : Stable (fun x => effect x i n) loss := by
    unfold effect
    exact Stable.sum _ (fun _ => Stable.ite _ (stable_bend ..) Stable.zero)
  exact Stable.ite _ ((entry i n).neg.mono one_le_loss)
    (he.smul (a := (r.diag i)⁻¹) (by simp [norm_diag])).neg

end HarmonicTransfer.ResonanceTuning.Mix

/-!
## Adjusting the waves and controllers

Time-dependent version of the mixing solution. This is how the emission
can be turned on smoothly in the exact nonlinear solve (Paper II A.9).
The incoming correction data `x` are charged (with `alpha`); they are
from samples of an error pressure at each selected pitch. Divide by
`alpha` to adjust the neutral controllers.

We don't need the mixing equations solved exactly, but the naive
linear adjustment already has quadratically small error. This leaves
a strict contraction.
-/

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField FrequencyGraph Time
open scoped FastPack

/-- Trial radius in spun pressure units. -/
def radius : ℝ := Real.exp (-0.2 * Ex.x)

/-- Disturbance of the prescribed chords and assignments. -/
def wobble : ℝ := Real.exp (-0.18 * Ex.x)

variable [Scale] {w : Width} {t : 𝓡}

lemma slow_one (w) : Cap.Slow w 1 :=
  TrigonometricField.Rate.one (fun _ _ => w.tRate_pos.le)

/-- Neutral activation. -/
def beta : TrigonometricField timeTile := ramp (-(2 * emissionTimescale))

lemma slow_beta (w) : Cap.Slow w beta :=
  (rate_ramp _).mono (fun _ _ => (by tfast)) (fun _ _ => le_sig.trans w.sig_le_tRate)

lemma norm_beta : ‖beta‖ ≤ 1 := norm_ramp _
lemma star_beta : star beta = beta := star_ramp _

lemma beta_off (ht : t ∈ timeTile.dom) (h : t ≤ -(3 * emissionTimescale)) : beta t = 0 := by
  refine ramp_zero ht (h.trans ?_)
  rw [show (3 : 𝓡) = 1 + 2 by norm_num, add_mul, one_mul, neg_add_rev, sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le_neg (div_le_self (by tfast) (by norm_num)))

lemma beta_one (ht : t ∈ timeTile.dom) (h : alpha t ≠ 0) : beta t = 1 :=
  ramp_one ht (le_of_not_gt fun e => h (alpha_off ht e.le))

lemma beta_alpha : beta * alpha = alpha := by
  ext t ht
  rw [TrigonometricField.mul_apply]
  by_cases h : alpha t = 0
  · rw [h, mul_zero]
  · rw [beta_one ht h, one_mul]

namespace Mix

variable {r : FrequencyGraph} {x : Source r}

/-- Error input from the pressure trial. -/
structure Input (w : Width) (x : Source r) : Prop where
  charged : ∀ i n, Charged w radius (x i n)
  narrow : w = .narrow → Narrow x

/-- Emission at assigned sector. -/
def wanted (i : r.Idx) (n : ℤ) : TrigonometricField timeTile := if n = r.m i.1 then 1 else 0

lemma slow_wanted (w) (i : r.Idx) (n) : Cap.Slow w (wanted i n) := by
  unfold wanted
  split
  · exact slow_one w
  · exact TrigonometricField.Rate.zero

lemma norm_wanted (i : r.Idx) (n) : ‖wanted i n‖ ≤ 1 := by
  unfold wanted
  split
  · exact norm_one.le
  · exact norm_zero.trans_le zero_le_one

lemma wanted_kernel {i} (hi : r.Spin i) (n) :
    r.diag i • wanted i n + ∑ j ∈ r.neighbors i, r.chord i j • wanted j n = 0 := by
  have term (j) : r.chord i j • wanted j n = r.chord i j • wanted i n := by
    by_cases e : i.1 = j.1
    · unfold wanted; rw [e]
    · rw [chord_zero e, zero_smul, zero_smul]
  rw [Finset.sum_congr rfl (fun j _ => term j), ← Finset.sum_smul,
    r.sum_chord hi, neg_smul, add_neg_cancel]

variable [Division]

def quotient (x : Source r) : Source r := fun i n => divide (x i n)

/-- Controller coefficient. -/
def edge (x : Source r) (i j : r.Idx) : TrigonometricField timeTile :=
  beta * (r.chord i j • 1 + bend (quotient x) i j)

/-- Spinning primary emission coefficient. -/
def emit (x : Source r) (i : r.Idx) (n : ℤ) : TrigonometricField timeTile :=
  alpha * (wanted i n + offset (quotient x) i n)

/-- Mismatch in the finite-dimensional principal system. -/
def residual (x : Source r) (i : r.Idx) (n : ℤ) : TrigonometricField timeTile :=
  r.diag i • emit x i n + ∑ j ∈ r.neighbors i, edge x i j * (emit x j n + x j n)

lemma edge_star {i j} (h : r.Adj i j) : star (edge x i j) = edge x j i := by
  rw [edge, star_mul', star_beta, star_add, star_smul, h.star_chord, star_one,
    star_bend _ h, edge]

lemma quotient_narrow (hx : Narrow x) : Narrow (quotient x) := by
  intro i n h
  rw [quotient, hx _ _ h, map_zero]

lemma emit_narrow (hx : Narrow x) : Narrow (emit x) := by
  intro i n h
  rw [emit, wanted, ite_eq_right h, offset_narrow (quotient_narrow hx) i n h, zero_add, mul_zero]

lemma edge_narrow (hx : Narrow x) {i j} (h : r.m i.1 ≠ r.m j.1) : edge x i j = 0 := by
  rw [edge, bend_narrow (quotient_narrow hx) h, add_zero,
    chord_zero (ne_of_apply_ne _ h), zero_smul, mul_zero]

lemma edge_off (ht : t ∈ timeTile.dom) (h : t ≤ -(3 * emissionTimescale)) (i j) :
    edge x i j t = 0 := by rw [edge, TrigonometricField.mul_apply, beta_off ht h, zero_mul]

variable [DivisionLaw]

namespace Input

variable (hx : Input w x)

include hx

lemma norm_quotient (i n) : ‖quotient x i n‖ ≤ radius :=
  DivisionLaw.norm (hx.charged i n)

lemma rate_quotient (i n) : Cap.Slow w (quotient x i n) :=
  DivisionLaw.rate (hx.charged i n)

lemma quotient_exact (i n) : alpha * quotient x i n = x i n :=
  DivisionLaw.exact (hx.charged i n)

lemma norm_bend (i j) : ‖bend (quotient x) i j‖ ≤ wobble :=
  ((stable_bend ..).norm (Real.exp_nonneg _) hx.norm_quotient).trans (by tfast)

lemma norm_offset (i n) : ‖offset (quotient x) i n‖ ≤ wobble :=
  ((stable_offset ..).norm (Real.exp_nonneg _) hx.norm_quotient).trans (by tfast)

lemma edge_slow (i j) : Cap.Slow w (edge x i j) :=
  (slow_beta w).mul (((slow_one w).smul _).add ((stable_bend ..).rate hx.rate_quotient))

lemma emit_slow (i n) : Cap.Slow w (emit x i n) :=
  (slow_alpha w).mul ((slow_wanted ..).add ((stable_offset ..).rate hx.rate_quotient))

open IsUltrametricDist

lemma edge_norm (i j) : ‖edge x i j‖ ≤ 1 := by
  exact um_mul_left norm_beta (um_add (um_smul_left (r.norm_chord ..) norm_one.le)
    ((hx.norm_bend ..).trans (by tfast)))

lemma edge_near (ht : t ∈ timeTile.dom) (h : alpha t ≠ 0) (i j) :
    ‖edge x i j t - r.chord i j‖ ≤ wobble := by
  rw [edge, TrigonometricField.mul_apply, beta_one ht h, one_mul,
    TrigonometricField.add_apply, TrigonometricField.smul_apply,
    TrigonometricField.one_apply, smul_eq_mul, mul_one, add_sub_cancel_left]
  exact (TrigonometricField.norm_apply_le _ _).trans (hx.norm_bend ..)

lemma emit_bound (i n) (t) : ‖emit x i n t‖ ≤ ‖alpha t‖ := by
  rw [emit, TrigonometricField.mul_apply]
  exact um_mul_right le_rfl <| (TrigonometricField.norm_apply_le ..).trans
    (um_add (norm_wanted ..) ((hx.norm_offset ..).trans (by tfast)))

lemma emit_near (i n) (t) :
    ‖emit x i n t - alpha t * wanted i n t‖ ≤ ‖alpha t‖ * wobble := by
  rw [emit, TrigonometricField.mul_apply, TrigonometricField.add_apply, mul_add, add_sub_cancel_left]
  exact norm_mul_le_of_le le_rfl ((TrigonometricField.norm_apply_le ..).trans (hx.norm_offset ..))

lemma residual_eq {i n} (hi : r.Spin i) (hn : |n| = |r.m i.1|) :
    residual x i n = alpha * ∑ j ∈ r.neighbors i,
      bend (quotient x) i j * (offset (quotient x) j n + quotient x j n) := by
  let y := quotient x
  have term (j) : edge x i j * (emit x j n + x j n) =
      alpha * (r.chord i j • wanted j n +
        r.chord i j • (offset y j n + y j n) +
        (if n = r.m j.1 then bend y i j else 0) +
        bend y i j * (offset y j n + y j n)) := by
    have h : bend y i j * wanted j n = if n = r.m j.1 then bend y i j else 0 := by
      rw [wanted]
      split
      · exact mul_one _
      · exact mul_zero _
    rw [edge, emit, ← hx.quotient_exact j n, ← mul_add, mul_mul_mul_comm, beta_alpha]
    rw [add_assoc (wanted j n), add_mul, smul_mul_assoc, one_mul, smul_add,
      mul_add (bend ..), h, ← add_assoc]
  rw [residual, Finset.sum_congr rfl (fun j _ => term j), ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← effect, emit, ← mul_smul_comm, ← mul_add, smul_add]
  rw [← add_assoc, ← add_assoc, add_add_add_comm (r.diag i • wanted i n), wanted_kernel hi,
    zero_add, linear y hi hn, zero_add]

lemma residual_bound {i n} (hi : r.Spin i) (hn : |n| = |r.m i.1|) (t) :
    ‖residual x i n t‖ ≤ ‖alpha t‖ * wobble ^ 2 := by
  rw [hx.residual_eq hi hn, TrigonometricField.mul_apply]
  refine norm_mul_le_of_le le_rfl ((TrigonometricField.norm_apply_le ..).trans ?_)
  refine norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _) (fun j _ => ?_)
  rw [sq]
  exact norm_mul_le_of_le (hx.norm_bend ..) <|
    um_add (hx.norm_offset ..) ((hx.norm_quotient ..).trans (by tfast))

end Input

/-! ### Analyticity on families -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {s : Set E} {f : E → Source r}
  (h : ∀ a ∈ s, Input w (f a))
  (hf : ∀ i n, RigOn (fun a => f a i n) s)

include h hf

private lemma rig_quotient (i n) : RigOn (fun a => quotient (f a) i n) s :=
  (DivisionLaw.rig w radius).comp (hf i n) (fun _ ha => (h _ ha).charged ..)

lemma rig_edge (i j) : RigOn (fun a => edge (f a) i j) s :=
  (RigOn.const _).mul ((RigOn.const _).add ((stable_bend ..).rig (rig_quotient h hf)))

lemma rig_emit (i n) : RigOn (fun a => emit (f a) i n) s :=
  (RigOn.const _).mul ((RigOn.const _).add ((stable_offset ..).rig (rig_quotient h hf)))

end Mix
end HarmonicTransfer.ResonanceTuning

end

end OAI.MathematicalPhysics.NavierStokes
