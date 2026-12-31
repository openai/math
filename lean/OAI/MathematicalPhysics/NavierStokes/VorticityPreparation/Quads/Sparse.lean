module

public import OAI.Analysis.AsymptoticField.Symbol.Basic
public import OAI.Analysis.Fourier.Quadrature.TrapezoidalRule
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quads.Palette
import OAI.Analysis.AsymptoticField.Symbol.Comp


open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Fourier.Quadrature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.Quads

open Analysis.AsymptoticField

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public section

/-- Contraction envelope, M^(-β (j−1−k)). -/
@[expose] def shrink (β : ℝ) (M j k : ℕ) : ℝ :=
  ((M : ℝ) ^ (j - 1 - k)) ^ (-β)

lemma shrink_le {β : ℝ} (hβ : 0 < β) {M : ℕ} (hM : (1 : ℝ) ≤ M) (j k) :
    |shrink β M j k| ≤ 1 := by
  rw [shrink, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hM) (neg_nonpos.mpr hβ.le)

variable [Scale]

/-- Multiscale datum. `u` is usually the unit vector for longitude.
The constant term `v` can encode entry coordinates, without size restriction.
Data take values in a general space `E` to allow e.g. packing normalized
longitude derivatives alongside the coordinates. -/
structure Lamina (M j : RepresentativeSequence ℕ) (β : ℝ)
    (u : RepresentativeSequence E) (p : RepresentativeSequence (ℝ → E)) where
  small : u ≼ 1
  v : RepresentativeSequence E
  f : RepresentativeSequence (ℕ → ℝ → E)
  rep : Ev i, ∀ z, p i z = v i + ((M i : ℝ) ^ j i * z) • u i +
    ∑ k ∈ Finset.range (j i), f i k ((M i : ℝ) ^ k * z)
  per : Ev i, ∀ k < j i, Function.Periodic (f i k) 1
  sym (k : RepresentativeSequence ℕ) (hk : Ev i, k i < j i) (z : RepresentativeSequence ℝ) :
    SymbolAt 1 (fun i => f i (k i)) z (fun i => shrink β (M i) (j i) (k i))

/-- Periodic in the longitude slot; symbol of size n^b in a neighborhood
of the curve p. -/
structure SymbolProbe (r : ℝ) (u : RepresentativeSequence E) (p : RepresentativeSequence (ℝ → E))
    (H : RepresentativeSequence (E → F)) (b : ℝ) : Prop where
  per : Ev i, Function.Periodic (H i) (u i)
  sym : ∀ (z : RepresentativeSequence ℝ) (x : RepresentativeSequence E),
    (fun i => x i - p i (z i)) ≺ scalePower (-r) →
    SymbolAt (scalePower (-r)) H x (scalePower b)

/-- Accuracy to all powers: shifted averages agree with the integral and
with one another. -/
structure Exact (n : RepresentativeSequence ℕ) (g : RepresentativeSequence (ℝ → F)) : Prop where
  error (z : RepresentativeSequence ℝ) :
    Rapid fun i => Trapezoidal.avg (n i) (fun x => g i (z i + x)) - ∫ x in (0 : ℝ)..1, g i x

lemma Exact.shift {n : RepresentativeSequence ℕ} {g : RepresentativeSequence (ℝ → F)}
    (h : Exact n g) (z z' : RepresentativeSequence ℝ) :
    Rapid fun i => Trapezoidal.avg (n i) (fun x => g i (z i + x)) -
      Trapezoidal.avg (n i) (fun x => g i (z' i + x)) :=
  ((h.error z).sub (h.error z')).congr (holds_of_all fun _ => sub_sub_sub_cancel_right ..)

/-- Good sparse grid. `r` sets the symbol radius and controls the sample count;
`b` giving a polynomial bound on symbol amplitude can be chosen afterwards. -/
structure Grid (M J : RepresentativeSequence ℕ) (r β : ℝ) (n : RepresentativeSequence ℕ) : Prop where
  pos : Ev i, 0 < n i
  card : (fun i => (n i : ℝ)) ≼ scalePower (2 * r / β + 2 * r)
  test {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {j : RepresentativeSequence ℕ} {u : RepresentativeSequence E}
        {p : RepresentativeSequence (ℝ → E)} {H : RepresentativeSequence (E → F)} {b : ℝ}
      (hj : Ev i, j i ≤ J i)
      (hp : Lamina M j β u p)
      (probe : SymbolProbe r u p H b) :
    Exact n (fun i => H i ∘ p i)

end

/-! ## Ordinary periodic symbols -/

variable [Scale] {a b r β w s : ℝ} {M J j : RepresentativeSequence ℕ}

section Low
variable {f : RepresentativeSequence (ℝ → E)}

/-- Internal periodic symbol with size exponent `b`, rate exponent `r`. -/
structure Wave (f : RepresentativeSequence (ℝ → E)) (r b : ℝ) : Prop where
  periodic : Ev i, Function.Periodic (f i) 1
  sym : ∀ z, SymbolAt (scalePower (-r)) f z (scalePower b)

lemma Wave.smooth (h : Wave f r b) (d : ℕ) : Ev i, ContDiff ℝ d (f i) := by
  simp only [contDiff_iff_contDiffAt]
  nonstandard
  exact fun z => (h.sym z).contDiffAt _

lemma Wave.continuous (h : Wave f r b) : Ev i, Continuous (f i) := by
  have h0 := h.smooth 0
  internal i
  exact h0.continuous

lemma Wave.low_band (h : Wave f r b) (a : ℝ) :
    Ev i, Trapezoidal.Band (Trapezoidal.window (cut a i)) (Trapezoidal.low (cut a i) (f i)) := by
  have hc := h.continuous
  internal i
  exact Trapezoidal.low_band hc _

lemma Wave.deriv_bound (h : Wave f r b) (d : ℕ) :
    Ev i, ∀ z, ‖iteratedFDeriv ℝ d (f i) z‖ ≤ scalePower (b + 1 + r * d) i := by
  nonstandard
  intro z
  have hder := ((h.sym z).iter d).lt_scalePower (show b < b + 1 by linarith)
  internal i
  apply le_of_mul_le_mul_left _ (pow_pos (scalePower_pos (-r) i) d)
  rw [abs_scalePower, Real.norm_eq_abs] at hder
  apply ((le_abs_self _).trans hder.le).trans
  rw [← Pi.pow_apply, ← scalePower_mul_natCast, ← scalePower_add_apply]
  exact scalePower_mono (by linarith) i

lemma Wave.rapid_low [CompleteSpace E] (h : Wave f r b) (hra : r < a) (z : RepresentativeSequence ℝ) :
    Rapid fun i => f i (z i) - Trapezoidal.low (cut a i) (f i) (z i) := by
  intro c
  obtain ⟨d, hd⟩ := exists_nat_gt ((b + 1 + 2 * r - c) / (a - r))
  rw [div_lt_iff₀ (sub_pos.mpr hra)] at hd
  have hpow : b + 1 + r * ((d + 2 : ℕ) : ℝ) - a * d ≤ c := by push_cast; linarith
  have hder := h.deriv_bound (d + 2)
  have hs := h.smooth (d + 2)
  have hp := h.periodic
  apply Growth.mono_scalePower _ hpow
  rw [← mul_one (scalePower _)]
  apply (Growth.refl _).mul_bound (Growth.const Trapezoidal.tailFactor)
  internal i
  apply (Trapezoidal.norm_sub_low_le hs hp hder (scalePower_pos ..) (le_cut a i) _).trans
  rw [Real.norm_eq_abs, abs_scalePower, scalePower_sub, scalePower_mul_natCast]
  exact mul_le_mul_of_nonneg_left (Real.le_norm_self _)
    (div_nonneg (scalePower_pos ..).le (pow_nonneg (scalePower_pos ..).le _))

lemma Wave.dilate_band (h : Wave f r b) (a : ℝ)
    {l : RepresentativeSequence ℕ} (hl : Ev i, l i ≤ J i) :
    Ev i, Trapezoidal.Band (palette M J a i)
      (fun z => Trapezoidal.low (cut a i) (f i) ((M i : ℝ) ^ l i * z)) := by
  have hb := h.low_band a
  internal i
  rw [← Nat.cast_pow]
  exact hb.dilate _ (fun _ hk => mem_palette hk hl)

end Low

lemma exact_of_approx [CompleteSpace F] {n : RepresentativeSequence ℕ}
    {f : RepresentativeSequence (ℝ → F)}
    (hn : Ev i, 0 < n i) (cf : Ev i, Continuous (f i))
    (approx : ∀ c : ℝ, ∃ (Λ : RepresentativeSequence (Finset ℤ)) (g : RepresentativeSequence (ℝ → F)),
      (Ev i, Trapezoidal.Avoid (n i) (Λ i)) ∧ (Ev i, Trapezoidal.Band (Λ i) (g i)) ∧
      ∀ z : RepresentativeSequence ℝ, (fun i => f i (z i) - g i (z i)) ≼ scalePower c) :
    Exact n f := by
  constructor
  intro z c
  obtain ⟨Λ, g, ha, hg, err⟩ := approx (c - 1)
  have h : Ev i, ∀ x, ‖f i x - g i x‖ ≤ scalePower c i := by
    nonstandard
    intro x
    exact growth_iff_le_scalePower.mp (err x) _ (by linarith)
  rw [← one_mul (scalePower c)]
  apply (Growth.const (2 : ℝ)).mul_bound (Growth.refl _)
  internal i
  rw [Real.norm_ofNat, Real.norm_eq_abs, abs_scalePower]
  exact Trapezoidal.error_bound hn ha cf hg h (z i)

/-- Ordinary periodic trapezoid rule, accurate to all powers.
Require a power margin in the grid size over the rate exponent `r`. -/
public lemma trapezoid [CompleteSpace F]
    {f : RepresentativeSequence (ℝ → F)} {n : RepresentativeSequence ℕ}
    (hr : 0 ≤ r)
    (hn : scalePower r ≺ (fun i => (n i : ℝ)))
    (per : Ev i, Function.Periodic (f i) 1)
    (sym : ∀ z, SymbolAt (scalePower (-r)) f z (scalePower b)) :
    Exact n f := by
  have h : Wave f r b := ⟨per, sym⟩
  obtain ⟨ε, hε, hf⟩ := hn
  obtain ⟨a, hra, ha⟩ := exists_between (show r < ε + r by linarith)
  have lt : Ev i, cut a i < n i := by
    have lt := (growth_cut (hr.trans hra.le)).lt_scalePower ha
    internal i
    rw [Real.norm_eq_abs, abs_scalePower, scalePower_neg, Pi.inv_apply, Nat.abs_cast,
      lt_inv_mul_iff₀ (scalePower_pos ..), ← scalePower_add_apply] at hf
    rw [Real.norm_natCast] at lt
    exact_mod_cast lt.trans hf
  refine exact_of_approx ?_ h.continuous ?_
  · internal i
    exact lt_of_le_of_lt (Nat.zero_le _) lt
  · intro c
    refine ⟨_, _, ?_, h.low_band a, fun z => h.rapid_low hra z c⟩
    internal i
    intro k hk hk0 dvd
    have lo := Int.le_of_dvd (abs_pos.mpr hk0) ((dvd_abs ..).mpr dvd)
    have hi := Trapezoidal.mem_window.mp hk
    exact lt.not_ge (by exact_mod_cast lo.trans hi)

variable {u : RepresentativeSequence E} {p : RepresentativeSequence (ℝ → E)}

/-- Approximable to all powers using frequencies from Λ. -/
def Captures (Λ : RepresentativeSequence (Finset ℤ)) (f : RepresentativeSequence (ℝ → E)) : Prop :=
  ∃ g : RepresentativeSequence (ℝ → E), (Ev i, Trapezoidal.Band (Λ i) (g i)) ∧
    ∀ z : RepresentativeSequence ℝ, Rapid fun i => f i (z i) - g i (z i)

/-- Input for the Taylor expansion.
* The tail (older terms) is small and accurately approximable in a
  thin palette with arbitrarily small positive exponent s.
* The recent part p−tail has a stronger property, at the cost of
  a wide palette with fixed exponent w: even after applying a symbol
  one still has accurate approximation. -/
structure Split (M J : RepresentativeSequence ℕ) (r w : ℝ)
    (u : RepresentativeSequence E) (p tail : RepresentativeSequence (ℝ → E)) : Prop where
  hr : 0 < r
  cont : Ev i, Continuous (p i)
  small : ∀ z : RepresentativeSequence ℝ, (fun i => tail i (z i)) ≼ scalePower (-2 * r)
  thin {s : ℝ} : 0 < s → Captures (palette M J s) tail
  wide {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : RepresentativeSequence (E → F)} {b : ℝ} : SymbolProbe r u p H b →
    Captures (palette M J w) (fun i z => H i (p i z - tail i z))

/-! ## Constructing a split -/

open Finset

/-- Lamina representation and split-level choice. -/
structure Frame (M J j : RepresentativeSequence ℕ) (r β : ℝ)
    (u : RepresentativeSequence E) (p : RepresentativeSequence (ℝ → E))
    extends Lamina M j β u p where
  lev : Levels M J
  hr : 0 < r
  hβ : 0 < β
  hm : (fun i => (M i : ℝ)) ≼ 1
  hj : Ev i, j i ≤ J i
  l : RepresentativeSequence ℕ
  hl : Ev i, l i ≤ j i
  recent : Ev i, (M i : ℝ) ^ (j i - 1 - l i) ≤ scalePower (2 * r / β) i
  old : Ev i, ∀ k < l i, scalePower (2 * r / β) i < (M i : ℝ) ^ (j i - 1 - k)

lemma Lamina.frame (hp : Lamina M j β u p) (lev : Levels M J)
    (hm : (fun i => (M i : ℝ)) ≼ 1)
    (hr : 0 < r) (hβ : 0 < β) (hj : Ev i, j i ≤ J i) :
    Nonempty (Frame M J j r β u p) := by
  classical
  let P i l := (M i : ℝ) ^ (j i - 1 - l) ≤ scalePower (2 * r / β) i
  have hend i : P i (j i) := by
    simpa [P, Nat.sub_eq_zero_of_le (Nat.sub_le (j i) 1)] using
      one_le_scalePower (show 0 ≤ 2 * r / β by positivity) i
  have hex i : ∃ l, P i l := ⟨_, hend i⟩
  refine ⟨hp, lev, hr, hβ, hm, hj, fun i => Nat.find (hex i), ?_, ?_, ?_⟩
  · exact holds_of_all fun i => Nat.find_min' (hex i) (hend i)
  · exact holds_of_all fun i => Nat.find_spec (hex i)
  · exact holds_of_all fun i _ hk => lt_of_not_ge (Nat.find_min (hex i) hk)

namespace Frame

variable (R : Frame M J j r β u p)

/-- Recent-level expression as a function of the common phase M^l z. -/
def core : RepresentativeSequence (ℝ → E) := fun i y =>
  R.v i + ((M i : ℝ) ^ (j i - R.l i) * y) • u i +
    ∑ k ∈ Ico (R.l i) (j i), R.f i k ((M i : ℝ) ^ (k - R.l i) * y)

def tail : RepresentativeSequence (ℝ → E) := fun i z =>
  ∑ k ∈ range (R.l i), R.f i k ((M i : ℝ) ^ k * z)

lemma eq : Ev i, ∀ z, p i z = R.core i ((M i : ℝ) ^ R.l i * z) + R.tail i z := by
  have rep := R.rep
  have hl := R.hl
  internal i
  intro z
  rw [rep, ← sum_range_add_sum_Ico _ hl, add_comm (R.core i _), core, tail]
  rw [add_left_comm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
  refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl ?_))
  intro k hk
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_Ico.mp hk).1]

lemma wave (k : RepresentativeSequence ℕ) (hk : Ev i, k i < j i) :
    Wave (fun i => R.f i (k i)) 0 0 where
  periodic := by
    have per := R.per
    internal i
    exact per _ hk
  sym z := by
    rw [neg_zero, scalePower_zero]
    apply (R.sym k hk z).weaken
    apply Growth.of_le
    have hm := R.lev.one
    internal i [hm]
    rw [Real.norm_eq_abs, Pi.one_apply, abs_one]
    exact shrink_le R.hβ hm ..

include R in
lemma cont : Ev i, Continuous (p i) := by
  have cf : Ev i, ∀ k < j i, Continuous (R.f i k) := by
    nonstandard
    exact fun k hk => (R.wave k hk).continuous
  have rep := R.rep
  internal i
  rw [funext rep]
  refine Continuous.add (by fun_prop) (continuous_finsetSum _ ?_)
  intro k hk
  exact (cf _ (mem_range.mp hk)).comp (by fun_prop)

lemma old_lt {k : RepresentativeSequence ℕ} (hk : Ev i, k i ∈ range (R.l i)) : Ev i, k i < j i := by
  have hl := R.hl
  internal i
  exact (mem_range.mp hk).trans_le hl

include R in
lemma tiny_count {c : RepresentativeSequence ℕ} (hc : Ev i, c i ≤ j i) :
    (fun i => (c i : ℝ)) ≼ 1 := by
  apply R.lev.growth_max.mono
  have hj := R.hj
  internal i
  simp only [Real.norm_natCast]
  exact_mod_cast Nat.le_succ_of_le (hc.trans hj)

lemma old_sum {f : RepresentativeSequence (ℕ → E)} {B : RepresentativeSequence ℝ}
    (hf : ∀ k : RepresentativeSequence ℕ, (Ev i, k i ∈ range (R.l i)) → (fun i => f i (k i)) ≼ B) :
    (fun i => ∑ k ∈ range (R.l i), f i k) ≼ B := by
  apply (Growth.sum_internal_const hf).trans
  simpa using! (Growth.refl B).mul (R.tiny_count R.hl)

lemma tail_small (z : RepresentativeSequence ℝ) :
    (fun i => R.tail i (z i)) ≼ scalePower (-2 * r) := by
  unfold tail
  apply R.old_sum
  intro k hk
  apply (R.sym k (R.old_lt hk) _).value.trans
  apply Growth.of_le_scalePower
  have h := R.old
  internal i
  rw [Real.norm_eq_abs, shrink, abs_of_nonneg (by positivity)]
  apply (Real.rpow_le_rpow_of_nonpos (scalePower_pos ..)
    (h _ (mem_range.mp hk)).le (neg_nonpos.mpr R.hβ.le)).trans
  unfold scalePower
  rw [← Real.rpow_mul (Scale.pos i).le, mul_neg, div_mul_cancel₀ _ R.hβ.ne', neg_mul]

lemma thin [CompleteSpace E] (hs : 0 < s) :
    Captures (palette M J s) R.tail := by
  let term i k z := Trapezoidal.low (cut s i) (R.f i k) ((M i : ℝ) ^ k * z)
  refine ⟨fun i z => ∑ k ∈ range (R.l i), term i k z, ?_, ?_⟩
  · have h : Ev i, ∀ k ∈ range (R.l i), Trapezoidal.Band (palette M J s i) (term i k) := by
      nonstandard
      intro k hk
      have hk' := R.old_lt hk
      apply (R.wave k hk').dilate_band
      have hj := R.hj
      internal i
      exact hk'.le.trans hj
    internal i
    exact Trapezoidal.Band.sum h
  · intro z c
    simp only [tail, ← sum_sub_distrib]
    apply R.old_sum
    intro k hk
    exact (R.wave k (R.old_lt hk)).rapid_low hs (fun i => (M i : ℝ) ^ k i * z i) c

lemma dilation (z : RepresentativeSequence ℝ) {k : RepresentativeSequence ℕ} (hk : Ev i, k i ≤ j i) :
    HAt .std 1 (scalePower (-(2 * r / β))) (fun i y => (M i : ℝ) ^ (k i - R.l i) * y) z 1 := by
  let L i := (M i : ℝ) ^ (k i - R.l i) • ContinuousLinearMap.id ℝ ℝ
  have hL : L ≼ scalePower (2 * r / β) := by
    rw [← one_mul (scalePower _)]
    apply R.hm.mul_bound (Growth.refl _)
    have hr := R.recent
    have hm := R.lev.one
    internal i
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_pow, Real.norm_natCast]
    rw [Real.norm_eq_abs, abs_scalePower]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
    rw [← pow_succ']
    exact pow_le_pow_right₀ hm (by omega)
  rw [← scalePower_zero, ← add_neg_cancel (2 * r / β), scalePower_add]
  exact HAt.clm hL

/-- Symbol rates for the recent levels in the common phase. Without a
size bound (constant term and lifted longitude). -/
lemma core_high (z : RepresentativeSequence ℝ) :
    HAt .std 1 (scalePower (-(2 * r / β))) R.core z 1 := by
  unfold core
  refine ((HAt.const _).add ?_).add ((GJetAt.sum_internal_const (A := 1) ?_).toHAt.weaken ?_)
  · have hu : (fun i => ContinuousLinearMap.toSpanSingleton ℝ (u i)) ≼ 1 := by
      apply R.small.mono
      internal i
      exact (ContinuousLinearMap.norm_toSpanSingleton _).le
    have d := R.dilation z (k := j) (holds_of_all fun _ => le_rfl)
    simpa using! d.map hu
  · intro k hk
    have hk' : Ev i, k i < j i := by internal i; exact (mem_Ico.mp hk).2
    have sym := (R.wave k hk').sym (fun i => (M i : ℝ) ^ (k i - R.l i) * z i)
    rw [neg_zero, scalePower_zero] at sym
    exact sym.comp (R.dilation z (by internal i; exact hk'.le))
  · simp only [Pi.one_apply, one_mul]
    apply R.tiny_count
    internal i
    rw [Nat.card_Ico]
    exact Nat.sub_le ..

variable {H : RepresentativeSequence (E → F)}

lemma core_periodic (probe : SymbolProbe r u p H b) :
    Ev i, Function.Periodic (H i ∘ R.core i) 1 := by
  have per := R.per
  have per' := probe.per
  internal i
  intro z
  let d := M i ^ (j i - R.l i)
  have he : R.core i (z + 1) = R.core i z + d • u i := by
    unfold core
    rw [mul_add, mul_one, add_smul, ← add_assoc, add_right_comm, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul]
    refine congrArg (· + _) (congrArg (_ + ·) (sum_congr rfl ?_))
    intro k hk
    rw [mul_add, mul_one, ← Nat.cast_pow]
    simpa using (per k (mem_Ico.mp hk).2).nsmul (M i ^ (k - R.l i)) _
  rw [Function.comp_apply, he, per'.nsmul]
  rfl

/-- Periodic with controlled symbol rate. Here we use the smallness of
the tail to land in the neighborhood where H satisfies its bounds. -/
lemma core_wave (probe : SymbolProbe r u p H b) :
    Wave (fun i => H i ∘ R.core i) (2 * r / β + r) b where
  periodic := R.core_periodic probe
  sym y := by
    let z i := y i / (M i : ℝ) ^ R.l i
    have close : (fun i => R.core i (y i) - p i (z i)) ≼ scalePower (-2 * r) := by
      apply (R.tail_small z).neg.congr
      have hm := R.lev.one
      have eq := R.eq
      internal i
      have hm' : 0 < (M i : ℝ) := one_pos.trans_le hm
      rw [eq, show (M i : ℝ) ^ R.l i * z i = y i from mul_div_cancel₀ _ (by positivity)]
      simp
    have sym := probe.sym z _ (close.trans_smaller (smaller_scalePower (by linarith [R.hr])))
    rw [neg_add_rev, scalePower_add]
    have hδ : scalePower (-r) ≼ 1 := by
      rw [← scalePower_zero]
      exact growth_scalePower (by linarith [R.hr])
    refine sym.comp ?_
    simpa using (R.core_high y).rescale hδ

end Frame

lemma Lamina.split [CompleteSpace E] (hp : Lamina M j β u p) (lev : Levels M J)
    (hm : (fun i => (M i : ℝ)) ≼ 1)
    (hr : 0 < r) (hβ : 0 < β) (hj : Ev i, j i ≤ J i) (hw : 2 * r / β + r < w) :
    ∃ tail, Split M J r w u p tail := by
  obtain ⟨R⟩ := hp.frame lev hm hr hβ hj
  refine ⟨_, hr, R.cont, R.tail_small, R.thin, ?_⟩
  intro F _ _ _ H b probe
  have h := R.core_wave probe
  have hl : Ev i, R.l i ≤ J i := by
    have hl := R.hl
    have hj' := R.hj
    internal i
    exact hl.trans hj'
  refine ⟨_, h.dilate_band _ hl, fun z => ?_⟩
  apply (h.rapid_low hw (fun i => (M i : ℝ) ^ R.l i * z i)).congr
  have eq := R.eq
  internal i [eq]
  simp only [Function.comp_apply, eq, add_sub_cancel_right]

/-!
## Taylor and Fourier approximation

Here we implement the Taylor expansion via an induction that simultaneously
does Fourier truncation. The Taylor variable `t` interpolates between
`recent` and `p = recent + tail`.

To get a polynomial of degree ≤ d approximating `H(recent + t • tail)`:

* At t=0, use rapid approximation in the wide band.
* For the derivative in t, recursively approximate `dH(recent + t • tail)`
  by a polynomial of degree < d, and apply to a band approximation of
  `tail`. Here each extra factor of `tail` costs one thin palette.
* Integrate the polynomial in t; control the error by MVT. One gains at
  least n^(−r) per degree, because `tail` has size ≼ n^(−2r) and
  differentiation of H costs n^r.
-/

/-! ## Taylor polynomial bookkeeping -/

def series (d : ℕ) (c : ℕ → F) (t : ℝ) : F :=
  ∑ k ∈ Finset.range d, t ^ k • c k

/-- Extend coefficients: constant term `b`, derivative `c` applied to `v`. -/
def extend (b : F) (c : ℕ → E →L[ℝ] F) (v : E) : ℕ → F
  | 0 => b
  | k + 1 => ((k : ℝ) + 1)⁻¹ • c k v

omit [Scale] in
lemma extend_zero (d : ℕ) (b : F) (c : ℕ → E →L[ℝ] F) (v : E) :
    series (d + 1) (extend b c v) 0 = b := by
  simp [series, Finset.sum_range_succ', extend]

omit [Scale] in
lemma extend_deriv (d : ℕ) (b : F) (c : ℕ → E →L[ℝ] F) (v : E) (t : ℝ) :
    HasDerivAt (series (d + 1) (extend b c v)) (series d c t v) t := by
  unfold series
  rw [_root_.sum_apply]
  simp only [Finset.sum_range_succ', extend, pow_zero, one_smul]
  refine (HasDerivAt.fun_sum ?_).add_const _
  intro k _
  refine ((hasDerivAt_pow (k + 1) t).smul_const _).congr_deriv ?_
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, smul_apply, smul_smul]
  rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]

/-- Propagate an error estimate from t=0 using a derivative estimate. -/
lemma propagate {f : RepresentativeSequence (ℝ → F)}
    {A : RepresentativeSequence ℝ} (h0 : (fun i => f i 0) ≼ A)
    (h : ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ Set.Icc 0 1) →
      ∃ d : RepresentativeSequence F, (Ev i, HasDerivAt (f i) (d i) (t i)) ∧ d ≼ A)
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Set.Icc 0 1) :
    (fun i => f i (t i)) ≼ A := by
  suffices hs : (fun i => f i (t i) - f i 0) ≼ A from
    (hs.add h0).congr (holds_of_all fun _ => sub_add_cancel ..)
  refine (Growth.sub_of_fderiv_bound (x := 0) (A := A)
    (holds_of_all fun _ => convex_Icc ..)
    (holds_of_all fun _ => Set.left_mem_Icc.mpr zero_le_one) ht ?_ ?_).trans ?_
  · nonstandard
    intro t ht
    obtain ⟨d, hd, -⟩ := h t ht
    exact hd.mono (fun _ h => h.differentiableAt)
  · intro t ht
    obtain ⟨d, hd, gd⟩ := h t ht
    refine gd.mono ?_
    internal i
    rw [← hd.deriv, norm_deriv_eq_norm_fderiv]
  · rw [sub_zero]
    apply Growth.of_le
    internal i
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, mag, abs_norm, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2

/-- An operator error times a small tail, and an operator times a tail error. -/
lemma eval_error {X Y : RepresentativeSequence (E →L[ℝ] F)} {v w : RepresentativeSequence E}
    (hx : PolyGrowth X) (hxy : (fun i => X i - Y i) ≼ scalePower a)
    (hv : v ≼ scalePower b) (hvw : Rapid fun i => v i - w i) :
    (fun i => X i (v i) - Y i (w i)) ≼ scalePower (a + b) := by
  have hw : w ≼ scalePower b :=
    (hv.sub (hvw b)).congr (holds_of_all fun _ => sub_sub_cancel ..)
  have h₁ : Rapid fun i => X i (v i - w i) :=
    hx.mul_bound_rapid hvw (holds_of_all fun i => (X i).le_opNorm _)
  have h₂ : (fun i => (X i - Y i) (w i)) ≼ scalePower (a + b) :=
    hxy.mul_bound_scalePower hw (holds_of_all fun i => (X i - Y i).le_opNorm _)
  apply ((h₁ _).add h₂).congr
  internal i
  rw [Pi.add_apply, map_sub, sub_apply, sub_add_sub_cancel]

/-! ## Taylor expansion -/

variable {v : RepresentativeSequence (ℝ → E)} {H : RepresentativeSequence (E → F)}

lemma SymbolProbe.diff (probe : SymbolProbe r u p H b) :
    SymbolProbe r u p (fun i => fderiv ℝ (H i)) (b + r) where
  per := probe.per.mono (fun _ hp => periodic_fderiv (h := hp) ℝ)
  sym z x close := by
    rw [← sub_neg_eq_add, scalePower_sub]
    exact (probe.sym z x close).toHAt.fderiv_std (holds_of_all fun _ => (scalePower_pos ..).ne')

namespace Split

variable (S : Split M J r w u p v) (hs : 0 < s)

include S

lemma along (probe : SymbolProbe r u p H b)
    (z : RepresentativeSequence ℝ) {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Set.Icc 0 1) :
    SymbolAt (scalePower (-r)) H (fun i => p i (z i) + (t i - 1) • v i (z i)) (scalePower b) := by
  apply probe.sym z
  have lt : -2 * r < -r := by linarith [S.hr]
  apply Growth.trans_smaller _ (smaller_scalePower lt)
  apply (S.small z).mono
  internal i
  rw [add_sub_cancel_left, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (abs_sub_le_of_nonneg_of_le ht.1 ht.2 zero_le_one le_rfl)

lemma continuous (probe : SymbolProbe r u p H b) :
    Ev i, Continuous (H i ∘ p i) := by
  simp only [continuous_iff_continuousAt]
  nonstandard
  intro z
  have c := (S.along probe z (t := 1)
    (holds_of_all fun _ => Set.right_mem_Icc.mpr zero_le_one)).contDiffAt 0
  have cp := S.cont
  internal i
  rw [Pi.one_apply, sub_self, zero_smul, add_zero] at c
  exact c.continuousAt.comp cp.continuousAt

include hs

lemma taylor [CompleteSpace F] (probe : SymbolProbe r u p H b) (d : ℕ) :
    ∃ c : RepresentativeSequence (ℝ → ℕ → F),
      (Ev i, ∀ k, Trapezoidal.Band (ladder M J w s d i) (fun z => c i z k)) ∧
      ∀ z t : RepresentativeSequence ℝ, (Ev i, t i ∈ Set.Icc 0 1) →
        (fun i => H i (p i (z i) + (t i - 1) • v i (z i)) - series d (c i (z i)) (t i))
          ≼ scalePower (b - d * r) := by
  induction d generalizing F b with
  | zero =>
    refine ⟨fun _ _ _ => 0, holds_of_all (fun _ _ => Trapezoidal.Band.zero), fun z t ht => ?_⟩
    simpa [series] using (S.along probe z ht).value
  | succ d ih =>
    obtain ⟨c, band_c, err_c⟩ := ih probe.diff
    obtain ⟨v', band_w, err_w⟩ := S.thin hs
    obtain ⟨A, band_A, err_A⟩ := S.wide probe
    refine ⟨fun i z => extend (A i z) (c i z) (v' i z), ?_, fun z t ht => ?_⟩
    · internal i [band_c, band_w, band_A]
      rintro (_ | k)
      · exact band_A.mono (subset_ladder ..)
      · exact ((band_c k).eval band_w add_ladder).smul _
    · refine propagate (f := fun i τ => H i (p i (z i) + (τ - 1) • v i (z i)) -
        series (d + 1) (extend (A i (z i)) (c i (z i)) (v' i (z i))) τ) ?_ ?_ ht
      · simp only [zero_sub, neg_smul, one_smul, ← sub_eq_add_neg, extend_zero]
        exact err_A z _
      intro τ hτ
      have hD := S.along probe.diff z hτ
      have err := eval_error hD.value.polyGrowth (err_c z τ hτ) (S.small z) (err_w z)
      refine ⟨_, ?_, err.mono_scalePower (by push_cast; linarith only [S.hr])⟩
      have smooth := (S.along probe z hτ).contDiffAt 1
      internal i [smooth]
      refine HasDerivAt.sub ?_ (extend_deriv ..)
      have path : HasDerivAt (fun t => p i (z i) + (t - 1) • v i (z i)) (v i (z i)) (τ i) := by
        apply HasDerivAt.const_add
        simpa using (((hasDerivAt_id' (τ i)).sub_const 1).smul_const (v i (z i)))
      exact (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ path

/-- The band approximation delivered by Taylor expansion and Fourier truncation. -/
lemma approx [CompleteSpace F] (probe : SymbolProbe r u p H b) (d : ℕ) :
    ∃ f : RepresentativeSequence (ℝ → F), (Ev i, Trapezoidal.Band (ladder M J w s d i) (f i)) ∧
      ∀ z : RepresentativeSequence ℝ,
        (fun i => H i (p i (z i)) - f i (z i)) ≼ scalePower (b - d * r) := by
  obtain ⟨c, band, err⟩ := S.taylor hs probe d
  refine ⟨fun i z => series d (c i z) 1, ?_, fun z => ?_⟩
  · internal i
    exact Trapezoidal.Band.sum fun k _ => (band k).smul _
  · simpa using err z 1 (holds_of_all fun _ => Set.right_mem_Icc.mpr zero_le_one)

end Split

/-- For winding base M≥2 subpower and level bound J such that M^J is polynomial,
there's one sparse grid that works for all Lamina with decay exponent β at all
levels j ≤ J against all symbols with rate exponent r. -/
public theorem sparse_grid (hr : 0 < r) (hβ : 0 < β) (hm : Ev i, 2 ≤ M i)
    (hm' : (fun i => (M i : ℝ)) ≼ 1)
    (poly : PolyGrowth fun i => (M i : ℝ) ^ J i) :
    ∃ n, Grid M J r β n := by
  obtain ⟨w, h₁, h₂⟩ := exists_between (show 2 * r / β + r < 2 * r / β + 2 * r by linarith)
  have lev : Levels M J := ⟨hm, poly⟩
  obtain ⟨n, hn, card, hav⟩ := select_grid lev (lt_trans (by positivity) h₁) h₂
  refine ⟨n, hn, card, ?_⟩
  intro E F _ _ _ _ _ _ j u p H b hj hp probe
  obtain ⟨v, S⟩ := hp.split lev hm' hr hβ hj h₁
  apply exact_of_approx hn (S.continuous probe)
  intro c
  obtain ⟨d, hd⟩ := exists_nat_gt ((b - c) / r)
  rw [div_lt_iff₀ hr] at hd
  obtain ⟨s, hs, avoid⟩ := hav d
  obtain ⟨f, band, err⟩ := S.approx hs probe d
  exact ⟨_, f, avoid, band, fun z => (err z).mono_scalePower (by linarith only [hd])⟩

end VorticityPreparation.Quads

end

end OAI.MathematicalPhysics.NavierStokes
