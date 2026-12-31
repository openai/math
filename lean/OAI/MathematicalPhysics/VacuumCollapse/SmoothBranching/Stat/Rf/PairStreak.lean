module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierYoung
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI

/-!
# Shift estimates for pairs

For natural covariance in Rf7 we use entrywise estimates, with Sobolev
costs in the total shift of a pair. These are for the standard calculus;
for the estimates that allow also painted non-standard operators, see
`Weights`.

* Weight `belt` detects frequency above **or** below scale N. Under
  shifts its growth can be controlled by powers of itself and of a
  weight (`skirt`) detecting frequencies above the low scale.
* `Charge` for a pair: after paying for chosen weights on both
  frequencies, bound the entries by an envelope depending only on
  the sum frequency (shift). `Holds` is our rapid estimate for pairs;
  `Carries` is the counterpart for operators, where one can charge
  weights on input to pay for weights on output. The regularity
  index refers to shift.
* To compose them (`link`), we use ordinary Sobolev product rules on
  envelopes, since the shift variable in frequency is adding.
* We get HS and diagonal estimates (`Holds.pair`, `Holds.diag`) as
  well as operator estimates via Schur at a high regularity index.
* All indices together amounts to smooth rapid estimates
  (`of_fast`, `to_fast`). Standard operators can pay all indices.
  `fast_of_std` handles the case where even after rescaling the
  operator remains standard at the adjusted order; this gives
  smooth rapid estimates of a pair.
* Provides `SmoothFastAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Streak
open scoped FilterAll Ultra.Grow

open Micro Ultra
open Freq (N)

/-! ## Weights -/

section

/-- Japanese bracket in the frequency lattice. -/
def span (k : Λ 3) : ℝ := brk (freq k)

theorem span_pos (k : Λ 3) : 0 < span k := brk_pos _

theorem span_lb (k : Λ 3) : 1 ≤ span k := one_le_brk _

theorem span_neg (k : Λ 3) : span (-k) = span k := by rw [span, span, freq_neg, brk_neg]

theorem span_add (k l : Λ 3) : span (k + l) ≤ span k + span l := by
  simp only [span, freq_add]; exact brk_add_le ..

/-- Weight charging distance from scale n. -/
def belt (n : ℝ) (k : Λ 3) : ℝ := max (span k / n) (n / span k)

/-- A slightly lower frequency cutoff scale. -/
def μ (n : ℝ) : ℝ := n ^ (0.9999 : ℝ)

/-- Wrapper for high-frequency decay starting at scale μ. -/
def skirt (n : ℝ) (k : Λ 3) : ℝ := max 1 (span k / μ n)

theorem belt_lb {n : ℝ} (hn : 0 < n) (k) : 1 ≤ belt n k :=
  (le_total n (span k)).elim
    (fun h => ((one_le_div hn).mpr h).trans (le_max_left ..))
    (fun h => ((one_le_div (span_pos k)).mpr h).trans (le_max_right ..))

theorem belt_pos {n : ℝ} (hn : 0 < n) (k) : 0 < belt n k :=
  zero_lt_one.trans_le (belt_lb hn k)

theorem belt_neg (n : ℝ) (k) : belt n (-k) = belt n k := by
  rw [belt, belt, span_neg]

theorem skirt_lb (n : ℝ) (k) : 1 ≤ skirt n k := le_max_left ..

theorem skirt_pos (n : ℝ) (k) : 0 < skirt n k := zero_lt_one.trans_le (skirt_lb ..)

theorem skirt_neg (n : ℝ) (k) : skirt n (-k) = skirt n k := by
  rw [skirt, skirt, span_neg]

/-- Charge both positive and negative normalized powers. -/
def beltWt (n d : ℝ) : Wt (Λ 3) := sw n d ⊔ sw n (-d)

theorem beltWt_apply {n d : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (k : Λ 3) :
    beltWt n d k = belt n k ^ d := by
  have h := (span_pos k).le
  rw [belt, Real.rpow_max (div_nonneg h hn.le) (div_nonneg hn.le h) hd,
    beltWt, Wt.sup_apply, sw_apply hn, sw_apply hn, sob_apply, sob_apply, ← span.eq_1,
    ← Real.div_rpow h hn.le, ← Real.div_rpow h hn.le, Real.rpow_neg (div_nonneg h hn.le),
    ← Real.inv_rpow (div_nonneg h hn.le), inv_div]

theorem beltWt_neg (n d : ℝ) : beltWt n (-d) = beltWt n d := by
  rw [beltWt, beltWt, neg_neg]
  ext
  rw [Wt.sup_apply, Wt.sup_apply, max_comm]

theorem sw_le_beltWt (n d : ℝ) (k) : sw n d k ≤ beltWt n |d| k := by
  have e : beltWt n |d| = beltWt n d := by
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, beltWt_neg]
  rw [e, beltWt, Wt.sup_apply]
  exact le_max_left ..

theorem span_hi {n : ℝ} (hn : 0 < n) (d : ℝ) (k : Λ 3) :
    span k ^ d ≤ n ^ d * belt n k ^ |d| := by
  rw [← div_le_iff₀' (Real.rpow_pos_of_pos hn d), ← beltWt_apply hn (abs_nonneg d)]
  have h := sw_le_beltWt n d k
  rw [sw_apply hn, sob_apply] at h
  exact h

theorem span_lo {n : ℝ} (hn : 0 < n) (d : ℝ) (k : Λ 3) :
    n ^ d ≤ span k ^ d * belt n k ^ |d| := by
  have h := span_hi hn (-d) k
  rw [abs_neg, ← div_le_iff₀' (Real.rpow_pos_of_pos hn _), Real.rpow_neg (span_pos k).le,
    Real.rpow_neg hn.le, inv_div_inv] at h
  exact (div_le_iff₀' (Real.rpow_pos_of_pos (span_pos k) _)).mp h

theorem bw_le_beltWt {n d : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (k : Λ 3) :
    bw n d k ≤ beltWt n d k := by
  rw [bw_apply' hn hd, beltWt_apply hn hd]
  exact Real.rpow_le_rpow ((le_max_left ..).trans' zero_le_one)
    (max_le (belt_lb hn _) (le_max_left ..)) hd

theorem span_ge (k : Hy (Λ 3)) : Ev (1 ≤ span k) := .of_forall (span_lb _)

theorem span_positive (k : Hy (Λ 3)) : Ev (0 < span k) := .of_forall (span_pos _)

variable [Freq]

theorem belt_ge (k : Hy (Λ 3)) : Ev (1 ≤ belt N k) :=
  Freq.huge.pos.mono fun h => belt_lb h _

theorem belt_positive (k : Hy (Λ 3)) : Ev (0 < belt N k) :=
  Freq.huge.pos.mono fun h => belt_pos h _

theorem skirt_ge (k : Hy (Λ 3)) : Ev (1 ≤ skirt N k) := .of_forall (skirt_lb ..)

theorem skirt_positive (k : Hy (Λ 3)) : Ev (0 < skirt N k) := .of_forall (skirt_pos ..)

theorem μpos : Ev (0 < μ N) := Freq.huge.pos.mono fun h => Real.rpow_pos_of_pos h _

theorem μge : Ev (1 ≤ μ N) := Freq.huge.one_lt.mono fun h => Real.one_le_rpow h.le (by norm_num)

omit [Freq] in
theorem same_max_add {x y : Hy ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y)) :
    max x y ≐ x + y := by
  constructor
  · exact .of_le (hx.mono fun h => h.le.trans (le_max_left ..))
      (filter_all _i => max_le (le_add_of_nonneg_right (¡hy).le) (le_add_of_nonneg_left (¡hx).le))
  · exact (.add (.of_le (hx.mono le_of_lt) (.of_forall (le_max_left ..)))
      (.of_le (hy.mono le_of_lt) (.of_forall (le_max_right ..))))

theorem belt_same (k : Hy (Λ 3)) : belt N k ≐ span k / N + N / span k :=
  same_max_add
    (Freq.huge.pos.mono fun h => div_pos (span_pos _) h)
    (Freq.huge.pos.mono fun h => div_pos h (span_pos _))

theorem skirt_same (k : Hy (Λ 3)) : skirt N k ≐ 1 + span k / N ^ (0.9999 : ℝ) :=
  same_max_add (.of_forall zero_lt_one)
    (μpos.mono fun h => div_pos (span_pos _) h)

/-- Weight comparison under shifts. For example if both frequencies are
small (below the low scale) this works even for a shift that drops the
frequency all the way to zero, by the large exponent. -/
theorem belt_shift {k k' l : Hy (Λ 3)}
    (h : span (k' - k) ≲ span l) :
    belt N k' ≲ (belt N k * skirt N l) ^ (10000 : ℝ) := by
  have f : span k' ≲ span k + span (k' - k) :=
    .of_le ((span_positive k').mono le_of_lt) (.of_forall (by
      intro
      nth_rw 1 [← add_sub_cancel k k']; exact span_add ..))
  have g : span k ≲ span k' + span (k' - k) :=
    .of_le ((span_positive k).mono le_of_lt) (.of_forall (by
      intro
      rw [← span_neg (k' - k), neg_sub]
      nth_rw 1 [← add_sub_cancel k' k]; exact span_add ..))

  ugrow [h, f, g, belt_same k, belt_same k', skirt_same l, span_ge k, span_ge k', span_ge l,
    span_positive (k' - k), Freq.huge.one_lt, belt_positive k, skirt_positive l]

theorem belt_shift_pow {k k' l : Hy (Λ 3)}
    (h : span (k' - k) ≲ span l) {d : ℝ} (hd : 0 ≤ d) :
    belt N k' ^ d ≲ belt N k ^ (10000 * d) * skirt N l ^ (10000 * d) := by
  have f : belt N k' ≲[Budget.base] (belt N k * skirt N l) ^ (10000 : ℝ) := by
    ugrow [belt_shift h]
  have p := f.rpow (powers_zero _) (.const d) (.of_forall hd)
    (Freq.huge.pos.mono fun h => Real.rpow_nonneg (mul_pos (belt_pos h _) (skirt_pos ..)).le _)
  have eq : Ev (((belt N k * skirt N l) ^ (10000 : ℝ)) ^ d =
      belt N k ^ (10000 * d) * skirt N l ^ (10000 * d)) := by
    filter_upwards [belt_positive k, skirt_positive l] with _ x y
    rw [← Real.rpow_mul (mul_pos x y).le, Real.mul_rpow x.le y.le]
  ugrow [p, eq]

end

/-! ## Positive envelopes -/

theorem series_dom {I : Type}
    {f : Hy (I → ℂ)} {g : Hy (I → ℝ)}
    {x : Hy ℂ} {y d C : Hy ℝ}
    (hf : Ev (HasSum f x)) (hg : Ev (HasSum g y)) (hp : Ev (∀ i, 0 ≤ g i))
    (h : ∀ i : Hy I, d * ‖f i‖ ≲[sharp] C * g i) :
    d * ‖x‖ ≲[sharp] C * y := by
  obtain ⟨A, hA, _, ha⟩ := Testable.uniformOn_mul
    (fun _ => True) (fun i => |d| * ‖f i‖) g C (R := sharp.Bound)
    (fun i _ => by fgrow [h i]) (hp.mono fun p i _ => p i)
  refine Budget.Bound.trans (.of_abs_le ?_) ((hA.mul .rfl).abs)
  filter_upwards [hf, hg, ha] with _ hf' hg' ha'
  rw [abs_abs, abs_mul d, abs_norm]
  refine le_trans ?_ (le_abs_self _)
  apply le_of_tendsto_of_tendsto' (hf'.norm.const_mul _) (hg'.const_mul _)
  intro s
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ha' i trivial

abbrev Mass (s : ℝ) (x : Hy (Arr (Λ 3))) (C : Hy ℝ) : Prop :=
  OBall sharp (sob s) x C

def positive (x : Arr (Λ 3)) : Arr (Λ 3) := fun k => ↑‖x k‖

/-- Convolution of absolute envelopes. -/
def mix (x y : Arr (Λ 3)) : Arr (Λ 3) :=
  convOp (positive x) (positive y)

section

variable {x y : Hy (Arr (Λ 3))} {s t u : ℝ} {C D : Hy ℝ}

theorem mass_positive (hx : Mass s x C) : Mass s (positive x) C :=
  hx.dom fun _ => by
    simp only [positive, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact .rfl

theorem conv_bd (h : SobProd 3 s t u) (hx : Mass s x C) :
    OBd sharp (sob t) (sob u) (convOp x) C := by
  obtain ⟨a, _, ha⟩ := h.bd_convOp
  obtain ⟨_, hx, hb⟩ := hx
  exact ⟨_, hx.mono ha, by fgrow [hb]⟩

variable (h : SobProd 3 s t u) (hx : Mass s x C) (hy : Mass t y D)
include h hx hy

theorem mix_mass : Mass u (mix x y) (C * D) :=
  (conv_bd h (mass_positive hx)).ap (mass_positive hy)

theorem mix_sum (d : Hy (Λ 3)) :
    Ev (HasSum (fun k => ‖x (d - k)‖ * ‖y k‖) (mix x y d).re) := by
  filter_upwards [(conv_bd h (mass_positive hx)).maps, (mass_positive hy).fits]
    with _ hm hf
  simpa only [mat_convOp, positive, ← Complex.ofReal_mul, Complex.ofReal_re, mix] using
    Complex.hasSum_re (hm.hasSum hf d)

theorem mix_dom {f : Hy (Λ 3 → ℂ)} {m : Hy ℂ} {d : Hy (Λ 3)} {w A : Hy ℝ}
    (hf : Ev (HasSum f m))
    (hb : ∀ k : Hy (Λ 3), w * ‖f k‖ ≲[sharp] A * (‖x (d-k)‖ * ‖y k‖)) :
    w * ‖m‖ ≲[sharp] A * ‖mix x y d‖ :=
  (series_dom hf (mix_sum h hx hy d) (.of_forall fun _ => by positivity) hb).trans
    (.mul .rfl (.of_abs_le (.of_forall (by intro; rw [abs_norm]; exact Complex.abs_re_le_norm _))))

end

/-! ## Charge calculus -/

variable {I J K : Type}

/-- Maps regular data to regular data. -/
def Regular (A : Hy (FOp 3 I J)) : Prop :=
  ∀ d : ℝ, ∃ e : ℝ, Ev (Maps (vsob e) (vsob d) A)

variable [Freq]

/-- Entry bound using a shift majorant of Sobolev order `s`. -/
def Charge (s d e : ℝ) (T : Hy (FPair I J)) (C : Hy ℝ) : Prop :=
  ∃ m : Hy (Arr (Λ 3)), Mass s m C ∧
    ∀ i : Hy (Port I), ∀ j : Hy (Port J),
      belt N i.1 ^ d * belt N j.1 ^ e * ‖T (i,j)‖ ≲[sharp] ‖m (i.1+j.1)‖

/-- Rapid bound with shift majorants. -/
def Holds (s : ℝ) (T : Hy (FPair I J)) (C : Hy ℝ) : Prop :=
  ∀ d e : ℝ, Charge s d e T C

/-- Operator bound with shift majorants; we can produce arbitrary output
decay (away from scale N) by paying for enough input decay. -/
structure Carries (s : ℝ) (A : Hy (FOp 3 I J)) (C : Hy ℝ) : Prop where
  reg : Regular A
  entry : ∀ d : ℝ, ∃ e : ℝ, Charge s d e (toPair A) C

variable {T S : Hy (FPair I J)} {C D : Hy ℝ}
  {s t u d e : ℝ}

namespace Charge

theorem trans (h : Charge s d e T C) (hc : C ≲[sharp] D) :
    Charge s d e T D := by
  obtain ⟨_, hm, hb⟩ := h
  exact ⟨_, hm.trans hc, hb⟩

theorem lower (h : Charge s d e T C) (ht : t ≤ s) :
    Charge t d e T C := by
  obtain ⟨_, hm, hb⟩ := h
  exact ⟨_, hm.sob_mono (.of_forall ht), hb⟩

theorem right (h : Charge s d e T C) {f : ℝ} (hf : f ≤ e) :
    Charge s d f T C := by
  obtain ⟨_, hm, hb⟩ := h
  refine ⟨_, hm, fun i j => Budget.Bound.trans (.mul (.mul .rfl ?_) .rfl) (hb i j)⟩
  exact .of_le ((belt_positive j.1).mono fun g => Real.rpow_nonneg g.le _)
    ((belt_ge j.1).mono fun g => Real.rpow_le_rpow_of_exponent_le g hf)

theorem congr (h : Charge s d e T C) (he : Ev (T = S)) :
    Charge s d e S C := by
  obtain ⟨_, hm, hb⟩ := h
  exact ⟨_, hm, fun i j =>
    Budget.Bound.trans (.of_ev_eq (he.mono fun g => by beta_reduce; rw [g])) (hb i j)⟩

theorem zero : Charge s d e (0 : Hy (FPair I J)) C := by
  refine ⟨0, RBall.zero, fun _ _ => ?_⟩
  simp only [Pi.zero_apply, norm_zero, mul_zero]
  exact .rfl

theorem mk_mul {m : Hy (Arr (Λ 3))}
    (hm : Mass s m C)
    (hb : ∀ i : Hy (Port I), ∀ j : Hy (Port J),
      belt N i.1 ^ d * belt N j.1 ^ e * ‖T (i,j)‖ ≲[sharp] D * ‖m (i.1+j.1)‖) :
    Charge s d e T (D * C) := by
  refine ⟨D • m, hm.rsmul .rfl, fun i j => ?_⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact (hb i j).trans (.mul (by fgrow []) .rfl)

theorem smul (h : Charge s d e T C) {a : Hy ℂ} (ha : ‖a‖ ≲[sharp] D) :
    Charge s d e (a • T) (D * C) := by
  obtain ⟨_, hm, hb⟩ := h
  refine mk_mul hm fun i j => ?_
  simp only [Pi.smul_apply, norm_smul]
  exact .trans (.of_ev_eq (.of_forall (mul_left_comm ..))) (ha.mul (hb i j))

theorem swap (h : Charge s d e T C) :
    Charge s e d (swapPair T) C := by
  obtain ⟨_, hm, hb⟩ := h
  refine ⟨_, hm, fun i j =>
    .trans (.mul (.of_ev_eq (.of_forall (mul_comm ..))) .rfl)
      ((hb j i).trans (.of_ev_eq (.of_forall ?_)))⟩
  intro; rw [add_comm]

end Charge

omit [Freq] in
theorem weighted_sum {f : Hy (I → ℂ)} {r : Finset I}
    (h : ∀ i ∈ r, D * ‖f i‖ ≲[sharp] C) :
    D * ‖∑ i ∈ r, f i‖ ≲[sharp] C := by
  classical
  induction r using Finset.induction with
  | empty => simp only [Finset.sum_empty, norm_zero, mul_zero]; exact .zero
  | @insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    have ha := (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simp only [← mul_add] at ha
    exact .trans (.mul .rfl (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))) ha

theorem belt_inv (k : Hy (Λ 3)) (d : ℝ) :
    Ev (belt N k ^ (-d) = (belt N k ^ d)⁻¹ ∧ 0 < belt N k ^ d) :=
  (belt_positive k).mono fun g => ⟨Real.rpow_neg g.le _, Real.rpow_pos_of_pos g _⟩

/-- Compose charges: pay equal and opposite weights on the linked slot. -/
theorem link [Fintype I] {A : Hy (FOp 3 I K)} {r : ℝ}
    (ha : Charge s d r (toPair A) C) (hA : Regular A)
    (hb : Charge t (-r) e T D)
    (hT : ∀ v : ℝ, ∀ j : Hy (Port J), Ev (Fits (vsob v) (fun i => T (i,j))))
    (hs : SobProd 3 s t u) :
    Charge u d e (onFst (Port J) A T) (C * D) := by
  obtain ⟨m, hm, hma⟩ := ha
  obtain ⟨n, hn, hnb⟩ := hb
  obtain ⟨v, hv⟩ := hA 0
  refine ⟨_, mix_mass hs hm hn, fun i j => ?_⟩
  let f : Hy (Λ 3 → I → ℂ) := fun k l => mat A i (k,l) * T ((k,l),j)
  have hf : Ev (HasSum (fun k => ∑ l, f (k-j.1) l) (onFst (Port J) A T (i,j))) := by
    filter_upwards [hv, hT v j] with _ hv' ht'
    exact without_expected_type (Equiv.subRight j.1).hasSum_iff.mpr ((hv'.hasSum ht' i).prod_fiberwise
      (g := fun k => ∑ l, f k l) (fun _ => hasSum_fintype _))
  refine (mix_dom (A := 1) hs hm hn hf ?_).trans (.of_ev_eq (.of_forall (one_mul _)))
  intro k
  refine weighted_sum (f := f (k-j.1)) fun l _ => ?_
  have h₁ := hma i (-(k-j.1),l)
  have h₂ := hnb (k-j.1,l) j
  simp only [toPair_apply, revFreq, neg_neg, belt_neg] at h₁
  simp only [neg_sub, ← add_sub_assoc] at h₁
  simp only [sub_add_cancel] at h₂
  simp only [f, norm_mul]
  fgrow [h₁, h₂, belt_inv (k-j.1) r]

/-! ## HS and diagonal -/

theorem bw_hi (k : Hy (Λ 3)) : bw N 2 k ≲ belt N k ^ (2:ℝ) :=
  .of_le (.of_forall (Wt.nonneg ..)) (Freq.huge.pos.mono fun g => by
    rw [← beltWt_apply g (by norm_num)]; exact bw_le_beltWt g (by norm_num) _)

theorem belt_hi (k : Hy (Λ 3)) (d : ℝ) :
    span k ^ d ≲ N ^ d * belt N k ^ |d| :=
  .of_le (.of_forall (Real.rpow_nonneg (span_pos _).le _))
    (Freq.huge.pos.mono fun g => span_hi g ..)

theorem belt_split (k : Hy (Λ 3)) (d e : ℝ) :
    Ev (belt N k ^ (d+e) = belt N k ^ d * belt N k ^ e) :=
  (belt_positive k).mono fun g => Real.rpow_add g ..

section

variable [Fintype I] [Fintype J]

/-- HS from shift estimates. Spending an extra two powers in the first
frequency, we can majorize with a tensor envelope depending on that
frequency and the total shift separately. Summing out the first frequency
costs the square root of volume. -/
theorem Charge.hs (h : Charge s (d+2) e T C) {w : Hy (Wt (Port I × Port J))}
    (hw : ∀ i : Hy (Port I), ∀ j : Hy (Port J),
      w (i,j) ≲ D * (belt N i.1 ^ d * belt N j.1 ^ e) * span (i.1+j.1) ^ s) :
    OBall sharp w T (D * (bern N * C)) := by
  obtain ⟨m, hm, hb⟩ := h
  let f : Port I × Port J → Port I × Port J := fun x => (x.1, x.1.1 + x.2.1, x.2.2)
  have hf : Ev (Function.Injective f) :=
    .of_forall (fun [_] => Function.LeftInverse.injective
      (g := fun x => (x.1, x.2.1 - x.1.1, x.2.2)) (by intro; simp only [f, add_sub_cancel_left]))
  have hm' : OBall sharp (sob s).fiber (fun i : Port J => m i.1) C :=
    .of_pr (fun _ => hm)
  refine (((oBall_bw_fiber Freq.huge.pos).outer hm').reindex hf).dom_mul ?_
  intro i
  simp only [reindexOp_apply, outer_apply, Pi.one_apply, one_mul, Wt.pull_apply, Wt.prod_apply,
    Wt.inv_apply, Wt.fiber_apply, f, sob_apply, ← span.eq_1]
  have p : Ev (0 < bw N 2 i.1.1) := .of_forall (Wt.pos ..)
  fgrow [p, hb i.1 i.2, hw i.1 i.2, belt_split i.1.1 d 2, bw_hi i.1.1]

theorem Holds.diag (h : Holds s T C) :
    OBall sharp (vsob s) (pairDiag N T) C := by
  refine diag_weighted (((h (2+2) 0).hs (D := 1) ?_).trans (.of_ev_eq (.of_forall (one_mul _))))
  intro i j
  simp only [Wt.mul_apply, Wt.pull_apply, Wt.fiber_apply, sob_apply,
    Real.rpow_zero, mul_one, one_mul]
  exact (bw_hi i.1).mul .rfl

theorem Holds.pair (h : Holds s T C) (hs : 0 ≤ s) :
    PairCost sharp T C := by
  intro d e
  refine ((h (|d|+2) |e|).hs (D := N ^ (d+e)) ?_).trans (by fgrow [])
  intro i j
  have hp : Ev (1 ≤ span (i.1+j.1) ^ s) := .of_forall (Real.one_le_rpow (span_lb _) hs)
  simp only [pairSob, Wt.mul_apply, Wt.pull_apply, Wt.fiber_apply, sob_apply, ← span.eq_1]
  fgrow [hp, belt_hi i.1 d, belt_hi j.1 e, Freq.huge.pos]

end

/-- Raising shift regularity by one costs N; we already have rapid decay
away from scale N. -/
theorem Holds.bump (h : Holds s T C) : Holds (s+1) T (N*C) := by
  intro d e
  obtain ⟨m, hm, hb⟩ := h (d+1) (e+1)
  have ha : Mass (s+1) (weightOp (sob (-1)) m) C := by
    apply rBall_weightOp_iff.mpr
    simp only [← sob_add, add_neg_cancel_right]
    exact hm
  refine Charge.mk_mul ha fun i j => ?_
  have g (k : Hy (Λ 3)) : span k ≲ N * belt N k := by
    simpa only [abs_one, Real.rpow_one] using belt_hi k 1
  have hs : Ev (span (i.1+j.1) ≤ span i.1 + span j.1) := .of_forall (span_add ..)
  simp only [weightOp_apply, norm_mul, Complex.norm_real, sob_apply, ← span.eq_1]
  ugrow [hb i j, g i.1, g j.1, hs, span_positive (i.1+j.1), span_positive i.1, span_positive j.1,
    belt_split i.1 d 1, belt_split j.1 e 1, belt_ge i.1, belt_ge j.1]

theorem col_pair (h : PairCost sharp T C)
    (v : ℝ) :
    Ev (∀ j, Fits (vsob v) (fun i => T (i,j))) := by
  have hf := h v 0
  have he : pairSob (I := I) (J := J) v 0 = (vsob v).fiber := by
    ext; simp only [pairSob, Wt.mul_apply, Wt.pull_apply, Wt.fiber_apply,
      sob_zero, Wt.one_apply, mul_one]
  simp only [he] at hf
  exact hf.fits.mono fun h j => h.pr j

theorem Holds.col [Fintype I] [Fintype J] (h : Holds s T C)
    (v : ℝ) (j : Hy (Port J)) :
    Ev (Fits (vsob v) (fun i => T (i,j))) := by
  have up (n : ℕ) : ∃ D : Hy ℝ, Holds (s+n) T D := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]; exact ⟨_, h⟩
    | succ n ih =>
      obtain ⟨_, g⟩ := ih
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨_, g.bump⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-s)
  obtain ⟨_, g⟩ := up n
  exact (col_pair (g.pair (neg_le_iff_add_nonneg'.mp hn)) v).mono (· j)

/-! ## Calculus of shift estimates -/

variable {A B : Hy (FOp 3 I K)} {R : Hy (FOp 3 J K)} {P : Hy (FOp 3 I J)}

namespace Regular

omit [Freq]

theorem add (ha : Regular A) (hb : Regular B) : Regular (A+B) := by
  intro d
  obtain ⟨e, he⟩ := ha d
  obtain ⟨f, hf⟩ := hb d
  exact ⟨max e f, filter_all _i =>
    ((¡he).wmono (vsob_mono (le_max_left ..)) le_rfl).add
      ((¡hf).wmono (vsob_mono (le_max_right ..)) le_rfl)⟩

theorem smul (ha : Regular A) (a : Hy ℂ) : Regular (a • A) :=
  fun d => let ⟨_, h⟩ := ha d; ⟨_, h.mono fun g => g.smul _⟩

theorem congr (ha : Regular A) (he : Ev (A = B)) : Regular B :=
  fun d => let ⟨v, h⟩ := ha d; ⟨v, filter_all _i => by beta_reduce; exact ¡he ▸ ¡h⟩

theorem comp (hr : Regular R) (hp : Regular P) : Regular (R ∘ₗ P) :=
  fun d => let ⟨e, h⟩ := hr d; let ⟨_, g⟩ := hp e; ⟨_, filter_all _i => (¡h).comp ¡g⟩

end Regular

namespace Holds

theorem lower (h : Holds s T C) (ht : t ≤ s) : Holds t T C :=
  fun d e => (h d e).lower ht

theorem smul (h : Holds s T C) {a : Hy ℂ} (ha : ‖a‖ ≲[sharp] D) :
    Holds s (a • T) (D * C) :=
  fun d e => (h d e).smul ha

theorem smul_const (h : Holds s T C) (a : ℂ) :
    Holds s (a • T) C := by
  simpa only [one_mul] using h.smul (a := a) (.const _)

theorem neg (h : Holds s T C) : Holds s (-T) C := by
  simpa only [neg_one_smul] using h.smul_const (-1)

theorem swap (h : Holds s T C) : Holds s (swapPair T) C :=
  fun d e => (h e d).swap

theorem left [Fintype I] [Fintype J] (h : Holds t T D)
    (ha : Carries s A C) (hs : SobProd 3 s t u) :
    Holds u (onFst (Port J) A T) (C * D) :=
  fun d e => let ⟨_, hb⟩ := ha.entry d; link hb ha.reg (h _ e) h.col hs

end Holds

/-! ## Schur estimates

When shift regularity exceeds half the dimension, a shift envelope
gives a Schur kernel. Thus `Holds` gives operator bounds (`Holds.pairOp`).
And `Carries` then allows acting even on pairs with just rapid HS
estimates (`Carries.leftHS`).
-/

/-- The algebra threshold we use. -/
abbrev high : ℝ := 1.505

section

variable [Fintype I] [Fintype J]

omit [Freq] in
theorem schur_sub {m : Hy (Arr (Λ 3))} (hm : Mass high m C) :
    OSchur sharp (fun (i : Port I) (j : Port J) => ‖m (i.1 - j.1)‖) C := by
  have hs : SobProd 3 high 0 0 := .inl (by norm_num [high])
  have hb := conv_bd hs (mass_positive hm)
  rw [sob_zero] at hb
  have hB : OBd sharp 1 1
      (block (fun (_ : I) (_ : J) => convOp (positive m))) C :=
    rBd_block_iff.mpr (fun _ _ => hb)
  refine rSchur_iff.mpr (hB.congr_mat (.of_forall fun [_] => (produces_liftK _).byRows) (.of_forall ?_))
  rintro _ ⟨_,_⟩ ⟨_,_⟩
  rw [mat_block, mat_convOp, mat_liftK, abs_norm]
  rfl

omit [Freq] in
theorem schur_add {m : Hy (Arr (Λ 3))} (hm : Mass high m C) :
    OSchur sharp (fun (i : Port I) (j : Port J) => ‖m (i.1 + j.1)‖) C := by
  have hr : Function.Injective (revFreq (I := J)) :=
    Function.LeftInverse.injective (g := revFreq) fun _ => by simp only [revFreq, neg_neg]
  simpa only [id, revFreq, sub_neg_eq_add] using
    (schur_sub (I := I) hm).reindex (.of_forall fun [_] => hr)
      (.of_forall fun [_] => Function.injective_id)

theorem Holds.pairOp (h : Holds high T C) : PairOpCost sharp T C := by
  intro d e
  obtain ⟨_, hm, hb⟩ := h |d| |e|
  refine (RTestBd.of_schur_mul (schur_add hm) ?_).bd (.of_forall ?_)
  · intro i j
    simp only [mat_asOp, Wt.inv_apply, vsob_apply, sob_apply, ← span.eq_1]
    fgrow [hb i j, belt_hi i.1 d, belt_hi j.1 e, Freq.huge.pos]
  · intro _
    rw [asOp_def]
    exact (produces_liftK _).byRows

theorem Carries.bd (h : Carries high P C) (d : ℝ) :
    ∃ e : ℝ, OBd sharp (beltWt N e).fiber (vsob d) (liftK (mat P)) (N ^ d * C) := by
  obtain ⟨e, he⟩ := h.entry |d|
  obtain ⟨_, hm, hb⟩ := he.right (neg_abs_le e)
  refine ⟨|e|, rBd_liftK_iff.mpr (RTestBd.of_schur_mul (schur_sub hm) ?_)⟩
  intro j i
  have ha := hb j (revFreq i)
  simp only [toPair_apply, revFreq, neg_neg, belt_neg, ← sub_eq_add_neg] at ha
  simp only [sob_apply, ← span.eq_1, Wt.fiber_apply]
  have hw : Ev (beltWt N |e| i.1 = belt N i.1 ^ |e|) :=
    Freq.huge.pos.mono fun g => beltWt_apply g (abs_nonneg _) _
  fgrow [ha, belt_hi j.1 d, belt_inv i.1 |e|, hw]

end

theorem Regular.via_lift (h : Regular A) (ht : PairCost sharp T D) :
    Ev (onFst (Port J) (liftK (mat A)) T = onFst (Port J) A T) := by
  obtain ⟨v, hv⟩ := h 0
  filter_upwards [hv, col_pair ht v] with _ ha ht
  funext ⟨k,j⟩
  exact produces_liftK _ _ _ _ (ha.hasSum (ht j) k)

theorem Carries.leftHS [Fintype I] [Fintype K]
    (h : Carries high A C) (ht : PairCost sharp T D) :
    PairCost sharp (onFst (Port J) A T) (C * D) := by
  have he := h.reg.via_lift ht
  intro d e
  obtain ⟨f, hf⟩ := h.bd d
  have ht' : OBall sharp ((beltWt N f).fiber.prod (sw N e).fiber) T (bern N * D) :=
    without_expected_type rBall_sup_left (pair_sw ht f e) (pair_sw ht (-f) e)
  refine ((((hf.onFst (sw N e).fiber).ap ht').congr he).wmono_mul (c := N ^ e) ?_).trans ?_
  · intro i
    refine .of_ev_eq (Freq.huge.pos.mono fun g => ?_)
    simp only [pairSob, Wt.mul_apply, Wt.pull_apply, Wt.fiber_apply,
      sw_apply g]
    rw [← mul_div_assoc _ _ _, mul_div_cancel₀ _ (Real.rpow_pos_of_pos g _).ne']
  · fgrow [Freq.huge.pos]

/-! ## Fast shifts -/

/-- Simple mass envelope, with decay costing two powers for summability. -/
def tail (s : ℝ) : Arr (Λ 3) :=
  fun k => ↑(span k ^ (-2-s))

omit [Freq] in
theorem tail_norm (s : ℝ) (k : Λ 3) : ‖tail s k‖ = span k ^ (-2-s) := by
  rw [tail, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (span_pos k).le _)]

omit [Freq] in
theorem tail_mass (s : ℝ) : Mass s (tail s) 1 := by
  have h : Ball (sob s) (tail s) (Real.sqrt (radialC 3 (-2 + -2))) := by
    refine ⟨Real.sqrt_nonneg _, fun p => ?_⟩
    rw [Real.sq_sqrt (radialC_nonneg ..)]
    refine Eq.trans_le (Finset.sum_congr rfl ?_) (sum_sob_sq_le (by norm_num) p)
    intro k _
    rw [sob_apply, sob_apply, tail_norm, ← span, ← Real.rpow_add (span_pos k),
      add_sub_cancel]
  exact ⟨_, .of_forall h, .const _⟩

theorem Charge.of_decay
    (h : ∀ i : Hy (Port I), ∀ j : Hy (Port J),
      belt N i.1 ^ d * belt N j.1 ^ e * ‖T (i,j)‖ ≲[sharp]
        C * span (i.1+j.1) ^ (-2-s)) :
    Charge s d e T C := by
  refine (Charge.mk_mul (D := C) (tail_mass s) ?_).trans (.of_ev_eq (.of_forall (mul_one _)))
  intro i j
  simp only [tail_norm]
  exact h i j

theorem belt_choice (k : Hy (Λ 3)) (d : ℝ) :
    ∃ a : ℝ, |a| = |d| ∧ Ev (belt N k ^ d * (span k / N) ^ a = 1) := by
  by_cases h : Ev (N / span k ≤ span k / N)
  · refine ⟨-d, abs_neg _, ?_⟩
    filter_upwards [Freq.huge.pos, h] with _ hn h
    rw [belt, max_eq_left h, ← Real.rpow_add (div_pos (span_pos _) hn),
      add_neg_cancel, Real.rpow_zero]
  · refine ⟨d, rfl, ?_⟩
    filter_upwards [Freq.huge.pos, ev_not.mpr h] with _ hn h
    have hp := span_pos k
    rw [belt, max_eq_right (le_of_not_ge h),
      ← Real.mul_rpow (div_pos hn hp).le (div_pos hp hn).le,
      div_mul_div_cancel₀ hp.ne', div_self hn.ne', Real.one_rpow]

theorem fast_entry (h : SmoothFast T C)
    (d e z : ℝ) (i : Hy (Port I)) (j : Hy (Port J)) :
    belt N i.1 ^ d * belt N j.1 ^ e * ‖T (i,j)‖ ≲[sharp]
      C * span (i.1+j.1) ^ z := by
  obtain ⟨a, _, ha⟩ := belt_choice i.1 d
  obtain ⟨b, _, hb⟩ := belt_choice j.1 e
  have hm := h a b z i j
  simp only [← span.eq_1] at hm
  fgrow [hm, ha, hb]

theorem of_fast (h : SmoothFast T C) (s : ℝ) : Holds s T C :=
  fun d e => .of_decay (fast_entry h d e _)

theorem belt_lo (k : Hy (Λ 3)) (d : ℝ) :
    1 ≲ (span k / N)^d * belt N k ^ |d| := by
  refine .of_le (.of_forall zero_le_one) (Freq.huge.pos.mono fun hn => ?_)
  rw [Real.div_rpow (span_pos k).le hn.le, div_mul_eq_mul_div,
    one_le_div (Real.rpow_pos_of_pos hn _)]
  exact span_lo hn d k

theorem to_fast (h : ∀ s : ℝ, Holds s T C) : SmoothFast T C := by
  intro d e s i j
  obtain ⟨_, hm, hb⟩ := h (-s) |d| |e|
  have hc := hm.coord (i.1+j.1)
  simp only [sob_apply, ← span.eq_1] at hc ⊢
  fgrow [hb i j, hc, belt_lo i.1 d, belt_lo j.1 e, span_positive (i.1+j.1)]

/-! ## Standard operators -/

theorem ratio_compare (k l : Hy (Λ 3)) (a : ℝ) :
    (span l / N)^a ≲[sharp] (span k / N)^a * span (k+l)^|a| := by
  have h : span l ^ a ≲[sharp] span (l+k) ^ |a| * span k ^ a := by
    simpa only [sob_apply, sub_neg_eq_add, ← span.eq_1, span_neg] using
      sob_peetre_budget (b := sharp) a l (-k)
  have f (m : Hy (Λ 3)) : Ev ((span m / N)^a = span m ^ a / N ^ a) :=
    Freq.huge.pos.mono fun g => Real.div_rpow (span_pos m).le g.le _
  have e : Ev (span (l+k)^|a| = span (k+l)^|a|) := .of_forall (by intro; rw [add_comm])
  fgrow [h, f k, f l, e]

theorem belt_peetre (k l : Hy (Λ 3)) (d : ℝ) :
    belt N k ^ d ≲[sharp] belt N l ^ |d| * span (k+l) ^ |d| := by
  obtain ⟨a, ha, h⟩ := belt_choice k d
  rw [← ha]
  fgrow [ratio_compare k l a, belt_lo l a, h]

section

variable [QTAPI] [Fintype I] [Fintype J] {m : ℝ}

omit [Freq] in
theorem decay (h : StdOp sharp m P)
    (j : Hy (Port J)) (i : Hy (Port I)) (a : ℝ) :
    ‖toPair P (j,i)‖ * span (j.1+i.1)^a ≲[sharp] span i.1 ^ m := by
  have hm := h.mat_decay j (revFreq i) a
  simp only [toPair_apply, vsob_apply, sob_apply, revFreq, sub_neg_eq_add,
    ← span.eq_1, span_neg] at hm ⊢
  exact hm

theorem entry_std (h : StdOp sharp m P)
    (d z : ℝ) (j : Hy (Port J)) (i : Hy (Port I)) :
    belt N j.1 ^ d * belt N i.1 ^ (-(|d|+|m|)) * ‖toPair P (j,i)‖ ≲[sharp]
      N ^ m * span (j.1+i.1)^z := by
  fgrow [decay h j i (|d|-z), belt_peetre j.1 i.1 d, belt_hi i.1 m,
    belt_inv i.1 (|d|+|m|), belt_split i.1 |d| |m|, span_positive (j.1+i.1)]

theorem of_std (h : StdOp sharp m P) (s : ℝ) : Carries s P (N ^ m) where
  reg d := by
    obtain ⟨_, _, hb⟩ := h.ord d
    exact ⟨_, hb.mono fun g => g.maps⟩
  entry d := ⟨_, .of_decay (entry_std h d _)⟩

/-- Standard order after all rescalings implies rapid pair decay. -/
theorem fast_of_std (m : ℝ)
    (h : ∀ s : ℝ, StdOp sharp (m+s) ((↑(N^s : ℝ) : ℂ) • P)) :
    SmoothFast (toPair P) (N ^ m) := by
  intro d e z j i
  simp only [← span.eq_1]
  have h' := decay (h (d+e-m)) j i (|d|-z)
  simp only [map_smul, Pi.smul_apply, norm_smul, Complex.norm_real, add_sub_cancel] at h'
  have f (b : ℝ) : Ev ((span i.1 / N)^b = span i.1 ^ b / N ^ b) :=
    Freq.huge.pos.mono fun g => Real.div_rpow (span_pos i.1).le g.le _
  fgrow [h', ratio_compare j.1 i.1 d, f d, f e, span_positive (j.1+i.1),
    span_positive i.1, Freq.huge.pos]

end

/-! ### With cutoff gain

In `Carries`, arbitrary savings if the operator output avoids the N scale.
Used for removing cutoff and gate.
-/

theorem carries_gap (h : Carries s P 1)
    (hzero : ∀ i : Hy (Port J), Ev (belt N i.1 ≤ N ^ (0.00001:ℝ)) →
      Ev (∀ x, P x i = 0))
    (r : ℝ) : Carries s P (N ^ r) := by
  let g : ℝ := |r| / 0.00001
  have hg : 0 ≤ g := div_nonneg (abs_nonneg _) (by norm_num)
  refine ⟨h.reg, fun d => ?_⟩
  obtain ⟨e, m, hm, hb⟩ := h.entry (d+g)
  refine ⟨e, (Charge.mk_mul (D := N ^ r) hm ?_).trans (.of_ev_eq (.of_forall (mul_one _)))⟩
  intro i j
  by_cases hl : Ev (belt N i.1 ≤ N ^ (0.00001:ℝ))
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [hzero i hl] with _ h
    simp only [toPair_apply, mat, h, norm_zero, mul_zero]
  · have ha : Ev (1 ≤ N ^ r * belt N i.1 ^ g) := by
      filter_upwards [ev_not.mpr hl, Freq.huge.one_lt] with _ hi hn
      have hp := zero_lt_one.trans hn
      rw [← div_le_iff₀' (Real.rpow_pos_of_pos hp _), one_div, ← Real.rpow_neg hp.le]
      refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) (le_of_not_ge hi) hg)
      rw [← Real.rpow_mul hp.le, show 0.00001*g = |r| from mul_div_cancel₀ _ (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le hn.le (neg_le_abs _)
    fgrow [ha, hb i j, belt_split i.1 d g]

section

variable [QTAPI] [Fintype I]

theorem of_std_zero [Fintype J] (h : StdOp sharp 0 P) (s : ℝ) :
    Carries s P 1 := by
  simpa only [Real.rpow_zero] using of_std h s

theorem carries_cut (s r : ℝ) :
    Carries s (lpLow (I := I) (N ^ 2) - LinearMap.id) (N ^ r) := by
  refine carries_gap (of_std_zero ((StdOp.lpLow ?_).sub .id) _) ?_ _
  · fgrow [Freq.huge.one_lt]
  · intro i hi
    have hg : Ev (span i.1 ≤ N ^ 2) := by
      ugrow [span_positive i.1, Freq.large, Freq.huge.pos, belt_positive i.1, hi, belt_same i.1]
    filter_upwards [hg, Freq.huge.pos] with _ g hn
    intro x
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, lpLow_apply,
      lpLowSym_eq_one (pow_pos hn _) ((eucl_le_brk _).trans g), Complex.ofReal_one,
      one_mul, sub_self]

theorem carries_gate (s r : ℝ) :
    Carries s (lpLow (I := I) (N ^ (0.99995:ℝ))) (N ^ r) := by
  refine carries_gap (of_std_zero (StdOp.lpLow ?_) _) ?_ _
  · fgrow [Freq.huge.one_lt]
  · intro i hi
    have hg : Ev (2 * N ^ (0.99995:ℝ) ≤ eucl (freq i.1)) := by
      have he : Ev (span i.1 ≤ 1 + eucl (freq i.1) ∧ 0 ≤ eucl (freq i.1)) :=
        .of_forall ⟨brk_le_one_add_eucl _, eucl_nonneg _⟩
      ugrow [span_positive i.1, Freq.large, Freq.huge.pos, belt_positive i.1, hi, belt_same i.1, he]
    filter_upwards [hg, Freq.huge.pos] with _ g hn
    intro x
    rw [lpLow_apply, lpLowSym_eq_zero (Real.rpow_pos_of_pos hn _) g, Complex.ofReal_zero, zero_mul]

end

/-! ## Smooth pair estimates -/

theorem left_fast [Fintype I] [Fintype J] (h : SmoothFast T C)
    (ha : ∀ s : ℝ, Carries s A D) :
    SmoothFast (onFst (Port J) A T) (D * C) := by
  refine to_fast fun s => ?_
  have hs : (↑(3:ℕ) : ℝ) / 2 < max s high :=
    lt_of_lt_of_le (by norm_num [high]) (le_max_right ..)
  exact ((of_fast h _).left (ha _) (.self hs)).lower (le_max_left ..)

end Streak
end

open Micro Ultra Streak

theorem makeSmoothFast [QTAPI] : SmoothFastAPI where
  pairCost h := (of_fast h _).pair le_rfl
  pairOpCost h := (of_fast h _).pairOp
  diag h s := (of_fast h s).diag
  left := fun h => fun ha => left_fast h (of_std ha)
  left_lpLow h d := by
    have g := left_fast h (fun s => carries_cut s d)
    simpa only [map_sub, LinearMap.sub_apply, onFst_id, LinearMap.id_apply] using g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.makeSmoothFast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
