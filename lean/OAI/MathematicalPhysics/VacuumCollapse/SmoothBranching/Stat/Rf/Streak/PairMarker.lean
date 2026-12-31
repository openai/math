module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairStreak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBasisAPI

/-!
# Low fields marking a pair

Shift bounds for the natural covariance (Rf7) must take into
account rough (but lower frequency) coefficients. Such scalar
coefficients act by multiplication; think of marking a pair at
one of its slots. If controlled with low scale μ, a marker
inherits a carrying estimate at the available spatial Sobolev
regularity (not necessarily high). We can move it through
a standard operator or across a target pair, with error
gaining an inverse power of N if we pay for a derivative of
the marker. See `Thin.strike_std`, `Polished.cross`.

We prove this commutator estimate as follows:

* Take a single lattice step (standard size), so our marker
  is just a modulation. Here ordinary symbolic calculus gives
  the gain.
* For any Fourier mode of the marker, we can telescope
  with such steps. The length costs one derivative. We
  must also pay to adjust belt weights from one frequency
  to another along the telescoping path; this is where it
  matters that the marker decay starts already at the low
  scale (`belt_shift`).
* Finally we sum in that Fourier mode using the same ordinary
  Sobolev product rule as for unadorned compositions.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open Freq (N)

variable {I J : Type}
variable {C D : Hy ℝ} {s t m : ℝ}

/-! ## Scalar markers on Fourier arrays -/

/-- Multiply by a scalar field (componentwise on the fibers). -/
def marker (b : Arr (Λ 3)) : FOp 3 I I := onFst I (convOp b)

/-- Translate just the frequency (by -a). -/
def move (i : Port I) (a : Λ 3) : Port I :=
  (i.1 - a, i.2)

theorem mat_marker (b : Arr (Λ 3)) (i j : Port I) :
    mat (marker b) i j = b (i.1-j.1) * unit j.2 i.2 := by
  rw [marker, mat_onFst, mat_convOp]

theorem pr_marker (b : Arr (Λ 3)) (x : FSeq 3 I) (i : I) :
    pr i (marker b x) = convOp b (pr i x) := rfl

section

variable {b : Arr (Λ 3)} {x : FSeq 3 I}

theorem maps_conv (hb : Fits (sob s) b) (hs : (↑(3:ℕ) : ℝ) / 2 < s) :
    Maps (sob s) (sob s) (convOp b) :=
  let ⟨_, _, h⟩ := (SobProd.self hs).bd_convOp
  let ⟨_, g⟩ := hb
  (h g).maps

theorem maps_marker (hb : Fits (sob s) b) (hs : (↑(3:ℕ) : ℝ) / 2 < s) :
    Maps (vsob s) (vsob s) (marker (I := I) b) := by
  simpa only [Wt.prod_one, marker] using (maps_conv hb hs).onFst (1 : Wt I)

theorem fits_marker (hb : Fits (sob 2) b) (hx : Fits (vsob 2) x) :
    Fits (vsob 2) (marker b x) :=
  (maps_marker hb (by norm_num)).ap hx

theorem sum_marker (hb : Fits (sob 2) b) (hx : Fits (vsob 2) x) (i : Port I) :
    HasSum (fun a => b a * x (move i a)) (marker b x i) := by
  have h := (Equiv.subLeft i.1).hasSum_iff.mpr
    ((maps_conv hb (by norm_num)).hasSum (hx.pr i.2) i.1)
  simp only [Function.comp_def, Equiv.subLeft_apply, mat_convOp, sub_sub_cancel] at h
  exact h

theorem exact₂ (hx : Fits (vsob 2) x) : vanalyze (vsynth x) = x := by
  funext ⟨k,i⟩
  simp only [vanalyze_apply, vsynth_apply, analyze_synth ((hx.pr i).summable_sob (by norm_num))]
  rfl

theorem synth_marker (hb : Fits (sob 2) b) (hx : Fits (vsob 2) x) (y : V 3) :
    vsynth (marker b x) y = synth b y • vsynth x y := by
  funext i
  have hb' := hb.summable_sob (by norm_num)
  have hu := (hx.pr i).summable_sob (by norm_num)
  have he := mulOp_eq_analyze (memLp_tvol (continuous_synth hb') _) hu
  rw [mulOp_eq, analyze_synth hb', ← pr_marker] at he
  rw [vsynth_apply, he, synth_analyze (fun y k =>
    congrArg₂ (· * ·) (tper_synth _ y k) (tper_synth _ y k))
    ((continuous_synth hb').mul (continuous_synth hu)) ?_]
  · rfl
  · rw [← he]
    exact ((fits_marker hb hx).pr i).summable_sob (by norm_num)

theorem marker_comm (hb : Fits (sob 2) b) {c : Arr (Λ 3)}
    (hc : Fits (sob 2) c) (hx : Fits (vsob 2) x) :
    marker b (marker c x) = marker c (marker b x) := by
  have hb' := fits_marker hb hx
  have hc' := fits_marker hc hx
  rw [← exact₂ (fits_marker hb hc'), ← exact₂ (fits_marker hc hb')]
  congr 1
  funext y
  rw [synth_marker hb hc', synth_marker hc hx, synth_marker hc hb',
    synth_marker hb hx, smul_comm]

theorem marker_unit_apply (a : Λ 3) (x : FSeq 3 I) (i : Port I) :
    marker (unit a) x i = x (move i a) := by
  rw [marker, onFst_apply, convOp_unit_left]; rfl

theorem marker_analyze [Fintype I] [DecidableEq I] (f : V 3 → ℂ) :
    marker (I := I) (analyze f) = vmulOp (fun y => f y • 1) := by
  refine entry_ext fun j i => ?_
  rw [entry_vmulOp]
  refine LinearMap.ext fun z => ?_
  change pr j (marker (analyze f) (inj i z)) = _
  rw [pr_marker, pr_inj]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, unit_apply]
  split
  · simp only [one_smul, mul_one, mulOp_eq]
  · simp only [zero_smul, map_zero, mul_zero]
    exact (show 0 = (mulOp 0) z by rw [map_zero, LinearMap.zero_apply])

theorem leading_unit [Fintype I] [DecidableEq I] (a : Λ 3) :
    Leading sharp 0 (marker (I := I) (unit a)) (fun z => osc a z.1 • 1) := by
  simp only [← analyze_osc, marker_analyze]
  -- Same unit modulation as in the physical kernel estimate.
  exact .vmul (((symb_position_fixed (tper_osc a) (contDiff_osc a)).smul
    .matrix_one).cong_order (zero_add _))

end

/-! ## Low fields -/

variable [Freq]

/-- The field has Sobolev regularity s with cost C, and extra
derivatives cost powers of the low scale μ. No support assumption. -/
def Low (s : ℝ) (x : Hy (FSeq 3 I)) (C : Hy ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → OBall sharp (vsob (s+d)) x (μ N ^ d * C)

/-- Scalar version of `Low`. -/
def Thin (s : ℝ) (b : Hy (Arr (Λ 3))) (C : Hy ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → Mass (s+d) b (μ N ^ d * C)

variable {b c : Hy (Arr (Λ 3))} {A : Hy (FOp 3 I J)}

namespace Low
variable {x : Hy (FSeq 3 I)}

theorem pr (h : Low s x C) (i : Hy I) : Thin s (Micro.pr i x) C :=
  fun d hd => (h d hd).pr i

theorem trans (h : Low s x C) (hc : C ≲[sharp] D) : Low s x D :=
  fun d hd => (h d hd).trans (.mul .rfl hc)

theorem lower (h : Low s x C) (ht : t ≤ s) : Low t x C :=
  fun d hd => (h d hd).vsob_mono (.of_forall (add_le_add_left ht _))

theorem raise (h : Low s x C) {e : ℝ} (he : 0 ≤ e) :
    Low (s+e) x (N ^ e * C) := by
  intro d hd
  simp only [add_assoc]
  refine (h _ (add_nonneg he hd)).trans ?_
  have hμ : Ev (μ N ^ e ≤ N ^ e) := by
    filter_upwards [Freq.huge.one_lt, μpos] with _ hn hp
    refine Real.rpow_le_rpow hp.le ?_ he
    exact (Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num : (0.9999 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  fgrow [hμ, μpos]

theorem ord (h : Low s x C) (ha : OrdOp sharp m A) :
    Low (s-m) (A x) C := by
  intro d hd
  have g := ha.bd (s-m+d)
  simp only [add_right_comm (s-m) d m, sub_add_cancel] at g
  simpa only [one_mul] using g.ap (h d hd)

end Low

namespace Thin

theorem lower (h : Thin s b C) (ht : t ≤ s) : Thin t b C :=
  fun d hd => (h d hd).sob_mono (.of_forall (add_le_add_left ht _))

theorem fits (h : Thin s b C) (v : ℝ) : Ev (Fits (sob v) b) :=
  (h _ (le_max_left 0 (v-s))).fits.mono fun g =>
    g.wmono (sob_mono ((sub_le_iff_le_add').mp (le_max_right ..)))

/-- Charge normalized derivatives above the low scale. -/
theorem pay (h : Thin s b C) {g : ℝ} (hg : 0 ≤ g) :
    Mass s (weightOp (bw (μ N) g) b) C := by
  apply rBall_weightOp_iff.mpr
  have f (d : ℝ) (hd : 0 ≤ d) : OBall sharp (sob s * sw (μ N) d) b C := by
    refine ((h d hd).wmono_mul (c := (μ N ^ d)⁻¹) ?_).trans (by fgrow [μpos])
    intro i
    refine .of_ev_eq (μpos.mono fun p => ?_)
    rw [Wt.mul_apply, sw_apply p, sob_add, Wt.mul_apply, ← mul_div_assoc, div_eq_inv_mul]
  exact rBall_sup_right (f 0 le_rfl) (f g hg)

theorem reg (h : Thin s b C) : Regular (marker (I := I) b) := by
  intro d
  have hs : (↑(3:ℕ) : ℝ) / 2 < max d 2 :=
    lt_of_lt_of_le (by norm_num) (le_max_right ..)
  exact ⟨_, (h.fits _).mono fun hb =>
    (maps_marker hb hs).wmono le_rfl (vsob_mono (le_max_left ..))⟩

end Thin

/-! ## Weight changes -/

variable {d e : ℝ}

theorem pay_norm (b : Hy (Arr (Λ 3))) {g : ℝ} (hg : 0 ≤ g) (k : Hy (Λ 3)) :
    Ev (‖weightOp (bw (μ N) g) b k‖ = skirt N k ^ g * ‖b k‖) :=
  μpos.mono fun p => by
    rw [weightOp_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Wt.nonneg ..),
      bw_apply' p hg]; rfl

/-- We can cover a belt weight at one frequency by a belt weight at
a second, paying some polynomial loss in skirt units on a displacement. -/
def Adjust (d r : ℝ) : Prop :=
  ∃ g : ℝ, 0 ≤ g ∧ ∀ k l a : Hy (Λ 3), span (k-l) ≲ span a →
    belt N k ^ d ≲ belt N l ^ r * skirt N a ^ g

theorem adjust_more (d : ℝ) : ∃ r : ℝ, Adjust d r := by
  refine ⟨_, _, ?_, fun k l a h =>
    (.trans ?_ (belt_shift_pow h (abs_nonneg d)))⟩
  · positivity
  · exact .of_le ((belt_positive k).mono fun g => Real.rpow_nonneg g.le _)
      ((belt_ge k).mono fun g => Real.rpow_le_rpow_of_exponent_le g (le_abs_self d))

theorem adjust_less (r : ℝ) : ∃ d : ℝ, Adjust d r := by
  obtain ⟨d, g, hg, f⟩ := adjust_more (-r)
  refine ⟨-d, g, hg, fun k l a h => ?_⟩
  have h' : span (l-k) ≲ span a := by
    refine .trans (.of_ev_eq (.of_forall ?_)) h
    intro; rw [← neg_sub k l, span_neg]
  fgrow [f l k a h', belt_inv l r, belt_inv k d]

omit [Freq] in
theorem unit_bound (i j : Hy I) : ‖unit i j‖ ≲ 1 := by
  classical
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro; rw [unit_apply]; split <;> simp

/-- A marker carries its scalar shift regularity. -/
theorem Thin.carries (h : Thin s b C) : Carries s (marker (I := I) b) C := by
  refine ⟨h.reg, fun d => ?_⟩
  obtain ⟨r, g, hg, f⟩ := adjust_more d
  refine ⟨-r, _, h.pay hg, fun i j => ?_⟩
  have ha := f i.1 (-j.1) (i.1+j.1) (by simp only [sub_neg_eq_add]; exact .rfl)
  simp only [belt_neg] at ha
  simp only [toPair_apply, mat_marker, revFreq, sub_neg_eq_add, norm_mul]
  fgrow [ha, belt_inv j.1 r, unit_bound j.2 i.2, pay_norm b hg (i.1+j.1)]

/-! ## Discrete differences

For an operator A regarded as a pair T, the difference here will
be the pair of its commutator with a shift. We telescope that
difference into short-step differences, never changing the
total shift of the entries being subtracted.
-/

section
omit [Freq]

theorem span_mono {k l : Λ 3} (h : ∀ i, |k i| ≤ |l i|) :
    span k ≤ span l := by
  unfold span brk
  refine Real.sqrt_le_sqrt (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _)
  rw [freq_apply, freq_apply, sq_le_sq, abs_mul, abs_mul (2 * Real.pi) (↑(l i)),
    ← Int.cast_abs, ← Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h i)) (abs_nonneg _)

theorem lattice_mvt (f : Λ 3 → ℂ) (a : Λ 3) :
    ∃ r s : Λ 3, span r ≤ span a ∧ span (a-s) ≤ span a ∧ ‖s-r‖ ≤ 1 ∧
      ‖f a - f 0‖ ≤ 2 * span a * ‖f s - f r‖ := by
  let p (t : ℕ) : Λ 3 := fun i => max (-↑t) (min (a i) t)
  let n : ℕ := ⌈span a⌉₊
  obtain ⟨t, _, h⟩ := (Finset.range n).exists_max_image
    (fun t => ‖f (p (t+1)) - f (p t)‖)
    (Finset.nonempty_range_iff.mpr (Nat.ceil_pos.mpr (span_pos _)).ne')
  refine ⟨p t, p (t+1), span_mono ?_, span_mono ?_, ?_, ?_⟩
  · intro i; unfold p
    have := abs_le.mp (le_refl |a i|); exact abs_le.mpr (by omega)
  · intro i; simp only [p, Pi.sub_apply]
    have := abs_le.mp (le_refl |a i|); exact abs_le.mpr (by omega)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Pi.sub_apply, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    unfold p; rw [abs_le]; omega
  · have h0 : p 0 = 0 := by funext; simp [p]
    have hn : p n = a := by
      funext i
      have ha : ‖a‖ ≤ span a := by
        refine le_trans ?_ (norm_le_brk (freq a))
        rw [norm_freq]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
      have hi : ‖a i‖ ≤ (n : ℝ) := (norm_le_pi_norm a i).trans (ha.trans (Nat.le_ceil _))
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_le] at hi
      unfold p; rw [min_eq_left hi.2, max_eq_right hi.1]
    have g := norm_sum_le_of_le (n := fun _ => _) _ h
    rw [Finset.sum_range_sub (fun t => f (p t)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, h0, hn] at g
    refine g.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [two_mul]
    exact (Nat.ceil_lt_add_one (span_pos a).le).le.trans (add_le_add_right (span_lb a) _)

/-- Difference along pair frequency, keeping shift fixed.
For a matrix (operator kernel) this shifts input and output together. -/
def delta (T : FPair I J) (a : Λ 3) (i : Port I) (j : Port J) : ℂ :=
  T (i,move j a) - T (move i a,j)

theorem delta_mvt (T : FPair I J) (i : Port I) (j : Port J) (a : Λ 3) :
    ∃ (k : Port I) (l : Port J) (h : Λ 3),
      ‖h‖ ≤ 1 ∧ span (i.1-k.1) ≤ span a ∧ span (j.1-l.1) ≤ span a ∧
      i.1 + j.1 - a = k.1 + l.1 - h ∧
      ‖delta T a i j‖ ≤ 2 * span a * ‖delta T h k l‖ := by
  obtain ⟨r, s, hr, hs, h, g⟩ := lattice_mvt (fun t =>
    T (move i (a-t),move j t)) a
  refine ⟨move i (a-s), move j r, s-r, h, ?_, ?_, ?_, ?_⟩
  · simpa only [move, sub_sub_cancel] using hs
  · simpa only [move, sub_sub_cancel] using hr
  · simp only [move]; abel
  · simpa only [delta, move, sub_self, sub_zero, sub_sub,
      add_sub_cancel, sub_add_sub_cancel] using g

end

/-- Unit-step estimate from which we get a marker estimate. -/
def Short (T : Hy (FPair I J)) (d e : ℝ) (D : Hy ℝ) : Prop :=
  ∀ (a : Λ 3) (z : ℝ) (i : Hy (Port I)) (j : Hy (Port J)),
    belt N i.1 ^ d * belt N j.1 ^ e * ‖delta T a i j‖ ≲[sharp]
      D * span (i.1+j.1) ^ z

omit [Freq] in
theorem step_fixed {h : Hy (Λ 3)} (hh : Ev (‖h‖ ≤ 1)) : ∃ a : Λ 3, Ev (h = a) := by
  have hf := (isCompact_closedBall (0 : Λ 3) 1).finite_of_discrete
  obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem (f := ultra.map @h) hf
    (show Ev (h ∈ Metric.closedBall 0 1) from hh.mono fun g => by simpa using g)
  refine ⟨a, show {a} ∈ ultra.map @h from ?_⟩
  rw [ha]
  exact Set.mem_singleton _

omit [Freq] in
theorem span_translate (a : Λ 3) (z : ℝ) (k : Hy (Λ 3)) :
    span k ^ z ≲[sharp] span (k-a) ^ z := by
  have g := sob_peetre_budget (b := sharp) z k (k-a)
  simp only [sub_sub_cancel] at g
  exact g.trans (.mul_left (.const _) .rfl)

variable {T : Hy (FPair I J)} {r t' : ℝ}

theorem Short.long (q : Short T r t' D) (hl : Adjust d r) (hr : Adjust e t') :
    ∃ g : ℝ, 0 ≤ g ∧
      ∀ (a : Hy (Λ 3)) (z : ℝ) (i : Hy (Port I)) (j : Hy (Port J)),
      belt N i.1 ^ d * belt N j.1 ^ e * ‖delta T a i j‖ ≲[sharp]
        D * (span (i.1+j.1-a) ^ z * (span a * skirt N a ^ g)) := by
  obtain ⟨u, hu, f⟩ := hl
  obtain ⟨v, hv, g⟩ := hr
  refine ⟨u+v, add_nonneg hu hv, fun a z i j => ?_⟩
  choose k l h hk using (fun [_i : UIdx] => delta_mvt T i j a)
  obtain ⟨a₀, ha⟩ := step_fixed (h := h) (.of_forall hk.1)
  have f' := f i.1 k.1 a (.of_le (.of_forall (span_pos _).le) (.of_forall hk.2.1))
  have g' := g j.1 l.1 a (.of_le (.of_forall (span_pos _).le) (.of_forall hk.2.2.1))
  have he : Ev (span (i.1+j.1-a) ^ z = span (k.1+l.1-a₀) ^ z ∧
      ‖delta T a i j‖ ≤ 2 * span a * ‖delta T a₀ k l‖ ∧
      skirt N a ^ (u+v) = skirt N a ^ u * skirt N a ^ v) := by
    filter_upwards [ha] with _ h
    rw [← h, hk.2.2.2.1]
    exact ⟨rfl, hk.2.2.2.2, Real.rpow_add (skirt_pos ..) ..⟩
  fgrow [q a₀ z k l, f', g', span_translate a₀ z (k.1+l.1), he]

/-- Marker commutator estimate in terms of unit shifts,
at the cost of a derivative of the marker. The unit estimates
should have slightly stronger weights (`Adjust`). Formulated
on entries to use for both pairs and operators. -/
theorem Short.charge (q : Short T r t' D) (hl : Adjust d r) (hr : Adjust e t')
    (hb : Thin (s+1) b C)
    {S : Hy (FPair I J)}
    (hs : SobProd 3 high s s)
    (hS : ∀ i : Hy (Port I), ∀ j : Hy (Port J),
      Ev (HasSum (fun a => b a * delta T a i j) (S (i,j)))) :
    Charge s d e S (D*C) := by
  obtain ⟨g, hg, h⟩ := q.long hl hr
  have hm : Mass s (weightOp (sob 1) (weightOp (bw (μ N) g) b)) C := by
    apply rBall_weightOp_iff.mpr
    simp only [← sob_add]
    exact hb.pay hg
  have hn := tail_mass high
  have hx := mix_mass hs hn hm
  simp only [one_mul] at hx
  refine Charge.mk_mul hx fun i j => mix_dom hs hn hm (hS i j) (fun a => ?_)
  simp only [norm_mul, tail_norm]
  have hz : ∀ x : Hy (Arr (Λ 3)),
      Ev (‖weightOp (sob 1) x a‖ = span a * ‖x a‖) :=
    fun _ => .of_forall (by
      intro
      rw [weightOp_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Wt.nonneg ..),
        sob_apply, Real.rpow_one, span])
  fgrow [h a (-2-high) i j, pay_norm b hg a, hz (weightOp (bw (μ N) g) b)]

/-! ## Markers against operators -/

/-- Marker commutator with an operator (operator times marker
minus marker times operator). -/
def strike (A : FOp 3 I J) (b : Arr (Λ 3)) : FOp 3 I J :=
  A ∘ₗ marker b - marker b ∘ₗ A

omit [Freq] in
theorem strike_unit (A : FOp 3 I J) (a : Λ 3)
    (j : Port J) (i : Port I) :
    toPair (strike A (unit a)) (j,i) = delta (toPair A) a j i := by
  classical
  have hu : marker (unit a) (unit (revFreq i)) = unit (revFreq (move i a)) := by
    funext ⟨l,k⟩
    rw [marker_unit_apply, unit_apply, unit_apply]
    simp only [move, revFreq, Prod.mk.injEq, sub_eq_iff_eq_add]
    rw [neg_sub, add_comm (-i.1), sub_eq_add_neg]
  simp only [toPair_apply, strike, mat, delta, LinearMap.sub_apply, LinearMap.comp_apply,
    hu, Pi.sub_apply, marker_unit_apply]

omit [Freq] in
theorem std_strike [QTAPI] [Fintype I] [Fintype J]
    (ha : StdOp sharp m A) (a : Λ 3) :
    StdOp sharp (m-1) (strike A (unit a)) := by
  classical
  simpa only [strike, add_zero] using ha.comm_scalar (leading_unit a) (leading_unit a)

theorem short_std [QTAPI] [Fintype I] [Fintype J]
    (ha : StdOp sharp m A) (d : ℝ) :
    ∃ e : ℝ, Short (toPair A) d e (N ^ (m-1)) := by
  refine ⟨-(|d|+|m-1|), fun a z j i => ?_⟩
  simp only [← strike_unit]
  exact entry_std (std_strike ha a) ..

omit [Freq] in
theorem sum_strike {A : FOp 3 I J} {b : Arr (Λ 3)}
    (j : Port J) (i : Port I)
    (hb : Fits (sob 2) b) (hA : Maps (vsob s) (vsob 2) A)
    (hm : Fits (vsob s) (marker b (unit (revFreq i)))) :
    HasSum (fun a => b a * delta (toPair A) a j i) (toPair (strike A b) (j,i)) := by
  classical
  have hl : HasSum (fun a => b a * toPair A (j,move i a)) (A (marker b (unit (revFreq i))) j) := by
    have ht : HasSum (fun k => mat A j (k, i.2) * b (k + i.1))
        (A (marker b (unit (revFreq i))) j) := by
      refine (hA.hasSum hm j).prod_fiberwise (fun k => (hasSum_ite_eq i.2
        (mat A j (k,i.2) * b (k+i.1))).congr_fun ?_)
      intro l
      have e := mat_marker b (k,l) (revFreq i)
      rw [mat] at e
      rw [e]
      by_cases h : l = i.2 <;> simp [revFreq, h]
    refine ((Equiv.subRight i.1).hasSum_iff.mpr ht).congr_fun (fun a => ?_)
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel,
      toPair_apply, move, revFreq, neg_sub]
    exact mul_comm ..
  have hc : Fits (vsob 2) (A (unit (revFreq i))) := hA.ap (ball_unit ..).fits
  simp only [delta, toPair_apply, mat] at hl ⊢
  exact (hl.sub (sum_marker hb hc j)).congr_fun fun a => mul_sub ..

omit [Freq] in
theorem Regular.sub {B : Hy (FOp 3 I J)} (hA : Regular A) (hB : Regular B) :
    Regular (A-B) :=
  (hA.add (hB.smul (-1))).congr (.of_forall (by intro; rw [neg_one_smul ℂ B, sub_eq_add_neg]))

/-- Commuting a marker with a standard operator gains a power of N,
paying a derivative on the marker. -/
theorem Thin.strike_std [QTAPI] [Fintype I] [Fintype J]
    (hb : Thin (s+1) b C)
    (ha : StdOp sharp m A)
    (hs : SobProd 3 high s s) :
    Carries s (strike A b) (N ^ (m-1) * C) := by
  have hr := (of_std ha high).reg
  refine ⟨(hr.comp hb.reg).sub (hb.reg.comp hr), fun d => ?_⟩
  obtain ⟨r, hl⟩ := adjust_more d
  obtain ⟨t, ht⟩ := short_std ha r
  obtain ⟨_, he⟩ := adjust_less t
  refine ⟨_, ht.charge hl he hb hs (fun j i => ?_)⟩
  obtain ⟨e, ha⟩ := hr 2
  obtain ⟨_, hm⟩ := hb.reg (I := I) e
  exact filter_all _i => sum_strike _ _ ¡(hb.fits 2) ¡ha ((¡hm).ap (ball_unit ..).fits)

/-! ## Crossing a smooth pair -/

/-- Rapid pair bound together with a gain on unit differences.
These are the pairs on which we'll use a marker on one slot or
the other, and need that difference to gain. -/
structure Polished (T : Hy (FPair I J)) : Prop where
  fast : SmoothFast T 1
  short (d e : ℝ) : Short T d e N⁻¹

theorem Polished.congr (h : Polished T) {S : Hy (FPair I J)} (he : Ev (T = S)) :
    Polished S := by
  refine ⟨h.fast.congr he, fun d e a z i j =>
    Budget.Bound.trans (.of_ev_eq ?_) (h.short d e a z i j)⟩
  exact he.mono fun g => by beta_reduce; rw [g]

section

variable [Fintype I] [Fintype J]

/-- Polished pairs allow moving a marker between slots. -/
theorem Polished.cross (h : Polished T)
    (hb : Thin (s+1) b C) (hs : SobProd 3 high s s) :
    Holds s (onFst (Port J) (marker b) T - onSnd (Port I) (marker b) T) (N⁻¹ * C) := by
  suffices Holds s (onSnd (Port I) (marker b) T - onFst (Port J) (marker b) T) (N⁻¹ * C) by
    simpa only [neg_sub] using this.neg
  intro d e
  obtain ⟨r, hr⟩ := adjust_more d
  obtain ⟨t, ht⟩ := adjust_more e
  refine (h.short r t).charge hr ht hb hs fun i j => ?_
  have g := of_fast h.fast high
  filter_upwards [hb.fits 2, g.col 2 j, g.swap.col 2 i] with _ hb hl hr
  exact ((sum_marker hb hr j).sub (sum_marker hb hl i)).congr_fun fun a => mul_sub ..

theorem standard_cut : StdOp sharp 0 (lpLow (n := 3) (I := I) (N ^ 2)) :=
  .lpLow (by fgrow [Freq.huge.one_lt])

variable [QTAPI]

theorem target_scaled {q : Hy (MSym 3 J I)} (hq : RapidSym m q) (d : ℝ) :
    StdOp sharp (m+d)
      ((↑(N ^ d : ℝ) : ℂ) • (lpLow (N ^ 2) ∘ₗ qt 0 q ∘ₗ lpLow (N ^ 2))) := by
  have h : Symb sharp 1 0 (m+d) ((↑(N ^ d : ℝ) : ℂ) • q) := hq d
  simpa only [add_zero, zero_add, map_smul, LinearMap.smul_comp, LinearMap.comp_smul] using
    standard_cut.comp ((StdOp.qt_left h).comp standard_cut)

theorem fast_target {q : Hy (MSym 3 J I)} (hq : RapidSym m q) :
    SmoothFast (target N q) (N ^ m) := by
  simp only [target_def]
  exact fast_of_std m (target_scaled hq)

theorem short_scaled
    (ha : ∀ d : ℝ, StdOp sharp (m+d) ((↑(N ^ d : ℝ) : ℂ) • A)) (d e : ℝ) :
    Short (toPair A) d e (N ^ (m-1)) := by
  intro a z j i
  simp only [← strike_unit]
  refine fast_entry (fast_of_std (m-1) ?_) d e z j i
  intro r
  have h := std_strike (ha r) a
  refine (h.cong_order (l := m-1+r) (by abel)).congr (.of_forall ?_)
  intro
  rw [strike, strike, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

theorem polished_target {q : Hy (MSym 3 J I)} (hq : RapidSym 0 q) :
    Polished (target N q) where
  fast := by simpa only [Real.rpow_zero] using fast_target hq
  short d e := by
    simpa only [target_def, zero_sub, Real.rpow_neg_one] using
      short_scaled (target_scaled hq) d e

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak
