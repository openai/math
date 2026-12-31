module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Integral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Scales
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kernel and periodic primitive

* Circle convolution by a smooth kernel, used both for
  fat atoms and local averaging. Like the convolution on fields
  (`TrigonometricField.Convolution`, where less regularity of the weight is needed);
  here we work with raw functions (no tile or cap, jet estimates
  can be purely directional).
* Local averaging: the sampled integral coincides with the phase
  average even if the slope is only available on small patches.
  Used for the ray kernel in Paper II A10.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Fat.Circle

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

abbrev period : 𝓡 := 2 * cpi
abbrev I := uIcc 0 period

@[simp] theorem period_norm : ‖period‖ = 1 := by simp [period]

theorem period_ne : period ≠ 0 := norm_pos_iff.mp (period_norm.symm ▸ one_pos)

structure Kernel where
  w : 𝓡 → 𝓡
  reg : RegularOn w I
  bound : ∀ t ∈ I, ‖w t‖ ≤ 1

def base : Kernel :=
  ⟨fun _ => period⁻¹, .const _, fun _ _ => by simp⟩

def saw : Kernel :=
  ⟨fun t => t * period⁻¹, RegularOn.id.mul (.const _), fun t ht => by
    have h := dc_norm_step ht
    simpa using h⟩

variable {X : Type}

def mean (F : X × 𝓡 → 𝓒) (x : X) := period⁻¹ • intervalIntegral 0 period fun φ => F (x, φ)

/-- Circle convolution (using forward shifts). -/
def op (k : Kernel) (F : X × 𝓡 → 𝓒) (p : X × 𝓡) :=
  intervalIntegral 0 period fun t => k.w t • F (p.1, p.2+t)

/-- Regular on an open-base slab. -/
structure On {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (S : Set X) (F : X × 𝓡 → 𝓒) : Prop where
  isOpen : IsOpen S
  reg : RegularOn F (S ×ˢ univ)

namespace On
variable {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {S : Set X} {F G : X × 𝓡 → 𝓒} {x : X}

theorem at_pt (h : On S F) (hx : x ∈ S) (φ : 𝓡) : RegularAt F (x, φ) :=
  h.reg.regAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)

theorem ni (h : On S F) (hx : x ∈ S) : NearlyInternal (fun t => F (x, t)) :=
  h.reg.ni.comp ((NearlyInternalOn.const x).prod .id) (fun _ _ => ⟨hx, trivial⟩)

theorem shift (h : On S F) (hx : x ∈ S) (φ) :
    NearlyInternalOn (fun t => F (x, φ+t)) I :=
  (h.ni hx).after ((NearlyInternalOn.const φ).add .id)

theorem op_base (h : On S F) (hx : x ∈ S) (hp : Function.Periodic (fun t => F (x, t)) period)
    (φ) : op base F (x, φ) = mean F x := by
  unfold op base
  dsimp
  rw [intervalIntegral_smul (h.shift hx φ), intervalIntegral_shift_period (h.ni hx) hp]
  rfl

theorem op_cov (h : On S F) (k) (hx : x ∈ S) {c : 𝓒} {d : 𝓡}
    (hp : ∀ φ, c * F (x, φ+d) = F (x, φ)) (φ) :
    c * op k F (x, φ+d) = op k F (x, φ) := by
  refine (intervalIntegral_const_mul (k.reg.ni.smul (h.shift hx (φ+d))) c).symm.trans ?_
  refine intervalIntegral_congr fun t _ => ?_
  change c * (k.w t • _) = _
  rw [mul_smul_comm, add_right_comm, hp]

theorem op_sub (h : On S F) (g : On S G) (k) (hx : x ∈ S) (φ) :
    op k (F-G) (x, φ) = op k F (x, φ) - op k G (x, φ) := by
  simpa only [op, Pi.sub_apply, smul_sub] using
    intervalIntegral_sub (k.reg.ni.smul (h.shift hx φ)) (k.reg.ni.smul (g.shift hx φ))

theorem diff (h : On S F) (v) : On S (dirDerivWithin univ v F) :=
  ⟨h.isOpen, h.reg.cds_univ (h.isOpen.prod isOpen_univ) [v]⟩

private theorem joint (h : On S F) (k : Kernel) :
    RegularOn (fun p : (X × 𝓡) × 𝓡 => k.w p.2 • F (p.1.1, p.1.2+p.2)) ((S ×ˢ univ) ×ˢ I) :=
  (k.reg.comp RegularOn.id.snd (fun _ h => h.2)).smul
    (h.reg.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.add RegularOn.id.snd))
      (fun _ h => ⟨h.1.1, trivial⟩))

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem on_op (h : On S F) (k) : On S (op k F) :=
  ⟨h.isOpen, (h.joint k).intervalIntegral_const_open (h.isOpen.prod isOpen_univ)⟩

theorem jet (h : On S F) (k) (hx : x ∈ S) {P A}
    (hj : ∀ φ, JetBound P F (x, φ) A) (φ) : JetBound P (op k F) (x, φ) A := by
  refine (JetBound.ci (A := A) (x := (x, φ)) (h.joint k) (h.isOpen.prod isOpen_univ)
    (show (x, φ) ∈ S ×ˢ univ from ⟨hx, trivial⟩) ?_).mono (by simp)
  intro t ht
  refine ((JetBound.const _).smul ?_).mono (mul_le_of_le_one_left (hj φ).nonneg (k.bound t ht))
  let L := ContinuousLinearMap.id 𝓡 (X × 𝓡)
  have he (y : X × 𝓡) : (y.1, y.2+t) = (0, t) + L y := Prod.ext (zero_add _).symm (add_comm ..)
  simp only [he]
  refine JetBound.comp_affine (Q := P) _ L ?_ (fun _ => id)
  rw [← he]
  exact hj _

theorem dirDerivWithin_op (h : On S F) (k) (hx : x ∈ S) (φ v) :
    dirDerivWithin univ v (op k F) (x, φ) = op k (dirDerivWithin univ v F) (x, φ) := by
  refine ((h.joint k).cds_intervalIntegral_const_open (x := (x, φ)) (h.isOpen.prod isOpen_univ)
    (show (x, φ) ∈ S ×ˢ univ from ⟨hx, trivial⟩) [v]).trans (intervalIntegral_congr fun t _ => ?_)
  have ht : HasRegularDerivAlongAt (x, φ) v (fun p => (p.1, p.2+t)) v :=
    HasRegularDerivAlongAt.id.fst.prod
      ((HasRegularDerivAlongAt.id.snd.add (.const _)).of_eq (add_zero _))
  exact ((ht.after F (h.at_pt hx _)).const_smul _).eqn

theorem primitive (h : On S F) (hx : x ∈ S)
    (hp : Function.Periodic (fun t => F (x, t)) period) (φ) :
    dirDerivWithin univ (0, 1) (op saw F) (x, φ) = F (x, φ) - op base F (x, φ) := by
  rw [h.dirDerivWithin_op saw hx]
  refine (intervalIntegral_parts saw.reg.ni base.reg.ni (h.shift hx φ) ((h.diff (0, 1)).shift hx φ)
    ?_ ?_).trans ?_
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    simpa [base, saw] using ((hasDerivAt_id' t).mul_const period⁻¹)
  · intro t _
    have ht : HasRegularDerivAlongAt t 1 (fun s => (x, φ+s)) (0, 1) :=
      (HasRegularDerivAlongAt.const x).prod
        (((HasRegularDerivAlongAt.const φ).add HasRegularDerivAlongAt.id).of_eq (zero_add _))
    exact (HasRegularDerivAlongAt.hasDerivAt (ht.after F (h.at_pt hx _))).hasDerivWithinAt
  · have h1 : saw.w period = 1 := mul_inv_cancel₀ period_ne
    have h0 : saw.w 0 = 0 := zero_mul _
    rw [h1, h0, one_smul, zero_smul, sub_zero]
    exact congrArg (· - _) (hp φ)

end On
end HarmonicTransfer.Fat.Circle

/-! ## Oscillatory integral recurrence and localization -/

namespace HarmonicTransfer.Fat.Circle.Average

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]

abbrev S := qBand.dom
abbrev J := uIcc qBand.lo qBand.hi
abbrev int := intervalIntegral (Y := 𝓒) qBand.lo qBand.hi
abbrev Pair := 𝓡 × 𝓡

def edge : Set 𝓡 := Metric.ball qBand.lo 1 ∪ Metric.ball qBand.hi 1

abbrev dirs (r : ℝ) := {v : Pair | ‖v.1‖ ≤ r ∧ v.2 = 0}

structure Bounded (r : ℝ) (G : Pair → 𝓒) (A : ℝ) : Prop extends On S G where
  per : ∀ q ∈ S, Function.Periodic (fun t => G (q, t)) period
  zero : ∀ q ∈ S, q ∈ edge → ∀ φ, G (q, φ) = 0
  jet : ∀ q ∈ S, ∀ φ, JetBound (dirs r) G (q, φ) A

def sample (a b : 𝓡) (G : Pair → 𝓒) (q : 𝓡) := G (q, a+b/q)
def gap (a b) (G : Pair → 𝓒) := int (sample a b G) - int (mean G)

def times (w : 𝓡 → 𝓡) (G : Pair → 𝓒) (p : Pair) := w p.1 • G p
abbrev partialQ := dirDerivWithin univ (1, 0) (Y := 𝓒) (X := Pair)

variable {a b q : 𝓡} {r : ℝ} {G : Pair → 𝓒} {A : ℝ}

theorem q_ne (hq : q ∈ S) : q ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_of_mem_qBand hq]; exact one_pos)

namespace Bounded

theorem mean_ni (h : Bounded r G A) : NearlyInternalOn (mean G) J :=
  (NearlyInternalOn.const _).smul (NearlyInternalOn.intervalIntegral_const (h.reg.ni.mono
    (prod_mono qBand.uIcc_dom (subset_univ _))))

theorem mean_zero (h : Bounded r G A) (hq : q ∈ S) (he : q ∈ edge) : mean G q = 0 := by
  simp [mean, h.zero q hq he]

theorem mean_times (h : Bounded r G A) (w) (hq : q ∈ S) :
    mean (times w G) q = w q • mean G q := by
  dsimp only [mean, times]
  rw [intervalIntegral_smul ((h.ni hq).mono (subset_univ _)), smul_comm]

theorem sampled (h : Bounded r G A) (a b) : NearlyInternalOn (sample a b G) J :=
  h.reg.ni.comp (NearlyInternalOn.id.prod
    ((NearlyInternalOn.const _).add ((NearlyInternalOn.const _).div .id
    (fun _ h => q_ne (qBand.uIcc_dom h))))) (fun _ h => ⟨qBand.uIcc_dom h, trivial⟩)

theorem norm_gap (h : Bounded r G A) (a b) : ‖gap a b G‖ ≤ A := by
  refine um_sub
    (norm_intervalIntegral_le_short (h.sampled a b) qBand.norm_len
      (fun _ hq => (h.jet _ (qBand.uIcc_dom hq) _).norm))
    (norm_intervalIntegral_le_short h.mean_ni qBand.norm_len ?_)
  intro q hq
  have hm := qBand.uIcc_dom hq
  rw [← h.toOn.op_base hm (h.per q hm) 0]
  exact (h.toOn.jet base hm (h.jet q hm) 0).norm

theorem kernel (h : Bounded r G A) (k) : Bounded r (op k G) A where
  toOn := h.toOn.on_op k
  per q hq φ := by
    dsimp [op]
    refine intervalIntegral_congr fun t _ => ?_
    rw [add_right_comm]
    exact congrArg _ (h.per q hq _)
  zero q hq he φ := by simp [op, h.zero q hq he]
  jet q hq := h.toOn.jet k hq (h.jet q hq)

theorem weight (h : Bounded r G A) {w D} (hw : RegularOn w S)
    (hj : ∀ q ∈ S, JetBound {v | ‖v‖ ≤ r} w q D) : Bounded r (times w G) (D * A) where
  isOpen := h.isOpen
  reg := (hw.comp RegularOn.id.fst (fun _ h => h.1)).smul h.reg
  per q hq φ := congrArg (w q • ·) (h.per q hq φ)
  zero q hq he φ := by simp [times, h.zero q hq he]
  jet q hq φ := ((hj q hq).comp_linear (.fst ..) (fun _ hv => hv.1)).smul (h.jet q hq φ)

theorem q_deriv (h : Bounded r G A) (hq : q ∈ S) (φ) :
    HasDerivAt (fun t => G (t, φ)) (partialQ G (q, φ)) q :=
  HasRegularDerivAlongAt.hasDerivAt
    ((HasRegularDerivAlongAt.id.prod (.const φ)).after G (h.at_pt hq _))

theorem dq (h : Bounded r G A) (hr : 0 < r) :
    Bounded r (partialQ G) (r⁻¹ * A) where
  toOn := h.toOn.diff _
  per q hq φ := by
    refine (h.q_deriv hq _).unique ((h.q_deriv hq φ).congr_of_eventuallyEq ?_)
    filter_upwards [h.isOpen.mem_nhds hq] with q hq using h.per q hq φ
  zero q hq he φ := by
    refine (h.q_deriv hq φ).unique ((hasDerivAt_const q 0).congr_of_eventuallyEq ?_)
    have hopen : IsOpen edge := Metric.isOpen_ball.union Metric.isOpen_ball
    filter_upwards [h.isOpen.mem_nhds hq, hopen.mem_nhds he] with q hq he using h.zero q hq he φ
  jet q hq φ := by
    rw [← div_eq_inv_mul]
    exact (h.jet q hq φ).dirDerivWithin_left_one hr (fun _ hs => ⟨hs, rfl⟩)

theorem edges (h : Bounded r G A) (φ ψ) : G (qBand.hi, φ) - G (qBand.lo, ψ) = 0 := by
  rw [h.zero _ qBand.hi_mem (.inr (Metric.mem_ball_self one_pos)),
      h.zero _ qBand.lo_mem (.inl (Metric.mem_ball_self one_pos)), sub_self]

theorem mean_dq (h : Bounded r G A) (hr : 0 < r) :
    int (mean (partialQ G)) = 0 := by
  have hi := h.kernel base
  have hn : NearlyInternalOn (fun q => op base G (q, 0)) J :=
    hi.reg.ni.comp (NearlyInternalOn.id.prod (.const _)) (fun _ h => ⟨qBand.uIcc_dom h, trivial⟩)
  refine (intervalIntegral_eq_sub hn (fun q hq => ?_)).trans (hi.edges ..)
  have hm := qBand.uIcc_dom hq
  have hd := h.dq hr
  rw [← hd.toOn.op_base hm (hd.per q hm) 0, ← h.toOn.dirDerivWithin_op]
  · exact (hi.q_deriv hm 0).hasDerivWithinAt
  · exact hm

def aux (b) (G : Pair → 𝓒) := times (fun q => -q^2 * b⁻¹) (op saw G)

theorem aux_ok (h : Bounded r G A) (hr1 : r < 1) (b) :
    Bounded r (aux b G) (‖b‖⁻¹ * A) := by
  refine (h.kernel saw).weight ((RegularOn.id.pow 2).neg.mul (.const _)) (fun q hq => ?_)
  exact (((JetBound.id (qBand.norm_le hq) (fun _ h => le_trans h hr1.le)).pow 2).neg.mul
    (JetBound.const _)).mono (by simp)

theorem phase_deriv (h : Bounded r G A) (hb : b ≠ 0) (hq : q ∈ S) (φ) :
    (-b/q^2) • dirDerivWithin univ (0, 1) (aux b G) (q, φ) = G (q, φ) - mean G q := by
  have h1 : HasRegularDerivAlongAt (q, φ) (0, 1) (fun p => -(p.1^2) * b⁻¹) 0 :=
    ((HasRegularDerivAlongAt.id.fst.pow 2).neg.mul (.const _)).of_eq (by simp)
  change _ • dirDerivWithin univ _ (fun p => (-(p.1^2) * b⁻¹) • op saw G p) _ = _
  rw [(h1.smul (((h.kernel saw).at_pt hq φ).cdat _)).eqn, zero_smul, zero_add,
    smul_smul, h.toOn.primitive hq (h.per q hq), h.toOn.op_base hq (h.per q hq)]
  have he : -b / q^2 * (-(q^2) * b⁻¹) = 1 := by have := q_ne hq; field_simp
  rw [he, one_smul]

theorem sample_deriv (h : Bounded r G A) (hr1 : r < 1) (a) (hb : b ≠ 0) (hq : q ∈ S) :
    HasDerivAt (sample a b (aux b G))
      (sample a b (partialQ (aux b G)) q + (sample a b G q - mean G q)) q := by
  have hc : HasRegularDerivAlongAt q 1 (fun t => (t, a+b/t)) ((1, 0) + (-b/q^2) • (0, 1)) :=
    (HasRegularDerivAlongAt.id.prod ((HasRegularDerivAlongAt.const a).add
      ((HasRegularDerivAlongAt.const b).div .id (q_ne hq)))).of_eq (by simp)
  refine HasRegularDerivAlongAt.hasDerivAt ((hc.after _ ((h.aux_ok hr1 b).at_pt hq _)).of_eq ?_)
  rw [dirDerivWithin_add_dir, dirDerivWithin_smul_dir, h.phase_deriv hb hq]; rfl

theorem recur (h : Bounded r G A) (hr : 0 < r) (hr1 : r < 1) (a) (hb : b ≠ 0) :
    gap a b G = - gap a b (partialQ (aux b G)) := by
  have hx := h.aux_ok hr1 b
  rw [gap, gap, hx.mean_dq hr, sub_zero, eq_neg_iff_add_eq_zero, add_comm]
  unfold int
  rw [← intervalIntegral_sub (h.sampled a b) h.mean_ni,
    ← intervalIntegral_add ((hx.dq hr).sampled a b) ((h.sampled a b).sub h.mean_ni)]
  exact (intervalIntegral_eq_sub (hx.sampled a b) fun q hq =>
    (h.sample_deriv hr1 a hb (qBand.uIcc_dom hq)).hasDerivWithinAt).trans (hx.edges ..)

/-- Fast circle averages are exact. -/
theorem exact_gap (h : Bounded r G A) (hr : 0 < r) (hr1 : r < 1)
    (a) (hb : r⁻¹ < ‖b‖) : gap a b G = 0 := by
  have hp := (inv_pos.mpr hr).trans hb
  have bound (n : ℕ) : ‖gap a b G‖ ≤ (r⁻¹ / ‖b‖)^n * A := by
    induction n generalizing G A with
    | zero => simpa only [pow_zero, one_mul] using h.norm_gap a b
    | succ n ih =>
      rw [h.recur hr hr1 a (norm_pos_iff.mp hp), norm_neg, pow_succ]
      exact (ih ((h.aux_ok hr1 b).dq hr)).trans (by rw [div_eq_mul_inv]; exact le_of_eq (by ring))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hp).mpr hb)).mul_const A
  rw [zero_mul] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht bound)

end Bounded

/-! ## Localization

Use weight `cut d c`, indexed by cut point `c`. As this point moves,
the weighted discrepancy stays locally constant by the global theorem
above applied to the difference of two nearby weights. Hence constant,
by near internality.
-/

def cut (d c : 𝓡) := cramp c (-d)

variable {d c s : 𝓡}

theorem cut_regular (d) : Regular (fun p : Pair => cut d p.1 p.2) := by
  simp only [cut, cramp, div_eq_mul_inv]
  exact ((RegularOn.id.snd.sub RegularOn.id.fst).mul (.const _)).cstep

theorem cut_on (d c) : RegularOn (cut d c) S :=
  (cramp.reg c (-d)).mono (subset_univ _)

theorem cut_swap (d c q) : cut d c q = cramp q d c := by
  unfold cut cramp
  rw [div_neg, ← neg_div, neg_sub]

theorem cut_zero (hd : 0 < d) (h : c ≤ q) : cut d c q = 0 :=
  (cut_swap ..).trans (cramp.left hd h)

theorem cut_one (hd : 0 < d) (h : d ≤ c-q) : cut d c q = 1 :=
  (cut_swap ..).trans (cramp.right hd (le_sub_iff_add_le'.mp h))

theorem cut_jet (d c q) : JetBound {v | ‖v‖ ≤ ‖d‖} (cut d c) q 1 :=
  cramp.jetNorm (norm_neg _).ge

theorem diff_supp (hd : 0 < d) (hs : ‖s-c‖ < ‖d‖) (hq : ‖d‖ < ‖q-c‖) :
    cut d s q = cut d c q := by
  have hs' := col_abs_lt hd.le hs
  have hq' : d+d < |q-c| := lt_of_le_of_lt (le_abs_self _) (col_abs_lt (abs_nonneg _) <| by
    rw [norm_abs_eq_norm]; exact um_add_lt hq hq)
  obtain ⟨h1, h2⟩ := abs_lt.mp hs'
  rcases lt_abs.mp hq' with h|h
  · rw [cut_zero hd, cut_zero hd] <;> linarith only [h, h2, hd]
  · rw [cut_one hd, cut_one hd] <;> linarith only [h, h1, hd]

def close (d : 𝓡) (f : 𝓡 → 𝓒) (c : 𝓡) := int fun q => cut d c q • f q

theorem close_zero {f : 𝓡 → 𝓒} (hd : 0 < d) (hd1 : ‖d‖ < 1) (hf : NearlyInternalOn f J)
    (he : ∀ q ∈ J, q ∈ edge → f q = 0)
    (hc : ∀ c ∈ J, ∀ s, ‖s-c‖ < ‖d‖ → close d f s = close d f c) :
    int f = 0 := by
  have hi : NearlyInternalOn (close d f) J :=
    NearlyInternalOn.intervalIntegral_const (((cut_regular d).ni.mono (subset_univ _)).smul
      (hf.comp NearlyInternalOn.id.snd (fun _ h => h.2)))
  have hw : int (fun _ => 0) = close d f qBand.hi - close d f qBand.lo := by
    refine intervalIntegral_eq_sub hi (fun c hc' => HasDerivAt.hasDerivWithinAt ?_)
    refine (hasDerivAt_const _ (close d f c)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds c (norm_pos_iff.mpr hd.ne')] with s hs
    exact hc c hc' s (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
  have ho {q} (hq : q ∈ J) : q ∈ Icc qBand.lo qBand.hi :=
    (uIcc_of_le qBand.lo_le) ▸ hq
  have h0 : close d f qBand.lo = int (fun _ => 0) :=
    intervalIntegral_congr (fun _ h => by rw [cut_zero hd (ho h).1, zero_smul])
  have h1 : close d f qBand.hi = int f := by
    refine intervalIntegral_congr fun q hq => ?_
    rcases le_total d (qBand.hi-q) with h|h
    · rw [cut_one hd h, one_smul]
    · have hb : q ∈ edge := .inr <| by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact (norm_mono (sub_nonneg.mpr (ho hq).2) h).trans_lt hd1
      rw [he _ hq hb, smul_zero]
  rw [h0, h1] at hw
  simpa [int] using hw.symm

theorem Bounded.local_sample (h : Bounded r G A) (hr : 0 < r) (hr1 : r < 1)
    {F : 𝓡 → 𝓒} (hf : NearlyInternalOn F S)
    (he : ∀ c ∈ S, ∃ a b, r⁻¹ < ‖b‖ ∧ ∀ q ∈ S, ‖q-c‖ ≤ r → F q = sample a b G q) :
    int F = int (mean G) := by
  obtain ⟨d, hd, rfl⟩ := exists_col_pos hr
  have hn := hf.mono qBand.uIcc_dom
  unfold int
  rw [← sub_eq_zero, ← intervalIntegral_sub hn h.mean_ni]
  have hu := hn.sub h.mean_ni
  refine close_zero hd hr1 hu ?_ ?_
  · intro q hq hx
    have hm := qBand.uIcc_dom hq
    obtain ⟨a, b, _, he⟩ := he q hm
    rw [h.mean_zero hm hx, sub_zero, he q hm (by simp)]
    exact h.zero _ hm hx _
  intro c hc s hs
  obtain ⟨a, b, hb, he⟩ := he c (qBand.uIcc_dom hc)
  let w q := cut d s q - cut d c q
  have hw : RegularOn w S := (cut_on d s).sub (cut_on d c)
  have hx := h.weight hw (fun q _ => (cut_jet d s q).sub (cut_jet d c q))
  have hi t := (cut_on d t).ni.mono qBand.uIcc_dom
  unfold close int
  rw [← sub_eq_zero, ← intervalIntegral_sub ((hi s).smul hu) ((hi c).smul hu)]
  refine Eq.trans ?_ (hx.exact_gap hr hr1 a hb)
  unfold gap int
  rw [← intervalIntegral_sub (hx.sampled a b) hx.mean_ni]
  refine intervalIntegral_congr (fun q hq => ?_)
  have hm := qBand.uIcc_dom hq
  rw [h.mean_times w hm, ← sub_smul]
  change w q • _ = w q • sample a b G q - _
  rw [← smul_sub]
  rcases le_or_gt ‖q-c‖ ‖d‖ with hp|hp
  · rw [he q hm hp]
  · rw [show w q = 0 from sub_eq_zero.mpr (diff_supp hd hs hp), zero_smul, zero_smul]

theorem edge_ne_mid (he : q ∈ edge) : ¬ (‖q-1‖ < 1 ∨ ‖q-2‖ < 1) := by
  change ¬ Compact.Central q
  rcases he with he | he <;> rw [Metric.mem_ball, dist_eq_norm] at he
  · exact (Compact.central_iff he).not.mpr Compact.low_exterior
  · exact (Compact.central_iff he).not.mpr Compact.high_exterior

end HarmonicTransfer.Fat.Circle.Average

namespace HarmonicTransfer

open Analysis.AsymptoticField Fat.Circle.Average

open Set

theorem local_phase_average [Scale] {r M : ℝ} (hr : 0 < r) (hr1 : r < 1)
      {F : 𝓡 → 𝓒} {G : 𝓡 × 𝓡 → 𝓒}
      (hf : NearlyInternalOn F qBand.dom)
      (hg : RegularOn G (qBand.dom ×ˢ univ))
      (hp : ∀ q ∈ qBand.dom, Function.Periodic (fun φ => G (q, φ)) (2 * cpi))
      (hj : ∀ q ∈ qBand.dom, ∀ φ,
        JetBound {v | ‖v.1‖ ≤ r ∧ v.2 = 0} G (q, φ) M)
      (hs : ∀ q ∈ qBand.dom, ∀ φ, G (q, φ) ≠ 0 →
        ‖q-1‖ < 1 ∨ ‖q-2‖ < 1)
      (he : ∀ q0 ∈ qBand.dom, ∃ a b : 𝓡, r⁻¹ < ‖b‖ ∧
        ∀ q ∈ qBand.dom, ‖q-q0‖ ≤ r → F q = G (q, a + b/q)) :
    intervalIntegral qBand.lo qBand.hi F =
      intervalIntegral qBand.lo qBand.hi fun q => (2*cpi)⁻¹ • intervalIntegral 0
        (2*cpi) fun φ => G (q, φ) :=
  Bounded.local_sample ⟨⟨qBand.isOpen_dom, hg⟩, hp,
    fun q hq hx φ => not_not.mp (mt (hs q hq φ) (edge_ne_mid hx)), hj⟩ hr hr1 hf he

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
