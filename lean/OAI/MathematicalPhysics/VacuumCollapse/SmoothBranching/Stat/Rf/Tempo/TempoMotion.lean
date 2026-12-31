module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bounded amplitude and paths

At the N scale, a Y-sequence is a smooth sequence
with field and all scaled jets bounded (through every fixed order,
allowing subpower costs), times a specified power of N.

* Orders m ≥ 0 cost Nᵐ on Y. For input satisfying Profile we
  can go down to m = −1. In fact Profile is equivalent to the
  Y condition for the potential of order 1 with size N⁻¹.
* Also on paths with time derivatives: Y has physical-space and
  Fourier-space versions respecting the operations in the equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

open Freq (N)
variable {I J : Type}
variable {paint : Paint} [paint.Law]

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b m : ℝ} [Freq]

/-! ## Fields at the active scale -/

local notation "X" => V 3

structure Field (a : ℝ) (f : Hy (X → E)) : Prop where
  per : Ev (TPer f)
  tilt (x : Hy X) : TiltAt subpow (N^a) (fun _ => N) f x

variable {f f' : Hy (X → E)}

lemma up (h : a ≤ b) : N^a ≲ₛ N^b :=
  .of_le (Freq.huge.pos.mono (fun h => Real.rpow_nonneg h.le _))
    (Freq.huge.one_lt.mono fun n => Real.rpow_le_rpow_of_exponent_le n.le h)

lemma combine (a b : ℝ) : N^a * N^b ≲ₛ N^(a+b) :=
  .of_ev_eq (Freq.huge.pos.mono fun h => (Real.rpow_add h ..).symm)

namespace Field

lemma mono (h : Field a f) (e : a ≤ b) : Field b f :=
  ⟨h.per, fun x => (h.tilt x).mono (up e)⟩

lemma nice (h : Field a f) : NicePer f :=
  ⟨h.per, fun k => (ev_forall.mpr (fun x => (h.tilt x).cd k)).mono fun p =>
    contDiff_iff_contDiffAt.mpr p⟩

lemma congr (h : Field a f) (e : Ev (f = f')) : Field a f' :=
  ⟨(h.per.and e).mono fun ⟨g, e⟩ => e ▸ g, fun x =>
    (h.tilt x).congr (e.mono fun e => by rw [e])⟩

lemma const (c : Hy E) (hc : ‖c‖ ≲ₛ N^a) : Field a (fun _ => c) :=
  ⟨.of_forall (fun _ _ => rfl), fun _ => .const (Freq.huge.pos.mono fun h _ => h.ne') hc⟩

lemma add (h : Field a f) (g : Field a f') : Field a (f + f') :=
  ⟨(h.per.and g.per).mono fun ⟨g, h⟩ => g.add h, fun x => (h.tilt x).add (g.tilt x)⟩

lemma map (h : Field a f) (L : E →L[ℝ] F) : Field a (fun x => L (f x)) :=
  ⟨h.per.mono fun h => h.map _, fun x => (h.tilt x).map L⟩

lemma bilinear (h : Field a f) {g : Hy (X → F)} (k : Field b g) (L : E →L[ℝ] F →L[ℝ] G) :
    Field (a+b) (fun x => L (f x) (g x)) :=
  ⟨(h.per.and k.per).mono fun ⟨h, k⟩ x i => by beta_reduce; rw [h, k],
    fun x => ((h.tilt x).bilinear L (k.tilt x)).mono (combine ..)⟩

lemma param [Later] {c : Hy (ℝ → X → E → F)} (h : Field 0 f) (hc : MacroParam c)
    (t : Hy ℝ) : Field 0 (fun x => c t x (f x)) := by
  refine ⟨(h.per.and hc.per).mono (fun ⟨h, k⟩ x i => by beta_reduce; rw [h, k t]), fun x => ?_⟩
  have tx : ShiftJet subpow (fun y => (t, y)) x := .prodMk .const .id
  have ht := h.tilt x
  simp only [Real.rpow_zero] at ht ⊢
  refine TiltAt.post_centered (f := fun y => ((t, y), f y)) ?_ ((hc.jet _).mono_budget sharp_le)
  exact (TiltAt.of_all tx (fun _ => Freq.large.bound)).prodMk ht.centered

end Field

/-! ## Potential class -/

variable [Fintype I] [Fintype J]

structure Y (a : ℝ) (u : Hy (FSeq 3 I)) : Prop where
  nice : NiceSeq u
  synth : Field a (vsynth u)

lemma Field.analyze {g : Hy (X → Arr I)} (h : Field a g) : Y a (vanalyze g) :=
  ⟨h.nice.vanalyze, h.congr (h.nice.vsynth_vanalyze.mono Eq.symm)⟩

variable {u v : Hy (FSeq 3 I)}

namespace Y

lemma mono (h : Y a u) (e : a ≤ b) : Y b u :=
  ⟨h.nice, h.synth.mono e⟩

lemma congr (h : Y a u) (e : Ev (u = v)) : Y a v :=
  ⟨h.nice.congr e, h.synth.congr (e.mono fun e => by rw [e])⟩

lemma add (h : Y a u) (g : Y a v) : Y a (u + v) :=
  ⟨h.nice.add g.nice, by simp only [map_add]; exact h.synth.add g.synth⟩

lemma scale (h : Y a u) {c : Hy ℝ} (hc : c ≲ₛ N^b) : Y (b+a) (c • u) := by
  have b := (Field.const c (by simpa only [Real.norm_eq_abs] using hc.abs)).bilinear h.synth
    (ContinuousLinearMap.lsmul ℝ ℝ)
  exact b.analyze.congr (h.nice.vanalyze_vsynth.mono fun e => by
    change vanalyze (c • vsynth u) = _
    rw [LinearMap.map_smul_of_tower, e])

lemma scaleTo (h : Y a u) {c : Hy ℝ} (e : c ≲ₛ N^(b-a)) : Y b (c • u) :=
  (h.scale e).mono (sub_add_cancel _ _).le

lemma ball (h : Y a u) (k : ℕ) : OBall subpow (vsob k) u (N^a * N^k) :=
  (GBound.tor_of_jet h.synth.per
    (fun x => (h.synth.tilt x).jet (fun _ => .refl _) Freq.large.bound k)).tor_vanalyze.congr
      h.nice.vanalyze_vsynth

lemma timelinePrice (h : Y a u) : OBall subpow (vsob 0.9) u (N^(a+0.9)) := by
  have p := read_interpolate (h.ball 0) (h.ball 1) (θ := 0.9) ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, zero_add, pow_one, pow_zero] at p
  refine p.trans (.of_ev_eq (Freq.huge.pos.mono fun h => ?_))
  rw [abs_of_pos (Real.rpow_pos_of_pos h _), abs_of_pos (mul_pos (Real.rpow_pos_of_pos h _) h),
    Real.mul_rpow (Real.rpow_pos_of_pos h _).le h.le, ← mul_assoc, ← Real.rpow_add
      (Real.rpow_pos_of_pos h _), sub_add_cancel, Real.rpow_one, Real.rpow_add h]

lemma active (h : Y 0 u) : Active u :=
  fun j => by simpa only [Real.rpow_zero, one_mul] using h.ball j

end Y

/-! ## Dyadic characterization -/

def Order (a : ℝ) (u : Hy (FSeq 3 I)) :=
  Active u ∧ ∀ p : Hy ℝ, Dyad p → Peak subpow (lpBand p u) (p^a/N^a)

section

variable [Later] [QTAPI] {T : Hy (FOp 3 I J)}

lemma Order.value (h : Order a u) (hT : InkOp paint subpow m T) (hm : -a ≤ m) (x : Hy X) (i : Hy J) :
    ‖vsynth (T u) x i‖ ≲ₛ N^m := by
  let L : Hy (FSeq 3 I →ₗ[ℂ] ℂ) :=
    LinearMap.proj i ∘ₗ LinearMap.proj x ∘ₗ vsynth ∘ₗ T
  have tiny (v : Hy (FSeq 3 I)) (hv : RBall poly.Little (vsob (2+m)) v 1) :
      ‖L v‖ ≲ₛ N^m :=
    eval_cost (by norm_num : (1.5:ℝ) < 2) ((hT.ord.bd 2).ap₁
      (hv.tiny_big (Freq.huge.same_poly_rpow (.const m)))) x i
  have piece (p : Hy ℝ) (hp : Dyad p) : ‖L (lpBand p u)‖ ≲ₛ N^m := by
    by_cases c : p ≲ₛ N
    · refine (InkOp.peak_synthesis hT hp (hp.one_le.mono fun g => supported_lpBand g _) (h.2 p hp)
        x i).trans ?_
      have c' := c.rpow (Budget.subpow_powers ..) (.const (m+a))
        (.of_forall (show 0 ≤ m+a by linarith only [hm])) (Freq.huge.pos.mono fun h => h.le)
      refine (.trans (.of_ev_eq (hp.pos.mono fun g => ?_))
        ((c'.mul (.refl ((N^a)⁻¹))).trans (.of_ev_eq (Freq.huge.pos.mono fun g => ?_))))
      · rw [Real.rpow_add g, div_eq_mul_inv, mul_assoc]
      · rw [Real.rpow_add g, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos g a).ne']
    · exact tiny _ (h.1.high_band (.lp hp.one_le) c _)
  let q : Hy ℝ := 2 ^ binary (8*N^2)
  have qq : Ev (8*N^2 < q*2) :=
    Freq.huge.one_lt.mono fun hn => by
      dsimp only [q]
      rw [← pow_succ]
      exact (binary_spec (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ hn.le))).2
  have tail := tiny _ (h.1.high_cut (p := q) (.of_forall (pow_pos (by norm_num) _))
    (by fgrow [Freq.huge.pos, Freq.large, qq]) _)
  have sum := GRel.norm_hsum_const (s := dyads N) (f := fun p => L (lpBand p u))
    (R := subpow.Bound) piece
  have e : Ev (L u = L (u - lpLow q u) + ∑ p ∈ dyads N, L (lpBand p u)) :=
    .of_forall (by
      intro
      rw [← map_sum, ← LinearMap.sum_apply, sum_powers_lpBand, ← map_add, sub_add_cancel])
  change ‖L u‖ ≲ₛ N ^ m
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (e.mono fun e => (congrArg norm e).le.trans (norm_add_le ..))) (tail.add ?_)
  fgrow [sum, dyads_card]

lemma Order.op (h : Order a u) (hT : InkOp paint subpow m T) (hm : -a ≤ m) : Y m (T u) := by
  have nice := ord_nice hT.ord h.1.fits
  refine ⟨nice, nice.vsynth.1, fun x => ⟨Freq.huge.pos.mono (fun n _ => n.ne'),
    fun k => (nice.vsynth.2 k).mono fun g => g.contDiffAt, fun l => ?_⟩⟩
  have d : InkOp paint subpow l.length (vdiffsOp (I := J) l) := by
    induction l with
    | nil =>
      simp only [vdiffsOp_nil, List.length_nil, Nat.cast_zero]
      exact .id
    | cons i l ih =>
      simp only [vdiffsOp_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1]
      exact (InkOp.diff i).comp ih
  have b : AllJetAt subpow (N^(l.length + m))
      (fun _ : ℝ => vsynth (vdiffsOp l (T u)) x) 0 :=
    .pi fun i => .const (h.value (d.comp hT) (hm.trans (le_add_of_nonneg_left (by positivity))) x i)
  simp only [TiltAt.prod_map_const]
  refine Budget.Bound.trans (.of_ev_eq ((nice.pds_vsynth l).mono fun e => by rw [e]))
    (b.val.trans (.of_ev_eq (Freq.huge.pos.mono fun n => ?_)))
  rw [Real.rpow_add n, Real.rpow_natCast, mul_comm]

omit [Later] in
lemma Y.band (h : Y a u) (hT : StdOp subpow m T) {p : Hy ℝ} (hp : Dyad p)
    (e : Ev (lpBand p (T u) = T (lpBand p u))) :
    Peak subpow (lpBand p (T u)) (p^m * N^a) := by
  refine ⟨hp.one_le.mono fun p => (supported_lpBand p _).finSupp (finite_ann ..), fun x i => ?_⟩
  have k : StdOp subpow m (T ∘ₗ lpBand p) := by
    simpa only [add_zero] using hT.comp (StdOp.lpBand (.of_le (.of_forall zero_le_one) hp.one_le))
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (e.mono fun e => ?_)) (k.sup_synth hp.one_le ((AnnularIn.band hp.one_le).comp _)
     h.nice.summable (fun y => (h.synth.tilt y).val) x)
  rw [e]
  exact norm_le_pi_norm _ _

omit [Later] in
lemma Y.order (h : Y 0 u) : Order 0 u :=
  ⟨h.active, fun p hp => by
    simpa only [Real.rpow_zero, LinearMap.id_apply, one_mul, div_one]
      using h.band .id hp (.of_forall rfl)⟩

lemma Y.op (h : Y a u) (hT : InkOp paint subpow m T) (hm : 0 ≤ m) : Y (m+a) (T u) := by
  have g : Y 0 (N^(-a) • u) := h.scaleTo (by simp only [zero_sub]; exact .refl _)
  refine ((g.order.op hT (by simpa)).scaleTo (c := N^a)
    (by simp only [add_sub_cancel_left]; exact .refl _)).congr (Freq.huge.pos.mono fun n => ?_)
  rw [LinearMap.map_smul_of_tower, smul_smul, ← Real.rpow_add n, add_neg_cancel,
    Real.rpow_zero, one_smul]

abbrev potential (a : ℝ) : FOp 3 I I := weightOp (vsob (-a))

lemma Y.potential (ha : 0 ≤ a) (h : Y (-a) u) : Order a (weightOp (vsob a) u) := by
  refine ⟨((h.op (paint := .std) (StdOp.weight a) ha).mono (by simp)).active, fun p hp =>
    (h.band (StdOp.weight a) hp (.of_forall (funext fun _ => ?_))).trans ?_⟩
  · rw [lpBand_apply, weightOp_apply, weightOp_apply, lpBand_apply, mul_left_comm]
  · exact .of_ev_eq (Freq.huge.pos.mono fun n => by rw [Real.rpow_neg n.le, div_eq_mul_inv])

lemma order_iff (ha : 0 ≤ a) : Order a u ↔ Y (-a) (potential a u) := by
  constructor
  · intro g
    exact g.op (paint := .std) (StdOp.weight (-a)) le_rfl
  · intro g
    simpa only [potential, vsob_neg, weightOp_cancel_inv_left] using g.potential ha

omit [Later] [QTAPI] [Fintype I] in
lemma profile_iff : Profile u ↔ Order 1 u := by
  simp only [Order, Real.rpow_one]
  exact ⟨fun h => ⟨h.active, h.peak⟩, fun h => ⟨h.1, h.2⟩⟩

lemma profile_op (h : Profile u) (hT : StdOp subpow 0 T) : Profile (T u) := by
  have g := profile_iff.mp h
  rw [profile_iff, order_iff zero_le_one]
  simpa only [add_zero, LinearMap.comp_apply] using
    g.op (paint := .std) ((StdOp.weight (-1)).comp hT) (by simp)

end

lemma of_source [Later] (h : ∀ r, OBall sharp (vsob r) u 1) : Y 0 u :=
  have g : RSeq subpow.Bound u (N ^ (0:ℝ)) := fun r => by simpa using (h r).mono sharp_le
  ⟨g.nice, g.nice.vsynth.1, fun x => .of_all (fun k => g.vsynth.jet k x) (fun _ => Freq.large.bound)⟩

/-! ## Physical paths

Here and below, paths live on the time axis already magnified to N scale.
-/

variable {k : ℕ}

def FD (g g' : ℝ → X → E) := ∀ t x, HasDerivAt (fun s => g s x) (g' t x) t

abbrev Fields (a : ℝ) (k : ℕ) :=
  DChain (α := Hy (ℝ → X → E)) (fun g => ∀ t : Hy ℝ, Field a (g t))
    (fun g g' => Ev (FD g g')) k

def slow (n t : ℝ) := n⁻¹ * t

omit [Freq] in
lemma slow_deriv (n t : ℝ) : HasDerivAt (slow n) n⁻¹ t := by
  simpa only [mul_one] using! (hasDerivAt_id' t).const_mul n⁻¹

namespace Fields

variable {g g' : Hy (ℝ → X → E)}

lemma mono (h : Fields a k g) (e : a ≤ b) : Fields b k g :=
  DChain.mono h fun _ h t => (h t).mono e

lemma congr (h : Fields a k g) (e : Ev (g = g')) : Fields a k g' :=
  h.change (fun t => (h.head t).congr (e.mono fun e => by rw [e]))
    (fun _ d => (d.and e).mono fun ⟨d, e⟩ => by rwa [← e])

lemma const (c : Hy E) (hc : ‖c‖ ≲ₛ N^a) : Fields a k (fun _ _ => c) :=
  DChain.steady (y := fun _ _ => 0) (fun _ => Field.const c hc)
    (.of_forall (fun t _ => hasDerivAt_const t c))
    (fun _ => Field.const 0 (by simp only [norm_zero]; exact .zero))
    (.of_forall (fun t _ => hasDerivAt_const t _))

lemma add (h : Fields a k g) (h' : Fields a k g') : Fields a k (g+g') :=
  h.map₂ h' (fun f g [UIdx] => f + g) (fun _ _ h k t => (h t).add (k t))
    (fun _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ t x => (d t x).add (e t x))

lemma map (h : Fields a k g) (L : E →L[ℝ] F) : Fields a k (fun t x => L (g t x)) :=
  DChain.map h (fun f [UIdx] t x => L (f t x)) (fun _ h t => (h t).map L)
    (fun _ _ _ _ d => d.mono fun d t x => L.hasFDerivAt.comp_hasDerivAt t (d t x))

lemma bilinear (h : Fields a k g) {f : Hy (ℝ → X → F)} (j : Fields b k f)
    (L : E →L[ℝ] F →L[ℝ] G) : Fields (a+b) k (fun t x => L (g t x) (f t x)) :=
  h.product j (fun g f [UIdx] t x => L (g t x) (f t x)) (fun g f [UIdx] => g+f)
    (fun _ _ h j t => (h t).bilinear (j t) L)
    (fun _ _ _ _ _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ t x =>
      (L.hasFDerivAt.comp_hasDerivAt t (d t x)).clm_apply (e t x))
    (fun _ _ _ => add)

variable {c : Hy (ℝ → X → E → F)}

def joint (c : ℝ → X → E → F) (z : (ℝ × X) × E) := c z.1.1 z.1.2 z.2

omit [Freq] in
lemma macro_d (h : MacroParam c) :
    MacroParam (fun t x w => fderiv ℝ (joint c) ((t, x), w)) := by
  refine ⟨h.per.mono fun p t x i => funext fun w => ?_, fun z => (h.jet z).fderiv⟩
  beta_reduce
  have e : ((t, x+grid i), w) = ((t, x), w) + ((0, grid i), 0) := by
    simp only [Prod.mk_add_mk, add_zero]
  have f : (fun z => joint c (z+((0, grid i), 0))) = joint c := by
    funext ⟨⟨t, x⟩, w⟩
    simp only [Prod.mk_add_mk, add_zero, joint]
    rw [p t]
  rw [e, ← fderiv_comp_add_right, f]

lemma vector (h : Fields 0 k g) :
    Fields 0 k (fun t x => (((N⁻¹, 0) : ℝ × X), g t x)) := by
  have c : ‖(((N⁻¹, 0) : ℝ × X), (0:E))‖ ≲ₛ N ^ (0:ℝ) := by
    simp only [Prod.norm_def, norm_zero, max_eq_left (abs_nonneg (_:ℝ)), Real.norm_eq_abs]
    fgrow [Freq.huge.one_lt]
  refine ((const _ c).add (h.map (ContinuousLinearMap.inr ..))).congr ?_
  exact .of_forall (by
    intro
    funext t x
    simp only [Pi.add_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add])

lemma param [Later] (h : Fields 0 k g) (hc : MacroParam c) :
    Fields 0 k (fun t x => c (slow N t) x (g t x)) := by
  induction k generalizing F g with
  | zero => exact DChain.base (fun t => (h.head t).param hc _)
  | succ k ih =>
    obtain ⟨g', d, k'⟩ := h.next
    have k' : Fields 0 k g' := k'
    refine DChain.succ (fun t => (h.head t).param hc _) ?_
      (((vector k').bilinear (ih h.lower (macro_d hc)) (ContinuousLinearMap.apply ℝ F)).mono
        (by simp))
    exact (d.and (hc.smooth 1)).mono fun ⟨d, cd⟩ t x =>
      ((cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (((slow_deriv N t).prodMk (hasDerivAt_const t x)).prodMk (d t x)))

end Fields

/-! ## Array paths -/

abbrev Tracks (a : ℝ) (k : ℕ) :=
  DChain (α := Hy (ℝ → FSeq 3 I)) (fun y => ∀ t : Hy ℝ, Y a (y t))
    (fun y y' => Ev (PathDerivOn univ y y')) k

variable {y y' : Hy (ℝ → FSeq 3 I)}

namespace Tracks

lemma mono (h : Tracks a k y) (ab : a ≤ b) : Tracks b k y :=
  DChain.mono h (fun _ h t => (h t).mono ab)

lemma congr (h : Tracks a k y) (e : Ev (y = y')) : Tracks a k y' :=
  h.change (fun t => (h.head t).congr (e.mono fun e => by rw [e]))
    (fun _ d => (d.and e).mono fun ⟨d, e⟩ => by rwa [← e])

lemma add (h : Tracks a k y) (g : Tracks a k y') : Tracks a k (y + y') :=
  h.map₂ g (fun y y' [UIdx] => y + y') (fun _ _ h g t => (h t).add (g t))
    (fun _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ => d.add e)

lemma fits (h : ∀ t : Hy ℝ, Y a (y t)) (s : ℝ) : Ev (FitsOn univ (vsob s) y) :=
  Timeline.fits (fun t => ((h t).ball ⌈s⌉₊).vsob_weak (Nat.le_ceil s))

lemma op [Later] [QTAPI] (h : Tracks a k y) {A : Hy (ℝ → FOp 3 I J)}
    (g : OpSmooth m k A paint) (hm : 0 ≤ m) :
    Tracks (m+a) k (fun t => A t (y t)) :=
  g.product h (fun x y [UIdx] t => x t (y t)) (fun x y [UIdx] => x+y)
    (fun _ _ g h t => (h t).op ((g t).mono_budget sharp_le) hm)
    (fun _ _ _ _ g h g' h' => OpSmooth.apply_deriv g g' (fits h _) (fits h' _))
    (fun _ _ _ => add)

lemma synthDeriv (g : ∀ t : Hy ℝ, Y a (y' t)) (d : Ev (PathDerivOn univ y y')) :
    Ev (FD (fun t => vsynth (y t)) (fun t => vsynth (y' t))) := by
  have b (x : Hy X) : OBd subpow (vsob 2) 1 (LinearMap.proj x ∘ₗ vsynth (n := 3) (I := I)) 1 :=
    .of_ap_one fun u h => .of_coord_weight (z := 1)
      (FinSupp.fits (by exact Set.toFinite _) _) (fun i => by
        simp only [mul_one, Wt.one_apply, one_mul]
        exact eval_cost (by norm_num) h x i)
  have m : Ev (∀ x : X, Maps (vsob 2) 1 (LinearMap.proj x ∘ₗ vsynth (I := I))) :=
    ev_forall.mpr fun x => (b x).maps
  filter_upwards [d, fits g 2, m] with _ d f m t x
  exact hasDerivAt_pi.mpr fun i => hasDerivWithinAt_univ.mp
    ((m x).path d convex_univ f i t trivial)

lemma synth (h : Tracks a k y) : Fields a k (fun t => vsynth (y t)) :=
  h.map (fun y [UIdx] t => vsynth (y t)) (fun _ h t => (h t).synth)
    (fun _ _ _ g => synthDeriv g)

end Tracks

open MeasureTheory Filter

omit [Freq] in
lemma FD.analyze {g g' : ℝ → X → Arr I} (d : FD g g') (h : ∀ t, Continuous (g t))
    (h' : ∀ t, Continuous (g' t)) {C : ℝ} (b : ∀ t x, ‖g' t x‖ ≤ C) :
    PathDerivOn univ (fun t => vanalyze (g t)) (fun t => vanalyze (g' t)) := by
  intro i t _
  have ci (t) : Continuous (fun x => g t x i.2) := (continuous_apply _).comp (h t)
  have cj (t) : Continuous (fun x => g' t x i.2) := (continuous_apply _).comp (h' t)
  simp only [vanalyze_apply, analyze_eq (integrable_tvol (ci _)), analyze_eq (integrable_tvol (cj _))]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t x => osc (-i.1) x * g' t x i.2)
    (F := fun t x => osc (-i.1) x * g t x i.2) univ_mem
    (.of_forall fun s => ((continuous_osc _).mul (ci s)).aestronglyMeasurable)
    (integrable_tvol ((continuous_osc _).mul (ci _)))
    (((continuous_osc _).mul (cj _)).aestronglyMeasurable)
    (.of_forall fun x t _ => ?_) (integrable_const C)
    (.of_forall fun x t _ => ((hasDerivAt_pi.mp (d t x)) i.2).const_mul _)
    ).2.hasDerivWithinAt
  rw [norm_mul, norm_osc, one_mul]
  exact (norm_le_pi_norm _ _).trans (b _ _)

lemma Fields.analyze {g : Hy (ℝ → X → Arr I)} (h : Fields a k g) :
    Tracks a k (fun t => vanalyze (g t)) := by
  refine DChain.map h (fun g [UIdx] t => vanalyze (g t)) (fun _ h t => (h t).analyze) ?_
  intro g g' h h' d
  obtain ⟨C, _, _, b⟩ := GRel.uniform (R := subpow.Bound) (fun _ => True)
    (fun z : ℝ × X => ‖g' z.1 z.2‖) (fun _ => N^a)
    (fun _ _ => ((h' _).tilt _).val)
  have c : Ev (∀ t, Continuous (g t)) := ev_forall.mpr fun t => (h t).nice.continuous
  have c' : Ev (∀ t, Continuous (g' t)) := ev_forall.mpr fun t => (h' t).nice.continuous
  filter_upwards [d, b, c, c'] with _ d b c c'
  exact d.analyze c c' fun t x => (le_abs_self _).trans (b (t, x) trivial)

omit [Freq] in
lemma ext {α β : Type} {f g : Hy (α → β)} (h : ∀ x : Hy α, Ev (f x = g x)) : Ev (f = g) :=
  (show Ev (∀ x, f x = g x) from ev_forall.mpr h).mono fun e => funext e

lemma Tracks.times (h : Tracks a k y) {c : Hy (ℝ → ℝ)} (hc : Fields b k (fun t _ => c t)) :
    Tracks (b+a) k (fun t => c t • y t) := by
  refine (hc.bilinear h.synth (ContinuousLinearMap.lsmul ..)).analyze.congr
    (ext fun t => (h.head t).nice.vanalyze_vsynth.mono fun e => ?_)
  change vanalyze (c t • vsynth (y t)) = _
  rw [LinearMap.map_smul_of_tower, e]

lemma Tracks.scale (h : Tracks a k y) {c : Hy ℝ} (hc : c ≲ₛ N^(b-a)) : Tracks b k (c • y) :=
  (h.times (Fields.const c (by simpa only [Real.norm_eq_abs] using hc.abs))).mono
    (sub_add_cancel _ _).le

/-! ## Rescaling the operators -/

omit [Freq] [Fintype I] in
lemma slow_path {u v : ℝ → FSeq 3 I} (h : PathDerivOn univ u v) (n : ℝ) :
    PathDerivOn univ (fun t => u (slow n t)) (fun t => n⁻¹ • v (slow n t)) :=
  fun i t _ => ((hasDerivWithinAt_univ.mp (h i _ trivial)).scomp t
    (slow_deriv n t)).hasDerivWithinAt

lemma tracks_slow [Later] (h : ArraySmooth k y) : Tracks 0 k (fun t => y (slow N t)) := by
  induction k generalizing y with
  | zero => exact DChain.base fun _ => of_source (h.ball _)
  | succ k ih =>
    obtain ⟨y', d, h'⟩ := h.next
    exact DChain.succ (fun _ => of_source (h.ball _))
      (d.mono fun d => slow_path d N)
      ((ih h').scale (c := N⁻¹) (by fgrow [Freq.huge.one_lt]))

lemma op_slow {A : Hy (ℝ → FOp 3 I J)} (h : OpSmooth m k A paint) :
    OpSmooth m k (fun t => A (slow N t)) paint := by
  induction k generalizing A with
  | zero => exact DChain.base (fun _ => h.ink _)
  | succ k ih =>
    obtain ⟨B, d, h'⟩ := h.next
    refine DChain.succ (fun _ => h.ink _) ?_ ((ih h').rsmul (c := N⁻¹)
      (.of_le (Freq.huge.pos.mono (fun g => (inv_pos.mpr g).le))
        (Freq.huge.one_lt.mono fun g => inv_le_one_of_one_le₀ g.le)))
    exact d.mono fun d j i t _ =>
      ((hasDerivWithinAt_univ.mp (d j i _ trivial)).scomp t (slow_deriv N t)).hasDerivWithinAt

/-! ## Joint jets -/

lemma Fields.continuous {g : Hy (ℝ → X → E)} (h : Fields a (k+1) g) :
    Ev (Continuous (Function.uncurry g)) := by
  obtain ⟨g', d, k⟩ := h.next
  have c : Ev (∀ t, Continuous (g t)) := ev_forall.mpr fun t => (h.head t).nice.continuous
  obtain ⟨C, _, pos, b⟩ := GRel.uniform (R := subpow.Bound) (fun _ => True)
    (fun z : ℝ × X => ‖g' z.1 z.2‖) (fun _ => N^a)
    (fun _ _ => ((k.head _).tilt _).val)
  filter_upwards [d, c, pos, b] with _ d c p b
  refine continuous_prod_of_continuous_lipschitzWith _ ⟨C*|N^a|, by positivity⟩ c fun x => ?_
  change LipschitzWith _ (fun t => g t x)
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (d t x).differentiableAt) (fun t => ?_)
  rw [(d t x).deriv]
  exact (le_abs_self ‖g' t x‖).trans (b (t, x) trivial)

local notation "Z" => ℝ × X

def zoom (n : ℝ) (y : ℝ → FSeq 3 I) (z : Z) : Arr I := vsynth (y z.1) (n⁻¹ • z.2)

abbrev Joint (a : ℝ) (k : ℕ) (f : Hy (Z → E)) :=
  ∀ z : Hy Z, JetAt subpow k (N^a) f z

lemma Joint.cont {f : Hy (Z → E)} (h : Joint a k f) : Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt, ev_forall]
  exact fun z => (h z).cd.mono fun g => g.continuousAt

open ContinuousLinearMap

lemma Joint.step {f : Hy (Z → E)} {L : Hy (Z → ℝ →L[ℝ] E)} {M : Hy (Z → X →L[ℝ] E)}
    (hf : ∀ z : Hy Z, ‖f z‖ ≲ₛ N^a)
    (l : Joint a k L) (m : Joint a k M)
    (dl : Ev (∀ z : Z, HasFDerivAt (fun x => f (x, z.2)) (L z) z.1))
    (dm : Ev (∀ z : Z, HasFDerivAt (fun x => f (z.1, x)) (M z) z.2)) :
    Joint a (k+1) f := by
  have j : Joint a k (fun z => (L z).coprod (M z)) :=
    fun z => ((l z).map ((compL ℝ (ℝ × X) ℝ E).flip (fst ℝ ℝ X))).add
      ((m z).map ((compL ℝ (ℝ × X) X E).flip (snd ℝ ℝ X)))
  intro z
  refine (j z).of_hasFDerivAt (hf z) ?_
  filter_upwards [dl, dm, l.cont, m.cont] with _ dl dm cl cm
  exact .of_forall fun _ => (hasStrictFDerivAt_uncurry_coprod
    (f := Function.curry f) (f₁ := Function.curry L) (f₂ := Function.curry M)
    (.of_forall dl) (.of_forall dm) cl.continuousAt cm.continuousAt).hasFDerivAt

lemma Tracks.value (h : Tracks a k y) (z : Hy Z) : ‖zoom N y z‖ ≲ₛ N^a :=
  ((h.head _).synth.tilt _).val

def part (n : ℝ) (y : ℝ → FSeq 3 I) (i : Fin 3) (t : ℝ) :=
  n⁻¹ • vdiffOp i (y t)

lemma Tracks.part_deriv (h : Tracks a k y) :
    Ev (∀ z : Z, HasFDerivAt (fun x => zoom N y (z.1, x))
      (∑ i : Fin 3, smulRightL ℝ X (Arr I) (proj i) (zoom N (part N y i) z)) z.2) := by
  refine ev_forall.mpr fun z => ?_
  have nice := (h.head z.1).nice
  have p : Ev (∀ i, pd i (vsynth (y z.1)) = vsynth (vdiffOp i (y z.1))) :=
    ev_forall.mpr nice.pd_vsynth
  filter_upwards [nice.vsynth.2 1, p] with _ cd p
  simp only [zoom, part, LinearMap.map_smul_of_tower, Pi.smul_apply]
  have d : Differentiable ℝ (fun x => vsynth (y z.1) (N⁻¹ • x)) :=
    (cd.differentiable (by simp)).comp (differentiable_id.const_smul N⁻¹)
  refine (d z.2).hasFDerivAt.congr_fderiv ?_
  rw [fderiv_comp_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [smul_apply, fderiv_apply_eq_sum_pd, Finset.smul_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p, smul_comm]
  rfl

lemma Tracks.joint [Later] [QTAPI] (h : Tracks a (k+1) y) : Joint a k (zoom N y) := by
  induction k generalizing y with
  | zero =>
    intro z
    refine JetAt.of_order_zero (h.synth.continuous.mono fun c => ?_) (h.value z)
    have : Continuous (zoom N y) :=
      c.comp (continuous_fst.prodMk (continuous_snd.const_smul N⁻¹))
    exact (contDiff_zero.mpr this).contDiffAt
  | succ k ih =>
    obtain ⟨y', d, k'⟩ := h.next
    have k' : Tracks a (k+1) y' := k'
    have l : Joint a k (fun z => smulRightL ℝ ℝ (Arr I) (.id ..) (zoom N y' z)) :=
      fun z => (ih k' z).map _
    have u : Tracks a (k+1) y := h.lower
    have kp (i) : Tracks a (k+1) (part N y i) :=
      (u.op (.const (StdOp.diff i)) zero_le_one).scale (c := N⁻¹)
        (.of_ev_eq (Freq.huge.pos.mono fun n => by
          rw [show a - (1+a) = -1 by ring, Real.rpow_neg n.le, Real.rpow_one]))
    refine Joint.step h.value l (fun z => JetAt.sum ?_) ?_ h.part_deriv
    · exact fun i _ => (ih (kp i) z).map _
    · exact (synthDeriv k'.head d).mono fun d z => (d z.1 (N⁻¹ • z.2)).hasFDerivAt

/-! ## Converse: joint jets to tracks -/

structure Sway (a : ℝ) (g : Hy (ℝ → X → E)) : Prop where
  per : Ev (∀ t, TPer (g t))
  jet (z : Hy Z) : AllJetAt subpow (N^a) (fun p : Z => g p.1 (N⁻¹ • p.2)) z

variable {g : Hy (ℝ → X → E)}

lemma Sway.field (h : Sway a g) (t : Hy ℝ) : Field a (g t) := by
  refine ⟨h.per.mono (fun p => p t), fun x => ?_⟩
  rw [TiltAt.iso_zoom_iff (Freq.huge.pos.mono fun n => n.ne')]
  have sh : ShiftJet subpow (fun y : X => (t, N • x + y)) 0 :=
    .prodMk .const (.add .const .id)
  refine (sh.post (h.jet _)).congr (Freq.huge.pos.mono fun n => .of_forall fun y => ?_)
  beta_reduce
  rw [smul_add, inv_smul_smul₀ n.ne']

lemma Sway.next (h : Sway a g) :
    ∃ g' : Hy (ℝ → X → E), Ev (FD g g') ∧ Sway a g' := by
  let g' : Hy (ℝ → X → E) := fun t x => deriv (fun s => g s x) t
  let f : Hy (Z → E) := fun z => g z.1 (N⁻¹ • z.2)
  let v : Z := (1, 0)
  have d : Ev (∀ t x, HasDerivAt (fun s => g s (N⁻¹ • x))
      (fderiv ℝ f (t, x) v) t) := ev_forall.mpr fun t => ev_forall.mpr fun x =>
    ((h.jet (t, x)) 1).cd.mono fun cd =>
      (cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := f)
        (l' := fderiv ℝ f (t, x)) (f := fun s => (s, x)) t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  refine ⟨g', ?_, ?_, fun z => ?_⟩
  · filter_upwards [d, Freq.huge.pos] with _ d n t x
    have q := d t (N • x)
    rw [inv_smul_smul₀ n.ne'] at q
    exact q.differentiableAt.hasDerivAt
  · exact h.per.mono fun p t x i => congrArg (fun f => deriv f t) (funext fun s => p s x i)
  · exact ((h.jet z).fderiv.map (apply ℝ E v)).congr (d.mono fun d =>
      .of_forall fun p => (d _ _).deriv)

lemma Sway.fields (h : Sway a g) : Fields a k g := by
  induction k generalizing g with
  | zero => exact DChain.base h.field
  | succ k ih =>
    obtain ⟨_, d, j⟩ := h.next
    exact DChain.succ h.field d (ih j)

lemma track_of_joint (h : ∀ k, Joint a k (zoom N y))
    (r : Ev (∀ t, vanalyze (vsynth (y t)) = y t)) : Tracks a k y :=
  have s : Sway a (fun t => vsynth (y t)) :=
    ⟨.of_forall (fun _ => tper_vsynth _), fun z k => h k z⟩
  s.fields.analyze.congr (r.mono fun r => funext r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo
