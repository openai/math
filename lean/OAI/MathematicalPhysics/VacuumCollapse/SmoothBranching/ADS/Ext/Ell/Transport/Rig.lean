module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Armor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Span
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak

/-!
# Path estimates and raw operators

Contents:
* Output estimates (and gain) under abstract kernel bounds
* Supply of bounds under hypotheses on the nominal geometry
* Raw proof concluding at `Transport.theory`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false
public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

/-!
## Kernel estimates and runaway gain

Two easy uses of a smooth ray kernel:

* At pitches above the kernel pitch, pass the estimate through
  by the ordinary product rule under both integrals.
* When the incoming pitch costs more than all kernel costs (the
  runaway case), output estimates hold at a *better* pitch. No more
  derivatives needed. To see it pointwise in integration time,
  reparametrize t = s². If s is small, the factor s already pays for
  a pitch gain. If s is not small, freeze the source coordinate
  completely via translation of the offset integration variable
  (`Ray.shifted`), gaining from full kernel smoothness.
-/
section

open Ultra Filter MeasureTheory Pump Press Kernels Track Loom
open scoped Topology ContDiff unitInterval Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {b : Budget} {p : Pitch} {k : ℕ} {C : Hy ℝ}
  {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α : Type} [Nonempty α]

omit [NormedSpace ℝ E] in
lemma nb_sum {s : Hy (Finset α)} {f : Hy (α → E)}
    (hf : ∀ i : Hy α, Ev (i ∈ s) → ‖f i‖ ≲[b] C) :
    ‖∑ i ∈ s, f i‖ ≲[b] (s.card : ℝ) * C := by
  obtain ⟨D, hd, hp, h⟩ := b.uniform (· ∈ s) (fun i => ‖f i‖) (fun _ => C) hf
  refine ⟨D, hd, hp, h.mono fun h => ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.card : ℝ)),
    abs_of_nonneg (norm_nonneg _), mul_left_comm]
  apply norm_sum_le_of_le _ (fun i hi => (le_abs_self _).trans (h i hi)) |>.trans_eq
  simp

lemma nb_int [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : μ s < ⊤)
    {f : Hy (α → E)}
    (hf : ∀ i : Hy α, Ev (i ∈ s) → ‖f i‖ ≲[b] C) :
    ‖∫ i in s, f i ∂μ‖ ≲[b] C := by
  obtain ⟨D, hd, hp, h⟩ := b.uniform (· ∈ s) (fun i => ‖f i‖) (fun _ => C) hf
  refine .trans (y := C * μ.real s) ⟨D, hd, hp, h.mono fun h => ?_⟩ (by ugrow [])
  rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg measureReal_nonneg, ← mul_assoc]
  exact norm_setIntegral_le_of_norm_le_const hs fun i hi => (le_abs_self _).trans (h i hi)

namespace Key
variable {x : Hy X}

lemma finset {s : Hy (Finset α)} {f : Hy (α → X → E)}
    (hf : ∀ i : Hy α, Ev (i ∈ s) → Key b k p C (f i) x) :
    Key b k p ((s.card : ℝ) * C) (∑ i ∈ s, f i) x := by
  have cd : Ev (∀ i ∈ s, ContDiffAt ℝ k (f i) x) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (hf i hi).cd
  refine Key.mk (cd.mono fun h => ?_) fun j hj => ?_
  · rw [show (∑ i ∈ s, f i) = fun y => ∑ i ∈ s, f i y from funext fun _ => Finset.sum_apply ..]
    exact ContDiffAt.sum h
  · simp only [mul_assoc]
    refine nb_eq (cd.mono fun h => iteratedFDeriv_sum_apply fun i hi =>
      (h i hi).of_le (by exact_mod_cast hj)) ?_
    exact nb_sum fun i hi => (hf i hi).iter hj

lemma integral {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {f : Hy (X → Y → E)} {s : Set Y} (hs : IsCompact s)
    (hc : Ev (ContDiff ℝ ∞ (Function.uncurry f)))
    (h : ∀ y : Hy Y, Ev (y ∈ s) → Key b k p C (fun z => f z y) x) :
    Key b k p C (fun z => ∫ y in s, f z y ∂μ) x := by
  refine (JetAt.setIntegral_compact' (ev_const.mpr hs) (fun y _ => hc.mono fun h => ?_)
    (fun y hy => (h y hy).jet)).mono (by ugrow [])
  exact (h.comp ((contDiff_const.add (contDiff_const.smul contDiff_fst)).prodMk
    contDiff_snd)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma const_reprice {f : Hy (X → E)} {p' : Pitch} (h : Key b k p C f x)
    {D : Hy ℝ} (hr : ∀ j : ℕ, j ≤ k → C * p.rate ^ j ≲[b] D * p'.rate ^ j) :
    Key b k p' D f x :=
  Key.mk h.cd fun j hj => (h.iter hj).trans (hr j hj)

end Key

variable {r : Hy (Ray 4)} {A : Hy (Kernel E)} {f : Hy (V 4 → ℝ)}
  {y : Hy (V 4)} {t : Hy ℝ} {H : Hy ℝ}

lemma slice_short (ca : Ev (ContDiff ℝ ∞ A)) (cf : Ev (ContDiff ℝ ∞ f))
    (ha : ∀ q, Key b k p H (freeze t A) q)
    (hf : ∀ x, Key b k p C f x) :
    Key b k p (C * H) (r.slice (feed A f) t) y := by
  apply Key.integral (compact 4)
  · exact (ca.and cf).mono fun h => (r.cd_push (cd_feed h.1 h.2)).comp
      (contDiff_const.prodMk contDiff_id)
  intro z _
  have j : JetAt b k 1 (fun x => (x - r.shift t z, z) - (y - r.shift t z, z)) y := by
    apply JetAt.prodMk
    · simpa using center_jet y
    · simpa using JetAt.zero
  exact ((hf _).comp_center j.fst).smul' ((ha _).comp_center j)

lemma slice_long {p₀ : Pitch}
    (ca : Ev (ContDiff ℝ ∞ A)) (cf : Ev (ContDiff ℝ ∞ f)) (sm : Ev (Small A))
    (ha : ∀ q, Key b k p₀ H (freeze t A) q)
    (hf : ∀ x : Hy (V 4), ‖f x‖ ≲[b] C)
    (ht : Ev (t ≠ 0)) (h : p₀.rate ≲[b] p.rate * (t * r.width)) :
    Key b k p (C * H) (r.slice (feed A f) t) y := by
  let s : Hy ℝ := t * r.width
  have ne : Ev (s ≠ 0) := ht.mono fun h => mul_ne_zero h r.pos.ne'
  let lift : Hy (V 4 → V 4 → E) := fun x z =>
    feed A f (t, y - r.shift t z, z + s⁻¹ • (x - y))
  refine (Key.integral (f := lift) (μ := volume) (compact 4) ?_ ?_).congr ?_
  · filter_upwards [ca, cf] with j ca cf
    have dz : ContDiff ℝ ∞ (r.shift t) := r.cd_shift.comp (contDiff_const.prodMk contDiff_id)
    exact (cd_feed ca cf).comp (contDiff_const.prodMk
      ((contDiff_const.sub (dz.comp contDiff_snd)).prodMk
        (contDiff_snd.add ((contDiff_const (c := s⁻¹)).smul (contDiff_fst.sub (contDiff_const (c := y)))))))
  · intro z _
    let u : Hy (V 4 → Pair) := fun x => (y - r.shift t z, z + s⁻¹ • (x - y))
    refine (Key.const (hf _)).smul' ((ha _).from_zoom (f := u) ?_)
    change JetAt _ _ _ (fun x => p₀.rate • (u (y + p.rate⁻¹ • x) - u y)) 0
    simp only [u, add_sub_cancel_left, sub_self, smul_zero, add_zero, Prod.mk_sub_mk,
      Prod.smul_mk, smul_smul]
    refine JetAt.zero.prodMk ?_
    change p₀.rate ≲[b] p.rate * s at h
    have h' : p₀.rate * (s⁻¹ * p.rate⁻¹) ≲[b] 1 := by ugrow [h, p.ge, ne]
    exact ((JetAt.id (.const _)).const_smul h').mono (by ugrow [])
  · filter_upwards [sm, ne] with j sm ne
    have c : Continuous fun x => ‖s⁻¹ • (x - y)‖ := by fun_prop
    refine (c.continuousAt.eventually (gt_mem_nhds
      (show ‖s⁻¹ • (y - y)‖ < 1 / 2 by norm_num))).mono ?_
    intro x hx
    have e := r.shifted (sm.feed f) t y (s⁻¹ • (x - y)) hx
    change r.slice _ t (y + s • (s⁻¹ • (x - y))) = _ at e
    rw [smul_inv_smul₀ ne, add_sub_cancel] at e
    exact e

lemma square_time {v : ℝ → E} (hv : Continuous v) :
    ∫ x in I, v x = ∫ s in I, (2 * s) • v (s ^ 2) := by
  have d (s : ℝ) : HasDerivAt (fun s => s ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  simpa [Function.comp_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] using
    (intervalIntegral.integral_deriv_smul_comp (a := 0) (b := 1)
      (fun s _ => d s) (continuous_const.mul continuous_id).continuousOn hv).symm

structure Exchange {l : Hy Loom} (w : Wind b l) (k : ℕ) (p q : Pitch) : Prop where
  base : w.high.rate ≲[b] p.rate
  either : ∀ s : Hy ℝ, Ev (s ∈ I) →
    (∀ j : ℕ, j ≤ k → s * p.rate ^ j ≲[b] q.rate ^ j) ∨
    w.high.rate ≲[b] q.rate * (s ^ 2 * l.θ)

variable {l : Hy Loom} {w : Wind b l} {q : Pitch} {A : Hy (Spools E)}

lemma Exchange.same (hb : w.high.rate ≲[b] p.rate) : Exchange w k p p :=
  ⟨hb, fun s hs => .inl (fun _ _ => by ugrow [unit_bounded (b := b) hs])⟩

lemma Exchange.ride (ex : Exchange w k p q) {A : Hy (Kernel E)}
    (hw : Ev (r.width = l.θ / 4))
    (ca : Ev (ContDiff ℝ ∞ A)) (cf : Ev (ContDiff ℝ ∞ f)) (sm : Ev (Small A))
    (ha : ∀ t : Hy ℝ, Ev (t ∈ I) → ∀ u, Key b k w.high H (freeze t A) u)
    (hf : ∀ x, Key b k p C f x)
    (mode : Bool) :
    Key b k q (C * H) (ride r (feed A f) mode) y := by
  let v : Hy (V 4 → ℝ → E) := fun x s =>
    (2 * s) • r.slice (feed A f) (clock mode (s ^ 2)) x
  have cd := (ca.and cf).mono fun h => r.cd_slice (cd_feed h.1 h.2)
  refine (Key.integral (f := v) (s := I) (μ := volume) isCompact_Icc ?_ ?_).congr ?_
  · exact cd.mono fun h => ((contDiff_const (c := (2:ℝ))).mul contDiff_snd).smul
      (h.comp (((clock_cd _).comp (contDiff_snd.pow 2)).prodMk contDiff_fst))
  · intro s hs
    let τ : Hy ℝ := clock mode (s ^ 2)
    have hs' : Ev (s ^ 2 ∈ I) := hs.mono fun h => by rw [sq]; exact unitInterval.mul_mem h h
    have ht : Ev (τ ∈ I) := hs'.mono fun h => clock_mem mode h
    rcases ex.either s hs with h | h
    · have short := slice_short (y := y) (r := r) ca cf
          (fun u => (ha τ ht u).mono_pitch ex.base) hf
      have c : ‖2 * s‖ ≲[b] s := by ugrow []
      exact ((Key.const c).smul' short).const_reprice fun j hj => by ugrow [h j hj]
    · have ht' : Ev (s ^ 2 ≤ τ) := by
        unfold τ
        cases mode
        · exact .of_forall (le_refl _)
        · exact hs'.mono fun h => h.2
      have req : w.high.rate ≲[b] q.rate * (τ * r.width) := by
        ugrow [h, ht', hs'.mono (fun h => h.1), hw, w.pos]
      have ne : Ev (τ ≠ 0) := by ugrow [req, w.high.ge]
      have c : ‖2 * s‖ ≲[b] 1 := by ugrow [unit_bounded (b := b) hs]
      exact (Key.const c).smul (slice_long ca cf sm (ha τ ht) (fun x => (hf x).val) ne req)
  · exact cd.mono fun h => .of_forall fun x => square_time
      (h.continuous.comp ((clock_cd mode).continuous.prodMk continuous_const))

lemma Wind_card (w : Wind b l) : (fun [UIdx] => (l.net.card : ℝ)) ≲[b] l.θ⁻¹ ^ 4 := by
  have h : Ev ((l.net.card : ℝ) ≤ (2 * count l.θ : ℝ) ^ 4) := by
    refine .of_forall ?_
    intro
    exact_mod_cast card_net l.θ l.W
  have hc : Ev ((count l.θ : ℝ) ≤ 40 / l.θ + 2 + 1) := by
    filter_upwards [w.pos] with j hp using (Nat.ceil_lt_add_one (by positivity)).le
  have pc : Ev (0 ≤ (count l.θ : ℝ)) := .of_forall (by intro; positivity)
  have pn : Ev (0 ≤ (l.net.card : ℝ)) := .of_forall (by intro; positivity)
  ugrow [h, hc, pc, pn, w.pos, w.small]

variable {f : Hy FieldV}

lemma Exchange.shuttle (ex : Exchange w k p q) (ha : Kernels.Fine w k A)
    (cf : Ev (ContDiff ℝ ∞ f)) (hf : ∀ x, Key b k p C f x)
    (mode : Bool) : Key b k q (C * l.θ⁻¹ ^ 9) (l.shuttle A mode f) y := by
  have patch (i : Hy Index) (hi : Ev (i ∈ l.net)) (d : Dir) :
      Key b k q (C * l.θ⁻¹ ^ 5) (fly (l.line i) (A i d) mode d f) y :=
    ex.ride (w.width hi)
      (ha.1.mono fun h => (h _ d).cd)
      (cf.mono fun h => (contDiff_apply ℝ ℝ d).comp h)
      (ha.1.mono fun h => (h _ d).small)
      (ha.2 i hi d) (fun x => (hf x).map (ContinuousLinearMap.proj d)) mode
  refine (Key.finset (C := C * l.θ⁻¹ ^ 5) (fun i hi => ?_)).mono ?_
  · exact (Key.sum (fun d _ => patch i hi d)).congr
      (.of_forall (.of_forall fun _ => Finset.sum_apply ..))
  · ugrow [Wind_card w]

lemma Key.avg (a : AxMean.Action E) {f : Hy (V 4 → E)}
    (cf : Ev (ContDiff ℝ ∞ f)) (hf : ∀ x, Key b k p C f x) :
    Key b k p C (a.avg f) y := by
  apply Key.mk
  · exact cf.mono fun h => (a.cd_avg h).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  intro j hj
  obtain ⟨_, _, _, h⟩ := a.high_ultra cf b j y
  exact h.trans ((hf _).iter hj)

lemma exchange_output (h : Blows b k l) (ex : Exchange h.toWind k p q)
    (cf : Ev (ContDiff ℝ ∞ f)) (hf : ∀ x, Key b k p C f x) :
    Key b k q (C * l.θ⁻¹ ^ 9) (l.cloth f) y ∧
    Key b k q (C * l.θ⁻¹ ^ 9) (l.error f) y :=
  ⟨Key.avg AxMean.matAction ((h.warp.1.and cf).mono fun h => h.1.cd _ h.2)
      (fun _ => ex.shuttle h.warp cf hf false),
    Key.avg AxMean.vecAction ((h.hem.1.and cf).mono fun h => h.1.cd _ h.2)
      (fun _ => ex.shuttle h.hem cf hf true)⟩

section Runaway
open ZoomCalc

variable [Zoom] {u : ℝ}

/-- In runaway (θ price zero), an exchange giving pitch improvement. -/
lemma exchange_gain (z : Wind thin l) (ht : 1 ≲[thin] l.θ)
    (k : ℕ) (hu : 0 < u) :
    ∃ v : ℝ, ∃ hv : 0 ≤ v, v < u ∧ Exchange z k (note hu.le) (note hv) := by
  have hp := z.pos
  have small : z.high.rate ≲[thin] 1 := by
    change (l.θ⁻¹ ^ 2) ^ 2 ≲[thin] 1
    ugrow [hp, ht]
  have e : ∀ᶠ v in 𝓝 u, ∀ j : ℕ, j ≤ k → -(j:ℝ) * v < u / 4 + (-j * u) :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun j _ =>
      (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by
        simpa using (show -(j:ℝ) * u < u / 4 + (-j * u) by linarith)))
  obtain ⟨v, hv, hv', lt⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
    (((lt_mem_nhds (half_lt_self hu)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio u)))).exists
  have hv0 : 0 ≤ v := (half_pos hu).le.trans hv'.le
  refine ⟨v, hv0, lt, small.trans (by ugrow [(note hu.le).ge]), ?_⟩
  intro s hs
  rcases (show s ≲[thin] stepR (u / 4) ∨ stepR (u / 4) ≲[thin] s from Budget.total ..) with h | h
  · left
    intro j hj
    refine (h.mul .rfl).trans ?_
    simp only [note_pow, ← stepR_add]
    exact stepR_thin_iff.mpr (hv j hj).le
  · right
    have h₂ : 1 ≲[thin] (note hv0).rate * (stepR (u / 4) * stepR (u / 4)) := by
      simp only [note, ← stepR_add]
      simpa using stepR_thin_iff.mpr (show -v + (u / 4 + u / 4) ≤ 0 by linarith)
    ugrow [h, h₂, ht, small]

end Runaway
end

section
open Ultra MeasureTheory Pump Press Kernels Track Loom
open scoped ContDiff unitInterval Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Low estimates

Work globally with increments at infinitesimal separations (twins).
Pay the weight price just once, at the input.
-/

variable {b : Budget} {E : Type} [NormedAddCommGroup E] {C d : Hy ℝ}
  {α : Type} [Nonempty α]

lemma twin_sum_card {s : Hy (Finset α)} {f g : Hy (α → E)}
    (h : ∀ i : Hy α, Ev (i ∈ s) → Twin b d C (f i) (g i)) :
    Twin b d ((s.card : ℝ) * C) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨nb_sum fun i hi => (h i hi).left, nb_sum fun i hi => (h i hi).right, ?_⟩
  simpa only [Finset.sum_sub_distrib, mul_left_comm] using
    nb_sum (f := fun i => f i - g i) fun i hi => (h i hi).diff

lemma twin_sum {ι : Type} (s : Finset ι) {f g : Hy (ι → E)}
    (h : ∀ i ∈ s, Twin b d C (f i) (g i)) :
    Twin b d C (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

@[expose] def Coarse (b : Budget) (C : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ x y : Hy (V 4), dist x y ≺[.base] 1 →
    Twin b (dist x y ^ (0.01 : ℝ)) C (f x) (f y)

variable {l : Hy Loom}

lemma coarse_of_Y (w : Wind b l) {f : Hy (V 4 → E)}
    (hy : YCost b 0.01 l.h C f) (hs : Ev (Function.support f ⊆ sourceAnn)) :
    Coarse b (C * l.θ⁻¹) f := by
  have hh := w.calm.scales
  have pos := w.calm.pos
  have hr (x : Hy (V 4)) : l.θ ≲[b] radius l.h x := by
    have lo : Ev (l.h ^ (0.9 : ℝ) ≤ radius l.h x) :=
      .of_forall (by
        intro
        unfold radius
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _))
    ugrow [lo, pos, hh.mono (fun h => h.2), w.pos, w.setup.mono (fun h => h.basin.small)]
  intro x y hd
  by_cases both : Ev (x ∈ belt ∧ y ∈ belt)
  · have t := hy.twin pos (by norm_num) both.left both.right w.pos (hr x) (hr y)
      (.of_forall dist_nonneg) .rfl
    refine ⟨t.left.trans ?_, t.right.trans ?_, t.diff.trans ?_⟩ <;>
      ugrow [w.pos, w.small, show Ev (0 ≤ dist x y) from .of_forall dist_nonneg]
  · apply Twin.zero.congr
    · by_contra ne
      have ann := (hs.and (ev_not.mpr ne)).mono fun h => h.1 h.2
      exact both ((ann.mono fun hx => ann_belt hx).and
        (into_belt ann (by simpa only [dist_eq_norm] using hd)))
    · by_contra ne
      have ann := (hs.and (ev_not.mpr ne)).mono fun h => h.1 h.2
      exact both ((into_belt ann (by simpa only [← dist_eq_norm, dist_comm] using hd)).and
        (ann.mono fun hx => ann_belt hx))

lemma Coarse.to_Y {h : Hy ℝ} (hh : Ev (h ∈ Set.Ioc 0 1))
    {f} (hf : Coarse (E := E) b C f) : YCost b 0.01 h C f := by
  have hp := hh.mono fun h => h.1
  apply YCost.of_twin hp (by norm_num)
  intro x y hx _ hd
  have pr := YCost.pr hp x y
  have le : Ev (YCost.pairRad h x y ≤ radius h x) := .of_forall (min_le_left ..)
  have rb : YCost.pairRad h x y ≲[.base] 1 := by ugrow [le, pr, radius_bound hh hx]
  refine ((hf x y (by ugrow [hd, rb])).mono_d ?_).mono ?_ <;>
    ugrow [pr, rb.mono b.base_le, show Ev (0 ≤ dist x y) from .of_forall dist_nonneg]

variable [NormedSpace ℝ E]

lemma twin_int [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : μ s < ⊤)
    {f g : Hy (α → E)} (hf : Ev (IntegrableOn f s μ)) (hg : Ev (IntegrableOn g s μ))
    (h : ∀ i : Hy α, Ev (i ∈ s) → Twin b d C (f i) (g i)) :
    Twin b d C (∫ i in s, f i ∂μ) (∫ i in s, g i ∂μ) :=
  ⟨nb_int hs fun i hi => (h i hi).left, nb_int hs fun i hi => (h i hi).right,
    nb_eq ((hf.and hg).mono fun h => (integral_sub h.1 h.2).symm)
      (nb_int hs fun i hi => (h i hi).diff)⟩

lemma twin_lip (w : Wind b l) {g : Hy (Pair → E)}
    (hg : ∀ z, Key b 1 w.high (l.θ⁻¹ ^ 5) g z) (x y : Hy Pair)
    (hd : dist x y ≺[.base] 1) :
    Twin b (dist x y ^ (0.01 : ℝ)) (l.θ⁻¹ ^ 9) (g x) (g y) := by
  have h : l.θ⁻¹ ^ 5 ≲[b] l.θ⁻¹ ^ 9 := by ugrow [w.pos, w.small]
  refine ⟨(hg x).val.trans h, (hg y).val.trans h, (nb_mean (fun z _ =>
    ⟨(hg z).cd.mono fun h => h.differentiableAt (by simp),
      (hg z).fderiv.val⟩)).trans ?_⟩
  simp only [← dist_eq_norm]
  change _ * ((l.θ⁻¹ ^ 2) ^ 2) * dist x y ≲[b] _
  ugrow [hd.bound.mono b.base_le, show Ev (0 ≤ dist x y) from .of_forall dist_nonneg]

lemma twin_smul {H a a' : Hy ℝ} {x y : Hy E} (ha : Twin b d C a a') (hx : Twin b d H x y) :
    Twin b d (C * H) (a • x) (a' • y) :=
  (ha.map (ContinuousLinearMap.id ℝ ℝ |>.smulRight (ContinuousLinearMap.id ℝ E))).eval hx

lemma coarse_fly (w : Wind b l)
    {A : Hy (Kernel E)} (ca : Ev (ContDiff ℝ ∞ A))
    (ha : ∀ t : Hy ℝ, Ev (t ∈ I) → ∀ z, Key b 1 w.high (l.θ⁻¹ ^ 5) (freeze t A) z)
    {f : Hy FieldV} (cf : Ev (ContDiff ℝ ∞ f)) (hf : Coarse b C f)
    (r : Hy (Ray 4)) (mode : Bool) (d : Dir) :
    Coarse b (C * l.θ⁻¹ ^ 9) (fly r A mode d f) := by
  intro x y h
  have cd := (ca.and cf).mono fun h => input_cd d h.1 h.2
  refine twin_int isCompact_Icc.measure_lt_top
    (cd.mono fun h => slice_itg r h mode x) (cd.mono fun h => slice_itg r h mode y) ?_
  intro t ht
  let τ : Hy ℝ := clock mode t
  refine twin_int (compact 4).measure_lt_top
    (cd.mono fun h => push_itg r h τ x) (cd.mono fun h => push_itg r h τ y) ?_
  intro z _
  let v : Hy (V 4) := r.shift τ z
  have h1 := hf (x - v) (y - v) (by simpa using h)
  have h2 := twin_lip w (ha τ (ht.mono (clock_mem mode))) (x - v, z) (y - v, z)
    (by simpa [Prod.dist_eq] using h)
  simp only [Prod.dist_eq, dist_sub_right, dist_self, max_eq_left dist_nonneg] at h1 h2
  exact twin_smul (h1.map (ContinuousLinearMap.proj d)) h2

lemma coarse_shuttle (w : Wind b l)
    {A : Hy (Spools E)} (ha : Kernels.Fine w 1 A)
    {f : Hy FieldV} (cf : Ev (ContDiff ℝ ∞ f)) (hf : Coarse b C f)
    (mode : Bool) :
    Coarse b (C * l.θ⁻¹ ^ 13) (l.shuttle A mode f) := by
  intro x y h
  simp only [shuttle, Finset.sum_apply]
  refine (twin_sum_card fun i hi => twin_sum _ fun d _ =>
    coarse_fly w (ha.1.mono fun h => (h i d).cd) (ha.2 i hi d)
      cf hf (l.line i) mode d x y h).mono ?_
  ugrow [Wind_card w]

open AxMean

lemma Coarse.avg (a : Action E) {f : Hy (V 4 → E)}
    (hf : Coarse b C f) (cf : Ev (ContDiff ℝ ∞ f)) :
    Coarse b C (a.avg f) := by
  intro x y hd
  have side (m : Bool) : Twin b (dist x y ^ (0.01 : ℝ)) C
      (∫ z in arc, a.sample f x m z) (∫ z in arc, a.sample f y m z) := by
    apply twin_int AxMean.compact.measure_lt_top
    · exact cf.mono fun h => (a.continuous_sample h x m).continuousOn.integrableOn_compact AxMean.compact
    · exact cf.mono fun h => (a.continuous_sample h y m).continuousOn.integrableOn_compact AxMean.compact
    intro z hz
    let L : Hy (V 4 →L[ℝ] V 4) := vec (R m z)
    have h : dist (L x) (L y) ≲[.base] dist x y := by
      simp only [dist_eq_norm, ← map_sub]
      exact (nb_clm (bound_vec m hz) .rfl).trans (by ugrow [])
    refine (Twin.same (a.bound_act m hz)).apply ((hf (L x) (L y)
      (by ugrow [h, hd])).mono_d ?_)
    ugrow [h.mono b.base_le, show Ev (0 ≤ dist x y) from .of_forall dist_nonneg,
      show Ev (0 ≤ dist (L x) (L y)) from .of_forall dist_nonneg]
  exact (Twin.const _).smul ((side false).add (side true))

lemma coarse_output (w : Blows b 1 l) {f : Hy FieldV}
    (hs : Ev (SourceV f)) (hy : YCost b 0.01 l.h C f) :
    YCost b 0.01 l.h (C * l.θ⁻¹ ^ 14) (l.cloth f) ∧
    YCost b 0.01 l.h (C * l.θ⁻¹ ^ 14) (l.error f) := by
  have h := coarse_of_Y w.toWind hy (hs.mono fun h => h.support)
  have cf := hs.mono fun h => h.cd
  have cm := (coarse_shuttle w.toWind w.warp cf h false).avg matAction
    ((w.warp.1.and cf).mono fun h => h.1.cd _ h.2)
  have cv := (coarse_shuttle w.toWind w.hem cf h true).avg vecAction
    ((w.hem.1.and cf).mono fun h => h.1.cd _ h.2)
  exact ⟨(cm.to_Y w.calm.scales).mono (by ugrow []), (cv.to_Y w.calm.scales).mono (by ugrow [])⟩

end

/-!
## Certificates from nominal hypotheses

After restricting h with a real certificate, we have:

* Uniform coverage of the basin for estimating path kernels.
* Low ODE coefficient grows with a strict fractional power of the
  log. Here path slow-motion meets the weakly singular geometry.
* In any subpower budget whose scale covers 1/h to a power,
  this gives the kernel estimates for low prices. For high prices,
  use also nominal width control.
-/

section
open Ultra Filter ZoomCalc Pump Track Press Kernels Loom
open scoped Topology ContDiff unitInterval Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Real

private lemma small_cost {B h : Hy ℝ} (hu : Huge 0 B) (hh : Ev (h ∈ Set.Ioc 0 1))
    (cover : ∃ s : ℝ, h⁻¹ ≲[.subpow 0 B] B ^ s) :
    |log h| ≲[.subpow 0 B] 1 ∧ exp (√|log h|) ≲[.subpow 0 B] 1 := by
  obtain ⟨s, hs⟩ := cover
  have hl : Ev (|log h| ≤ (1 + s) * log B) := by
    filter_upwards [hu.pos, hh,
      hu.bound_subpow_iff.mp hs 1 (.const _) (.of_forall zero_lt_one)] with j p hh hs
    rw [abs_of_nonpos (Real.log_nonpos hh.1.le hh.2), ← Real.log_inv, ← Real.log_rpow p]
    rw [abs_of_pos (inv_pos.mpr hh.1), abs_of_pos (Real.rpow_pos_of_pos p _),
      ← Real.rpow_add p] at hs
    exact Real.log_le_log (inv_pos.mpr hh.1) hs
  constructor
  · ugrow [hu.log_subpow, hl]
  · rw [hu.bound_subpow_iff]
    intro e he hp
    have ht : Std 0 ((1 + s) / e^2) := he.map (fun t => (1 + s)/t^2)
    filter_upwards [hu.log _ ht, hp, hl, hu.pos, hu.log.pos] with j ht hp hl hb hx
    rw [abs_of_pos (exp_pos _), abs_one, mul_one, Real.rpow_def_of_pos hb, exp_le_exp]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, hl.trans ((mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (sq_pos_of_pos hp)).mp ht).le hx.le).trans_eq (by ring))⟩

section
open scoped Press.FastPress
private lemma drive_bound {p : Pitch} {g : Hy FieldM} (hg : Fleet g)
    {x : Hy (V 4)} (hx : Ev (x ∈ sourceAnn))
    (hs : ‖iteratedFDeriv ℝ 2 g x‖ ≲[.base] p.rate) :
    ‖drive (ambient g) x‖ ≲[.base] p.rate := by
  have h : Key .base 1 p 1 (ambient g) x := by
    have hb := hx.mono fun h => ann_belt h
    refine (hg.key_lower hb (hg.key_stamp hb ?_)).congr (hx.mono fun h => ambient_eq h)
    rintro j ⟨a, b⟩
    obtain rfl : j = 1 := le_antisymm b a
    simpa using hs
  have hi : 1 ≲[.base] p.rate := by ugrow [p.ge]
  have hm := (((h.prev.mono hi).prod (h.fderiv.mono (by ugrow []))).map wheelL)
  exact (hm.add (.const ((Budget.Bound.const ‖offset‖).trans hi))).val

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : Hy (Ray 4)}
  {q : Hy Pair} {t : Hy ℝ}

private lemma coef_norm {L : Hy (V 4 → (Dir → E) →L[ℝ] E)} {K : Hy ℝ}
    (h : ‖L (q.1 + r.shift t q.2)‖ ≲[.base] K) :
    ‖r.coef L (t, q)‖ ≲[.base] K * ‖r.vel t q.2‖ := by
  simp only [Ray.coef, norm_neg]
  refine .trans (nb_le (.of_forall (ContinuousLinearMap.opNorm_comp_le ..))) (h.mul ?_)
  exact (nb_clm (.const _) .rfl).trans (by ugrow [])

end

variable [Respond]

@[expose] def Loom.Nom (l : Loom) : Prop :=
  Basin l.h l.θ l.W l.D ∧ ∃ a, NomCap l.h a l.θ l.g

lemma Loom.Nom.safe {l} (h : Nom l) : SafeMetric l.h l.g :=
  let ⟨a, ha⟩ := h.2
  ⟨a, ha.safe⟩

variable {l : Hy Loom}

private lemma coef_estimate (hg : Fleet l.g) (hn : Ev l.Nom)
    (hh : Ev (l.h ∈ Set.Ioc 0 1)) (hl : Huge 0 |log l.h|)
    {i : Hy Index} (he : Ev (Exposure l.h l.θ i (l.line i)))
    {t : Hy ℝ} (ht : Ev (t ∈ I)) {q : Hy Pair}
    (hz : Ev (q.2 ∈ box 4)) (hx : Ev (‖coord l.θ i q.1‖ ≤ 1)) :
    Ev (‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≤ √|log l.h|) := by
  let y : Hy (V 4) := q.1 + (l.line i).shift t q.2
  have hy : Ev (y ∈ sourceAnn ∧
      (radius l.h y < √l.h / 2 → ‖(l.line i).vel t q.2‖ ≤ 2 * l.h ^ (0.2 : ℝ))) := by
    filter_upwards [he, ht, hz, hx] with j he ht hz hx
    exact he.atPoint _ ht _ hz _ hx
  have ha := hy.left
  have pos := hh.mono fun h => h.1
  have small := hh.mono fun h => h.2
  have big : 1 ≺[.base] |log l.h| := fun h => hl.one_strict (h.mono (Budget.base_le _))
  have cost (K : Hy ℝ) (hk : Ev (1 ≤ K)) (hs : Ev (‖iteratedFDeriv ℝ 2 l.g y‖ ≤ K)) :
      ‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≲[.base] K * ‖(l.line i).vel t q.2‖ :=
    coef_norm (drive_bound (p := ⟨K, hk⟩) hg ha (nb_le hs))
  by_cases far : Ev (√l.h / 2 ≤ radius l.h y)
  · have v : Ev (‖(l.line i).vel t q.2‖ ≤ 2 * |log l.h| ^ (0.1 : ℝ)) := by
      filter_upwards [he, ht, hz] with j he ht hz using he.speed _ ht _ hz
    have u := cost (|log l.h| ^ (0.1 : ℝ)) (by ugrow [big, hl.pos]) (by
      filter_upwards [hn, ha, far] with j hn ha far
      obtain ⟨_, hn⟩ := hn.2
      exact hn.outer _ ha far)
    ugrow [u, v, big, hl.pos]
  · have v := (hy.and (ev_not.mpr far)).mono fun h => h.1.2 (not_le.mp h.2)
    have u := cost (l.h ^ (-0.1 : ℝ)) (hh.mono fun h =>
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.1 h.2 (by norm_num)) (by
        filter_upwards [hn, ha] with j hn ha
        obtain ⟨_, hn⟩ := hn.2
        exact hn.hess _ ha)
    ugrow [u, v, pos, small, big, hl.pos]

private lemma ground (hg : Fleet l.g) (hn : Ev l.Nom) (hh : Near (𝓝[>] 0) l.h) :
    Ev (Ground l) := by
  have hb := hn.mono fun h => h.1
  have setup : Ev (l.SetUp) := (hg.body.and hb).mono fun h => ⟨h.1, h.2⟩
  have hs : Ev (l.h ∈ Set.Ioc 0 1) := hh.ev (Ioc_mem_nhdsGT zero_lt_one)
  have hl : Huge 0 |log l.h| := by
    intro x hx
    simpa only [log_inv] using ((near_huge hh).log x hx).mono
      (fun h => h.trans_le (show log (l.h⁻¹) ≤ |log l.h| by rw [log_inv]; exact neg_le_abs _))
  have hd := hl.one_lt.mono le_of_lt
  have he : Ev (∀ i ∈ l.net, Exposure l.h l.θ i (l.line i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => exposure (hs.mono fun h => h.1)
      (near_tiny hh) hd hb ((hb.and hi).mono fun h => ray_true h.1 h.2)
  have hc : Ev (∀ i ∈ l.net, ∀ t ∈ I, ∀ q : Pair, q.2 ∈ box 4 →
      ‖coord l.θ i q.1‖ ≤ 1 → ‖(l.line i).coef (drive (ambient l.g)) (t, q)‖ ≤ √|log l.h|) := by
    simp only [ev_forall, ev_imp]
    intro i hi t ht q hz hx
    exact coef_estimate hg hn hs hl ((he.and hi).mono fun h => h.1 i h.2) ht hz hx
  filter_upwards [setup, hs, hd, he, hc] with j s h d e c using ⟨s, h, d, e, c⟩

structure Shelter (ok : ℝ → Prop) : Prop where
  near : ∀ᶠ h in 𝓝[>] 0, ok h
  safe {h : Hy ℝ} {g : Hy FieldM} :
    Ev (ok h) → Ev (SafeMetric h g) → Calm h g
  covered (l : Loom) : ok l.h → l.Nom → Ground l

lemma shelter [RawTheory] [SchwCloseTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory] :
    ∃ ok, Shelter ok := by
  obtain ⟨w, hw, safe⟩ := armor
  refine ⟨fun h => w h ∧ ∀ l : Loom, l.h = h → l.Nom → Ground l,
    ?_, fun hw => safe hw.left, fun l h => h.2 _ rfl⟩
  rw [eventually_and]
  refine ⟨hw, ?_⟩
  rw [eventually_iff_near]
  intro h hh
  simp only [ev_forall, ev_imp]
  intro l hl hn
  have h' : Near (𝓝[>] 0) l.h :=
    hh.tendsto.congr' (EventuallyEq.symm hl)
  exact ground (safe (h'.ev hw) (hn.mono fun h => h.safe)).toFleet hn h'

variable {ok : ℝ → Prop}

lemma Shelter.wind (s : Shelter ok) (ho : Ev (ok l.h)) (hn : Ev l.Nom)
    {B : Hy ℝ} (hu : Huge 0 B)
    (cover : ∃ e : ℝ, l.h⁻¹ ≲[.subpow 0 B] B ^ e) :
    Wind (.subpow 0 B) l :=
  let g := (ho.and hn).mono fun h => s.covered l h.1 h.2
  let ⟨u, v⟩ := small_cost hu (g.mono fun h => h.h) cover
  ⟨g, s.safe ho (hn.mono fun h => h.safe), u, v⟩

lemma blows_low {b} (w : Wind b l) (hn : Ev l.Nom) : Blows b 1 l := by
  refine ⟨w, ?_⟩
  intro x hx
  have hb := hx.mono fun h => ann_belt h
  obtain ⟨_, -, hx'⟩ := w.calm.near_stamp hb
  apply Key.mk
  · exact (w.calm.metric hb).mono fun h =>
      (stamp_cd h.nice).fst.of_le (WithTop.coe_le_coe.mpr le_top)
  rintro (_|_|_|j) hj
  · simpa [stamp] using near_nb (b := b) (hx'.map continuousAt_fst)
  · have h := near_nb (b := b) (hx'.map continuousAt_snd)
    simp only [stamp] at h
    simpa [← norm_iteratedFDeriv_fderiv] using
      h.trans (show 1 ≲[b] w.pitch.rate by ugrow [w.pitch.ge])
  · have hs : Ev (‖iteratedFDeriv ℝ 2 l.g x‖ ≤ l.h ^ (-0.1 : ℝ)) := by
      filter_upwards [hx, hn] with j hx hn
      obtain ⟨_, hn⟩ := hn.2
      exact hn.hess _ hx
    change ‖iteratedFDeriv ℝ 2 l.g x‖ ≲[b] 1 * l.θ⁻¹ ^ 2
    ugrow [hs, w.pos, w.small, w.ground.mono (fun h => h.h.1),
      w.setup.mono (fun s => s.basin.small)]
  · apply nb_le
    filter_upwards [hx, hn, w.pitch.ge] with t hx hn ge
    obtain ⟨_, hn⟩ := hn.2
    rw [one_mul]
    exact (hn.higher _ hx _ ⟨by omega, hj⟩).trans (le_self_pow₀ ge (by omega))

variable [Zoom]

@[expose] def collar : Set (KV 4) :=
  {x | AxK.srad x ∈ Set.Icc 2.5 4.1}

omit [Respond] in
lemma collar_sub : collar ⊆ kBelt := fun _ hx =>
  .inl ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩

section
variable [AxK.Theory] {g : Hy FieldM} {e : ℝ}

omit [Respond] in
lemma Fleet.key_metric (hg : Fleet g)
    (hr : RateZ g kBelt 0 e) (he : 0 ≤ e)
    (k : ℕ) (x : Hy (V 4)) (hx : Ev (x ∈ sourceAnn)) :
    Key thin k (note he) 1 g x := by
  have hb := hx.mono fun h => ann_belt h
  obtain ⟨y, ry⟩ := Moderate.exists_norm_value (A := KV 4)
    ((now_bound hb).mono (Budget.base_le _))
  have hy : y ∈ kBelt := by
    have h := AxK.model_srad (Set.mem_univ _) ry
    have hy : Ev (now x ∈ sourceAnn) :=
      hx.mono fun h => by simpa [sourceAnn, now_shift, Ax.srad_shiftT] using h
    apply collar_sub
    exact ⟨(reads_scientific ..).le h (hy.mono fun h => h.1),
      h.le (reads_scientific ..) (hy.mono fun h => h.2)⟩
  have j := (rate_iff he).mp hr hy ry k
  simp only [stepR_zero] at j
  apply (j.comp ((jet_now hb).mono_budget (Budget.base_le _))).congr
  filter_upwards [hg.body, hx] with i hg hx
  exact (near_belt hx).mono fun z hz => by
    beta_reduce
    rw [now_shift]
    exact ((hg.toric _ hz).time _).symm

end

structure Steady (l : Hy Loom) (e : ℝ) : Prop extends Wind thin l where
  ge : 0 ≤ e
  scale : l.θ ≐[thin] stepR e
  jets : RateZ l.g kBelt 0 e

lemma Shelter.steady (s : Shelter ok) (ho : Ev (ok l.h)) (hn : Ev l.Nom)
    {e : ℝ} (ge : 0 ≤ e)
    (hs : l.θ ≐[thin] stepR e) (jets : RateZ l.g kBelt 0 e) :
    Steady l e := by
  refine ⟨s.wind ho hn Zoom.huge ⟨e, ?_⟩, ge, hs, jets⟩
  have g := (ho.and hn).mono fun h => s.covered l h.1 h.2
  have hz : stepR e ≲[thin] l.h := hs.2.trans (.of_abs_le (g.mono fun h => by
    rw [abs_of_pos h.basin.clearance, abs_of_pos h.h.1]
    exact h.basin.small.trans (pow_le_of_le_one h.h.1.le h.h.2 (by decide))))
  have eq : Ev (Zoom.big ^ e = (stepR e)⁻¹) := .of_forall (by
    intro
    rw [← stepR_neg, stepR, neg_neg])
  change l.h⁻¹ ≲[thin] Zoom.big ^ e
  ugrow [eq, hz, g.mono (fun h => h.h.1), show Ev (0 < stepR e) from .of_forall (stepR_pos e)]

omit [Respond] in
lemma Steady.pitch_rate {e} (w : Steady l e) : w.pitch.rate ≐[thin] stepR (-e) := by
  simp only [stepR_neg]
  change l.θ⁻¹ ≐[thin] _
  ugrow [w.scale]

omit [Respond] in
lemma Steady.blows [AxK.Theory] {e} (w : Steady l e) (k) : Blows thin k l :=
  ⟨w.toWind, fun x hx =>
    (w.calm.key_metric w.jets w.ge _ x hx).mono_pitch w.pitch_rate.2⟩

end

/-!
## The supported stress operators

Pay the endpoint error by vertical transport. This completes the real
inverses and estimates (`TransportTheory`).
-/

section
open EE.Spot Cal Ultra Filter ZoomCalc Kernels Loom Meridian
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Loom

private lemma exists_right (l : Loom) : ∃ L : Op, l.SetUp → ∀ f,
    ContDiff ℝ ∞ f → L f = l.cloth f + vertical l.g (l.error f) := by
  by_cases s : l.SetUp
  swap; · exact ⟨0, fun h => (s h).elim⟩
  let F := fun f => l.cloth f + vertical l.g (l.error f)
  have step {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
      F (a • f + g) = a • F f + F g := by
    dsimp only [F]
    rw [s.cloth_linear hf hg, s.error_linear hf hg, map_add, map_smul,
      smul_add, add_add_add_comm]
  have z : ContDiff ℝ ∞ (0 : FieldV) := contDiff_const
  have hz : F 0 = 0 := by simpa using (step z z 1).symm
  obtain ⟨L, h⟩ := extend_smooth F fun f g hf hg a b => by
    have c : ContDiff ℝ ∞ (b • g) := hg.const_smul b
    rw [step hf c]
    apply congrArg (a • F f + ·)
    simpa only [add_zero, hz] using step hg z b
  exact ⟨L, fun _ => h⟩

def right (l : Loom) : Op := (exists_right l).choose

variable {l : Loom} {f : FieldV}

lemma right_eq (s : l.SetUp) (r : Ready l.g)
    (hf : SourceV f) (hw : Function.support f ⊆ l.W) :
    l.right f = l.cloth f + stress l.g (l.error f) := by
  rw [← vertical_eq r (s.error_good hf hw).1.cd]
  exact (exists_right l).choose_spec s f hf.cd

lemma div_add (g : FieldM) {S T} (hs : SourceM S) (ht : SourceM T) :
    divDen g (S + T) = divDen g S + divDen g T := by
  funext x
  have h {S} (hs : SourceM S) : niceM S x :=
    niceM_real.mpr (.of_forall fun _ => hs.cd.contDiffAt)
  rw [div_eq _ (h (hs.add ht)), Pi.add_apply, Pi.add_apply, div_eq _ (h hs),
    div_eq _ (h ht), fderiv_add (hs.cd.differentiable (by simp) x)
      (ht.cd.differentiable (by simp) x), map_add, map_add, add_add_add_comm]

lemma solves [EE.Theory] (s : l.SetUp) (r : Ready l.g)
    (hf : SourceV f) (hw : Function.support f ⊆ l.W) :
    SourceM (l.right f) ∧ Function.support (l.right f) ⊆ l.W ∧
      divDen l.g (l.right f) = f := by
  rw [right_eq s r hf hw]
  obtain ⟨c, cs⟩ := s.cloth_good hf hw
  obtain ⟨e, es⟩ := s.error_good hf hw
  have h := s.basin.terminal
  have eb := es.trans (terminal_box h)
  have m := r.source e eb
  refine ⟨c.add m, (Function.support_add ..).trans
    (Set.union_subset cs ((r.support e h es).trans s.basin.sub)), ?_⟩
  rw [div_add _ c m, s.div_cloth hf hw, r.solves e eb, sub_add_cancel]

end Loom

variable {l : Hy Loom} {f : Hy FieldV} {b : Budget}
  {k : ℕ} {C : Hy ℝ} {p q : Pitch}

section
variable (hf : Ev (SourceV f ∧ Function.support f ⊆ l.W))
include hf

lemma right_eq_ev (w : Wind b l) :
    Ev (l.right f = l.cloth f + stress l.g (l.error f)) :=
  ((w.setup.and w.calm.ready).and hf).mono fun ⟨⟨s, r⟩, h, u⟩ => right_eq s r h u

variable [EE.Theory]

lemma right_solves (w : Wind b l) :
    Ev (SourceM (l.right f) ∧ Function.support (l.right f) ⊆ l.W ∧
      divDen l.g (l.right f) = f) :=
  ((w.setup.and w.calm.ready).and hf).mono fun ⟨⟨s, r⟩, h, u⟩ => Loom.solves s r h u

lemma right_key (w : Blows b k l) (e : Exchange w.toWind k p q)
    (hq : w.high.rate ≲[b] q.rate)
    (key : ∀ x, Key b k p C f x) (y) :
    Key b k q (C * l.θ⁻¹ ^ 9) (l.right f) y := by
  have out (x) := exchange_output (y := x) w e (hf.mono fun h => h.1.cd) key
  refine ((out y).1.add (w.calm.key_global
      (fun _ hx => (w.key_stamp hx).prev.prev.mono_pitch
        ((Pitch.square_le _).trans hq))
      (fun x _ => (out x).2) ?_ y)).congr
    ((right_eq_ev hf w.toWind).mono fun h => Filter.EventuallyEq.of_eq h)
  filter_upwards [w.setup, hf] with i s h
  obtain ⟨m, hm⟩ := s.error_good h.1 h.2
  exact ⟨m, hm.trans (terminal_box s.basin.terminal)⟩

lemma right_cost (w : Blows b 1 l)
    (hy : Ev (Y 0.01 l.h C f)) :
    YCost b 0.01 l.h (C * l.θ⁻¹ ^ 14) (l.right f) := by
  have he : Ev (SourceV (l.error f)) :=
    (w.setup.and hf).mono fun ⟨s, h, u⟩ => (s.error_good h u).1
  obtain ⟨⟨U, bu, hu⟩, ⟨V, bv, hv⟩⟩ :=
    coarse_output w (hf.mono fun h => h.1) (.of_ev hy)
  obtain ⟨V', bv', hv'⟩ := w.calm.cost he (.of_ev hv)
  refine ⟨U+V', by ugrow [bu, bv, bv'], ?_⟩
  filter_upwards [hu, hv', right_eq_ev hf w.toWind] with i hu hv h
  rw [h]
  exact hu.add hv

end
variable [Respond] [EE.Theory] {ok : ℝ → Prop}

lemma right_works (s : Shelter ok)
    (hh : Near (𝓝[>] 0) l.h) (hn : Ev l.Nom) :
    Ev (Works l.h (l.θ ^ (-(tieLoss : ℝ) / 2)) l.W l.g l.right) := by
  have w := s.wind (hh s.near) hn (near_huge hh) ⟨1, by simp; ugrow []⟩
  apply ev_works (fun _ h u => right_solves (h.and u) w)
  intro f C hf hu hy
  apply absorb_y (right_cost (hf.and hu) (blows_low w hn) hy)
  · exact (w.pos.and hy).mono fun ⟨h, y⟩ => mul_nonneg (by positivity) y.nonneg
  have sm := w.setup.mono fun h => h.basin.small
  rw [show -(tieLoss:ℝ) / 2 = -500000 by norm_num [tieLoss]]
  ugrow [sm, w.pos, (near_huge hh).one_strict]

lemma right_wins [AxK.Theory] [Zoom] {u : ℝ}
    (s : Shelter ok) (ho : Ev (ok l.h)) (hn : Ev l.Nom)
    (hf : Ev (SourceV f ∧ Function.support f ⊆ l.W))
    (hu : 0 < u) (ht : 1 ≲[thin] l.θ) (r : RateZ l.g kBelt 0 0)
    (fit : Fits k u f) : Wins k u (l.right f) := by
  have g := (ho.and hn).mono fun ⟨o, n⟩ => s.covered _ o n
  have steady := s.steady ho hn le_rfl (by
    simp only [stepR_zero]
    ugrow [ht, g.mono fun h => h.small, g.mono fun h => h.basin.clearance]) r
  have w := steady.blows k
  obtain ⟨v, hv, hvu, e⟩ := exchange_gain w.toWind ht k hu
  have hq : w.high.rate ≲[thin] (note hv).rate := by
    change ((l.θ⁻¹)^2)^2 ≲[thin] (note hv).rate
    ugrow [ht, (note hv).ge]
  have kn : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have key := (fits_iff hu.le (hf.mono fun h => h.1.cd.of_le kn)).mp fit
  have c := (right_solves hf w.toWind).mono fun h => h.1.cd
  refine Fits.wins ((fits_iff hv (c.mono fun h => h.of_le kn)).mpr ?_) hvu
  exact fun y => (right_key hf w e hq key y).mono (by ugrow [ht])

@[expose] def rig (c : ℝ) : Kit :=
  ⟨vertical, fun h θ W D g => Loom.right ⟨h, θ, W, D, g⟩, c⟩

lemma low (s : Shelter ok) : ∀ᶠ h in 𝓝[>] 0, ∀ c, LowWorks (rig c) h := by
  apply eventually_iff_near.mpr
  intro h hh
  have hr : Ev (∀ g, SafeMetric h g → Ready g) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun u => (s.safe (hh s.near) u).ready
  have hv : Ev (∀ D g, Terminal D → SafeMetric h g →
      Works h (h ^ (-0.0001 : ℝ)) D g (vertical g)) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun d =>
    ev_imp.mpr fun u => vertical_works hh (s.safe (hh s.near) u) d
  have hp : Ev (∀ θ W D g, Loom.Nom ⟨h, θ, W, D, g⟩ →
      Works h (θ ^ (-(tieLoss : ℝ) / 2)) W g (Loom.right ⟨h, θ, W, D, g⟩)) :=
    ev_forall.mpr fun θ => ev_forall.mpr fun W => ev_forall.mpr fun D =>
    ev_forall.mpr fun g => ev_imp.mpr (right_works (l := ⟨h, θ, W, D, g⟩) s hh)
  filter_upwards [hr, hv, hp] with i hr hv hp c
  refine ⟨hv _ _, ?_, fun b n => hp _ _ _ _ ⟨b, _, n⟩⟩
  simp only [rig]
  intro D g g' f hd u u' hf hs hs'
  rw [vertical_eq (hr _ u) hs'.cd, vertical_eq (hr _ u') hf.cd]
  exact (hr _ u').project hf (hs.trans (terminal_box hd)) (hr _ u)

theorem theory [RawTheory] [SchwCloseTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
    [AxK.Theory] : TransportTheory := by
  obtain ⟨ok, s⟩ := shelter
  obtain ⟨c, hc, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (s.near.and (low s))
  constructor
  refine ⟨rig c, hc, fun ha hb => (h ⟨ha, hb⟩).2 c, ?_, ?_⟩
  · intro _ h' D g f n u v wu hs hf
    have fleet := (s.safe (v.mono fun x => (h ⟨x.1, x.2.1⟩).1)
      (v.mono fun x => x.2.2.2.1)).toFleet
    have hf' : Ev (SourceV f ∧ Function.support f ⊆ Meridian.box) :=
      v.mono fun ⟨_, _, d, _, m, t⟩ => ⟨m, t.trans (terminal_box d)⟩
    have he : Ev ((rig c).J g f = stress g f) :=
      (fleet.ready.and hf').mono fun ⟨r, m, _⟩ => vertical_eq r m.cd
    have high := fleet.runaway hf' wu hs hf
    have eq (x : Hy (V 4)) (j : ℕ) :
        Ev (‖iteratedFDeriv ℝ j ((rig c).J g f) x‖ =
          ‖iteratedFDeriv ℝ j (stress g f) x‖) :=
      he.mono fun he => by rw [he]
    constructor
    · intro x j hj
      ugrow [eq x j, high.1 x j hj]
    · intro x j jp hj
      ugrow [eq x j, high.2 x j jp hj]
  · intro _ h' a θ W D gd f n u v
    exact right_wins (l := ⟨h', θ, W, D, gd⟩) s
      (v.mono fun x => (h ⟨x.1, x.2.1⟩).1)
      (v.mono fun ⟨_, _, b, n, _⟩ => ⟨b, _, n⟩)
      (v.mono fun x => x.2.2.2.2)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Transport.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
