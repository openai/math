module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.API
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Tape
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Halo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Transfer from short centered moment statistics

Two elementary steps:
* Lift to the full required range of line lengths by subdivision.
* Transfer by bilinearity through any readout satisfying a pointwise
  jet expansion. For the true bounds (as opposed to subpower-loss
  bounds) on moments, use straightforward inequalities; in the end
  we take the lines in the time direction and integrate spatially.

We then verify the jet expansion hypothesis to conclude (`provide`).

At a nearby reference point we take the differential of the metric
readout in its slot, at zero slot value. The metric increment jets are
well-approximated by applying this fixed linear map to slot jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

section
open scoped SmoothBranching.FilterAll

open MeasureTheory Kernel

/-! ## Calculus of averages -/

lemma int_of {f : ℝ → ℝ} (h : ContinuousOn f band) :
    IntervalIntegrable f volume 0 1 :=
  h.intervalIntegrable_of_Icc zero_le_one

lemma on_piece {f : ℝ → ℝ} (hf : ContinuousOn f band) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    let d := (n : ℝ)⁻¹
    ∃ s ∈ band, s + d ∈ band ∧
      |avg f - c| ≤ |avg (fun t => f (s + d * t)) - c| := by
  intro d
  let a (k : ℕ) := k * d
  have hd : 0 ≤ d := by unfold d; positivity
  have z : a 0 = 0 := by simp [a]
  have e : a n = 1 := mul_inv_cancel₀ (by positivity)
  have step k : a (k + 1) = a k + d := by simp [a, add_mul]
  have mem {k} (hk : k ≤ n) : a k ∈ band :=
    ⟨mul_nonneg (by positivity) hd,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd).trans_eq e⟩
  let g (k : ℕ) := avg (fun t => f (a k + d * t))
  have total : ∑ k ∈ Finset.range n, d * g k = avg f := by
    have h : ∀ k < n, IntervalIntegrable f volume (a k) (a (k + 1)) := by
      intro k hk
      apply ContinuousOn.intervalIntegrable
      exact hf.mono ((ordConnected_Icc).uIcc_subset (mem hk.le) (mem hk))
    have m := intervalIntegral.sum_integral_adjacent_intervals h
    rw [z, e] at m
    refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) m
    rw [step]
    simpa [g, avg] using intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f d (a k)
  have const (x : ℝ) : ∑ _k ∈ Finset.range n, d * x = x := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] using
      show a n * x = x by rw [e, one_mul]
  obtain ⟨j, hj, max⟩ := Finset.exists_max_image _ (fun k => |g k - c|)
    (Finset.nonempty_range_iff.mpr hn.ne')
  have lt := Finset.mem_range.mp hj
  refine ⟨a j, mem lt.le, (step j) ▸ mem lt, ?_⟩
  change _ ≤ |g j - c|
  conv_lhs =>
    rw [← total, ← const c, ← Finset.sum_sub_distrib]
  rw [← const |g j - c|]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun k hk => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (max k hk) hd

def Cont (f : Hy (ℝ → ℝ)) := Ev (ContinuousOn f band)

lemma piece {f : Hy (ℝ → ℝ)} (h : Cont f) {r : Hy ℝ} (hp : Ev (0 < r)) (hr : r ≲ 1) (c : Hy ℝ) :
    ∃ s d : Hy ℝ, Ev (s ∈ band) ∧ Ev (s + d ∈ band) ∧ d ≐ r ∧
      avg f - c ≲ avg (fun t => f (s + d * t)) - c := by
  let n : Hy ℕ := ⌈r⁻¹⌉₊
  have hn : Ev (0 < n) := hp.mono fun h => Nat.ceil_pos.mpr (by positivity)
  unfold Cont at h
  obtain ⟨s, hs⟩ := ev_exists.mp ((h.and hn).mono fun h => on_piece h.1 c h.2)
  refine ⟨s, (n : ℝ)⁻¹, hs.left, hs.right.left, ?_, .of_abs_le hs.right.right⟩
  unfold n
  ugrow [Ev.of_forall (Nat.le_ceil (r⁻¹)), hp, hr, hp.mono
    (fun h => Nat.ceil_lt_add_one (inv_nonneg.mpr h.le))]

/-! ## Subdivide -/

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {ι : Indices} {P : Paint}
variable {U : Set (V 3)} {x v z : Hy X}

lemma point (hl : Line U x v) {t : Hy ℝ} (ht : Ev (t ∈ band)) : Halo U (x + t • v) :=
  hl.start.segment hl.stop.time hl.short.small ht

/-- A scan at reference point z. -/
structure Scan (U : Set (V 3)) (z x v : Hy X) : Prop where
  halo : Halo U z
  line : Line U x v
  close : ‖z - x‖ ≺ₛ 1

lemma begin_scan (hl : Line U x v) : Scan U x x v :=
  ⟨hl.start, hl, by simp only [sub_self, norm_zero]; ugrow []⟩

lemma Scan.offset (h : Scan U z x v) {w : Hy X} (hw : Offset w) : Scan U z (x + w) v where
  halo := h.halo
  line :=
    let e : ‖w‖ ≺ 1 := by ugrow [offset_tiny hw]
    ⟨h.line.start.offset hw.spatial e, by
      simpa only [add_right_comm] using h.line.stop.offset hw.spatial e, h.line.short⟩
  close := by
    simp only [← sub_sub]
    vgrow [h.close, offset_tiny hw]

lemma Scan.near (h : Scan U z x v) {t : Hy ℝ} (ht : Ev (t ∈ band)) : ‖z - (x + t • v)‖ ≺ₛ 1 := by
  simp only [← sub_sub]
  vgrow [h.close, band_bound ht, h.line.short.tiny]

variable {c : Data I J ι P}

/-- Centered statistics on any scan. -/
lemma across (g : ShortLaw c) (h : Scan c.U z x v) {w : Hy X} (hw : Offset w) :
    Sharp c z x v w := by
  obtain ⟨ρ, hρ, G⟩ := g
  by_cases good : ‖v‖ ≺ₛ ρ
  · exact G h.line good hw h.halo.time h.close
  have bad : ρ ≲ₛ ‖v‖ := not_not.mp good
  let r : Hy ℝ := √(N⁻¹ * |ρ|) / ‖v‖
  have hr : Ev (0 < r) := by unfold r; vgrow [hρ, bad, Freq.huge.pos]
  have small : r ≺ₛ 1 := by unfold r; ugrow [hρ, bad, Freq.huge.pos]
  have zoom : ∀ (f : Hy (ℝ → ℝ)), Ev (Continuous f) → ∀ (a : Hy ℝ),
      ∃ s d : Hy ℝ, Sharp c z (x + s • v) (d • v) w ∧
        avg f - a ≲ avg (fun t => f (s + d * t)) - a := by
    intro f hf a
    obtain ⟨s, d, hs, hs', e, b⟩ := piece (hf.mono fun h => h.continuousOn) hr (by ugrow [small]) a
    have size : ‖d • v‖ ≐ₛ √(N⁻¹ * |ρ|) := by
      unfold r at e
      vgrow [e, hρ, bad]
    have tiny : ‖d • v‖ ≺ₛ ρ := by ugrow [size, hρ, Freq.huge.pos]
    refine ⟨s, d, G ?_ tiny hw h.halo.time (h.near hs), b⟩
    exact ⟨point h.line hs, by simpa only [add_smul, ← add_assoc] using point h.line hs',
      by ugrow [size, hρ, Freq.huge.pos],
      by ugrow [tiny, bad, h.line.short.upper]⟩
  have e [UIdx] (i : Keys J) (x : X) (s d t : ℝ) :
      c.trace i z x v (s + d * t) = c.trace i z (x + s • v) (d • v) t := by
    rw [Data.trace, Data.trace, add_smul, ← add_assoc, mul_comm d, smul_smul]
  constructor
  · intro i
    obtain ⟨s, d, m, b⟩ := zoom _ (c.cont_trace i z x v) 0
    simp only [e, sub_zero] at b
    ugrow [b, m.one i]
  · intro i j
    obtain ⟨s, d, m, b⟩ := zoom _
      (((c.cont_trace i z x v).and (c.cont_trace j z (x + w) v)).mono fun a => a.1.mul a.2)
      (c.pred i j z w).re
    have a := m.two i j
    simp only [Pi.mul_apply, e, add_right_comm] at a b
    ugrow [b, a]
  · intro i k
    obtain ⟨s, d, m, b⟩ := zoom _ ((c.cont_trace i z x v).mono fun a => a.pow (2 * k)) 0
    simp only [Pi.pow_apply, e, sub_zero] at b
    ugrow [b, m.more i k]

lemma no_offset : Offset 0 :=
  ⟨.of_forall rfl, by simp only [norm_zero]; ugrow []⟩

/-! ## Linear readout -/

open scoped _root_.ContDiff

/-- Short statistics and their connection to the metric, at jet level. -/
structure Decode (c : Data I J ι P) (g : G) (a : Hy G) where
  reg : Regular c.U g
  regular : Ev (Regular c.U a)
  short : ShortLaw c
  coeff : Hy (X → Fin 4 → Fin 4 → J → ℝ)
  cheap {z : Hy X} : Halo c.U z → ∀ i j k, coeff z i j k ≲ 1
  estimate {z y : Hy X} : Halo c.U z → Halo c.U y → ‖z - y‖ ≺ₛ 1 →
    ∀ d i j, jet g a d i j y - ∑ k, coeff z i j k * c.part d k y ≺ₛ 1

variable {g : G} {a : Hy G}

def readJet [UIdx] (g a : G) (x v : X) (d : Word) (i j : Fin 4) (t : ℝ) :=
  jet g a d i j (x + t • v)

structure Soft (f : Hy (ℝ → ℝ)) : Prop where
  cont : Cont f
  bound (t : Hy ℝ) : Ev (t ∈ band) → f t ≲ₛ 1

namespace Decode

omit [Freq] in
lemma mat (A : Mat 4 4) : ‖A‖ ≤ ∑ i, ∑ j, |A i j| :=
  (Matrix.norm_le_iff (by positivity : 0 ≤ ∑ i, ∑ j, |A i j|)).mpr fun i j =>
    le_trans (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (Finset.mem_univ i))

variable (D : Decode c g a)
include D

lemma bound (hx : Halo c.U x) (d : Word) (i j : Fin 4) : jet g a d i j x ≲ₛ 1 := by
  have he : ∑ k, D.coeff x i j k * c.part d k x ≲ₛ 1 :=
    cost_sum fun k _ => by ugrow [D.cheap hx i j k, c.soft_part d k x]
  vgrow! [D.estimate hx hx (by simp only [sub_self, norm_zero]; ugrow []) d i j, he]

lemma close (hx : Halo c.U x) : ‖a x - g x‖ ≺ₛ 1 := by
  have e : ‖a x - g x‖ ≲ₛ N⁻¹ := by
    apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (mat (a x - g x)))).trans
    refine cost_sum fun i _ => cost_sum fun j _ => ?_
    have h := D.bound hx [] i j
    simp only [jet, List.length_nil, pow_zero, mul_one, pds_nil, Pi.sub_apply] at h
    ugrow [h, Freq.huge.pos]
  ugrow [e, Freq.large]

lemma field (L : Line c.U x v) (d : Word) (i j : Fin 4) :
    Soft (readJet g a x v d i j) where
  bound _ ht := D.bound (point L ht) d i j
  cont := by
    unfold Cont ContinuousOn
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(point L ht).mem c.isOpen, D.regular] with _ hy ha
    have cd : ContDiffAt ℝ ∞ (a - g) (x + t • v) :=
      (ha _ hy).1.contDiffAt.sub (D.reg _ hy).1.contDiffAt
    have p : ContinuousAt (pds d (a - g)) (x + t • v) :=
      (cd.pds d (m := ∞) (WithTop.coe_le_coe.mpr le_top)).continuousAt
    have line : ContinuousAt (fun t => x + t • v) t :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have pd : ContinuousAt (fun t => pds d (a - g) (x + t • v)) t :=
      ContinuousAt.comp (f := fun t => x + t • v) p line
    exact (continuousAt_const.mul (pd.matrix_elem i j)).continuousWithinAt

end Decode

/-! ## Comparison of means -/

lemma tiny_sum {f : Hy (J → ℝ)} (h : ∀ k, f k ≺ₛ 1) : ∑ k, f k ≺ₛ 1 := by
  have e : ∑ k, f k ≺₀[subpow] 1 := cost_sum fun k _ => .inr (h k)
  ugrow [e]

lemma avg_expand {f : Hy (ℝ → ℝ)} {g : Hy (J → ℝ → ℝ)} {r : Hy (J → ℝ)}
    (hf : Cont f) (hg : ∀ k, Cont (g k))
    (e : ∀ t : Hy ℝ, Ev (t ∈ band) → f t - ∑ k, r k * g k t ≺ₛ 1) :
    avg f - ∑ k, r k * avg (g k) ≺ₛ 1 := by
  have a : ‖avg (fun t => f t - ∑ k, r k * g k t)‖ ≺ₛ 1 :=
    Stat.Rf.Short.integral_small fun t ht => by ugrow [e t ht]
  have cg : Ev (∀ k, ContinuousOn (g k) band) := Filter.eventually_all.mpr hg
  have b : Ev (avg (fun t => f t - ∑ k, r k * g k t) = avg f - ∑ k, r k * avg (g k)) := by
    filter_upwards [hf, cg] with _ cf cg
    have c (k) : ContinuousOn (fun t => r k * g k t) band := continuousOn_const.mul (cg k)
    unfold avg
    rw [intervalIntegral.integral_sub (int_of cf)
      (int_of (continuousOn_finsetSum _ fun k _ => c k)),
      intervalIntegral.integral_finsetSum (fun k _ => int_of (c k))]
    simp only [intervalIntegral.integral_const_mul]
  ugrow [a, b]

def corr (f g : ℝ → ℝ) := avg (fun t => f t * g t)

omit [Freq] in
lemma corr_comm (f g : ℝ → ℝ) : corr f g = corr g f := by simp only [corr, mul_comm]

omit [Freq] in
lemma Cont.mul {f g : Hy (ℝ → ℝ)} (cf : Cont f) (cg : Cont g) : Cont (fun t => f t * g t) :=
  filter_all _i => (¡cf).mul ¡cg

lemma trace_cont (c : Data I J ι P) (k : Keys J) (z x v : Hy X) : Cont (c.trace k z x v) :=
  (c.cont_trace k z x v).mono fun a => a.continuousOn

lemma tiny_chain {r s t u : Hy ℝ} (e : r - s ≺ₛ 1) (f : s - t ≺ₛ 1) (g : u - t ≺ₛ 1) :
    r - u ≺ₛ 1 := by
  have h : Ev (r - u = (r - s) + (s - t) - (u - t)) := .of_forall (by intro; abel)
  ugrow [e, f, g, h]

lemma Scan.soft [Later] [QTAPI] [P.Law] (A : Scan c.U z x v) (k : Keys J) : Soft (c.trace k z x v) :=
  ⟨trace_cont .., fun _ _ => (c.soft_read k _).sub (c.soft_offset k A.halo.time)⟩

variable {y u : Hy X}

def first (p : Fin 4) (k : J) : Keys J := (⟨[p], by simp⟩, k)

namespace Decode
variable (D : Decode c g a)
include D

lemma expand (A : Scan c.U z x v) (p i j : Fin 4) {f : Hy (ℝ → ℝ)} (hf : Soft f) :
    corr (readJet g a x v [p] i j) f -
      ∑ k, D.coeff z i j k * corr (c.trace (first p k) z x v) f ≺ₛ 1 := by
  refine avg_expand ((D.field A.line [p] i j).cont.mul hf.cont)
    (fun k => (trace_cont c (first p k) _ _ _).mul hf.cont) ?_
  intro t ht
  simp only [readJet, Data.trace, Data.read, Data.offset, Data.bias, first, Keys.d, List.cons_ne_nil,
    ↓reduceIte, sub_zero, ← mul_assoc, ← Finset.sum_mul, ← sub_mul]
  ugrow [D.estimate A.halo (point A.line ht) (A.near ht) [p] i j, hf.bound t ht]

/-- Transfer a comparison of correlations from traces to metric first jets. -/
lemma transfer (A : Scan c.U z x v) (B : Scan c.U z y u)
    (p i j : Fin 4) {f f' : Hy (ℝ → ℝ)} (hf : Soft f) (hf' : Soft f')
    (ht : ∀ k, corr (c.trace k z x v) f - corr (c.trace k z y u) f' ≺ₛ 1) :
    corr (readJet g a x v [p] i j) f - corr (readJet g a y u [p] i j) f' ≺ₛ 1 := by
  refine tiny_chain (D.expand A p i j hf) ?_ (D.expand B p i j hf')
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact tiny_sum fun k => by ugrow [ht (first p k), D.cheap A.halo i j k]

lemma osc (A : Scan c.U z x v) (p i j : Fin 4) : avg (readJet g a x v [p] i j) ≺ₛ 1 := by
  have m := D.expand A p i j
    (show Soft (fun _ => 1) from ⟨.of_forall continuousOn_const, fun _ _ => .rfl⟩)
  simp only [corr, mul_one] at m
  have b : ∑ k, D.coeff z i j k * avg (c.trace (first p k) z x v) ≺ₛ 1 :=
    tiny_sum fun k => by ugrow [(across D.short A no_offset).one (first p k), D.cheap A.halo i j k]
  vgrow! [m, b]

variable [Later] [QTAPI] [P.Law]

lemma pair (A : Scan c.U z x v) (B : Scan c.U z y u)
    {w s : Hy X} (hw : Offset w) (hs : Offset s) (hws : ‖w - s‖ ≺ₛ (N⁻¹ + ‖w‖))
    (p q i j k l : Fin 4) :
    corr (readJet g a x v [p] i j) (readJet g a (x + w) v [q] k l) -
      corr (readJet g a y u [p] i j) (readJet g a (y + s) u [q] k l) ≺ₛ 1 := by
  have compares (i j : Keys J) :
      corr (c.trace i z x v) (c.trace j z (x + w) v) -
        corr (c.trace i z y u) (c.trace j z (y + s) u) ≺ₛ 1 := by
    refine tiny_chain ((across D.short A hw).two i j) ?_ ((across D.short B hs).two i j)
    simp only [← Complex.sub_re]
    vgrow [c.pred_move i j A.halo.time B.halo.time
      (by simp only [sub_self, norm_zero]; ugrow []) hw.spatial (offset_tiny hw) hws]
  have A' := A.offset hw
  have B' := B.offset hs
  refine D.transfer A B p i j (D.field A'.line _ _ _) (D.field B'.line _ _ _) (fun i' => ?_)
  simpa only [corr_comm] using D.transfer A' B' q k l (A.soft i') (B.soft i')
    (fun j' => by simpa only [corr_comm] using compares i' j')

end Decode

/-! ## Fubini -/

variable {K : Set (V 3)}

omit [Freq] in
lemma in_tx {p : ℝ × V 3} : txCLE 3 p ∈ plank K ↔ p ∈ band ×ˢ K := by
  simp only [plank, txCLE_apply, mem_ofPred_eq, tx_zero, sp_tx, mem_prod]

omit [Freq] in
lemma fubini (hc : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f (plank K)) :
    (∫ z in plank K, f z) = ∫ y in K, avg (fun t => f (tx t y)) := by
  have s : MeasurePreserving (txCLE 3).symm volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (3 + 1) => ℝ) 0
  have t : MeasurePreserving (txCLE 3) volume volume :=
    .symm (txCLE 3).symm.toHomeomorph.toMeasurableEquiv s
  have ht : ContinuousOn (fun z => f (txCLE 3 z)) (band ×ˢ K) :=
    hf.comp (txCLE 3).continuous.continuousOn (fun _ => in_tx.mpr)
  have hi : Integrable (fun z => f (txCLE 3 z))
      ((volume.restrict band).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact ht.integrableOn_compact (isCompact_Icc.prod hc)
  rw [← t.setIntegral_preimage_emb (txCLE 3).toHomeomorph.measurableEmbedding,
    show txCLE 3 ⁻¹' plank K = band ×ˢ K from Set.ext fun _ => in_tx,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  simp only [txCLE_apply, band, integral_Icc_eq_integral_Ioc,
    avg, intervalIntegral.integral_of_le zero_le_one]

omit [Freq] in
lemma tx_halo (hc : IsCompact K) (hu : K ⊆ U) {y : Hy (V 3)} {t : Hy ℝ}
    (hy : Ev (y ∈ K)) (ht : Ev (t ∈ band)) : Halo U (tx t y) := by
  exact Halo.of_plank hc hu ((ht.and hy).mono fun h => (in_tx (p := (_, _))).mpr h)

lemma bulk (hc : IsCompact K) (hu : K ⊆ U) {f : Hy (X → ℝ)} (hf : Ev (ContinuousOn f (plank K)))
    (h : ∀ {x v : Hy X}, Line U x v → avg (fun t => f (x + t • v)) ≲ 1) :
    (∫ z in plank K, f z) ≲ 1 := by
  suffices s : ∀ y : Hy (V 3), Ev (y ∈ K) → avg (fun t => f (tx t y)) ≲ 1 by
    have a : ‖∫ y in K, avg (fun t => f (tx t y))‖ ≲[Budget.base] 1 * 1 :=
      Thin.setIntegral_bound (.of_forall hc.measure_lt_top) (by ugrow [])
        (fun y hy => Budget.bound_base.mpr (by ugrow [s y hy]))
    ugrow [Budget.bound_base.mp a, hf.mono (fun h => fubini hc h)]
  intro y hy
  have c : Cont (fun t => f (tx t y)) := by
    filter_upwards [hf, hy] with _ hf hy
    exact hf.comp ((txCLE 3).continuous.comp
      (continuous_id'.prodMk continuous_const)).continuousOn
      (fun t ht => (in_tx (p := (t, y))).mpr ⟨ht, hy⟩)
  let r : Hy ℝ := N ^ (-0.75 : ℝ)
  obtain ⟨s, d, hs, hs', e, b⟩ := piece (r := r) c (by unfold r; fgrow [Freeze.pace])
    (by unfold r; fgrow [Freeze.pace]) 0
  have L : Line U (tx s y) (tx d 0) := by
    refine ⟨tx_halo hc hu hy hs, ?_, ?_⟩
    · simp only [← tx_add, add_zero]
      exact tx_halo hc hu hy hs'
    have eq : Ev (‖tx d (0 : V 3)‖ = ‖d‖) := .of_forall (by intro; rw [norm_tx]; simp)
    unfold r at e
    constructor <;> fgrow [eq, e, Freeze.pace]
  simp only [sub_zero] at b
  exact b.trans (by
    have s := h L
    simp only [← tx_smul, ← tx_add, smul_zero, add_zero] at s
    simpa only [mul_comm] using s)

/-! ## An envelope without the slow bias

For a slot jet, subtract a local average (say, along the first spatial
direction). This has the effect of subtracting the bias taken at any
nearby reference point, up to tiny error. Using the average makes
continuity easy.
-/

def hop [UIdx] : X := Pi.single 1 (N ^ (-0.75 : ℝ))

lemma hop_line (hx : Halo U x) : Line U x hop := by
  have e : Optic.Short ‖hop‖ := by
    simp only [hop, Pi.norm_single]
    constructor <;> vgrow [Freeze.pace]
  exact ⟨hx, hx.offset (.of_forall (Pi.single_eq_of_ne (by decide) _)) e.small, e⟩

namespace Data
variable (c : Data I J ι P)

def fluct [UIdx] (i : Keys J) (x : X) : ℝ :=
  c.read i x - avg (fun t => c.read i (x + t • hop))

/-- Up to an additive constant, the sup norm of fluctuations. -/
def weight [UIdx] (x : X) : ℝ :=
  max 1 (‖fun i => c.fluct i x‖ - 1)

lemma cont_fluct (i : Keys J) : Ev (Continuous (c.fluct i)) := by
  filter_upwards [c.cont_read i] with _ h
  exact h.sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => c.read i (x + t • hop))
    (h.comp (continuous_fst.add (continuous_snd.smul continuous_const))) _ _)

lemma cont_weight : Ev (Continuous c.weight) :=
  (show Ev (∀ i, Continuous (c.fluct i)) from Filter.eventually_all.mpr c.cont_fluct).mono
    (fun h => continuous_const.max ((continuous_pi h).norm.sub continuous_const))

lemma one_le [UIdx] (x : X) : 1 ≤ c.weight x := le_max_left _ _

lemma unbias (g : ShortLaw c) (i : Keys J)
    (hz : Halo c.U z) (hx : Halo c.U x) (h : ‖z - x‖ ≺ₛ 1) :
    c.fluct i x - (c.read i x - c.offset i z) ≺ₛ 1 := by
  have e : Ev (c.fluct i x - (c.read i x - c.offset i z) = -avg (c.trace i z x hop)) := by
    filter_upwards [c.cont_read i] with _ hc
    have h : Continuous (fun t : ℝ => c.read i (x + t • hop)) :=
      hc.comp (continuous_const.add (continuous_id'.smul continuous_const))
    unfold fluct trace avg
    rw [intervalIntegral.integral_sub (int_of h.continuousOn) (int_of continuousOn_const),
      intervalIntegral.integral_const, sub_zero, one_smul]
    abel
  ugrow [e, (across g ⟨hz, hop_line hx, h⟩ no_offset).one i]

/-- The additive slack in the weight absorbs fluctuation errors. -/
lemma major [UIdx] (u : X) (b : Keys J → ℝ)
    (h : ∀ i, |c.fluct i u - b i| ≤ 1) {d : ℕ} (hd : Even d) :
    c.weight u ^ d ≤ 1 + ∑ i, b i ^ d := by
  let f := fun i => c.fluct i u
  rcases (show c.weight u = 1 ∨ c.weight u = ‖f‖ - 1 from max_choice ..) with e | e
  · rw [e, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hd.pow_nonneg _)
  have pos := zero_lt_one.trans_le (c.one_le u)
  have big : ¬ ‖f‖ < c.weight u + 1 := not_lt.mpr (eq_sub_iff_add_eq.mp e).le
  obtain ⟨i, a⟩ := not_forall.mp (mt (pi_norm_lt_iff (by positivity)).mpr big)
  have abs : c.weight u ≤ |b i| := le_of_add_le_add_right ((not_lt.mp a).trans
    (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub (f i) (b i)).trans (h i))))
  refine (pow_le_pow_left₀ pos.le abs d).trans ?_
  rw [hd.pow_abs]
  exact (Finset.single_le_sum (f := fun i => b i ^ d)
    (fun _ _ => hd.pow_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

lemma moments (g : ShortLaw c) (l : Line c.U x v) (m : ℕ) :
    avg (fun t => c.weight (x + t • v) ^ (2 * m)) ≲ 1 := by
  let d := 2 * m
  let b : Hy (Keys J → ℝ → ℝ) := fun i t => c.trace i x x v t ^ d
  have cb : Ev (∀ i, Continuous (b i)) :=
    Filter.eventually_all.mpr fun i => (c.cont_trace i x x v).mono fun h => h.pow d
  have small : Ev (∀ t ∈ band, ∀ i, |c.fluct i (x + t • v) - c.trace i x x v t| ≤ 1) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => Filter.eventually_all.mpr fun i => by
      change Ev (|c.fluct i (x + t • v) - c.trace i x x v t| ≤ 1)
      unfold trace
      ugrow [c.unbias g i l.start (point l ht) ((begin_scan l).near ht)]
  have hd : Even d := even_two_mul _
  refine (Bound.of_le (.of_forall (intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => hd.pow_nonneg _))) (y := 1 + ∑ i, avg (b i)) ?_).trans
    (Bound.add .rfl (.sum fun i _ => (across g (begin_scan l) no_offset).more i m))
  filter_upwards [small, cb, c.cont_weight] with _ s cb cw
  have ib : Continuous (fun t => ∑ i, b i t) := continuous_finsetSum _ (fun i _ => cb i)
  have iw : Continuous (fun t : ℝ => c.weight (x + t • v) ^ d) :=
    (cw.comp' (continuous_const.add (continuous_id'.smul continuous_const))).pow d
  have c₁ : Continuous (fun t => 1 + ∑ i, b i t) := continuous_const.add ib
  have w := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (iw.intervalIntegrable ..) (c₁.intervalIntegrable ..)
    (fun t ht => c.major _ _ (s t ht) hd)
  rwa [intervalIntegral.integral_add intervalIntegrable_const (ib.intervalIntegrable ..),
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_finsetSum (fun i _ => (cb i).intervalIntegrable ..)] at w

lemma controls (g : ShortLaw c) (i : Keys J)
    (hz : Halo c.U z) (hx : Halo c.U x) (h : ‖z - x‖ ≺ₛ 1) :
    c.read i x - c.offset i z ≲ c.weight x := by
  have f : Ev (|c.fluct i x| ≤ c.weight x + 1) := .of_forall
    ((norm_le_pi_norm (fun j => c.fluct j x) i).trans
      (sub_le_iff_le_add.mp (le_max_right _ _)))
  vgrow! [c.unbias g i hz hx h, f, Ev.of_forall (c.one_le x)]

end Data

namespace Decode
variable (D : Decode c g a)

def base [UIdx] (z : X) (d : Word) (i j : Fin 4) : ℝ :=
  ∑ k, D.coeff z i j k * c.bias d k z

lemma base_zero [UIdx] (z : X) (p : Fin 4) (d : Word) (i j : Fin 4) :
    D.base z (p :: d) i j = 0 := by simp [base, Data.bias]

lemma controls (hz : Halo c.U z) (hx : Halo c.U x) (h : ‖z - x‖ ≺ₛ 1)
    (d : Word) (hd : d.length ≤ 2) (i j : Fin 4) :
    jet g a d i j x - D.base z d i j ≲ c.weight x := by
  have e : (∑ k, D.coeff z i j k * c.part d k x) - D.base z d i j ≲ c.weight x := by
    simp only [base, ← Finset.sum_sub_distrib, ← mul_sub]
    refine .sum fun k _ => ?_
    have b : c.part d k x - c.bias d k z ≲ c.weight x := c.controls D.short (⟨d, hd⟩, k) hz hx h
    ugrow [b, D.cheap hz i j k]
  have b : jet g a d i j x - (∑ k, D.coeff z i j k * c.part d k x) ≲ c.weight x := by
    ugrow [D.estimate hz hx h d i j, Ev.of_forall (c.one_le x)]
  simpa only [sub_add_sub_cancel] using b.add e

lemma uniform (hc : IsCompact K) (hu : K ⊆ c.U) :
    ∃ C : ℝ, Ev (∀ z ∈ plank K, ∀ x ∈ plank K, dist z x ≤ √(N⁻¹) →
      ∀ d : Word, d.length ≤ 2 → ∀ i j,
        |jet g a d i j x - D.base z d i j| ≤ C * c.weight x) := by
  let f [UIdx] (z x : X) (k : Keys (Fin 4 × Fin 4)) :=
    |jet g a k.d k.2.1 k.2.2 x - D.base z k.d k.2.1 k.2.2|
  have halo {x : Hy X} (h : Ev (x ∈ plank K)) : Halo c.U x := Halo.of_plank hc hu h
  obtain ⟨C, _, bound⟩ := uniformizeBound
    (fun zx : X × X => zx.1 ∈ plank K ∧ zx.2 ∈ plank K ∧ dist zx.1 zx.2 ≤ √(N⁻¹))
    (fun zx => ∑ k, f zx.1 zx.2 k) (fun zx => c.weight zx.2) (by
      intro zx h
      have e : ‖zx.1 - zx.2‖ ≺ₛ 1 := by
        simp only [dist_eq_norm] at h
        ugrow [h.right.right, Freq.large, Freq.huge.pos]
      exact .sum fun k _ => (D.controls (halo h.left) (halo h.right.left) e k.d k.1.2 _ _).abs)
  refine ⟨C, bound.mono fun b z hz x hx e d hd i j => ?_⟩
  have h : |∑ k, f z x k| ≤ C * |c.weight x| := b (z, x) ⟨hz, hx, e⟩
  rw [abs_of_nonneg (zero_le_one.trans (c.one_le x))] at h
  let k : Keys (Fin 4 × Fin 4) := (⟨d, hd⟩, i, j)
  exact (Finset.single_le_sum (f := f z x) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)).trans ((le_abs_self _).trans h)

include D
lemma envelope (hc : IsCompact K) (hu : K ⊆ c.U) :
    ∃ w : Hy (X → ℝ), Ev (Envelope (plank K) N⁻¹ (a - g) w) ∧
      ∀ m : ℕ, (∫ x in plank K, |w x| ^ (2 * m)) ≲ 1 := by
  obtain ⟨C, b⟩ := D.uniform hc hu
  refine ⟨fun x => C * c.weight x, ?_, ?_⟩
  · filter_upwards [b, c.cont_weight, Freq.huge.pos] with _ b cw hp
    have self (x : X) : dist x x ≤ √(N⁻¹) := by rw [dist_self]; positivity
    constructor
    · exact (continuous_const.mul cw).continuousOn
    · intro p i j x hx
      simpa only [pds_cons, pds_nil, base_zero, sub_zero, jet, List.length_cons, List.length_nil, zero_add,
        pow_one, mul_inv_cancel₀ hp.ne', one_mul] using b x hx x hx (self x) [p] (by simp) i j
    · intro p q i j x hx
      have e : N * N⁻¹ ^ 2 = N⁻¹ := by field_simp
      simpa only [pds_cons, pds_nil, base_zero, sub_zero, jet, List.length_cons, List.length_nil, zero_add,
        show 1 + 1 = (2 : ℕ) from rfl, e, abs_mul, abs_of_pos (inv_pos.mpr hp)]
        using b x hx x hx (self x) [p, q] (by simp) i j
    · intro i j x hx y hy h
      have h₁ := b x hx x hx (self x) [] (by simp) i j
      have h₂ := b x hx y hy h [] (by simp) i j
      have s : |jet g a [] i j x - jet g a [] i j y| ≤ C * c.weight x + C * c.weight y :=
        (abs_sub_le _ _ _).trans (add_le_add h₁ ((abs_sub_comm _ _).trans_le h₂))
      simpa only [le_inv_mul_iff₀ hp, jet, pds_nil, List.length_nil, pow_zero, mul_one, ← mul_sub,
        abs_mul, abs_of_pos hp] using s
  · intro m
    simp only [(even_two_mul m).pow_abs, mul_pow, integral_const_mul]
    exact Bound.const_mul _ (bulk hc hu (c.cont_weight.mono (fun h => (h.pow _).continuousOn))
      (fun l => c.moments D.short l m))

end Decode

lemma Decode.report [Later] [QTAPI] [P.Law] (D : Decode c g a) : Report c.U g a where
  close := D.close
  law := {
    bound d _ i j _ hx := D.bound hx d i j
    osc p i j _ _ L := D.osc (begin_scan L) p i j
    pair p q i j k l _ _ _ _ _ _ L M h hw hs hws :=
      D.pair (begin_scan L) ⟨L.start, M, h⟩ hw hs hws p q i j k l
  }
  envelope := D.envelope

end

/-! ## Linearize the metric readout -/

open _root_.Filter Topology Kernel
open scoped _root_.ContDiff

section
variable [Freq]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma apply_small [CompleteSpace F] {x : Hy X} {δ : Hy ℝ} {f : Hy (X → E)} {c : Hy E} {y : E} {g : E → F}
    (h : Tilt δ (fun t => f t - c) x) (hd : δ ≺ₛ 1) (hc : Near (𝓝 y) c)
    (hg : ContDiffAt ℝ ∞ g y) :
    Near (𝓝 y) (f x) ∧ Tilt δ (fun t => g (f t) - g c) x := by
  have e : Near (𝓝 y) (f x) := near_sub hc (by ugrow [h.val, hd])
  have b : Tilt 1 (fun _ => c) x := .const h.nz (by ugrow [near_finite hc])
  have hf : Tilt 1 f x := by
    simpa only [sub_add_cancel] using (h.mono hd.bound).add b
  refine ⟨e, TiltAt.of_zoom h.nz (h.zoom.comp_sub_of_near hf.zoom b.zoom hg ?_ hc)⟩
  simpa only [mul_zero, add_zero] using e

lemma displacement {x z : Hy X} {δ : Hy ℝ}
    (e : ‖x - z‖ ≲ₛ δ) (h : N⁻¹ ≲ₛ δ) : Tilt δ (fun t => t - z) x := by
  have a : AllJetAt subpow 1 (fun t : X => t) 0 := .id (by simp only [norm_zero]; ugrow [])
  have b := a.const_smul h
  simp only [mul_one] at b
  apply via_zoom
  simp only [add_sub_right_comm]
  exact (AllJetAt.const e).add b

omit [Freq] in
def linear (g : X × E → F) (z : X) : E →L[ℝ] F :=
  (fderiv ℝ g (z, 0)).comp (ContinuousLinearMap.inr ..)

def slab : Set X := {x | x 0 ∈ band}

omit [Freq] in
lemma unique_slab : UniqueDiffOn ℝ slab := by
  apply uniqueDiffOn_convex
  · exact fun _ hx _ hy _ _ ha hb e => convex_Icc _ _ hx hy ha hb e
  · have p : (1 / 2 : ℝ) ∈ interior band := by rw [band, interior_Icc]; constructor <;> norm_num
    exact ⟨fun _ => 1 / 2, preimage_interior_subset_interior_preimage
      (continuous_apply (0 : Fin 4)) p⟩

lemma jet_linear [CompleteSpace F] {f : Hy (X → E)} {g : X × E → F} {v : Hy (X → F)}
    {x z : Hy X} {p : X} (hf : Tilt N⁻¹ f x) (hg : ContDiffAt ℝ ∞ g (p, 0))
    (hv : Ev (ContDiffAt ℝ ∞ v x))
    (hx : Ev (x ∈ slab)) (he : Ev (∀ᶠ t in 𝓝[slab] x, v t = g (t, f t) - g (t, 0)))
    (hz : Near (𝓝 p) z) (hzx : ‖z - x‖ ≺ₛ 1) (d : Word) :
    ‖scaled v d x - linear g z (scaled f d x)‖ ≺ₛ 1 := by
  let δ : Hy ℝ := N⁻¹ + ‖z - x‖
  have hd : δ ≺ₛ 1 := by unfold δ; ugrow [hzx, Freq.large]
  have h : N⁻¹ ≲ₛ δ := by unfold δ; vgrow [Freq.huge.pos]
  -- Model the remainder as a difference of chords applied to a small slot value.
  let ends : Hy (X → (X × E) × (X × E)) := fun t => ((t, f t), (t, 0))
  let ref : Hy ((X × E) × (X × E)) := ((z, 0), (z, 0))
  let rem : Hy (X → F) := fun t => (chord g (ends t) - chord g ref) (0, f t)
  have de : Tilt δ (fun t => ends t - ref) x := by
    have a := displacement (x := x) (z := z) (by
      unfold δ
      vgrow [Freq.huge.pos, Ev.of_forall (norm_sub_rev x z)]) h
    change Tilt δ (fun t => ((t - z, f t - 0), (t - z, (0 : E) - 0))) x
    simp only [sub_zero]
    exact (a.prodMk (hf.mono h)).prodMk (a.prodMk (.zero hf.nz))
  have r : Near (𝓝 ((p, 0), (p, 0))) ref :=
    (hz.prodMk (.const _)).prodMk (hz.prodMk (.const _))
  have seg : ∀ q ∈ segment ℝ (p, 0) (p, 0), ContDiffAt ℝ ∞ g q := by simpa using hg
  have pch : ContDiffAt ℝ ∞ (chord g) ((p, 0), (p, 0)) :=
    contDiffAt_chord (by rwa [show (∞+1 : WithTop ℕ∞) = ∞ by simp]) (by simp)
  obtain ⟨en, dt⟩ := apply_small (f := ends) (c := ref) de hd r pch
  have tr : Tilt (δ * N⁻¹) rem x := dt.clm_apply ((TiltAt.zero hf.nz).prodMk hf)
  -- This model agrees with the remainder on the slab.
  have ce : Ev (ContinuousAt ends x) := (hf.cd 0).mono fun a =>
    (continuousAt_id.prodMk a.continuousAt).prodMk (continuousAt_id.prodMk continuousAt_const)
  have ee := en.mem (eventually_eventually_nhds.mpr
    (eventually_chord_apply_sub (fun q h => (seg q h).of_le (by simp))))
  have eq : Ev (rem =ᶠ[𝓝[slab] x] fun t => v t - linear g z (f t)) := by
    filter_upwards [ce, ee, he] with _ ce ee he
    filter_upwards [ce.continuousWithinAt.eventually ee, he] with t a b
    have e : (ends t).1 - (ends t).2 = (0, f t) := Prod.ext (sub_self _) (sub_zero _)
    rw [e] at a
    unfold rem
    rw [sub_apply, a, b, show chord g ref = _ from chord_diag g (z, 0)]
    rfl
  have eqd : Ev (scaled rem d x = scaled v d x - linear g z (scaled f d x)) := by
    filter_upwards [eq, hx, hv, tr.cd d.length, hf.cd d.length] with _ eq hx hv tr hf
    have g₁ : ContDiffAt ℝ d.length v x := contDiffAt_infty.mp hv _
    have g₂ : ContDiffAt ℝ d.length (fun t => linear g z (f t)) x :=
      (linear g z).contDiff.comp_contDiffAt _ hf
    unfold scaled
    rw [← pdsWithin_eq_pds unique_slab hx tr, eq.pdsWithin_eq (eq.eq_of_nhdsWithin hx),
      pdsWithin_eq_pds unique_slab hx (g₁.sub g₂), pds_fun_sub g₁ g₂, pds_clm_comp _ hf,
      smul_sub, map_smul]
  vgrow [eqd, (scaled_tilt tr d).val, hd]
end

section

variable {I J : Type} [Fintype I] [Fintype J] {ι : Indices} {P : Paint}

omit [Freq] in
lemma entry (A : Hy (Mat 4 4)) (i j : Fin 4) : A i j ≲ ‖A‖ :=
  .of_abs_le (.of_forall ((Matrix.norm_entry_le_entrywise_sup_norm A (i := i) (j := j)).trans
    (le_abs_self _)))

omit [Freq] in
lemma expansion [DecidableEq J] (L : (J → ℝ) →L[ℝ] Mat 4 4) (b : J → ℝ) (i j : Fin 4) :
    L b i j = ∑ k, L (Pi.single k 1) i j * b k := by
  have e : ∑ k, b k • (Pi.single k 1 : J → ℝ) = b := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [← e, map_sum]
  simp [Matrix.sum_apply, mul_comm]

lemma from_readout [Later] [QTAPI] [P.Law] (c : Data I J ι P)
    {g : G} {a : Hy G} (hg : Regular c.U g) (ha : Ev (Regular c.U a))
    (h : Reads c.U c.S c.u g a) (s : ShortLaw c) : Report c.U g a := by
  classical
  obtain ⟨f, hf, h⟩ := h
  refine Decode.report (c := c) ⟨hg, ha, s,
    fun z i j k => linear f z (Pi.single k 1) i j, ?_, ?_⟩
  · intro z hz i j k
    obtain ⟨p, hp, e⟩ := hz.near
    have b := near_finite ((e.prodMk (Near.const 0)).map_nhds
      ((hf p hp).1.continuousAt_fderiv (by simp)))
    change fderiv ℝ f (z, 0) (0, Pi.single k 1) i j ≲ 1
    exact (entry _ _ _).trans (by vgrow [b])
  · intro z x hz hx hzx d i j
    obtain ⟨p, hp, e⟩ := hz.near
    have v : Ev (ContDiffAt ℝ ∞ (a - g) x) := by
      filter_upwards [hx.mem c.isOpen, ha] with _ hx ha
      exact (ha _ hx).1.contDiffAt.sub (hg _ hx).1.contDiffAt
    have germ : Ev (∀ᶠ t in 𝓝[slab] x,
        (a - g) t = f (t, slot c.S c.u t) - f (t, 0)) := by
      filter_upwards [hx.mem c.isOpen, h] with _ hx h
      have n : ContinuousWithinAt sp slab x :=
        (txCLE 3).symm.continuous.snd.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin, n (c.isOpen.mem_nhds hx.2)] with t ht hs
      rw [Pi.sub_apply, h t ⟨ht, hs⟩, (hf t ⟨ht, hs⟩).2]
    have b := jet_linear (c.smooth x) (hf p hp).1 v hx.time germ e hzx d
    change scaled (a - g) d x i j - ∑ k, linear f z (Pi.single k 1) i j *
      scaled (slot c.S c.u) d x k ≺ₛ 1
    simp only [← expansion]
    change (scaled (a - g) d x - linear f z (scaled (slot c.S c.u) d x)) i j ≺ₛ 1
    exact Budget.Bound.trans_strict (subpow.of_bound (entry _ _ _)) b
end

end

public theorem provide [QTAPI] : API := by
  constructor
  intro _ _ I J _ _ ι P _ s S rig
  obtain ⟨f, h, works⟩ := short_format (I := I) (J := J) (ι := ι) P
  refine ⟨f s S, h s S, ?_⟩
  intro q u A A' run U hU win g a hg ha reads
  obtain ⟨m, width, keeps⟩ := Freeze.choose run.wave.wave
  let c : Data I J ι P :=
    ⟨s, S, rig, f s S, q, u, A, A', run, U, hU, win, m, width, keeps, rig.tilt_slot run.regular⟩
  exact from_readout c hg ha reads (works c (.of_forall rfl))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.Law.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law
