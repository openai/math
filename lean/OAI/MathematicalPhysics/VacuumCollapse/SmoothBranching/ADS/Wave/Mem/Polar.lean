module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Polar area and log test

Read the ordinary polar integral, pass to signed radius and use this
to start the weak analysis of the log kernel in the menu.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Polar

set_option autoImplicit false

noncomputable section
namespace Raw
open Set MeasureTheory Real

abbrev Plane := Fin 2 → ℝ

def P (r θ : ℝ) : Plane := MeasurableEquiv.finTwoArrow.symm (r * cos θ, r * sin θ)

@[simp] theorem Px (r θ : ℝ) : P r θ 0 = r * cos θ := rfl
@[simp] theorem Py (r θ : ℝ) : P r θ 1 = r * sin θ := rfl

@[fun_prop] theorem cont_P : Continuous (Function.uncurry P) := by
  refine continuous_pi ?_
  intro i
  fin_cases i <;> simp [Function.uncurry] <;> fun_prop

def rd (f : Plane → ℝ) (r : ℝ) :=
  (max r 0) * ∫ θ in -π..π, f (P r θ)

theorem area {f : Plane → ℝ} (hc : Continuous f) (hi : Integrable f) :
    Integrable (rd f) ∧ (∫ x, f x) = ∫ r, rd f r := by
  let g := f ∘ MeasurableEquiv.finTwoArrow.symm
  have mp := (volume_preserving_finTwoArrow ℝ).symm
  have me := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  have ig : Integrable g := (mp.integrable_comp_emb me).mpr hi
  let h := fun p : ℝ × ℝ => p.1 * f (P p.1 p.2)
  have ih : IntegrableOn h polarCoord.target := by
    refine ⟨(continuous_fst.mul (hc.comp cont_P)).aestronglyMeasurable, ?_⟩
    have e := ig.hasFiniteIntegral
    rw [HasFiniteIntegral, ← lintegral_comp_polarCoord_symm] at e
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) e
    refine (ae_restrict_mem polarCoord.open_target.measurableSet).mono ?_
    intro p hp
    change ‖p.1 * _‖ₑ = ENNReal.ofReal p.1 * ‖f (P p.1 p.2)‖ₑ
    rw [enorm_mul, enorm_eq_ofReal (le_of_lt hp.1)]
  rw [polarCoord_target, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at ih
  have e : rd f = (Ioi (0:ℝ)).indicator (fun r => ∫ θ in Ioo (-π) π, h (r, θ)) := by
    ext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi 0 from hr), rd, max_eq_left hr.le]
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr), rd, max_eq_right (not_lt.mp hr), zero_mul]
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr ih.integral_prod_left, ?_⟩
  rw [← mp.integral_comp me f, ← integral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_indicator measurableSet_Ioi]
  exact integral_prod h ih

theorem hit {f : Plane → ℝ} {r : ℝ} (hr : rd f r ≠ 0) :
    ∃ y : Plane, f y ≠ 0 ∧ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = r := by
  have hp : 0 ≤ r := by
    by_contra! h
    rw [rd, max_eq_right h.le, zero_mul] at hr
    contradiction
  by_contra! hn
  have e : (fun θ => f (P r θ)) = fun _ => 0 := by
    funext θ
    contrapose! hn
    refine ⟨_, hn, ?_⟩
    rw [Px, Py, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hp]
  rw [rd, e, intervalIntegral.integral_zero, mul_zero] at hr
  contradiction

end Raw

open ZoomCalc Pack Ultra

section
open Raw MeasureTheory

variable [Zoom]

private theorem rd_support {f : Hy (Plane → ℝ)} (hf : ReadableSupport Y f) :
    ReadableSupport K (rd f) := by
  intro r hr
  obtain ⟨y, hy⟩ := ev_exists.mp (hr.mono fun h => Raw.hit h)
  obtain ⟨x, hx⟩ := hf y hy.left
  exact ⟨_, (((hx 0).pow 2).add ((hx 1).pow 2)).sqrt.congr hy.right⟩

private theorem rd_area [RenderIntegrationTheory] {φ : Y → K} (hφ : IntegrableZ φ volumeZ) :
    (∫ᶻ y, φ y) = ∫ᶻ r, (max r (0:K)) •
      ∫ᶻ θ in -K.pi..K.pi, φ (r • yDir θ) := by
  obtain ⟨f, mf, sf, cf⟩ := continuous_readableSupport hφ
  have hi : Ev (Integrable f) := cf.mono fun c => c.1.integrable_of_hasCompactSupport c.2
  have ee := (cf.and hi).mono fun c => Raw.area c.1.1 c.2
  refine (reads_volumeZ_pi mf sf hi).eq
    (reads_volumeZ_k ?_ (rd_support sf) ee.left) ee.right
  intro r _ t ht
  have pp : Reads K.pi Real.pi := .real _
  refine (ht.max .zero).mul (reads_boxZ_k pp.neg pp ?_ ?_)
  · intro θ _ s hs
    refine mf (Set.mem_univ _) ?_
    intro i
    fin_cases i
    · exact ht.mul hs.cos
    · exact ht.mul hs.sin
  · exact cf.mono fun a =>
      (a.1.comp (cont_P.comp (continuous_const.prodMk continuous_id))).intervalIntegrable ..

end

/-! ## Signed radius -/

public section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

-- prefer the path through additive groups, to save elaboration time

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

theorem dir_step (θ : K) : yDir (θ + K.pi) = -yDir θ := by
  ext i
  fin_cases i <;> simp [yDir, K.sin_add, K.cos_add]

@[local zmove] theorem lifts_yDir : Lifts yDir := by
  apply LiftsOn.pi
  intro i
  fin_cases i <;> simp [yDir] <;> zmove

variable [IntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem period_shift {f : K → A} (hf : Lifts f) {a : K}
    (hp : ∀ θ, f (θ + a) = f θ) (t : K) :
    (∫ᶻ θ in t..(t + a), f θ) = ∫ᶻ θ in 0..a, f θ := by
  have e := boxZ_translate (a := 0) (b := t) (t := a)
    (hf.mono (Set.subset_univ _))
  simp only [hp, zero_add] at e
  have chain (u : K) := boxZ_add_k (a := 0) (b := u) (c := t + a)
    (hf.mono (Set.subset_univ _))
  apply add_left_cancel (a := ∫ᶻ θ in 0..t, f θ)
  rw [chain t, ← chain a, ← e, add_comm]

@[expose] def ringMean (φ : Y → A) (r : K) :=
  ∫ᶻ θ in 0..2 * K.pi, φ (r • yDir θ)

attribute [local zmove] IntegrationTheory.liftsOn_boxZ

@[local zmove] theorem lifts_ringMean {φ : Y → A} (h : Lifts φ) :
    Lifts (ringMean φ) := by unfold ringMean; zmove [h] <;> zside

theorem ringMean_eq {φ : Y → A} (h : Lifts φ) (r t : K) :
    (∫ᶻ θ in t..(t + 2 * K.pi), φ (r • yDir θ)) = ringMean φ r := by
  refine period_shift (by zmove [h]; zside) (fun θ => ?_) _
  rw [two_mul, ← add_assoc, dir_step, dir_step, neg_neg]

theorem ringMean_neg {φ : Y → A} (h : Lifts φ) (r : K) :
    ringMean φ (-r) = ringMean φ r := by
  rw [← ringMean_eq h r K.pi, add_comm K.pi]
  nth_rw 1 [show K.pi = 0 + K.pi from (zero_add _).symm]
  rw [←boxZ_translate]
  · simp [dir_step, ringMean]
  · zmove [h] <;> zside

theorem area [RenderIntegrationTheory] {φ : Y → A} (h : IntegrableZ φ volumeZ) :
    (∫ᶻ y, φ y) = ∫ᶻ r, max r 0 • ringMean φ r := by
  refine Cart.coord.injective (funext fun i => ?_)
  rw [Cart.coord_integralZ, Cart.coord_integralZ, rd_area]
  · have hl : Lifts φ := h.lifts
    apply integralZ_congr'
    intro r _
    rw [←ringMean_eq hl r (-K.pi), show -K.pi + 2 * K.pi = K.pi by ring, map_smul,
      Pi.smul_apply, Cart.coord_integralZ]
  · exact h.comp (g := fun x => Cart.coord x i) (by zmove) (by simp)

@[expose] def Cut {B : Type} [Zero B] (S : K) (φ : Y → B) :=
  ∀ y, φ y ≠ 0 → knorm y ≤ S

variable {φ : Y → A} {S : K}

section
omit [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem integrable (hl : Lifts φ) (h : Cut S φ) : IntegrableZ φ volumeZ := by
  obtain ⟨p, hp⟩ := exists_price S
  exact hl.integrable_volumeZ ⟨p, fun y hy => price_knorm_iff.mp
    (hp.of_abs_le ((abs_of_nonneg (knorm_nonneg y)).le.trans ((h y hy).trans (le_abs_self _))))⟩

theorem cut (h : IntegrableZ φ volumeZ) : ∃ S, 0 ≤ S ∧ Cut S φ := by
  obtain ⟨p, hp⟩ := h.boundSupport
  exact ⟨mon (p-1), (mon_pos _).le, fun y hy => (le_abs_self _).trans
    (price_mon_all_iff.mp (hp y hy).knorm _ (by linarith)).le⟩

end

omit R [IntegrationTheory] in
theorem cut_ringMean (h : Cut S φ) (r : K) (hr : ringMean φ r ≠ 0) : |r| ≤ S := by
  contrapose! hr
  refine Eq.trans (integralZ_congr' ?_) (integralZ_zero _)
  intro θ _
  by_contra hn
  have := h _ hn
  rw [knorm_smulK, knorm_yDir, mul_one] at this
  exact (hr.not_ge this)

theorem i_ringMean (h : IntegrableZ φ volumeZ) : IntegrableZ (ringMean φ) volumeZ := by
  obtain ⟨S, _, hc⟩ := cut h
  obtain ⟨p, hp⟩ := exists_price S
  exact (lifts_ringMean h.lifts).integrable_volumeZ ⟨p, fun r hr =>
    hp.of_abs_le ((cut_ringMean hc r hr).trans (le_abs_self S))⟩

variable {F : K → K}

theorem fold_pos (h : IntegrableZ φ volumeZ) (hl : Lifts F) (h0 : F 0 = 0) :
    (∫ᶻ r, (F |r|/2) • ringMean φ r) =
    (∫ᶻ r, F (max r 0) • ringMean φ r) := by
  let g := fun r => (F (max r 0) / 2) • ringMean φ r
  have ig : IntegrableZ g volumeZ := (i_ringMean h).smul_left (by
    show Lifts _
    zmove [hl]
    zside)
  calc
    _ = ∫ᶻ r, g r + g (-r) := by
      refine integralZ_congr' (fun r _ => ?_)
      simp only [g, ringMean_neg h.lifts]
      rcases le_total 0 r with hr|hr
      · rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (neg_nonpos.mpr hr),
          h0, zero_div, zero_smul, add_zero]
      · rw [abs_of_nonpos hr, max_eq_right hr, max_eq_left (neg_nonneg.mpr hr),
          h0, zero_div, zero_smul, zero_add]
    _ = _ := by
      rw [integralZ_add, volumeZ_neg ig, ← integralZ_add]
      simp only [g, ←add_smul, add_halves]

theorem fold_box (h : Lifts φ) (hS : 0 ≤ S) (hc : Cut S φ)
    (hl : Lifts F) (h0 : F 0 = 0) :
    (∫ᶻ r, F (max r 0) • ringMean φ r) =
    (∫ᶻ r in 0..S, F r • ringMean φ r) := by
  rw [volumeZ_eq_boxZ (a := 0) (b := S) _ (fun _ => hS)]
  · refine integralZ_congr' fun r hr => ?_
    rw [boxZ_set_k, Set.uIcc_of_le hS] at hr
    rw [max_eq_left hr.1]
  · intro r hr
    rw [boxZ_set_k, Set.uIcc_of_le hS]
    refine ⟨?_, (le_abs_self r).trans (cut_ringMean hc r (right_ne_zero_of_smul hr))⟩
    by_contra! hn
    rw [max_eq_right hn.le, h0, zero_smul] at hr
    contradiction
  · zmove [h, hl]
    zside

theorem polar [RenderIntegrationTheory] (h : IntegrableZ φ volumeZ) :
    (∫ᶻ y, φ y) = ∫ᶻ r, (|r|/(2:K)) • ringMean φ r :=
  (area h).trans (fold_pos h (F := id) .id rfl).symm

theorem radial [RenderIntegrationTheory] (h : Lifts φ) (hS : 0 ≤ S) (hc : Cut S φ) :
    (∫ᶻ y, φ y) = ∫ᶻ r in 0..S, r • ringMean φ r :=
  (area (integrable h hc)).trans (fold_box h hS hc (F := id) .id rfl)

theorem log_radial (h : Lifts φ) (hS : 0 ≤ S) (hc : Cut S φ) :
    logPair φ = ∫ᶻ r in 0..S, K.rlog r • ringMean φ r := by
  have h0 : K.rlog 0 = 0 := zero_mul _
  have hl : Lifts K.rlog := by zmove
  exact (logPair_eq φ).trans ((fold_pos (integrable h hc) hl h0).trans
    (fold_box h hS hc hl h0))

/-! ### Regularity -/

theorem lifts_log_cut {α U : Type} [Reps α U] {f : α → Y → A} {s : Set α} {r : α → K}
    (h : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hl : LiftsOn r s) (hc : ∀ a ∈ s, Cut (r a) (f a)) :
    LiftsOn (fun a => logPair (f a)) s := by
  have e (a : α) (ha : a ∈ s) := log_radial (φ := f a) (by zmove [h]; zside [ha]) (abs_nonneg (r a))
    (fun y hy => (hc a ha y hy).trans (le_abs_self _))
  apply LiftsOn.congr _ (Set.EqOn.symm e)
  unfold ringMean
  zmove [h, hl] <;> zside

theorem lifts_log {α U : Type} [Reps α U] {f : α → Y → A} {s : Set α} {p : ℝ}
    (h : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hc : ∀ a ∈ s, ∀ y, f a y ≠ 0 → Price p y) :
    LiftsOn (fun a => logPair (f a)) s :=
  lifts_log_cut h (r := fun _ => mon (p-1)) (.const _)
    (fun a ha y hy => (le_abs_self _).trans
      (price_mon_all_iff.mp (hc a ha y hy).knorm _ (by linarith)).le)

attribute [local zmove] LiftsOn.knorm

omit R [IntegrationTheory] in
theorem knorm_sub_le (x y : A) : knorm (x - y) ≤ knorm x + knorm y := by
  simpa [sub_eq_add_neg] using knorm_add_le x (-y)

omit R [IntegrationTheory] [Module K A] [Prices A] [Arcs A] [Cart A] in
theorem cut_reverse (hc : Cut S φ) (x : Y) :
    Cut (knorm x + S) (fun y => φ (x - y)) := by
  intro y hy
  calc
    _ = knorm (x - (x - y)) := by rw [sub_sub_cancel]
    _ ≤ _ := (knorm_sub_le ..).trans (by gcongr; exact hc _ hy)

omit [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem i_reverse (h : IntegrableZ φ volumeZ) (x : Y) :
    IntegrableZ (fun y => φ (x - y)) volumeZ := by
  obtain ⟨_, _, hc⟩ := cut h
  exact integrable (by zmove [show Lifts φ from h.lifts]; zside) (cut_reverse hc x)

theorem lifts_potential (h : IntegrableZ φ volumeZ) : Lifts (logPotential φ) := by
  obtain ⟨_, _, hc⟩ := cut h
  exact lifts_log_cut (by zmove [show Lifts φ from h.lifts]; zside)
    (by zmove) (fun x _ => cut_reverse hc x)

section
variable {f : K → Y → A}

theorem arc_dif_log (ha : Arc f) (hi : ∀ t ∈ delta, IntegrableZ (f t) volumeZ) :
    Arc (fun t => logPair (f t)) ∧ ∀ t ∈ delta, ∀ v,
    HasDifZ (fun s => logPair (f s)) t v (logPair fun y => difZ (fun s => f s y) t v) := by
  simp_rw [logPair_eq]
  let g := fun (r:K) t θ => f t (r • yDir θ)
  have ag r θ : Arc (fun t => g r t θ) := ha _
  have ig r t (ht:t∈delta) : IntegrableZ (g r t) (boxZ 0 (2 * K.pi)) :=
    let hl : Lifts (f t) := (hi t ht).lifts
    Lifts.integrableZ (by unfold g; zmove [hl]; zside) _
  let G := fun t (r : K) => (K.rlog |r| / 2) • ringMean (f t) r
  have ai r : Arc (fun t => G t r) :=
    (.smul (.const _) (arc_integralZ (fun θ _ => ag r θ) (ig r)))
  have i t (ht : t ∈ delta) : IntegrableZ (G t) volumeZ :=
    (i_ringMean (hi _ ht)).smul_left (by zmove)
  refine ⟨arc_integralZ (fun r _ => ai r) i, fun t ht v =>
    (hasDifZ_integralZ_arc v (fun r _ => ai r) i ht).congr_value (integralZ_congr' ?_)⟩
  intro r _
  exact ((hasDifZ_integralZ_arc v (fun θ _ => ag r θ) (ig r) ht).const_smul _).difZ

end

omit R [IntegrationTheory] in
/-- Test a prescribed tangent by one arc constrained to a price disc. -/
theorem path (x v : A) (p : ℝ) :
    ∃ (c : K → A) (k : K), c 0 = x ∧ Arc c ∧ Set.MapsTo c delta (disc p x) ∧
      HasDifZ c 0 k v := by
  obtain ⟨q, hq⟩ := exists_price v
  refine ⟨_, (mon (p-q))⁻¹, by simp, Arc.line x (mon (p-q) • v), fun t ht => ?_, ?_⟩
  · show High p (_ - _)
    rw [add_sub_cancel_left]
    zprice [hq, show High 0 t from ht]
  · simpa [smul_smul, ne_of_gt (mon_pos _)] using HasDifZ.add (HasDifZ.const x)
      ((HasDifZ.id (x := (0:K)) (v := (mon (p-q))⁻¹)).smul (HasDifZ.const (mon (p-q) • v)))

section

variable {p q : ℝ}
section
omit [Module K A] [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
omit [IntegrationTheory] in
private theorem arc_reverse (h : PhaseBand p q φ) {x : Y} {c : K → Y}
    (ca : Arc c) (cm : Set.MapsTo c delta (disc q x)) :
    Arc (fun t y => φ (c t - y)) := by
  intro y
  refine (h.hol (x - y)).arc (ca.sub (.const y)) (fun t ht => ?_)
  show High q (_ - _)
  rw [sub_sub_sub_cancel_right]
  exact cm ht

private theorem i_band (h : PhaseBand p q φ) : IntegrableZ φ volumeZ :=
  h.lifts.integrable_volumeZ ⟨_, h.support⟩

end

theorem hol_potential (h : PhaseBand p q φ) (x : Y) :
    Hol (logPotential φ) (disc q x) :=
  fun _ ca cm => (arc_dif_log (arc_reverse h ca cm) (fun _ _ => i_reverse (i_band h) _)).1

theorem dif_potential [ArcTheory] (h : SoftZ φ) (x v : Y) :
    HasDifZ (logPotential φ) x v (logPotential (fun y => difZ φ y v) x) := by
  obtain ⟨q, h⟩ := h
  obtain ⟨c, k, rfl, ca, cm, cd⟩ := path x v q
  have ha : HolAt (logPotential φ) (c 0) := ⟨q, hol_potential h _⟩
  have e (y : Y) : difZ (fun t => φ (c t - y)) 0 k = difZ φ (c 0 - y) v := by
    have hb : HolAt φ (c 0-y) := ⟨q, h.hol _⟩
    simpa using ((cd.sub (.const y)).comp hb).difZ
  apply (ha.hasDifZ _).congr_value
  apply (cd.comp ha).uniq
  simpa only [logPotential, e] using (arc_dif_log (arc_reverse h ca cm)
    (fun _ _ => i_reverse (i_band h) _)).2 _ zero_mem_delta k

end

/-! ### Fubini -/

section
variable [GenericTheory]

theorem integral_log {α U : Type} [Reps α U]
    {μ : MeasureZ α} [μ.Local] {f : α → Y → A}
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (hs : SupportZ (Function.uncurry f) (μ.set ×ˢ Set.univ)) :
    (∫ᶻ a, logPair (f a) ∂μ) = logPair (fun y => ∫ᶻ a, f a y ∂μ) := by
  obtain ⟨T, ct, sub, supp⟩ := hs
  simp_rw [logPair_eq]
  rw [integralZ_swap]
  · refine integralZ_congr' fun r _ => ?_
    rw [integralZ_smul, integralZ_swap]
    · zmove [hl] <;> zside
    · refine ⟨(Prod.fst '' T) ×ˢ _, ct.fst.prod (boxZ _ _).compact_set,
        Set.prod_mono (Set.image_subset_iff.mpr fun _ h => (sub h).1) .rfl,
        fun x hx hn => ⟨⟨_, supp (x.1, r • yDir x.2) ⟨hx.1, trivial⟩ hn, rfl⟩, hx.2⟩⟩
  · change LiftsOn (fun p : α × K => (K.rlog |p.2| /2) •
      ∫ᶻ θ in 0..2 * K.pi, f p.1 (p.2 • yDir θ)) _
    zmove [hl] <;> zside
  · let k := knorm '' (Prod.snd '' T)
    have ck : CompactZ k := ct.snd.image (by zmove)
    refine ⟨(Prod.fst '' T) ×ˢ (k ∪ Neg.neg '' k),
      ct.fst.prod (ck.union (ck.image (by zmove))),
      Set.prod_mono (Set.image_subset_iff.mpr fun _ h => (sub h).1) (Set.subset_univ _), ?_⟩
    rintro ⟨a, r⟩ hr
    contrapose!
    intro hn
    simp only [Function.uncurry]
    refine smul_eq_zero_of_right _ ((integralZ_congr' ?_).trans (integralZ_zero _))
    intro θ _
    by_contra hh
    have hs := supp (a, r • yDir θ) ⟨hr.1, trivial⟩ hh
    have h : |r| ∈ k :=
      ⟨_, ⟨_, hs, rfl⟩, by simp [knorm_smulK]⟩
    apply hn
    refine ⟨⟨_, hs, rfl⟩, ?_⟩
    rcases le_total 0 r with hp | hp
    · exact .inl ((abs_of_nonneg hp) ▸ h)
    · exact .inr ⟨_, h, by rw [abs_of_nonpos hp, neg_neg]⟩

omit [GenericTheory] in
theorem log_reverse (h : Lifts φ) : logPair (fun y => φ (-y)) = logPair φ := by
  rw [logPair_eq, logPair_eq]
  exact integralZ_congr' fun r _ => congrArg (_ • ·) (by
    simpa only [ringMean, neg_smul] using ringMean_neg h r)

omit [IntegrationTheory] in
private theorem convolution_lift_support {f g : Y → KC}
    (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    LiftsOn (fun p : Y × Y => f p.1 * g (p.1-p.2)) ((volumeZ : MeasureZ Y).set ×ˢ Set.univ) ∧
    SupportZ (fun p : Y × Y => f p.1 * g (p.1-p.2)) ((volumeZ : MeasureZ Y).set ×ˢ Set.univ) := by
  constructor
  · zmove [show Lifts f from hf.lifts, show Lifts g from hg.lifts] <;> zside
  · obtain ⟨U, cu, _, su⟩ := hf.support
    obtain ⟨V, cv, _, sv⟩ := hg.support
    refine ⟨(fun p => (p.1, p.1-p.2)) '' (U ×ˢ V), (cu.prod cv).image (by zmove),
      fun _ _ => ⟨trivial, trivial⟩, fun p _ h =>
        ⟨(p.1, p.1-p.2), ⟨su _ trivial (left_ne_zero_of_mul h),
          sv _ trivial (right_ne_zero_of_mul h)⟩, by simp⟩⟩

theorem convolution {f g : Y → KC} (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    (∫ᶻ x, f x * logPotential g x) =
      logPair (fun y => ∫ᶻ x, f x * g (x - y)) := by
  rw [←integral_log]
  · exact integralZ_congr' fun x _ => map_logPair (LinearMap.mulLeft K (f x)) _
  · exact (convolution_lift_support hf hg).1
  · exact (convolution_lift_support hf hg).2

theorem swap {f g : Y → KC} (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    (∫ᶻ x, f x * logPotential g x) = ∫ᶻ x, g x * logPotential f x := by
  have hl : Lifts g := hg.lifts
  rw [convolution hf hg, convolution hg hf, ←log_reverse]
  · refine congrArg _ (funext fun y => ?_)
    rw [←volumeZ_translate (-y)]
    · simp [mul_comm, sub_eq_add_neg]
    · exact hf.mul_right (by zmove [hl]; zside)
  · apply LiftsOn.integralZ
    · exact (convolution_lift_support hf hg).1.comp (f := Prod.swap)
        (by unfold Prod.swap; zmove) (fun _ h => ⟨h.2, h.1⟩)
    · exact (convolution_lift_support hf hg).2.family_swap
end

/-! ### Regularizing -/

variable [GenericTheory]

omit [IntegrationTheory] in
/-- Integrate a norm bound. -/
theorem knorm_integral_le {α U : Type} [Reps α U] {μ : MeasureZ α} [μ.Pos]
    {f : α → A} {g : α → K}
    (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) (h : ∀ x ∈ μ.set, knorm (f x) ≤ g x) :
    knorm (integralZ μ f) ≤ integralZ μ g := by
  let a := integralZ μ f
  rcases (knorm_nonneg a).eq_or_lt with hz|hp
  · exact hz.ge.trans (integralZ_nonneg hg fun x hx => (knorm_nonneg _).trans (h x hx))
  let L : A →ₗ[K] K :=
    { toFun := pairZ a
      map_add' := pairZ_add_right _
      map_smul' := pairZ_smul_right _ }
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = L (integralZ μ f) := (sq _).symm.trans (knorm_sq a)
    _ ≤ ∫ᶻ x, knorm a * g x ∂μ := by
      rw [map_integralZ]
      exact integralZ_mono (hf.comp (g := L) (by zmove) (map_zero _))
        (hg.mul_left (.const _)) (fun x hx => ((le_abs_self _).trans (abs_pairZ_le ..)).trans
          (mul_le_mul_of_nonneg_left (h x hx) hp.le))
    _ = _ := integralZ_const_mul ..

theorem knorm_box_le {f : K → A} {g : K → K}
    (hS : 0 ≤ S) (hf : Lifts f) (hg : LiftsOn g (Set.Icc 0 S))
    (h : ∀ x ∈ Set.Icc 0 S, knorm (f x) ≤ g x) :
    knorm (∫ᶻ x in 0..S, f x) ≤ ∫ᶻ x in 0..S, g x := by
  have : (boxZ 0 S).Pos := boxZ_pos_of_le (fun _ => hS)
  rw [←Set.uIcc_of_le hS, ← boxZ_set_k] at hg h
  exact knorm_integral_le (hf.integrableZ _) hg.integrableZ h

theorem knorm_box_bound {f : K → A} {B : K}
    (hS : 0 ≤ S) (hf : Lifts f) (h : ∀ x ∈ Set.Icc 0 S, knorm (f x) ≤ B) :
    knorm (∫ᶻ x in 0..S, f x) ≤ S * B := by
  simpa [integralZ_const_boxZ] using knorm_box_le hS hf (.const _) h

section
omit [GenericTheory] [IntegrationTheory]
theorem log_le {x : K} (hx : 0 < x) : K.log x ≤ x - 1 := by
  have h := Reads.rep x
  exact (h.log hx.ne').le (h.sub .one) ((h.ev_pos hx).mono fun hx => Real.log_le_sub_one_of_pos hx)

theorem dir_bound : 2 * K.pi ≤ (10:K) := by
  have g := Real.pi_le_four
  have p : K.pi ≤ (4:K) := by
    simpa only [K.pi, map_ofNat] using
      ((Reads.real Real.pi).le (Reads.real 4) (.of_forall g) : (K.pi:K) ≤ _)
  linarith

theorem pos_dir : 0 < 2 * K.pi := mul_pos (by norm_num) K.pi_pos

theorem reg_dir (ε r θ : K) :
    regLog ε (r • yDir θ) = K.log (ε ^ 2 + r ^ 2)/2 := by
  rw [regLog, ← knorm_sq, knorm_smulK, knorm_yDir, mul_one, sq_abs]

theorem radial_cost {r : K} (hr : 0 ≤ r) (ε : K) :
    |r * (K.log (ε ^ 2 + r ^ 2)/2) - K.rlog r| ≤ |ε| := by
  rcases hr.eq_or_lt with e|p
  · rw [←e, zero_mul, K.rlog, zero_mul, sub_zero, abs_zero]
    exact abs_nonneg _
  have lo := K.log_le_log (pow_pos p 2) (le_add_of_nonneg_left (sq_nonneg ε))
  rw [K.log_pow] at lo
  have h : ε ^ 2 + r ^ 2 ≤ (|ε|+r) ^ 2 := by
    rw [add_sq, sq_abs]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hi := K.log_le_log (by positivity) h
  rw [K.log_pow] at hi
  have q : 0 < |ε|+r := by positivity
  have e := log_le (div_pos q p)
  rw [K.log_div q.ne' p.ne', add_div, div_self p.ne', add_sub_cancel_right] at e
  norm_num at lo hi
  rw [K.rlog, ←mul_sub]
  apply abs_le.mpr
  constructor
  · exact (neg_nonpos.mpr (abs_nonneg _)).trans (mul_nonneg hr
      (sub_nonneg.mpr ((le_div_iff₀' zero_lt_two).mpr lo)))
  rw [mul_comm r, ←le_div_iff₀ p]
  exact (sub_le_sub ((div_le_iff₀' zero_lt_two).mpr hi) le_rfl).trans e

@[local zmove] theorem lifts_regLog {ε : K} (he : ε ≠ 0) : Lifts (regLog ε) := by
  unfold regLog
  simp only [← knorm_sq]
  zmove
  intro y _
  positivity

end

variable [RenderIntegrationTheory]

theorem reg_error {ε B : K} (hl : Lifts φ) (hS : 0 ≤ S) (hc : Cut S φ)
    (hb : ∀ y, knorm (φ y) ≤ B) (he : ε ≠ 0) :
    knorm (regPair ε φ - logPair φ) ≤ 10 * |ε| * S * B := by
  let a := fun r => K.log (ε ^ 2 + r ^ 2)/2
  have la : Lifts a := by
    unfold a
    zmove
    intro _ _
    positivity
  rw [regPair, radial ((lifts_regLog he).smul hl) hS (fun _ h => hc _ (right_ne_zero_of_smul h)),
    log_radial hl hS hc, ← integralZ_sub]
  have e r : ringMean (fun y => regLog ε y • φ y) r = a r • ringMean φ r := by
    simp only [ringMean, reg_dir, integralZ_smul, a]
  simp only [e, smul_smul, ← sub_smul]
  rw [show 10 * |ε| * S * B = S * (|ε| * (10 * B)) by ring]
  refine knorm_box_bound hS (by zmove [hl, la]) ?_
  intro r hr
  rw [knorm_smulK]
  refine mul_le_mul (radial_cost hr.1 ε) ?_ (knorm_nonneg _) (abs_nonneg _)
  exact (knorm_box_bound pos_dir.le (by zmove [hl]; zside) (fun _ _ => hb _)).trans
    (mul_le_mul_of_nonneg_right dir_bound ((knorm_nonneg _).trans (hb 0)))

theorem price_error {ε : K} {p a b : ℝ} (hl : Lifts φ)
    (hc : ∀ y, φ y ≠ 0 → Price a y) (hb : Price b φ) (he : ε ≠ 0) (hp : Price p ε) :
    Price (p + a + b) (regPair ε φ - logPair φ) := by
  apply Price.close
  intro q hq
  let d := (p + a + b-q)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have e := reg_error hl (mon_pos (a - d)).le (B := mon (b-d))
    (fun y hy => (le_abs_self _).trans
      (price_mon_all_iff.mp (hc _ hy).knorm _ (by linarith)).le)
    (fun y => (le_abs_self _).trans
      (price_mon_all_iff.mp ((show Price b (φ y) from hb y).knorm) _ (by linarith)).le) he
  have eg : Price q (10 * |ε| * mon (a - d) * mon (b-d)) := by
    zprice [hp, show q = p + (a - d) + (b-d) by dsimp [d]; ring]
  apply price_knorm_iff.mp
  apply eg.of_abs_le
  rw [abs_of_nonneg (knorm_nonneg _)]
  exact e.trans (le_abs_self _)

open Filter

theorem log_convs (h : IntegrableZ φ volumeZ) :
    Convs (fun n => regPair (mon n) φ) (logPair φ) := by
  obtain ⟨a, ha⟩ := h.boundSupport
  obtain ⟨T, ct, _, hs⟩ := h.support
  obtain ⟨b, hb⟩ := ct.exists_price_image (h.lifts.mono (Set.subset_univ _))
  have bp : Price b φ := by
    intro y
    by_cases hy : φ y = 0
    · rw [hy]
      exact .zero
    · exact hb _ (hs _ trivial hy)
  intro p
  filter_upwards [eventually_ge_atTop ⌈p-b-a⌉₊] with n hn
  exact (price_error h.lifts ha bp (mon_pos _).ne' (.mon _)).mono
    (by linarith [Nat.ceil_le.mp hn])

omit [RenderIntegrationTheory] [IntegrationTheory] [GenericTheory] in
theorem cardY : Nat.card (Cart.Index Y) = 2 := by
  change Nat.card (Σ _ : Fin 2, Unit) = 2
  simp

omit [GenericTheory] in
theorem log_as_integral (h : IntegrableZ φ volumeZ)
    (hl : Lifts (fun y => K.log (knorm y) • φ y)) :
    logPair φ = ∫ᶻ y, K.log (knorm y) • φ y := by
  rw [polar ⟨hl, h.support.smul_left _⟩, logPair_eq]
  simp only [ringMean, knorm_smulK, knorm_yDir, mul_one, integralZ_smul, smul_smul]
  refine integralZ_congr' fun r _ => ?_
  rw [div_mul_eq_mul_div]

omit [GenericTheory] in
theorem log_far (h : IntegrableZ φ volumeZ) {D : K}
    (hp : 0 < D) (hd : ∀ y, φ y ≠ 0 → D ≤ knorm y) :
    IntegrableZ (fun y => K.log (knorm y) • φ y) volumeZ ∧
      logPair φ = ∫ᶻ y, K.log (knorm y) • φ y := by
  have i : IntegrableZ (fun y => K.log (knorm y) • φ y) volumeZ := by
    have h0 : Lifts (fun y : Y => K.log (max D (knorm y))) := by
      zmove
      exact fun _ _ => (hp.trans_le (le_max_left ..)).ne'
    refine (h.smul_left h0).congr (fun y _ => ?_)
    by_cases hy : φ y = 0
    · simp [hy]
    · simp only [max_eq_right (hd y hy)]
  exact ⟨i, log_as_integral h i.lifts⟩

theorem log_orth [LinChangeTheory] (h : IntegrableZ φ volumeZ) {e : Y → Y} (he : KOrth e) :
    logPair (fun y => φ (e y)) = logPair φ := by
  have hh : IntegrableZ (fun y => φ (e y)) volumeZ := by
    obtain ⟨S, _, hc⟩ := cut h
    have le : Lifts e := by
      change Lifts (fun y => he.equiv.toLinearMap y)
      zmove
    exact integrable (h.lifts.comp le (fun _ _ => trivial))
      (S := S) (fun y hy => (he.knorm y).ge.trans (hc _ hy))
  apply (log_convs hh).uniq
  have eq (r : ℝ) : regPair (mon r) (fun y => φ (e y)) = regPair (mon r) φ := by
    simpa only [regPair, regLog, he _ _] using
      (he.integralZ_comp (h.smul_left (lifts_regLog (mon_pos r).ne')))
  simp only [eq]
  exact log_convs h

theorem log_scale (h : IntegrableZ φ volumeZ) {t : K} (ht : t ≠ 0) :
    (t ^ 2) • logPair (fun y => φ (t • y)) =
      logPair φ - K.log t • ∫ᶻ y, φ y := by
  let F := fun r => (|r| * K.log |r| / 2) • ringMean φ r -
    K.log t • ((|r|/2) • ringMean φ r)
  have i : IntegrableZ F volumeZ :=
    ((i_ringMean h).smul_left (show LiftsOn (fun r => K.rlog |r| / 2) _ by zmove)).sub
      (((i_ringMean h).smul_left (by zmove)).const_smul _)
  calc
    _ = |t| ^ Nat.card (Cart.Index K) • ∫ᶻ r, F (t • r) := by
      have c : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
      rw [logPair_eq, ←integralZ_smul, ←integralZ_smul, c, pow_one]
      apply integralZ_congr'
      intro r _
      by_cases hr : r = 0
      · simp [hr, F]
      simp only [F, smul_eq_mul, ringMean, smul_smul, abs_mul, K.log_abs, K.log_mul ht hr, ←sub_smul]
      congr 1
      rw [←sq_abs t]
      ring
    _ = ∫ᶻ r, F r := volumeZ_scale i ht
    _ = _ := by
      rw [logPair_eq, polar h]
      simp only [F, ringMean, integralZ_sub, integralZ_smul]

omit [RenderIntegrationTheory] [GenericTheory] in
theorem volume_reverse (h : IntegrableZ φ volumeZ) (x : Y) :
    (∫ᶻ y, φ (x - y)) = ∫ᶻ y, φ y := by
  rw [←volumeZ_neg (i_reverse h x)]
  simpa [add_comm x] using volumeZ_translate x h

theorem scaled (h : IntegrableZ φ volumeZ) {t : K} (ht : t ≠ 0) (x : Y) :
    logScaled t φ x =
      logPotential φ (t⁻¹ • x) + K.log t • ∫ᶻ y, φ y := by
  simpa only [logScaled, logPotential, smul_sub, inv_pow, K.log_inv, neg_smul, sub_neg_eq_add,
    volume_reverse h] using log_scale (i_reverse h (t⁻¹ • x)) (inv_ne_zero ht)

omit [RenderIntegrationTheory] [GenericTheory] in
theorem reg_reverse (h : IntegrableZ φ volumeZ) (x : Y) {ε : K} (he : ε ≠ 0) :
    regPair ε (fun y => φ (x - y)) = ∫ᶻ y, regLog ε (x - y) • φ y := by
  simpa only [regPair, sub_sub_cancel] using
    (volume_reverse ((i_reverse h x).smul_left (lifts_regLog he)) x).symm

variable {a b : ℝ}

omit [RenderIntegrationTheory] [GenericTheory] in
theorem price_volume (hl : Lifts φ) (hs : ∀ y, φ y ≠ 0 → Price a y) (hb : Price b φ) :
    Price (2 * a + b) (∫ᶻ y, φ y) := by
  simpa [cardY, add_comm b] using price_volumeZ hl hb hs

theorem price_potential (hl : Lifts φ) (hs : ∀ y, φ y ≠ 0 → Price a y) (hb : Price b φ) :
    Price (2 * a + b) (logPotential φ) := by
  intro x
  have h := hl.integrable_volumeZ ⟨a, hs⟩
  refine (log_convs (i_reverse h x)).price (.of_forall fun n => ?_)
  rw [reg_reverse h x (mon_pos _).ne']
  apply price_volume (by zmove [hl, lifts_regLog (mon_pos (n:ℝ)).ne']; zside)
    (fun y hy => hs y (right_ne_zero_of_smul hy))
  intro y
  beta_reduce
  unfold regLog
  zprice [show Price b (φ y) from hb y, Price.log ((mon n : K) ^ 2 + pairZ (x - y) (x - y))]

theorem price_log (hl : Lifts φ) (hs : ∀ y, φ y ≠ 0 → Price a y) (hb : Price b φ) :
    Price (2 * a + b) (logPair φ) := by
  have h : Price (2 * a + b) (logPotential φ 0) := price_potential hl hs hb _
  simpa [logPotential, log_reverse hl] using h

theorem price_scaled (hl : Lifts φ) (hs : ∀ y, φ y ≠ 0 → Price a y) (hb : Price b φ)
    (t : K) : Price (2 * a + b) (logScaled t φ) := by
  intro x
  by_cases ht : t = 0
  · simp [ht, logScaled]
  rw [scaled (hl.integrable_volumeZ ⟨a, hs⟩) ht]
  exact (show Price _ (logPotential φ _) from price_potential hl hs hb _).add
    (by zprice [Price.log t, price_volume hl hs hb])
/-! ### The weak gradient -/

-- In this section keep a uniform group of hypotheses (integration, rendering,
-- arc calculus) through our gradient calculations. This is internal to our
-- implementation; as usual the API contract itself doesn't require them.

set_option linter.unusedSectionVars false

@[expose] def regGrad (ε : K) (v y : Y) :=
  pairZ v y / (ε ^ 2 + pairZ y y)

variable [ArcTheory] [ElemTheory] {ε : K}

theorem den_pos (he : ε ≠ 0) (y : Y) : 0 < ε ^ 2 + pairZ y y := by
  rw [←knorm_sq]
  positivity

attribute [local zmove] lifts_regLog

@[local zmove] theorem lifts_regGrad (he : ε ≠ 0) (v : Y) : Lifts (regGrad ε v) := by
  unfold regGrad
  simp only [←knorm_sq, ←pairZLinear_apply]
  zmove
  intro _ _; positivity

theorem dif_reg (he : ε ≠ 0) (y v : Y) :
    HasDifZ (regLog ε) y v (regGrad ε v y) := by
  have h := HasDifZ.id (x := y) (v := v)
  refine ((((HasDifZ.const (ε ^ 2)).add (h.bilinear h pairZLinear)).log
    (den_pos he _).ne').div (.const 2) (by norm_num)).congr_value ?_
  simp only [regGrad, pairZLinear_apply, pairZ_comm y v]
  ring

/-- Dual definition as a kernel limit. -/
theorem grad_convs (h : SoftZ φ) (v : Y) :
    Convs (fun n => ∫ᶻ y, regGrad (mon n) v y • φ y) (gradPair v φ) := by
  unfold gradPair
  intro p
  filter_upwards [log_convs (h.difZ v).integrableZ p] with n hn
  have he : mon n ≠ (0:K) := (mon_pos _).ne'
  have eq := volumeZ_dif (h.integrableZ.smul_left (lifts_regLog he))
    ((h.integrableZ.smul_left (lifts_regGrad he v)).add
      ((h.difZ v).integrableZ.smul_left (lifts_regLog he)))
    (fun y => (dif_reg he y v).smul (h.hasDifZ y v))
  rw [integralZ_add] at eq
  rw [eq_neg_of_add_eq_zero_left eq, neg_sub_neg, ← neg_sub]
  exact hn.neg

theorem tail_kernel {e : K} (he : 0 < e) (hS : 0 ≤ S) :
    (∫ᶻ r in 0..S, e ^ 2/(e ^ 2 + r ^ 2)) ≤ 2 * e := by
  have hp r (hr : r ∈ Set.Icc 0 S) : 0 < e + r := add_pos_of_pos_of_nonneg he hr.1
  let F := fun r => -(2 * e ^ 2)/(e + r)
  let g := fun r => (2 * e ^ 2)/(e + r) ^ 2
  have lg : LiftsOn g (Set.uIcc 0 S) := by
    unfold g
    rw [Set.uIcc_of_le hS]
    zmove
    exact fun r hr => pow_ne_zero _ (hp r hr).ne'
  have : (boxZ 0 S).Pos := boxZ_pos_of_le (fun _ => hS)
  calc
    _ ≤ ∫ᶻ r in 0..S, g r := by
      apply integralZ_mono
      · exact Lifts.integrableZ (by zmove; intro _ _; positivity) _
      · apply LiftsOn.integrableZ; rwa [boxZ_set_k]
      · rw [boxZ_set_k, Set.uIcc_of_le hS]
        intro r hr
        exact (div_le_div_iff₀ (by positivity) (pow_pos (hp r hr) _)).mpr
          (by rw [mul_comm 2, mul_assoc]; gcongr; exact add_sq_le)
    _ = F S - F 0 := by
      refine integralZ_eq_sub ?_ lg ?_
      · rw [Set.uIcc_of_le hS]
        unfold F
        zmove
        exact fun r hr => (hp r hr).ne'
      · rw [Set.uIoo_of_le hS]
        intro r hr
        refine ((HasDifZ.const (x := r) (v := 1) (-(2 * e ^ 2))).div
          ((HasDifZ.const e).add .id) ?_).congr_value ?_
        · exact (hp r ⟨hr.1.le, hr.2.le⟩).ne'
        · simp [g]
    _ ≤ _ := by
      have : F S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      have e0 : F 0 = -(2 * e) := by
        unfold F
        rw [add_zero, neg_div, sq, ←mul_assoc, mul_div_cancel_right₀ _ he.ne']
      rwa [e0, sub_neg_eq_add, add_le_iff_nonpos_left]

-- Main limit in positive polar radius. The error near 0 is bounded by
-- the integral of a nonsingular kernel, itself bounded via FTC above.

theorem cut_convs (hS : 0 ≤ S) {g : K → A} (lg : Lifts g) :
    Convs (fun n => ∫ᶻ r in 0..S, (r ^ 2 / ((mon n) ^ 2 + r ^ 2)) • g r)
      (∫ᶻ r in 0..S, g r) := by
  obtain ⟨b, hb⟩ := (boxZ 0 S).compact_set.exists_price_image (lg.mono (Set.subset_univ _))
  rw [boxZ_set_k, Set.uIcc_of_le hS] at hb
  let B := mon (b-1)
  intro p
  filter_upwards [eventually_ge_atTop ⌈p-(b-1)⌉₊] with n hn
  let e : K := mon n
  have he : 0 < e := mon_pos _
  have hh : Price p (2 * e * B) := by
    dsimp [e, B]
    zprice [Nat.ceil_le.mp hn]
  apply price_knorm_iff.mp
  apply hh.of_abs_le
  rw [abs_of_nonneg (knorm_nonneg _), ←integralZ_sub]
  apply le_trans _ ((mul_le_mul_of_nonneg_right (tail_kernel he hS)
    (mon_pos (b-1)).le).trans (le_abs_self _))
  rw [←integralZ_mul_const]
  refine knorm_box_le hS (by
    change Lifts (fun r => (r ^ 2/(e ^ 2 + r ^ 2)) • g r - g r)
    zmove [lg]; intro _ _; positivity)
    (by zmove; intro _ _; positivity) ?_
  intro r hr
  have k : r ^ 2/(e ^ 2 + r ^ 2) = 1 - e ^ 2/(e ^ 2 + r ^ 2) := by
    rw [one_sub_div (by positivity), add_sub_cancel_left]
  rw [k, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, knorm_neg, knorm_smulK,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (price_mon_all_iff.mp (hb r hr).knorm _ (sub_lt_self _ zero_lt_one)).le) (by positivity)

theorem grad_radial (h : SoftZ φ) (hS : 0 ≤ S) (hc : Cut S φ) (v : Y) :
    gradPair v φ = ∫ᶻ r in 0..S,
      ∫ᶻ θ in 0..2 * K.pi, pairZ v (yDir θ) • φ (r • yDir θ) := by
  apply (grad_convs h v).uniq
  convert cut_convs hS
    (g := fun r => ∫ᶻ θ in 0..2 * K.pi, pairZ v (yDir θ) • φ (r • yDir θ))
    (by simp only [←pairZLinear_apply]; zmove [h.lifts] <;> zside) using 1
  funext n
  rw [radial ((lifts_regGrad (mon_pos _).ne' _).smul h.lifts) hS
    (fun y hy => hc _ (right_ne_zero_of_smul hy))]
  refine integralZ_congr' fun r _ => ?_
  rw [ringMean, ←integralZ_smul, ←integralZ_smul]
  refine integralZ_congr' fun θ _ => ?_
  rw [regGrad, ←knorm_sq, knorm_smulK, knorm_yDir, mul_one, sq_abs,
    pairZ_smul_right, smul_smul, smul_smul]
  congr 1
  ring

theorem grad_coord (h : SoftZ φ) (hS : 0 ≤ S) (hc : Cut S φ) (i j : Fin 2) :
    gradPair (yAxis i) (fun y => y j • φ y) =
      ∫ᶻ r in 0..S, ∫ᶻ θ in 0..2 * K.pi,
        (yDir θ i * yDir θ j) • r • φ (r • yDir θ) := by
  obtain ⟨q, h⟩ := h
  have hg : SoftZ (fun y => y j • φ y) :=
    ⟨q, h.smul_of_right (by zmove) (by intro; zmove)⟩
  rw [grad_radial hg hS (fun y hy => hc _ (right_ne_zero_of_smul hy))]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul, pairZ_yAxis_left, mul_comm, mul_left_comm]

theorem rotate (h : SoftZ φ) (i j : Fin 2) :
    gradPair (yAxis i) (fun y => y j • φ y) =
      gradPair (yAxis j) (fun y => y i • φ y) := by
  obtain ⟨S, hS, hc⟩ := cut h.integrableZ
  simp only [grad_coord h hS hc, mul_comm]

theorem dot (h : SoftZ φ) :
    (∑ i, gradPair (yAxis i) (fun y => y i • φ y)) = ∫ᶻ y, φ y := by
  obtain ⟨S, hS, hc⟩ := cut h.integrableZ
  rw [Fin.sum_univ_two, grad_coord h hS hc, grad_coord h hS hc, radial h.lifts hS hc]
  simp only [←integralZ_add, ←add_smul, ←pairZ_y, ←knorm_sq, knorm_yDir, one_pow,
    one_smul, ringMean, integralZ_smul]

theorem y_resolve (x : Y) : ∑ i, x i • yAxis i = x := by
  ext i
  fin_cases i <;> simp [yAxis, Pi.single_apply]

theorem dif_resolve {x : Y} (h : HolAt φ x) (v : Y) :
    ∑ i, v i • difZ φ x (yAxis i) = difZ φ x v := by
  change ∑ i, v i • h.difZLinear (yAxis i) = h.difZLinear v
  rw [←y_resolve v, map_sum]
  simp only [map_smul, y_resolve]

/-- Now polarize the gradient pairing. Contracting against ∇φ we see
exactly a radial derivative, hence a boundary value at 0. -/
theorem green (h : SoftZ φ) :
    (∑ i, gradPair (yAxis i) (fun y => difZ φ y (yAxis i))) = -((2 * K.pi) • φ 0) := by
  obtain ⟨p, hp⟩ := h
  let T : K := mon (-p-1)
  have hw y (hy : Price (-p) (y:Y)) : knorm y < T :=
    lt_of_le_of_lt (le_abs_self _) (price_mon_all_iff.mp hy.knorm _ (by linarith))
  have ht : 0 ≤ T := (mon_pos _).le
  simp only [grad_radial (hp.difZ _).softZ ht
    (fun y hy => (hw y ((hp.difZ _).support y hy)).le),
    ←integralZ_sum, pairZ_yAxis_left]
  let g := fun (r θ:K) => ∑ i, yDir θ i • difZ φ (r • yDir θ) (yAxis i)
  have lg : Lifts (Function.uncurry g) := by
    apply LiftsOn.sum
    intro i _
    have hl := (hp.difZ (yAxis i)).lifts
    zmove [hl] <;> zside
  rw [integralZ_swap (lg.mono (Set.subset_univ _))
    ⟨_, (boxZ _ _).compact_set.prod (boxZ _ _).compact_set, .rfl, fun _ h _ => h⟩]
  have e θ : (∫ᶻ r in 0..T, g r θ) = -φ 0 := by
    have e : φ (T • yDir θ) = 0 := by
      by_contra hn
      have := hw _ (hp.support _ hn)
      simp [knorm_smulK, abs_of_nonneg ht] at this
    rw [integralZ_eq_sub (f := fun r => φ (r • yDir θ))]
    · rw [e, zero_smul, zero_sub]
    · zmove [hp.lifts]; zside
    · exact lg.comp (f := fun x => (x, θ)) (by zmove) (fun _ _ => trivial)
    · intro r _
      have hr : HasDifZ (fun r => r • yDir θ) r 1 (yDir θ) := by
        simpa using (HasDifZ.id (x := r) (v := 1)).smul (HasDifZ.const (yDir θ))
      unfold g
      rw [dif_resolve (hp.holAt _)]
      exact hr.comp (hp.holAt _)
  simp [e, integralZ_const_boxZ]

theorem soft_rev (h : SoftZ φ) (x : Y) : SoftZ (fun y => φ (x - y)) := by
  simpa only [sub_eq_add_neg, add_comm x] using (h.translate x).reflect

theorem dif_rev (h : SoftZ φ) (x v : Y) :
    (fun y => difZ (fun z => φ (x - z)) y v) = -(fun y => difZ φ (x - y) v) := by
  ext y
  rw [((HasDifZ.const x).sub .id |>.comp (h.holAt _)).difZ, zero_sub]
  exact map_neg ((h.holAt _).difZLinear) v

theorem grad_neg (h : SoftZ φ) (v : Y) :
    gradPair v (-φ) = -gradPair v φ := by
  have e : (fun y => difZ (-φ) y v) = -(fun y => difZ φ y v) :=
    funext fun y => (h.hasDifZ y v).neg.difZ
  rw [gradPair, e, logPair_neg]; rfl

theorem grad_pot (h : SoftZ φ) (x v : Y) :
    difZ (logPotential φ) x v = gradPair v (fun y => φ (x - y)) := by
  rw [(dif_potential h x v).difZ, gradPair, dif_rev h, logPair_neg, neg_neg]
  rfl

theorem lap (h : SoftZ φ) (x : Y) :
    (∑ i, difZ (fun y => difZ (logPotential φ) y (yAxis i)) x (yAxis i)) =
      (2 * K.pi) • φ x := by
  have e := green (soft_rev h x)
  simp only [dif_rev h x, grad_neg (soft_rev (h.difZ _) x),
    ←grad_pot (h.difZ _), Finset.sum_neg_distrib, neg_inj, sub_zero] at e
  simpa only [(dif_potential h _ _).difZ] using e

end

public theorem provides [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory]
    [ArcTheory] [ElemTheory] [LinChangeTheory] : PolarTheory where
  volumeZ_polar := polar
  volumeZ_radial := radial
  logPair_radial := log_radial
  gradPair_radial := grad_radial
  regPair_error := reg_error
  price_regPair_error := price_error
  convs_logPair := log_convs
  logPair_eq_integral := log_as_integral
  logPair_far h ht := log_far h ht
  price_logPair := price_log
  price_logPotential := price_potential
  price_logScaled := price_scaled
  logPair_orth h ht := log_orth h ht
  logPair_scale h ht := log_scale h ht
  logScaled_eq h ht := scaled h ht
  integralZ_logPair := integral_log
  integralZ_mul_logPotential := convolution
  integralZ_mul_logPotential_swap := swap
  liftsOn_logPair := lifts_log
  liftsOn_logPair_radius := lifts_log_cut
  arc_logPair ha hi := (arc_dif_log ha hi).1
  hasDifZ_logPair_arc ha hi := (arc_dif_log ha hi).2 _
  lifts_logPotential := lifts_potential
  hol_logPotential := hol_potential
  hasDifZ_logPotential := dif_potential
  gradPair_green := green
  gradPair_dot := dot
  lap_logPotential := lap
  gradPair_rotate := rotate

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Polar.provides
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Polar
