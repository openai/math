module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build.Kernel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

-- internal

/-!
# Plotting in moving charts

This file proves a change-of-variables lemma over the moving chart image.
It handles both:
* tangent coherence of wavefront tests under a velocity (`Chart.wave_tangent`)
* elliptic cutoff preserving plots as we move (`Ready.op_moving`)

The same chart-Jacobian approximation estimates handle both. For elliptic
division, this pays for the high-frequency kernel as we use a simultaneous
chart translation (both variables). The translation alone need not be
small compared to a kernel wavelength.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel

set_option autoImplicit false

noncomputable section

open scoped Price VDom

open scoped Accelerate

-- begin internal

open Build Filter MeasureTheory Torus

namespace Chart
open scoped Sat.Tactic

variable {k : PlotKind} {a b : ℝ}

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Plot evaluation at a moving point (relative to a center). -/
lemma along {u : ℋ (X 4 → V)} {x : ℋ (X 4)} {c : ℋ (ℝ → X 4)}
    (hu : ∀ y : ℋ (X 4), K.Bd (-a) (y-x) → K.Sym a b u y)
    (hc : K.Plot k (fun t => c t - x))
    (hm : ∀ t : ℋ ℝ, K.PlotDom k t → K.Fine a (c t - x)) :
    K.Plot k (fun t => u (c t)) :=
  Scale.plot_eval (fun _ _ y hy => hu y hy.bd)
    (fun y hy => Scale.Plot.const_bd (hu y hy.bd).kval) hc hm

/-- Compact plot integration specialized to a box in our chart. -/
lemma plot_box {x : ℋ (X 4)} {f : ℋ (ℝ → X 4 → V)}
    (hc : ∀ t : ℋ ℝ, K.PlotDom k t →
      ∀ y : ℋ (X 4), Ev (y ∈ box x a) → Ev (ContinuousAt (f t) y))
    (hp : ∀ y : ℋ (X 4), Ev (y ∈ box x a) → K.Plot k (fun t => f t y)) :
    K.Plot k (fun t => ∫ y in box x a, f t y) := by
  refine Scale.plot_setIntegral (by evt []; exact box_meas _ _)
    (by evt []; exact (box_compact _ _).measure_lt_top)
    (box_volume x a).modt (fun t ht => ?_) hp
  have h : Ev (∀ y ∈ box x a, ContinuousAt (f t) y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr (hc t ht y)
  evt [h]
  exact ContinuousOn.integrableOn_compact (box_compact _ _)
    (fun _ hy => (h _ hy).continuousWithinAt)

end

variable [Epoch] {F : ℋ (X 4 → X 4)} {p x y v : ℋ (X 4)}

lemma jac_bound (hF : Chart F p) : K.Bd 0 (jac F p) :=
  (hF.drift p (by vdom)).kjac_neg.kval

/-- Size of our working patch in powers. -/
def τ := -1.05*z

attribute [price_unfold] τ

lemma slow : τ < -z := by price [show 0 < z from Epoch.tiny_pos _]

lemma patch (hF : Chart F p) : K.g.IsChart ⊤ F p (K.val ^ z) (K.val ^ τ) := by
  refine ⟨le_top, by vdom, by vdom, by vdom [slow], ?_, ?_⟩
  · intro y hy
    exact (hF.drift y ((K.bd_iff_dom.mpr hy).mono slow.le)).mono (by vdom)
  · refine ⟨(jac F p).inv.clm, ?_, ?_⟩
    · have hA := hF.jac_bound.mat_inv₀ hF.det
      exact Gauge.Dom.clm (y := (jac F p).inv) (by vdom [hA])
        Mat.clmEquiv.toContinuousLinearMap
    · have hd : Ev ((jac F p).det ≠ 0) := by vdom [hF.det]
      evt [hd]
      exact ⟨(fun y => by rw [← jac_mv]; exact Mat.inv_mv_mv hd y),
        Function.LeftInverse.injective (Mat.mv_inv_mv hd)⟩

section
variable (hF : Chart F p)
include hF

lemma centered (hx : K.Bd (-z) (x-p)) :
    K.Sym z (-z) (fun y => F y - F p) x := by
  refine ((hF.drift x hx).sub (Gauge.Drift.const _)).ksym ?_
  vdom [hx.wander_lip hF.drift]

lemma mapsBd (hx : K.Bd τ (x-p)) : K.Bd τ (F x - F p) :=
  K.bd_iff_dom.mpr (hF.patch.maps (K.bd_iff_dom.mp hx))

lemma bd_iff (hx : K.Bd τ (x-p)) (hy : K.Bd τ (y-p)) :
    K.Bd a (F x - F y) ↔ K.Bd a (x-y) := by
  have hx' := K.bd_iff_dom.mp hx
  have hy' := K.bd_iff_dom.mp hy
  constructor <;> intro h
  · vdom [hF.patch.lower hx' hy', h]
  · vdom [hF.patch.upper hx' hy', h]

lemma differentiable (hx : K.Bd τ (x-p)) : Ev (DifferentiableAt ℝ F x) :=
  (hF.drift _ (hx.mono slow.le)).uc.diff le_top

/-- Linearization error controlled relative to the chord. -/
lemma chord (hx : K.Bd τ (x-p)) (hy : K.Bd τ (y-p)) (h : K.Bd a (x-y)) :
    K.Bd (τ+z+a) (F x - F y - (jac F p).mv (x-y)) := by
  simp only [jac_mv]
  refine K.bd_iff_dom.mpr ((hF.patch.secant (K.bd_iff_dom.mp hx) (K.bd_iff_dom.mp hy)).trans ?_)
  vdom [h]

lemma det_sym (hx : K.Bd (-z) (x-p)) :
    K.Sym z 0 (fun y => (jac F y).det) x :=
  (hF.drift x hx).kjac_neg.det.mono (by simp only [Real.rpow_zero, one_pow]; exact .refl)

end

/-- A plot of chart translations. -/
structure Shift (k : PlotKind) (r : ℋ (ℝ → X 4)) : Prop where
  plot : K.Plot k r
  bd {t : ℋ ℝ} : K.PlotDom k t → K.Bd τ (r t)

variable {r : ℋ (ℝ → X 4)} {t : ℋ ℝ}

lemma Shift.move (h : Shift k r) (hx : K.Bd τ (x-p)) (ht : K.PlotDom k t) :
    K.Bd τ ((x + r t) - p) := by vdom [hx, h.bd ht]

lemma Shift.along {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Shift k r) (hx : K.Bd τ (x-p)) {u : ℋ (X 4 → V)}
    (hu : ∀ y : ℋ (X 4), K.Bd (-z) (y-p) → K.Sym z a u y) :
    K.Plot k (fun t => u (x + r t)) := by
  refine Chart.along hu ?_ fun _ ht => (h.move hx ht).fine slow
  exact ((Scale.Plot.const_bd hx).add h.plot).congr fun _ _ => by evt []; abel

lemma path (hF : Chart F p) (h : Shift k r) (hx : K.Bd τ (x-p)) :
    K.Plot k (fun t => F (x + r t) - F p) :=
  h.along hx fun _ => hF.centered

lemma weight (hF : Chart F p) (h : Shift k r) (hx : K.Bd τ (x-p)) :
    K.Plot k (fun t => |(jac F (x + r t)).det|) := by
  have hw := h.along hx fun _ => hF.det_sym
  -- Determinant varies less than its size at p, so sign is fixed along the plot.
  have hv (t : ℋ ℝ) (ht : K.PlotDom k t) :=
    (h.move hx ht).wander_lip (f := fun y => (jac F y).det)
      (fun _ hy => (hF.det_sym (hy.mono slow.le)).drift)
  by_cases hp : Ev (0 ≤ (jac F p).det)
  · exact hw.congr fun t ht => by vdom [hv t ht, hF.det, slow, hp]
  · exact hw.neg.congr fun t ht => by vdom [hv t ht, hF.det, slow, hp]

/-! ### Integrating over moving chart images -/

/-- Image with prescribed source box-size and translation. -/
def patchSet [Cur] (F : X 4 → X 4) (p : X 4) (a : ℝ) (v : X 4) : Set (X 4) :=
  (fun y => F (y + v)) '' box p a

omit [Epoch] in
lemma patch_mem : Ev (x ∈ patchSet F p a v) ↔
    ∃ y : ℋ (X 4), Ev (y ∈ box p a) ∧ Ev (F (y + v) = x) := by
  simp only [patchSet, Set.mem_image, Ev.exists_iff, Ev.and_iff]

lemma in_patch (ha : a ≤ τ) (hv : K.Bd τ v) (hy : Ev (y ∈ box p a)) :
    K.Bd τ ((y + v) - p) := by vdom [box_bd hy, ha, hv]

section
variable (hF : Chart F p)
include hF

lemma patch_diff (ha : a ≤ τ) (hv : K.Bd τ v) :
    Ev (∀ y ∈ box p a, HasFDerivAt (fun y => F (y+v)) (fderiv ℝ F (y+v)) y) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  evt [hF.differentiable (in_patch ha hv hy)] with hd
  exact hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const v)

lemma patch_inj (ha : a ≤ τ) (hv : K.Bd τ v) :
    Ev (Set.InjOn (fun y => F (y+v)) (box p a)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
    Ev.imp_iff.mpr fun he => ?_
  have he' := hF.patch.inj (K.bd_iff_dom.mp (in_patch ha hv hx))
    (K.bd_iff_dom.mp (in_patch ha hv hy)) he
  evt [he']; exact add_right_cancel he'

lemma patch_compact (ha : a ≤ τ) (hv : K.Bd τ v) :
    Ev (IsCompact (patchSet F p a v)) := by
  evt [hF.patch_diff ha hv] with hd
  exact (box_compact _ _).image_of_continuousOn
    (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)

lemma patch_bound (ha : a ≤ τ) (hv : K.Bd τ v) (hx : Ev (x ∈ patchSet F p a v)) :
    K.Bd τ (x - F p) := by
  obtain ⟨y, hy, he⟩ := patch_mem.mp hx
  exact (hF.mapsBd (in_patch ha hv hy)).congr (by evt [he]; rw [he])

lemma patch_volume (ha : a ≤ τ) (hv : K.Bd τ v) :
    K.Bd (4*(-z)) (volume.real (patchSet F p a v)) := by
  have hs : Ev (patchSet F p a v ⊆ box (F p) (-z)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => box_of (hF.patch_bound ha hv hx) slow
  refine (box_volume (F p) (-z)).mono_left ?_
  evt [hs]
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono hs (box_compact _ _).measure_lt_top.ne

lemma covers (ha : a ≤ τ) (hv : K.Bd τ v)
    (hx : K.Bd b (x - F (p+v))) (hb : b < a) :
    Ev (x ∈ patchSet F p a v) := by
  have hv' : K.Bd τ ((p+v)-p) := by vdom [hv]
  have hx' : K.Bd τ (x - F p) := by vdom [hx, hF.mapsBd hv', hb, ha]
  obtain ⟨hy, he⟩ := hF.patch.right_near (K.bd_iff_dom.mp hx')
  have hd : K.Bd b (localInv F p x - (p+v)) :=
    (hF.bd_iff (K.bd_iff_dom.mpr hy) hv').mp
      (hx.congr (by evt [he]; rw [he]))
  exact patch_mem.mpr ⟨localInv F p x - v, box_of (by vdom [hd]) hb,
    by evt [he]; rw [sub_add_cancel]; exact he⟩

/-- Change variables on the moving chart. -/
lemma transport {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℋ (ℝ → X 4 → V)}
    (ha : a ≤ τ) (hr : Shift k r)
    (hc : ∀ t : ℋ ℝ, K.PlotDom k t →
      ∀ y : ℋ (X 4), Ev (y ∈ box p a) → Ev (ContinuousAt (f t) (F (y + r t))))
    (hp : ∀ y : ℋ (X 4), Ev (y ∈ box p a) → K.Plot k (fun t => f t (F (y + r t)))) :
    K.Plot k (fun t => ∫ x in patchSet F p a (r t), f t x) := by
  suffices h : K.Plot k (fun t => ∫ y in box p a, |(jac F (y + r t)).det| • f t (F (y + r t))) by
    refine h.congr fun t ht => ?_
    evt [hF.patch_diff ha (hr.bd ht), hF.patch_inj ha (hr.bd ht)] with hd hi
    simp only [← fderiv_det_eq]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume (box_meas _ _)
      (fun _ hy => (hd _ hy).hasFDerivWithinAt) hi _).symm
  refine plot_box ?_ (fun y hy => (hF.weight hr ((box_bd hy).mono ha)).smul (hp y hy))
  intro t ht y hy
  have hy' := in_patch ha (hr.bd ht) hy
  evt [hc t ht y hy, (hF.det_sym (hy'.mono slow.le)).uc 0 le_top,
    hF.differentiable hy'] with hg hj hd
  have hc' : ContinuousAt (fun y => y + r t) y := continuousAt_id.add continuousAt_const
  exact (hj.continuousAt.abs.smul (hg.comp hd.continuousAt)).comp
    (f := fun y => y + r t) hc'

end

/-! ### Moving the kernel -/

variable {Q : ℋ (X 4 → Mat 4)} {μ : ℋ (X 4 → ℝ)}

lemma kernel_plot (d : Pel) (m : ℝ) {q : ℋ (ℝ → Mat 4)} {w : ℋ (ℝ → X 4)}
    (hletter : ∀ η : ℋ (X 4), K.Plot k (fun t => letter d m (q t) η))
    {w₀ : ℋ (X 4)} (hw : K.Plot k (fun t => w t - w₀))
    (hm : ∀ t : ℋ ℝ, K.PlotDom k t → K.Fine m (w t - w₀)) :
    K.Plot k (fun t => kernel d m (q t) (w t)) := by
  simp only [kernel_eq]
  refine plot_box (fun _ _ _ _ => by evt []; exact (atom_cont ..).continuousAt) fun η hη => ?_
  have hp : K.Plot k (fun t => wave (-w t) η) :=
    (along (fun _ _ => wave_sym (show K.Bd m (-η) by vdom [box_zero hη])) hw hm).congr
      (fun _ _ => by evt []; rw [← wave_neg, wave_comm])
  exact (K.plot_const _ (cvol 4)).smul (hp.mul (hletter η))

variable [Ladder] {D : View K (X 4)} {m : ℝ}

/-- Source box; a little wider than the hard kernel radius. -/
def span (m : ℝ) := -m + 12*δ

attribute [price_unfold] span

lemma span_size (hm : e ≤ m) : span m ≤ τ := by price [hm]

/-- Translate both kernel variables together: the relative vector stays
fixed up to errors finer than the wavelength (chord estimate). -/
lemma simultaneous (hF : Chart F p) (hr : Shift k r)
    (h : Ready (1.04*z) D Q μ) (hp : D.has (F p))
    (d : Pel) (hm : e ≤ m) (hy : K.Bd (span m) (y - p)) :
    K.Plot k (fun t => kernel d m (Q (F (p + r t))) (F (y + r t) - F (p + r t))) := by
  have hp0 : K.Bd τ (p-p) := by vdom
  have hy' := hy.mono (span_size hm)
  refine kernel_plot d m ?_ (w₀ := (jac F p).mv (y-p)) ?_ ?_
  · intro η
    exact along (fun x hx => (letter_x _ _
      (h.principal.bare_sym (by price) x (h.ball hp hx).1) η).kcost (by price))
      (hF.path hr hp0) (fun t ht => (hF.mapsBd (hr.move hp0 ht)).fine (by price))
  · have hA := hF.jac_bound.mv hy
    exact (((hF.path hr hy').sub (hF.path hr hp0)).congr
      (g := fun t => F (y + r t) - F (p + r t)) (fun _ _ => by evt []; abel)).sub
        (Scale.Plot.const_bd hA)
  · intro t ht
    have hd : K.Bd (span m) ((y+r t) - (p+r t)) := by vdom [hy]
    have hc := hF.chord (hr.move hy' ht) (hr.move hp0 ht) hd
    simp only [add_sub_add_right_eq_sub] at hc
    exact hc.fine (by price)

omit [Ladder] in
/-- Restore the whole kernel over a set covering its hard cutoff. -/
lemma restore (d : Pel) {q : ℋ (Mat 4)} (hq : K.Bd 0 q)
    {s : ℋ (Set (X 4))} (hs : Ev (IsCompact s)) (hv : K.Modt (volume.real s))
    (he : ∀ y : ℋ (X 4), Ev (y ∈ box x (radius m)) → Ev (y ∈ s))
    {f : ℋ (X 4 → ℂ)}
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ s) → Ev (ContinuousAt f y) ∧ K.Modt (f y)) :
    K.Negl (slice d m q (fun w => f (x+w)) - ∫ y in s, f y * kernel d m q (y-x)) := by
  obtain ⟨b, hb⟩ := hv
  obtain ⟨a, ha⟩ := Scale.Modt.uniform (show Sat (fun y : ℋ (X 4) => Ev (y ∈ s)) by sati)
    (fun y hy => (hf y hy).2)
  have hc : Ev (ContinuousOn f s) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    evt [(hf y hy).1] with hc; exact hc.continuousWithinAt
  have hmass := (indicator_packet (w := 1) (a := a) hs hb hc
    (fun y hy => by vdom [ha y hy])).2
  have hn : K.Negl (slice d m q (fun w => f (x+w)) - full d m q (s.indicator f) x) := by
    have he' : ∀ y : ℋ (X 4), Ev (y ∈ box x (radius m)) → Ev (f y = s.indicator f y) := by
      intro y hy; evt [he y hy] with hy'; rw [Set.indicator_of_mem hy']
    intro c
    vdom [slice_full d hq hmass he' (c-(a+b))]
  refine hn.congr ?_
  evt [hs]
  rw [full, ← integral_indicator hs.measurableSet]
  simp only [Set.indicator_mul_left]

section

variable (hF : Chart F p) (hr : Shift k r)
    (h : Ready (1.04*z) D Q μ) (hp : D.has (F p))
    {u : ℋ (ℝ → X 4 → ℂ)}
    (hc : ∀ t : ℋ ℝ, K.PlotDom k t → ∀ x : ℋ (X 4), D.has x → Ev (ContinuousAt (u t) x))
    (hu : ∀ y : ℋ (X 4), K.Bd (-0.97*e) (y-p) → K.Plot k (fun t => u t (F (y + r t))))

include hF hr h hp hc hu

lemma slice_plot (d : Pel) (hm : e ≤ m) :
    K.Plot k (fun t =>
      slice d m (Q (F (p+r t))) (fun w => u t (F (p+r t) + w))) := by
  have ha := span_size hm
  have hall (x : ℋ (X 4)) (hx : K.Bd τ (x-F p)) :=
    (h.ball hp (hx.mono (by price))).1
  have hu' (y : ℋ (X 4)) (hy : Ev (y ∈ box p (span m))) :=
    hu y ((box_bd hy).mono (by price [hm]))
  have hi : K.Plot k (fun t => ∫ x in patchSet F p (span m) (r t),
      u t x * kernel d m (Q (F (p+r t))) (x - F (p+r t))) := by
    refine hF.transport ha hr ?_
      (fun y hy => (hu' y hy).mul (hF.simultaneous hr h hp d hm (box_bd hy)))
    intro t ht y hy
    evt [hc t ht _ (hall _ (hF.mapsBd (in_patch ha (hr.bd ht) hy)))] with hc'
    exact hc'.mul ((kernel_cont ..).continuousAt.comp
      (continuousAt_id.sub continuousAt_const))
  refine hi.congr_negl fun t ht => ?_
  have hv := hr.bd ht
  have hq := (h.principal.bare_sym (by price) _
    (hall _ (hF.mapsBd (hr.move (x := p) (by vdom) ht)))).kval
  refine (restore d hq (hF.patch_compact ha hv) (hF.patch_volume ha hv).modt
    (x := F (p+r t)) (m := m) (f := u t)
    (fun _ hx => hF.covers ha hv (box_bd hx) (by price)) ?_).neg.congr (by evt []; rw [neg_sub])
  intro x hx
  refine ⟨hc t ht x (hall _ (hF.patch_bound ha hv hx)), ?_⟩
  obtain ⟨y, hy, he⟩ := patch_mem.mp hx
  exact ((hu' y hy).modt ht).congr (by evt [he]; rw [he])

end

/-! ### Tangency at a wavefront hit -/

section
omit [Ladder]

lemma close : K.XNear zoom x y ↔ K.Bd (-2*z) (x-y) := by rw [near, neg_mul]

lemma inside : -2*z < τ := by price [slow]

/-- Chart translation at a given cost. -/
structure Line (b : ℝ) (d : ℋ (X 4)) : Prop where
  high : 2*z < b
  vel : K.Bd (-b) d

variable {d ξ : ℋ (X 4)}

lemma Line.step (l : Line b d) (ht : K.PlotDom .arc t) :
    K.Bd (-b) (t • d) := by vdom [ht.bd, l.vel]

lemma Line.shift (l : Line b d) : Shift .arc (fun t => t • d) :=
  ⟨(K.plot_id .arc).smul (Scale.Plot.const_bd l.vel),
    fun ht => (l.step ht).mono (by price [l.high, inside])⟩

variable (hF : Chart F p) (l : Line b d)
include hF l

lemma line_delta (hy : K.Bd τ (y-p)) (ht : K.PlotDom .arc t) :
    K.Bd (-b) (F (y + t • d) - F y) :=
  (hF.bd_iff (l.shift.move hy ht) hy).mpr (by vdom [l.step ht])

lemma line_plot (hy : K.Bd τ (y-p)) :
    K.Plot .arc (fun t => F (y + t • d) - F y) :=
  ((hF.path l.shift hy).sub (Scale.Plot.const_bd (hF.mapsBd hy))).congr
    fun _ _ => by evt []; abel

lemma line_close (hy : K.Bd τ (y-p)) (ht : K.PlotDom .arc t) :
    K.XNear zoom (F (y + t • d)) (F p) ↔ K.Bd (-2*z) (y-p) := by
  rw [close, hF.bd_iff (l.shift.move hy ht) (by vdom)]
  constructor <;> intro h <;> vdom [h, l.step ht, l.high]

lemma line_covers (ht : K.PlotDom .arc t) (hx : K.XNear zoom x (F p)) :
    Ev (x ∈ patchSet F p τ (t • d)) := by
  have hd := hF.line_delta l (y := p) (by vdom) ht
  exact hF.covers le_rfl (l.shift.bd ht)
    (by vdom [close.mp hx, hd, l.high]) inside

/-- Translate one variable, subtracting the linearized drift: again the
change is finer than the wavelength. -/
lemma line_wave (hy : K.Bd τ (y-p)) (hξ : K.Bd b ξ) :
    K.Plot .arc (fun t => wave (-ξ) (F (y + t • d) - t • (jac F p).mv d)) := by
  refine along (x := F y) (fun _ _ => wave_sym (show K.Bd b (-ξ) by vdom [hξ])) ?_ ?_
  · have ha := hF.jac_bound.mv l.vel
    exact ((hF.line_plot l hy).sub ((K.plot_id .arc).smul (Scale.Plot.const_bd ha))).congr
      fun _ _ => by evt []; abel
  · intro t ht
    have hd : K.Bd (-b) ((y + t • d) - y) := by vdom [l.step ht]
    have hc := hF.chord (l.shift.move hy ht) hy hd
    simp only [add_sub_cancel_left, Mat.mv_smul] at hc
    exact (hc.fine (by price [slow])).congr (by evt []; abel)

variable {χ : ℋ (X 4 → ℂ)}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : ℋ (X 4 → V)}

lemma line_window (hχ : K.Aperture zoom (F p) χ)
    (ha : ∀ y : ℋ (X 4), K.Bd (-2*z) (y-p) → K.Plot .arc (fun t => u (F (y + t • d))))
    (hy : K.Bd τ (y-p)) :
    K.Plot .arc (fun t => χ (F (y + t • d)) • u (F (y + t • d))) := by
  by_cases hy' : K.Bd (-2*z) (y-p)
  · have hs (x : ℋ (X 4)) : K.Sym (2*z) 0 χ x := (hχ.sym x).mono (by vdom)
    exact (along (fun x _ => hs x) (hF.line_plot l hy)
      (fun _ ht => (hF.line_delta l hy ht).fine (by price [l.high]))).smul (ha y hy')
  · refine (K.plot_const _ (0 : V)).congr fun t ht => ?_
    have hoff := hχ.off resolution (fun hn => hy' ((hF.line_close l hy ht).mp hn.symm))
    evt [hoff]
    rw [hoff.eq_of_nhds, Pi.zero_apply, zero_smul]

omit hF l in
lemma window_cont (hχ : K.Aperture zoom x χ)
    (hu : ∀ y : ℋ (X 4), K.Bd (-2*z) (y-x) → Ev (ContinuousAt u y)) (y : ℋ (X 4)) :
    Ev (ContinuousAt (fun x => χ x • u x) y) := by
  by_cases hy : K.XNear zoom x y
  · evt [hu y (close.mp hy.symm), (hχ.sym y).uc 0 le_top] with hc hcχ
    exact hcχ.continuousAt.smul hc
  · evt [hχ.off resolution hy] with he
    refine (continuousAt_const (y := (0 : V))).congr ?_
    filter_upwards [he] with t ht
    rw [ht, Pi.zero_apply, zero_smul]

omit hF l [Epoch] in
lemma modulate (w ξ : X 4) (u : X 4 → V) {χ : X 4 → ℂ} {s : Set (X 4)}
    (hs : Function.support χ ⊆ s) (t : ℝ) :
    Complex.exp ((((ξ ⬝ᵥ w) * t : ℝ) : ℂ) * Complex.I) • Axes.test χ u ξ =
      ∫ x in s, wave (-ξ) (x - t • w) • χ x • u x := by
  have he : Complex.exp ((((ξ ⬝ᵥ w) * t : ℝ) : ℂ) * Complex.I) = wave ξ (t • w) := by
    rw [wave, dotProduct_smul, smul_eq_mul, mul_comm t, mul_comm Complex.I]
  rw [he, Axes.test, Axes.ft, ← integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1
    funext x
    rw [wave_sub, neg_neg, wave_axes, mul_comm, mul_smul]
  · intro x hx
    have h0 : χ x = 0 := by_contra fun h => hx (hs h)
    rw [h0, zero_smul, smul_zero]

end
end Chart
open Chart

-- end internal

/-! ### Conclusions -/

section

variable [Epoch] [Ladder]
variable {Q : ℋ (X 4 → Mat 4)} {μ : ℋ (X 4 → ℝ)}
variable {d : View K (X 4)} {k : PlotKind}
variable {F : ℋ (X 4 → X 4)} {p : ℋ (X 4)} {r : ℋ (ℝ → X 4)}

omit [Ladder] in
public theorem Chart.id (p : ℋ (X 4)) : Chart (fun y => y) p := /-impl-/ by
  change Chart _root_.id p
  refine ⟨fun _ _ => Gauge.Drift.kid _, ?_⟩
  simp only [jac_id, Mat.det_one]
  vdom

variable {u : ℋ (ℝ → X 4 → ℂ)}

/-- Moving plot preservation. Shift in chart by a plot-valued vector
of size exponent ≤ −1.05z. The input plot hypothesis is needed
on the reach ball only; also need continuity on the view. -/
public theorem Ready.op_moving (h : Ready (1.04*z) d Q μ) (T : Pel)
    (hF : Chart F p) (hx : d.has (F p))
    (hr : K.Plot k r) (hb : ∀ t : ℋ ℝ, K.PlotDom k t → K.Bd (-1.05 * z) (r t))
    (hc : ∀ t : ℋ ℝ, K.PlotDom k t → ∀ y : ℋ (X 4), d.has y → Ev (ContinuousAt (u t) y))
    (hu : ∀ y : ℋ (X 4), K.Bd (-0.97 * e) (y - p) → K.Plot k (fun t => u t (F (y + r t)))) :
    K.Plot k (fun t => T.op Q μ (u t) (F (p + r t))) := /-impl-/ by
  have hs : Shift k r := ⟨hr, fun ht => hb _ ht⟩
  have h0 : K.Bd τ (p-p) := by vdom
  have hμ : K.Plot k (fun t => μ (F (p+r t))) :=
    along (fun _ hy => (h.mask.bare_sym (by price) _ (h.ball hx hy).1).kcost (by price))
      (hF.path hs h0) (fun _ ht => (hF.mapsBd (hs.move h0 ht)).fine (by price))
  simp only [op_eq, part]
  exact Scale.Plot.sum _ fun n _ =>
    hμ.smul (hF.slice_plot hs h hx hc hu _ (level_ge (n+1)))

end

variable [Epoch] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- An arc of chart translations forces wavefront tangency in powers.
The test times the modulation by the putative tangent frequency
is itself a plot, by change of variables. -/
public theorem Chart.wave_tangent {F : ℋ (X 4 → X 4)} {p : ℋ (X 4)} (hF : Chart F p)
    {u : ℋ (X 4 → V)} {ξ : ℋ (X 4)}
    (hu : ∀ x : ℋ (X 4), K.Bd (-2*z) (x - F p) → Ev (ContinuousAt u x))
    (hit : K.Hit (fun _ => K.val ^ (2*z)) u (F p) ξ)
    {b : ℝ} (hb : 2*z < b) (hξ : K.Bd b ξ)
    {d : ℋ (X 4)} (hd : K.Bd (-b) d)
    (ha : ∀ y : ℋ (X 4), K.Bd (-2*z) (y - p) →
      K.Plot .arc (fun t => u (F (y + t • d)))) :
    K.Fine 0 (dotProduct ξ ((jac F p).mv d)) := /-impl-/ by
  have l : Line b d := ⟨hb, hd⟩
  change K.Hit zoom u _ ξ at hit
  obtain ⟨χ, hχ, hn⟩ := Scale.hit_iff.mp hit
  let w : ℋ (X 4) := (jac F p).mv d
  have hi : K.Plot .arc (fun t => ∫ x in patchSet F p τ (t • d),
      wave (-ξ) (x - t • w) • χ x • u x) := by
    refine hF.transport le_rfl l.shift ?_
      (fun y hy => (hF.line_wave l (box_bd hy) hξ).smul
        (hF.line_window l hχ ha (box_bd hy)))
    intro t _ y _
    evt [window_cont hχ hu (F (y + t • d))] with hc
    exact ContinuousAt.smul (by fun_prop) hc
  have hm : K.Plot .arc (fun t =>
      Complex.exp ((((ξ ⬝ᵥ w) * t : ℝ) : ℂ) * Complex.I) • Axes.test χ u ξ) := by
    refine hi.congr fun t ht => ?_
    have hs : Ev (Function.support χ ⊆ patchSet F p τ (t • d)) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => hF.line_covers l ht (hχ.near hx)
    evt [hs]; exact (modulate _ _ _ hs _).symm
  have h0 : K.Bd 0 (0 : ℋ ℝ) := by vdom
  have ht : K.Modt (Axes.test χ u ξ) := by simpa using hm.modt (t := 0) h0
  intro hbad
  exact hn ((Scale.Plot.const ht).osc hm (by simpa only [neg_zero] using hbad) h0)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel
