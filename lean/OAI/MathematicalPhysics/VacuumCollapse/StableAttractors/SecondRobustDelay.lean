module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Slab -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Realign -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack -- internal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Low-level estimate for the linearized Eulerian operator with readings

[V] L7, used for uniqueness. Deduce from polynomial energy for the
*frozen* equation: on an echo or shorter interval a moderate field with
negligible linearized residual (including feedback, if requested) and
negligible first jet at the start has negligible first jet throughout.

* `first_end_negl`: aligned propagation, from start to a point. Basic
  energy; upgrade to pointwise by the spatial cone condition.
* `lab_end`: pull, propagate, push.
* `through_negl`: restore feedback chronologically. There's positive
  delay: the FIR corrections use only first jets on a scan of earlier times.
  The energy hypothesis only concerns propagation from the chosen start to
  arbitrary intermediate times — a prefix version, to use also during
  the proof of the energy estimates themselves.
* `PolyHost.negl_lin`: at a polynomial host.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate

section
namespace Robust
open scoped Dominance Price Sat.Tactic Source.Config

open Wave Aug ER Set Filter MeasureTheory
open scoped Topology

variable {K : Scale} {s : Stage}

-- begin internal

variable {ι : Type} [Fintype ι]

/-! ## From negligible slice energy to negligible values

On a slice with a uniform inward cone, we propagate a putative
inverse polynomial pointwise lower bound on a field to a whole
ball on that scale (allowing polynomial derivative cost).
-/

section
open scoped VPrice
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem lower_cone {D : Set (X 3)} {δ r : ℝ} {x v : X 3} (hx : x ∈ D)
    (hv : ‖v‖ ≤ 1) (hi : InwardAt D x v δ) (hr : 0 < r) (hr' : r ≤ δ)
    {f : X 3 → E} (hf : IntegrableOn (fun y => ‖f y‖^2) (interior D))
    (hs : ∫ y in interior D, ‖f y‖^2 <
      ((r*δ)^3 * volume.real (ball (0 : X 3) 1)) * r^2) :
    ∃ y, segment ℝ x y ⊆ D ∧ ‖y-x‖ ≤ r * (δ+1) ∧ ‖f y‖ ≤ r := by
  have hd := hr.trans_le hr'
  let B := closedBall (x + r • v) (r*δ)
  have hg y (hy : y ∈ B) :
      y ∈ interior D ∧ segment ℝ x y ⊆ D ∧ ‖y-x‖ ≤ r * (δ+1) := by
    unfold B at hy
    let w := r⁻¹ • (y-x)
    have hw : dist w v ≤ δ := by unfold w; vprice only [hr, hy]
    have hw' := hi x (subset_closure hx) (by simpa using hd.le) w hw
    have he : r • w = y-x := smul_inv_smul₀ hr.ne' _
    refine ⟨by simpa [he] using hw' r ⟨hr, hr'⟩, ?_, by vprice only [hr, hv, hy]⟩
    rw [segment_eq_image']
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    rcases ht.eq_or_lt with rfl|ht
    · simpa
    dsimp only
    rw [← he, ← mul_smul]
    exact interior_subset (hw' _ ⟨mul_pos ht hr, (mul_le_of_le_one_left hr.le ht').trans hr'⟩)
  by_contra! hnot
  have hb : B ⊆ interior D := fun y hy => (hg y hy).1
  have he : volume.real B = (r*δ)^3 * volume.real (ball (0 : X 3) 1) := by
    have : Module.finrank ℝ (X 3) = 3 := by simp [X]
    unfold B
    rw [Measure.addHaar_real_closedBall _ _ (mul_pos hr hd).le, this]
  apply hs.not_ge
  have he' : (∫ _ in B, r^2) = ((r*δ)^3 * volume.real (ball (0 : X 3) 1)) * r^2 := by
    rw [setIntegral_const, smul_eq_mul, he]
  rw [← he']
  refine le_trans ?_ (setIntegral_mono_set hf (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hb))
  refine setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top.ne)) (hf.mono_set hb)
    measurableSet_closedBall fun y hy => ?_
  exact pow_le_pow_left₀ hr.le (hnot y (hg y hy).2.1 (hg y hy).2.2).le _

private theorem slice_negl (hs : s.Valid) {t : ℋ ℝ} {f : ℋ (X 3 → E)}
    (hi : Ev (IntegrableOn (fun y => ‖f y‖^2) (interior (s.slice t))))
    (hf : ∀ L : Scale, L.Bd 0 K.val → ∀ y : ℋ (X 3), Ev (y ∈ s.slice t) →
      L.g.Sym 1 f y 1 1)
    (he : K.Negl (∫ y in interior (s.slice t), ‖f y‖^2))
    {x : ℋ (X 3)} (hx : Ev (x ∈ s.slice t)) :
    K.Negl (f x) := by
  obtain ⟨δ, hd, hc⟩ := hs.cones
  let A := volume.real (ball (0 : X 3) 1)
  have hA : 0 < A := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_lt_top.ne
  obtain ⟨L, hl, he'⟩ := K.exists_bigger_negl _ (fun _ : Unit => he)
  have hd' : Ev (L.val⁻¹ < δ) := by dominance only [hd]
  have he'' : Ev (∫ y in interior (s.slice t), ‖f y‖^2 <
      ((L.val⁻¹*δ)^3 * A) * L.val⁻¹^2) := by
    dominance only [hd, hA, he' ()]
  have hy : Ev (∃ y, segment ℝ x y ⊆ s.slice t ∧ ‖y-x‖ ≤ L.val⁻¹ * (δ+1) ∧ ‖f y‖ ≤ L.val⁻¹) := by
    evt [hx, hd', hi, he'']
    obtain ⟨v, hv, hv'⟩ := hc.common_slice x
    exact lower_cone hx hv (hv' _ (mem_range_self t)) (inv_pos.mpr L.pos) hd'.le hi he''
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hy
  obtain ⟨hy, hy'⟩ := Ev.and_iff.mp hy
  obtain ⟨hyd, hyf⟩ := Ev.and_iff.mp hy'
  have he : L.g.Dom (f y - f x) (1 * ‖y-x‖) := by
    refine Gauge.dom_segment fun z hz => ?_
    have hf' := hf L hl z (by evt [hy, hz]; exact hy hz)
    refine ⟨hf'.uc.diff le_rfl, fun i => ?_⟩
    simpa only [Pi.one_apply, mul_one] using (hf'.pd (l := 0) i le_rfl).val
  apply Scale.Negl.of_boost hl (a := -1) _ (by norm_num)
  dominance only [hyd, hyf, he, hd]

private theorem place_drift (G : Gauge) (k : ℕ∞) (t : ℋ ℝ) (x : ℋ (X 3)) :
    G.Drift k (X.cons t) x 1 1 :=
  ((Gauge.Drift.const t).prodMk Gauge.Drift.id).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

end

section
open Metric

private theorem integral_negl {d : ℕ} {E : Type} [NormedAddCommGroup E]
    {D : ℋ (Set (X d))} {f : ℋ (X d → E)} {c : ℋ (X d)} {R : ℝ}
    (hb : Ev (D ⊆ closedBall c R))
    (hf : ∀ x : ℋ (X d), Ev (x ∈ D) → K.Negl (f x)) :
    K.Negl (∫ x in D, ‖f x‖^2) := by
  refine Scale.Negl.setIntegral (hb.mono fun h =>
    (measure_mono h).trans_lt measure_closedBall_lt_top) ?_ (fun x hx => by dominance only [hf x hx])
  let C := volume.real (closedBall (0 : X d) R)
  have hv : Ev (volume.real D ≤ C) := hb.mono fun h =>
    (measureReal_mono h measure_closedBall_lt_top.ne).trans_eq
      (Measure.addHaar_real_closedBall_center ..)
  have hn : Ev (0 ≤ volume.real D) := Ev.all measureReal_nonneg
  dominance only [hv, hn]

private theorem slab_ball {a b : ℝ} (hs : s.Valid) (h : b ≤ a+s.L) :
    s.slab (Icc a b) ⊆ closedBall (X.cons a 0) (s.L+1) := by
  rintro x ⟨hx, h₁, h₂⟩
  have hy := (norm_le_len _).trans (hs.small hx)
  rw [← X.cons_tail x, mem_closedBall, dist_eq_norm, ← X.cons_sub,
    X.norm_cons, sub_zero]
  refine max_le ?_ (hy.trans (le_add_of_nonneg_left hs.pos.le))
  change a ≤ x 0 at h₁
  change x 0 ≤ b at h₂
  rw [Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  price only [h₂, h]

/-- Aligned propagation step, from a to the time of x. -/
private theorem first_end_negl (hs : s.Valid) {a : ℋ ℝ} {x : ℋ (X 4)}
    (hab : Ev (a ≤ x 0)) (ht : Ev (x 0 ≤ a+s.L)) (hx : Ev (x ∈ s.D))
    {Q : ℋ (LinearEq ι)}
    (he : ∃ C : ℋ ℝ, K.Modt C ∧ Ev (Estimate s.slice Q a (x 0) C))
    {u : ℋ (X 4 → ι → ℝ)}
    (hm : ∀ y : ℋ (X 4), Ev (y ∈ s.slab (Icc a (x 0))) →
      ∀ L : Scale, L.Bd 0 K.val → L.g.Sym 2 u y 1 1)
    (hi : ∀ y : ℋ (X 4), Ev (y ∈ s.slab {a}) → K.Negl (first u y))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ s.slab (Icc a (x 0))) → K.Negl (residual Q u y)) :
    K.Negl (first u x) := by
  let b : ℋ ℝ := x 0
  obtain ⟨C, hc, he⟩ := he
  have hu : Ev (COn 2 u (s.slab (Icc a b))) := by
    obtain ⟨L, hl⟩ := larger K
    exact Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (hm y hy L hl).uc _ le_rfl
  -- Tiny inputs ⇒ tiny slice energy at the end
  have h₁ : K.Negl (eSq s.slice a u) := by
    refine integral_negl (c := 0) (R := 1) (f := first u ∘ X.cons a) ?_ ?_
    · evt []
      intro y hy
      rw [mem_closedBall, dist_zero_right]
      exact Aug.norm_slice hs.small (interior_subset hy : y ∈ s.slice a)
    · exact fun y hy => hi _ (hy.mono fun hy => ⟨(interior_subset hy : y ∈ s.slice a), rfl⟩)
  have h₂ := integral_negl (D := spaceTime s.slice (Icc a b)) (f := residual Q u)
    (c := X.cons a 0) (ht.mono fun h => (spaceTime_subset _ _).trans (slab_ball hs h))
    (fun x hx => hf x (hx.mono fun h => spaceTime_subset _ _ h))
  have h₃ : K.Negl (eSq s.slice b u) := by
    intro k
    refine ((hc.mul_negl (h₁.add h₂)) k).mono_left ?_
    evt [he, hu]
    rw [Real.norm_of_nonneg (eSq_nonneg ..)]
    exact (he u (by rwa [Stage.region_eq])).trans (le_abs_self _)
  -- Turn this into pointwise control
  refine (slice_negl hs (f := first u ∘ X.cons b) ?_ ?_ h₃ (x := X.tail x) ?_).congr ?_
  · evt [hu, hab]
    exact eSq_int hs fun _ hy => hu _ ⟨hy, right_mem_Icc.mpr hab⟩
  · intro L hl y hy
    have h : Ev (X.cons b y ∈ s.slab (Icc a b)) := by
      evt [hy, hab]; exact ⟨hy, right_mem_Icc.mpr hab⟩
    exact (sym_first (n := 1) (hm _ h L hl)).comp (place_drift _ _ _ _).fits_one
  · simpa only [Stage.slice, mem_preimage, b, X.cons_tail]
  · exact Ev.all (congrArg (first u) (X.cons_tail x))

end

-- end internal

/-! ## Eulerian propagation -/

/-- Evaluating a feedback correction costs only the first jets in the scan. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyBase.negl_read
    {c : Source.Config} [c.Ready] {K : Scale} {s : Stage} {p : ℋ (Play c)}
    (h : PolyBase K s p)
    {x : ℋ (X 4)} (hx : Ev (x ∈ p.domain))
    (v : ℋ TenF) {d : ℝ} {W : ℋ (Set (X 4))}
    (hp : Panel p.par 0 p.L d W)
    (hw : Ev (W ⊆ p.domain))
    (hv : ∀ y : ℋ (X 4), Ev (y ∈ scan 0 p.L d W x) →
      Ev (CAt 1 v y) ∧ K.Negl (first v y)) :
    K.Negl (p.law.linF p.g v x - p.frozen.linF p.g v x) := /-impl-/ by
  have ht : Ev (x ∈ Cyl.tube 1) := by
    evt [hx, h.evSolves, h.evValid] with hx hs hv
    exact hs.charts.domain_subset hv hx
  let Q : ℋ Frozen := p.law.varFreeze p.g v
  suffices K.Negl (p.frozen.varF p.g Q 0 x) from
    this.congr (Ev.all (sub_eq_iff_eq_add'.mpr (Frozen.varF_lin p.frozen Q p.g v x)).symm)
  -- Boost to a larger scale where scan jets are still power small.
  obtain ⟨L, hl, hvr⟩ := K.exists_bigger
    (fun L => ∀ y : ℋ (X 4), Ev (y ∈ scan 0 p.L d W x) → L.Bd (-1) (first v y)) (by sati)
    (fun _ hb y hy => (hv y hy).2.change_scale hb _)
  refine Scale.Negl.of_boost hl (Scale.of_dom_bd
    (Frozen.varF_sym (k := 0)
      (Frozen.input_sym ((h.g_sym hl hx).lower (by budget c []))
        ((h.frozen_sym hl ht).lower le_top))
      ⟨h.temporal hx, (h.size hx).of_ordinary⟩
      (Frozen.input_sym .zero ?_)).val (L.pow_mag (-1)).bd) (by norm_num)
  refine (hp.varFreeze (g := p.g) (v := v) ?_ ?_).lower le_top
  · intro y hy
    have hy' : Ev (y ∈ p.domain) := by
      evt [hy, hw]
      exact hw hy.1
    exact ⟨(h.g_sym hl hy').lower (PolyBase.one_le_watch c), h.temporal hy',
      (h.size hy').of_ordinary⟩
  · intro y hy
    exact sym_of_first (hvr _ hy).dom (hv y hy).1

variable {c : Source.Config} {p : ℋ (Play c)}

-- begin internal

/-- Endpoint step in lab variables. Pull the field to the aligned slab.
This preserves moderateness. The frozen linearization on it *is*
the aligned residual; changing the equation costs negligibly.
Apply energy propagation there and pull the tiny jet back. -/
private theorem lab_end [c.Ready] (h : PolyBase K s p) {a : ℋ ℝ} {x : ℋ (X 4)}
    (hab : Ev (a ≤ x 0)) (ht : Ev (x 0 ≤ a+s.L)) (hx : Ev (x ∈ p.domain))
    {q : ℋ (LinearEq IdS)} (hq : Unchanged K s p.alignedEqn q)
    (he : ∃ C : ℋ ℝ, K.Modt C ∧ Ev (Estimate s.slice q a (x 0) C))
    {u : ℋ TenF}
    (hm : ∀ y : ℋ (X 4), Ev (y ∈ p.lab (Icc a (x 0))) →
      ∀ L : Scale, L.Bd 0 K.val → L.g.Sym 2 u y 1 1)
    (hi : ∀ y : ℋ (X 4), Ev (y ∈ p.lab {a}) → K.Negl (first u y))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ p.lab (Icc a (x 0))) →
      K.Negl (p.frozen.linF p.g u y)) :
    K.Negl (first u x) := by
  let v : ℋ TenF := u ∘ p.phi
  let D : ℋ (Set (X 4)) := s.slab (Icc a (x 0))
  have φ {I : ℋ (Set ℝ)} {y : ℋ (X 4)} (hy : Ev (y ∈ s.slab I)) :
      Ev (p.phi y ∈ p.lab I) := by
    evt [h.stage, hy] with e hy
    rw [← e] at hy
    exact ⟨y, hy, rfl⟩
  have hv (y : ℋ (X 4)) (hy : Ev (y ∈ D)) (L : Scale) (hl : L.Bd 0 K.val) :
      L.g.Sym 2 v y 1 1 :=
    (hm _ (φ hy) L hl).comp ((h.phi_drift hl y).lower (by budget c [])).fits_one
  obtain ⟨L, hl⟩ := larger K
  have ψ := h.psi_in hx
  suffices hn : K.Negl (first v (p.psi x)) by
    have hy : Ev (p.psi x ∈ D) := by evt [ψ, hab]; exact ⟨ψ, right_mem_Icc.mpr hab⟩
    refine (first_pull_negl (φ := p.psi)
      (fun _ hl => (h.psi_drift hl x).lower (PolyBase.one_le_watch c))
      ((hv _ hy L hl).uc _ (by decide)) hn).congr ?_
    evt [h.evSolves] with hs
    rw [show v ∘ p.psi = u from funext fun z => congrArg u (hs.charts.phi_psi z)]
  refine first_end_negl h.valid (x := p.psi x) hab ht ψ he hv ?_ ?_
  · intro y hy
    have hyr : Ev (y ∈ D) := by
      evt [hy, hab]
      exact ⟨hy.1, (show y 0 = a from hy.2).symm ▸ left_mem_Icc.mpr hab⟩
    exact first_pull_negl (fun _ hl => (h.phi_drift hl y).lower (PolyBase.one_le_watch c))
      ((hm _ (φ hyr) L hl).uc _ (by decide))
      (hi _ (φ hy))
  · intro y hy
    have hd := acc_negl (a := q y - p.alignedEqn y)
      (hq.close y (hy.mono fun hy => hy.1) [] (by simp)) (hv y hy)
    refine ((hf _ (φ hy)).sub hd).congr ?_
    evt [h.evSolves, h.stage, hy, (hm _ (φ hy) L hl).uc _ le_rfl] with hs e hy hr
    rw [← e] at hy
    rw [← hs.realign hy.1 hr, Coeff.sub_acc]
    exact sub_sub_sub_cancel_right .. -- (A-B) - (C-B) = A-C
-- end internal

/-- Propagation of negligibility, given polynomial energy on each prefix for some
negligible amendment of the aligned equation. As usual, for a forward interval
(the explicit time-order hypothesis matches the main API; without it the
negative-length case would just be vacuous). -/
theorem through_negl [c.Ready] (h : PolyBase K s p)
    {free : Bool} {a b : ℋ ℝ} (_hab : Ev (a ≤ b)) (hw : Ev (p.Window free a b))
    {q : ℋ (LinearEq IdS)} (hq : Unchanged K s p.alignedEqn q)
    (energy : ∀ t : ℋ ℝ, Ev (t ∈ Icc a b) →
      ∃ C : ℋ ℝ, K.Modt C ∧ Ev (Estimate s.slice q a t C))
    {u : ℋ TenF} (hu : Ev (COn 2 u (p.lab (Icc a b))))
    (hm : ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) →
      ∀ w : List (Fin 4), w.length ≤ 2 → K.Modt (pds w u x))
    (hf : ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) →
      K.Negl ((if free then p.frozen.linF p.g u else p.law.linF p.g u) x))
    (hi : ∀ x : ℋ (X 4), Ev (x ∈ p.lab {a}) → K.Negl (first u x)) :
    ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) → K.Negl (first u x) := /-impl-/ by
  obtain ⟨d, hd, hpanel⟩ := h.panel
  have sh : Ev (b ≤ a+s.L) := by
    evt [h.stage, hw] with he hw
    rw [← he]
    exact hw.short
  have hr {x : ℋ (X 4)} (hx : Ev (x ∈ p.lab (Icc a b))) : Ev (CAt 2 u x) := by
    evt [hu, hx]; exact hu x hx

  -- Iterate up to one period, in strips of the fixed delay width.
  suffices ∀ t : ℝ, ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) →
      Ev (x 0 ≤ a + t) → K.Negl (first u x) by
    intro x hx
    refine this s.L x hx ?_
    evt [sh, hx]; exact ((Play.Charts.lab _).mp hx).2.2.trans sh
  intro t
  induction t using arch_ind hd (-1) with
  | base t ht =>
    intro x hx he
    exfalso
    apply Ev.const_iff.mp
    evt [hx, he]
    price only [((Play.Charts.lab _).mp hx).2.1, he, ht]
  | step t ih =>
    intro x hx ht
    obtain ⟨hx, ht'⟩ := Ev.and_iff.mp (hx.mono fun hx => (Play.Charts.lab _).mp hx)
    have sub : Ev (p.lab (Icc a (x 0)) ⊆ p.lab (Icc a b)) := by
      evt [ht']
      exact image_mono fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans ht'.2⟩

    refine lab_end h (ht'.mono fun ht => ht.1)
      (by evt [ht', sh]; exact ht'.2.trans sh) hx hq (energy _ ht') ?_ hi ?_
    · intro y hy L hl
      have hyv : Ev (y ∈ p.lab (Icc a b)) := by evt [sub, hy]; exact sub hy
      exact Gauge.Sym.of_one_cost (UCAt.of_ev (hr hyv)) fun w hw _ =>
        Scale.Bd.zero_iff.mp ((hm _ hyv w (by exact_mod_cast hw)).boost hl)

    -- Convert negligible equation error to negligible frozen residual.
    intro y hy
    have hj := hf y (by evt [sub, hy]; exact sub hy)
    by_cases hfree : free = true
    · simpa only [ite_eq_left hfree] using hj
    simp only [ite_eq_right hfree] at hj
    suffices hh : K.Negl (p.law.linF p.g u y - p.frozen.linF p.g u y) by
      simpa only [sub_sub_cancel] using hj.sub hh

    -- On the scan, the induction hypothesis already applies.
    obtain ⟨hy, ht''⟩ := Ev.and_iff.mp (hy.mono fun hy => (Play.Charts.lab _).mp hy)
    refine h.negl_read hy u hpanel (Ev.all (by intro; exact Subset.rfl)) ?_
    intro z hz
    have he : Ev (z ∈ p.lab (Icc a b) ∧ z 0 ≤ a + (t - d)) := by
      evt [hz, ht, ht', ht'', hw, h.evValid] with hz ht ht' ht'' hw hv
      have ha := hw.start (by simpa using hfree)
      have hy0 : 0 ≤ y 0 := ha ▸ ht''.1
      have hk : 0 ≤ shiftBlock 0 p.L y := by
        have := hv.pos
        unfold shiftBlock
        rw [sub_zero]
        positivity
      have hz₁ : a ≤ z 0 := ha.le.trans ((add_nonneg le_rfl hk).trans hz.2.1.le)
      have hz₂ : z 0 ≤ x 0 - d := hz.2.2.trans (sub_le_sub ht''.2 le_rfl)
      have hz₃ : z 0 ≤ b := (hz₂.trans (sub_le_self _ hd.le)).trans ht'.2
      exact ⟨(Play.Charts.lab _).mpr ⟨hz.1, hz₁, hz₃⟩, by price only [hz₂, ht]⟩
    obtain ⟨hz, hz'⟩ := Ev.and_iff.mp he
    exact ⟨(hr hz).mono fun hc => hc.lower (by decide), ih z hz hz'⟩

end Robust
end

namespace Aug

open Robust ER Set

/-- Uniqueness modulo negligible. -/
theorem PolyHost.negl_lin
    {c : Source.Config} [c.Ready] {K : Scale} {s : Stage} {p : ℋ (Play c)}
    (h : PolyHost K s p)
    {free : Bool} {a b : ℋ ℝ} (hab : Ev (a ≤ b)) (hw : Ev (p.Window free a b))
    {u : ℋ TenF} (hu : Ev (COn 2 u (p.lab (Icc a b))))
    (hm : ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) →
      ∀ w : List (Fin 4), w.length ≤ 2 → K.Modt (pds w u x))
    (hf : ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) →
      K.Negl ((if free then p.frozen.linF p.g u else p.law.linF p.g u) x))
    (hi : ∀ x : ℋ (X 4), Ev (x ∈ p.lab {a}) → K.Negl (first u x)) :
    ∀ x : ℋ (X 4), Ev (x ∈ p.lab (Icc a b)) → K.Negl (first u x) := /-impl-/ by
  obtain ⟨q, hq, C, hc, he⟩ := h.wave.energy
  refine through_negl h.toPolyBase hab hw hq ?_ hu hm hf hi
  intro t ht
  refine ⟨C, hc, ?_⟩
  evt [he, ht, hw, h.stage] with he ht hw hs
  refine he _ _ ht.1 (ht.2.trans ?_)
  rw [← hs]
  exact hw.short

end Aug

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
