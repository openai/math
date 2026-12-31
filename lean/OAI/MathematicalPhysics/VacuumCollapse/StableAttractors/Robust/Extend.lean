module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RobustSingular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Rotation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral -- internal
import Mathlib.MeasureTheory.Group.Integral

-- internal

/-!
# Singular extension

Some wave-operator perturbation results on static cylinders `{x | x.tail ∈ D}`:

* `NodeBound.norm2`: a term power-small with a spine loss is power-small in
  spatial L².
* For a pair of wave blocks on one period: `Harness` is a criterion
  for extending the pair of free equations to a global `Singular` pair
  (one period, ambient torus), and for persistence of the decay test.
  Applications of the more general constructions in Shell and Rotation,
  translating decay into the language.

See Robust.Contraction for the stability transfer of the blocks:
there we put these results together with assumptions about how
the channels are perturbed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Dominance

open Wave Set
open scoped Accelerate

/-! ### Spine loss on a slice

Locally, dominate norm-square by a power-small factor times a translate
of an integrable kernel; use saturation to pass from the monad to
a neighborhood, compact induction to pass from local to global.
-/

open MeasureTheory

-- begin internal

section
open Metric Filter

private def kernel : X 3 → ℝ := (ball 0 1).indicator fun x => (‖x‖ ^ 2)⁻¹

private theorem ker_pos (x : X 3) : 0 ≤ kernel x :=
  indicator_nonneg (fun x _ => by positivity) _

private theorem ker_int : Integrable kernel := by
  have hd : Module.finrank ℝ (X 3) = 3 := by simp [X]
  refine (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_ball_of_norm_le_rpow (α := 2) (C := 1)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num) (ae_of_all _ ?_) (by fun_prop))
  intro x
  simp [Real.rpow_neg (norm_nonneg x)]

variable {K : Scale} {D : Set (X 3)}

/-- Uniformity in a neighborhood; use one parameter for radius
and exponent simultaneously, testing infinitesimal values. -/
private theorem uniform_pw (p : X 3) (f : ℋ (X 3 → ℝ))
    (h : ∀ x : ℋ (X 3), Ev (x ∈ D) → Cv x p → Pw K (f x)) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ x ∈ D, x ∈ ball p r → f x ≤ K.val ^ (-r)) := by
  refine Spillover.right fun r cr _ => Ev.forall_iff.mpr fun x =>
    Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun hnear => ?_
  have hc : Cv x p := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Ev.all dist_nonneg) (hnear.mono fun h => (mem_ball.mp h).le) cr)
  obtain ⟨b, hb, hsmall⟩ := Scale.not_lo_iff.mp (h x hx hc)
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  evt [hsmall d hd, cr.ev (gt_mem_nhds (neg_pos.mpr hd'))] with hm hr
  exact (le_abs_self _).trans (hm.trans
    (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (le_neg.mpr hr.le)))

private theorem pow_mass {s : Set (X 3)} {b : ℋ ℝ} {f : ℋ (X 3 → ℝ)}
    (hn : ∀ [Cur], 0 ≤ f) (hb : Pw K b) (hle : Ev ((∫ x in s, f x) ≤ b)) :
    Pw K (∫ x in s, f x) := by
  apply hb.mono
  evt [hle]
  exact (Real.norm_of_nonneg (integral_nonneg hn)).trans_le (hle.trans (le_abs_self _))

/-- Compact induction: local power-smallness of mass implies global. -/
private theorem integral_pw (hd : IsCompact D) (f : ℋ (X 3 → ℝ)) (hn : ∀ [Cur], 0 ≤ f)
    (hi : Ev (IntegrableOn f D))
    (h : ∀ x ∈ D, ∃ s ∈ nhdsWithin x D, s ⊆ D ∧ Pw K (∫ x in s, f x)) :
    Pw K (∫ x in D, f x) := by
  let P (s : Set (X 3)) := s ⊆ D ∧ Pw K (∫ x in s, f x)
  suffices g : P D from g.2
  refine hd.induction_on ?_ ?_ ?_ h
  · refine ⟨empty_subset _, ?_⟩
    simpa using Pw.zero (K := K) (E := ℝ)
  · rintro s t sub ⟨ht, h⟩
    refine ⟨sub.trans ht, pow_mass hn h ?_⟩
    evt [hi]
    exact integral_mono_measure (Measure.restrict_mono sub le_rfl)
      (ae_of_all _ hn) (hi.mono_set ht)
  · rintro s t ⟨hs, h⟩ ⟨ht, h'⟩
    refine ⟨union_subset hs ht, pow_mass hn (h.add h') ?_⟩
    evt [hi]
    rw [← integral_add_measure (hi.mono_set hs) (hi.mono_set ht)]
    exact integral_mono_measure (Measure.restrict_union_le s t) (ae_of_all _ hn)
      (Integrable.add_measure (hi.mono_set hs) (hi.mono_set ht))

private theorem integral_ball (hd : MeasurableSet D) (f : ℋ (X 3 → ℝ)) (hn : ∀ [Cur], 0 ≤ f)
    (p : X 3) (z : ℋ (X 3)) (hz : Cv z p)
    (h : ∀ x : ℋ (X 3), Ev (x ∈ D) → Cv x p → Pw K (f x * ‖x-z‖^2)) :
    ∃ s ∈ nhdsWithin p D, s ⊆ D ∧ Pw K (∫ x in s, f x) := by
  obtain ⟨r, hr, hu⟩ := uniform_pw p (fun x => f x * ‖x-z‖^2) h
  refine ⟨D ∩ ball p (min r (1/2)),
    inter_mem_nhdsWithin _ (ball_mem_nhds _ (by positivity)),
    inter_subset_left, ?_⟩
  have hp : Pw K (K.val ^ (-r) * ∫ x, kernel x) := by dominance
  apply pow_mass hn hp
  evt [hu, hz.ev (ball_mem_nhds p (show (0 : ℝ) < 1/2 by norm_num))] with hu hz
  rw [← integral_sub_right_eq_self kernel z, ← integral_const_mul]
  have hi := (ker_int.comp_sub_right z).const_mul (K.val ^ (-r))
  refine (integral_mono_of_nonneg (ae_of_all _ hn) hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (ae_of_all _ fun x =>
      mul_nonneg (Real.rpow_nonneg K.pos.le _) (ker_pos _)))
  have hne : ∀ᵐ x ∂volume, x ≠ z := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (hd.inter measurableSet_ball)]
    with x ne ⟨hx, hb⟩
  obtain ⟨hr', hd⟩ := lt_min_iff.mp (mem_ball.mp hb)
  have ha : x-z ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (dist_triangle_right x z p).trans_lt ((add_lt_add hd hz).trans_eq (add_halves _))
  rw [kernel, indicator_of_mem ha, ← div_eq_mul_inv]
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))).mpr (hu x hx hr')

end

-- end internal

/-- Unweighted power smallness on slices. -/
theorem NodeBound.norm2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Scale} {f : ℋ (X 4 → E)} {v : X 4 → X 3}
    {D : Set (X 3)} {s t : ℝ} {u : ℋ ℝ}
    (h : NodeBound K (cyl D s t) v f)
    (hD : IsCompact D) (hu : Ev (u ∈ Icc s t))
    (hc : Ev (ContinuousOn (slice f u) D)) :
    ¬ K.Lo 0 (StableAttractors.norm2 (volume.restrict D) (slice f u)) := /-impl-/ by
  let F : ℋ (X 3 → ℝ) := fun x => ‖slice f u x‖^2
  have hn : ∀ [Cur], 0 ≤ F := fun _ => sq_nonneg _
  suffices hi : Pw K (∫ x in D, F x) by
    change Pw K (Real.sqrt (∫ x in D, F x))
    have hs : Pw K (Real.sqrt (∫ x in D, F x) ^ 2) :=
      hi.congr (Ev.all (Real.sq_sqrt (integral_nonneg hn)).symm)
    dominance only [hs]
  obtain ⟨t₀, -, cu⟩ := exists_cv_mem isCompact_Icc hu
  refine integral_pw hD F hn (hc.mono fun h => (h.norm.pow 2).integrableOn_compact hD) ?_
  intro p _
  obtain ⟨z, hz, hx⟩ := h (X.cons t₀ p)
  refine integral_ball hD.measurableSet F hn p (z u) (by simpa using hz.has u cu) (fun x hd cv => ?_)
  have hh := Pw.norm (hx (X.cons u x) (by evt [hu, hd]; simpa [cyl] using And.intro hu hd)
    (Cv.post (cu.prodMk_nhds cv) X.continuous_cons.continuousAt))
  have hp : Pw K (‖slice f u x‖ * ‖x-z u‖) := by
    apply hh.mono
    evt []
    rw [norm_norm, norm_smul, wrad, X.tail_cons]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (inv_nonneg.mpr K.pos.le)).trans (le_abs_self _)) (norm_nonneg _)
  simp only [F, ← mul_pow]
  dominance only [hp]

/-! ### Extension and decay -/

variable {ι : Type} [Fintype ι]

@[expose] def fullTube (D : Set (X 3)) := {x : X 4 | x.tail ∈ D}

/-- A valid block linked with a periodic equation. -/
structure Linked (bc : Boundary) (D : Set (X 3)) (P : ℝ)
    (b : LinearBlock ι) (L : LinearEq ι) : Prop where
  valid : b.CylValid 200 bc D 0 P
  /-- For downstream contraction. -/
  int : b.Internal (cyl D 0 P)
  eqn : EqOn b.eqn L (cyl D 0 P)
  reg : COn 200 L (fullTube D)
  periodic : Function.Periodic L (X.cons P 0)

/-- Criterion on a block pair, testing the contrast of their linked equations.
z is the perturbation, b is fixed. No channel convergence required here. -/
structure Harness (K : Scale) (bc : Boundary) (D : Set (X 3)) (P : ℝ)
    (z : ℋ (LinearBlock ι)) (b : LinearBlock ι) (a : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop where
  base : Linked bc D P b L
  trial : Ev (Linked bc D P z a)
  poly (x : ℋ (X 4)) : Ev (x.tail ∈ D) → ∀ w : List (Fin 4), w.length ≤ 5 →
    K.Modt (pds w a x)
  contrast : Contrast K (fullTube D) a L
  /-- Power gain even without spine loss in boundary monads. -/
  boundary (p : X 4) : p.tail ∈ frontier D → ∀ x : ℋ (X 4), Cv x p → Ev (x.tail ∈ D) →
    ¬ K.Lo 0 (a x - L x, fderiv ℝ a.wp x - fderiv ℝ L.wp x)

open Construction -- internal

variable {K : Scale} {bc : Boundary} {D : Set (X 3)} {P : ℝ}
variable {L : LinearEq ι} {a : ℋ (LinearEq ι)}
variable {z : ℋ (LinearBlock ι)} {b : LinearBlock ι}

/-- The regular situation: power gain even without spine loss on the whole tube. -/
theorem Contrast.of_close
    (h : ∀ x : ℋ (X 4), Ev (x.tail ∈ D) → ¬ K.Lo 0 (a x - L x, fderiv ℝ a.wp x - fderiv ℝ L.wp x)) :
    Contrast K (fullTube D) a L := /-impl-/
  contrast_quiet h

-- begin internal

private lemma Linked.posture (h : Linked bc D P b L) : Posture (fullTube D) P :=
  posture_cyl h.valid.domain h.valid.lt

private lemma Linked.article (h : Linked bc D P b L) {k : ℕ} (le : k ≤ 200) :
    Article (fullTube D) P k L := by
  refine Article.lower (k := 200) ⟨h.reg, h.periodic, ?_⟩ le
  intro x hx
  obtain ⟨n, hn⟩ := roll_time h.valid.lt x
  have hm : x + n • X.cons P 0 ∈ cyl D 0 P := ⟨hn, (h.posture.per.zsmul n x).mpr hx⟩
  rw [← h.periodic.zsmul n x, ← h.eqn hm]
  exact h.valid.good _ hm

/-- Reinterpret the decay test using the linked equation.
Any other eligible equation must agree on the whole tube. -/
private lemma Linked.decay_iff [DecidableEq ι] {j : ℝ} (h : Linked bc D P b L) :
    b.CylDecay 100 D 0 P j ↔ Aug.Decay (fullTube D) P L j := by
  have hc := h.posture
  have hl := h.article (k := 100) (by decide)
  have stay (p : X 4 → WP) (t e z) :
      RayStays p D 0 t e z ↔ Aug.Stays (fullTube D) p 0 t e z := by
    simp only [RayStays, Aug.Stays, Ray.event, fullTube, mem_ofPred, X.tail_cons]
  simp only [LinearBlock.CylDecay, sub_zero, zero_add, stay]
  refine ⟨?_, fun d => ⟨L, hl.smooth, hl.periodic, h.eqn, d⟩⟩
  rintro ⟨B, hb, hp, he', d⟩
  have eq : EqOn B L (fullTube D) := by
    intro x hx
    obtain ⟨n, hn⟩ := roll_time hc.pos x
    rw [← hp.zsmul n x, ← hl.periodic.zsmul n x]
    exact (he'.symm.trans h.eqn) ⟨hn, (hc.per.zsmul n x).mpr hx⟩
  have hB : Article (fullTube D) P 100 B :=
    ⟨hb, hp, fun x hx => by rw [eq hx]; exact hl.good x hx⟩
  exact decay_congr hc (hB.lower (by decide)) (hl.lower (by decide)) eq d

-- end internal

namespace Harness

variable (h : Harness K bc D P z b a L)
include h

/-- If the base block b passes the decay test, then so does z. -/
theorem decay [DecidableEq ι] {j : ℝ} (hd : b.CylDecay 100 D 0 P j) :
    Ev (z.CylDecay 100 D 0 P j) := /-impl-/ by
  have g := persist_decay h.base.posture (h.base.article (by decide))
    (h.trial.mono fun t => t.article (by decide))
    (contrast_erase h.contrast) (h.base.decay_iff.mp hd)
  evt [h.trial, g] with t d
  exact t.decay_iff.mpr d

/-- Extend the equations to an ambient singular family. -/
theorem singular :
    ∃ A : ℋ (LinearEq ι), ∃ B : LinearEq ι,
      Ev (EqOn A z.eqn (cyl D 0 P)) ∧ EqOn B b.eqn (cyl D 0 P) ∧
      Function.Periodic B (X.cons P 0) ∧ Singular K (Icc 0 P) A B := /-impl-/ by
  have ha := h.trial.mono fun t => t.article (k := 5) (by decide)
  obtain ⟨B, A, j⟩ := jacket (M := .all ι) h.base.posture (by decide) (by decide)
    (h.base.article (k := 101) (by decide)) ha
    (fun x hx => ⟨by evt [ha, hx]; exact ha.smooth x hx, h.poly x hx⟩)
    h.contrast (fun p hp x hx cv =>
      h.boundary p (X.continuous_tail.frontier_preimage_subset D hp) x cv hx)
  refine ⟨A, B, ?_, fun _ hx => (j.equal hx.2).trans (h.base.eqn hx).symm, j.ref.periodic, ?_⟩
  · evt [j.agrees, h.trial] with e t
    exact fun _ hx => (e hx.2).trans (t.eqn hx).symm
  refine ⟨?_, j.ref.toReference,
    ⟨j.globalA.mono (fun g x _ => g.smooth x trivial),
     j.globalA.mono (fun g t _ => g.per t),
     j.globalA.mono (fun g x _ => (g.good x).1),
     fun x _ => (j.modt x).bound⟩, ?_⟩
  · exact ⟨Ev.all (by intro; exact isCompact_Icc), Ev.all ordConnected_Icc,
      P, Ev.all fun _ h => (abs_of_nonneg h.1).trans_le h.2⟩
  · exact contrast_mono j.contrast (Ev.all fun _ => trivial)

end Harness

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
