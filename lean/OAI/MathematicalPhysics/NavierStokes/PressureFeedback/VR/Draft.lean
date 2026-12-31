module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Tape
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Stencil
import OAI.Analysis.MetricEntropy.Volumetric
import Mathlib.MeasureTheory.Function.Floor

/-!
# Drafting raw fields

Starting with global Col tracks (`Tape`), pass to envelope
coordinates, then lift to measurable representatives with exact
constraints; the next file will regularize them.

## Removing the carrier

Before any raw smoothing we pass to envelope coordinates:
use **phase**, not phase offset. We then have a fixed anisotropic
jet window for the whole envelope field.

To do this globally we need a phase polynomial for each lane and
a way to interpolate between them through quiet regions. Use
a smooth selector (so both the Col transformation and its smooth
representative are easy); locally, the field is unaffected if we
just use the fixed lane.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Symbol
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.MetricEntropy
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR

open Analysis.AsymptoticField Set Filter
open scoped FastCol Cache Matrix Matrix.Norms.Elementwise Topology

section
variable [Scale]

namespace Screen

/-- Smooth selector times phase. -/
def gloss (s : Screen) (p : AsymptoticVector3) :=
  ∑ a, cstep (-(s.L a (p 2) + s.L a (p 2))) • tone s a p

open ContinuousLinearMap in
def unwrap (s : Screen) (a : Lane) : Pt →L[𝓡] Pt :=
  (fst ..).prod (lab.prod ((snd ..).comp (snd ..) - (tone s a).comp lab))

variable {s : Screen} [k : Params]

theorem Ok.gloss_regular (h : s.Ok) : Regular s.gloss := by
  refine RegularOn.sum fun a _ => ?_
  have r : Regular (fun p : AsymptoticVector3 => s.L a (p 2)) :=
    (h.l_mark a).reg.after (RegularOn.id.apply (2 : Fin 3))
  exact (r.add r).neg.cstep.smul (RegularOn.id.clm _)

/-- True ray holds on a neighborhood, using a fixed lane. -/
theorem Ok.gloss_ray (h : s.Ok) {p : AsymptoticVector3} (hw : s.W (p 2) ≤ 0.9) :
    s.gloss =ᶠ[𝓝 p] tone s (s.lane (p 2)) := by
  obtain ⟨on, off⟩ := h.lane hw
  have c (a) : Continuous (fun q : AsymptoticVector3 => s.L a (q 2)) :=
    (continuousOn_univ.mp (h.l_mark a).reg.continuousOn).comp (continuous_apply 2)
  have high : ∀ᶠ q in 𝓝 p, ∀ a, a ≠ s.lane (p 2) → 0 < s.L a (q 2) :=
    eventually_all.mpr fun a => eventually_all.mpr fun ne =>
      (c a).continuousAt.eventually <| lt_mem_nhds
        (lt_of_lt_of_le (by norm_num) (off a ne))
  have low : ∀ᶠ q in 𝓝 p, s.L (s.lane (p 2)) (q 2) < -0.5 :=
    (c _).continuousAt.eventually (gt_mem_nhds (on.trans_lt (by norm_num)))
  filter_upwards [low, high] with q lo hi
  unfold gloss
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (s.lane (p 2))) ?_,
    cstep_one_of_one_le, one_smul]
  · exact le_trans (by norm_num : (1 : 𝓡) ≤ -(-0.5 + -0.5)) (by gcongr)
  · intro a _ ne
    rw [cstep_zero_of_nonpos (neg_nonpos.mpr (add_nonneg (hi a ne).le (hi a ne).le)), zero_smul]

end Screen

def envelope (s : Screen) (f : Pt → 𝓡) (x : Pt) :=
  f (x.1, x.2.1, x.2.2 - s.gloss x.2.1)

/-- Optional blackout condition. -/
def Dead (s : Screen) (f : Pt → 𝓡) :=
  ∀ x, -0.9 < s.A x.2.1 → f x = 0

variable [k : Params] {s : Screen}

/-- Optional horizontal constancy condition. Only needed on a
tiny polynomial radius. -/
def Level (s : Screen) (f : Pt → 𝓡) :=
  ∀ t (p q : AsymptoticVector3), -0.84 ≤ s.A p → -0.84 ≤ s.B p →
    p 2 = q 2 → ‖p - q‖ ≤ (bill 900)⁻¹ → ∀ α β, f (t, p, α) = f (t, q, β)

/-- Lane-independent jet window. -/
def fieldStop (r : ℝ) :=
  {v : Pt | v ∈ air r rough ∧ ∀ i, ‖v.2.2 i‖ ≤ if i = probe then 1 else (angular i)⁻¹}

structure Expose (s : Screen) (f : Pt → 𝓡) : Prop extends Boxed f where
  reg : Regular f
  size (x) : ‖f x‖ ≤ bill 877
  hush : Hush s univ univ f
  loop : Loop univ univ f
  window : ∃ r A, ∀ x, JetBound (fieldStop r) f x A

variable {f : Pt → 𝓡} {B : ℝ}

omit k in
theorem Dead.envelope (h : Dead s f) : Dead s (envelope s f) := fun _ b => h _ b

theorem Level.envelope (h : Level s f) : Level s (envelope s f) :=
  fun t p q a b eq d _ _ => h t p q a b eq d _ _

namespace Track
variable (hs : s.Ok) (h : Track s univ univ f B)
include hs h

theorem unwrap (x) :
    envelope s f =ᶠ[𝓝 x] f ∘ (s.unwrap (s.lane (x.2.1 2))) := by
  by_cases q : -0.9 < s.A x.2.1
  · filter_upwards [lab.continuous.tendsto x (hs.hush_open.mem_nhds q)] with _ a
    exact h.quiet trivial trivial a _ _
  have hw := (hs.a ((le_of_not_gt q).trans (by norm_num))).2
  have e := hs.gloss_ray (hw.trans (by norm_num))
  filter_upwards [lab.continuous.tendsto x e] with y ey
  change s.gloss y.2.1 = _ at ey
  rw [envelope, ey]
  rfl

theorem expose [Separated k] (box : Boxed f) (small : B ≤ bill 877) :
    Expose s (envelope s f) where
  cut _ := box.cut _
  left := box.left.imp fun _ hf t ht _ => hf t ht _
  right := box.right.imp fun _ hf t ht _ => hf t ht _
  reg :=
    have r : Regular f := by simpa using h.reg
    r.after <| RegularOn.id.fst.prod <| RegularOn.id.snd.fst.prod <|
      RegularOn.id.snd.snd.sub (hs.gloss_regular.after RegularOn.id.snd.fst)
  size _ := (h.size (by simp)).trans small
  hush _ _ _ _ a _ _ := h.quiet trivial trivial a _ _
  loop := by
    rintro ⟨t, p, α⟩ _ i
    have e := h.period (t, p, α - s.gloss p) (by simp) i
    simp only [Prod.mk_add_mk, add_zero, envelope] at e ⊢
    rwa [add_sub_right_comm]
  window := by
    obtain ⟨r, A, j⟩ := h.wide
    refine ⟨r, A, fun x =>
      (JetBound.comp_linear (s.unwrap _) (j _ (by simp)) ?_).congr (h.unwrap hs x)⟩
    intro v hv
    refine in_sunny hv.1 (fun i => ?_)
    change ‖(v.2.2 i - s.phase x.2.1 v.2.1 i) + s.phase x.2.1 v.2.1 i‖ ≤ _
    rw [sub_add_cancel]
    exact hv.2 i

end Track

namespace Stage.Launch
variable {l : Stage}

/-- Off both apertures the horizontal derivative vanishes. -/
private theorem horiz (h : l.Launch s) (x : Pt)
    (a : -0.9 ≤ s.A x.2.1) (b : -0.9 ≤ s.B x.2.1)
    {v : AsymptoticVector3} (hv : v 2 = 0) :
    dirDerivWithin univ (0, v, 0) (still l.stream) x = 0 := by
  have z : still l.η x = 0 := of_not_not fun ne =>
    (h.live x.2 ne).elim (not_lt.mpr a) (not_lt.mpr b)
  have x₁ : side 1 (still l.stream) x = 0 := by
    simpa [z, ear, sign] using (h.η_apply x 0).symm
  have x₀ : side 0 (still l.stream) x = 0 := by
    simpa [z, ear, sign] using (h.η_apply x 1).symm
  unfold side dirDerivWithin at x₀ x₁
  have split : (0, v, 0) = v 0 • step 0 + v 1 • step 1 := by
    simp only [step, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    congr 2
    simpa [Fin.sum_univ_three, hv] using (sum_smul_asymptoticUnitVec v).symm
  rw [split, dirDerivWithin, map_add, map_smul, map_smul, x₀, x₁, smul_zero, smul_zero, add_zero]

variable [Separated k]

theorem level (hs : s.Ok) (h : l.Launch s) : Level s (still l.stream) := by
  intro t p q a b z d α β
  rw [h.signal.quiet (t := t) (p := p) trivial trivial (lt_of_lt_of_le (by norm_num) a) α β]
  have r : Regular (still l.stream) := by simpa using h.signal.reg
  rw [eq_comm, ← sub_eq_zero, show (t, q, β) = (t, p, β) + (0, q - p, 0) by simp]
  refine norm_le_zero_iff.mp
    (r.ni.segment_le (x := (t, p, β)) (v := (0, q - p, 0)) r.diff (fun _ _ => trivial) ?_)
  intro w hw
  have tiny : ‖(p + w • (q - p)) - p‖ < (bill 810.8)⁻¹ := by
    rw [add_sub_cancel_left, norm_smul, norm_sub_rev]
    have u := (norm_mono hw.1 hw.2).trans norm_one.le
    trop [u, d]
  have num {x y : 𝓡} (hy : -0.84 ≤ y) (e : |x - y| < 0.001) : -0.9 ≤ x :=
    le_trans (by norm_num : (-0.9 : 𝓡) ≤ -0.001 + -0.84)
      ((add_le_add le_rfl hy).trans (le_sub_iff_add_le.mp (abs_lt.mp e).1.le))
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact norm_le_zero_iff.mpr (h.horiz (t, p + w • (q - p), β) (v := q - p)
    (num a (hs.a_mark.move_patch tiny))
    (num b (hs.b_mark.move_patch tiny))
    (sub_eq_zero.mpr z.symm))

end Stage.Launch

end

/-! ## The selector in representatives -/

section
variable [Scale]

abbrev Cellulose := ℝ × Grid × ChamberPackets.Ang
abbrev Emulsion := Cellulose → ℝ

namespace Stencil

open scoped ContDiff

def ray (d : Stencil) (a : Lane) : Grid →L[ℝ] ChamberPackets.Ang :=
  .pi fun i => d.K i • (d.project a).comp vectorGrid.symm.toContinuousLinearMap

def gloss (d : Stencil) (p : Grid) :=
  ∑ a, Real.smoothTransition (-(d.L a (p 2) + d.L a (p 2))) • d.ray a p

def rephase (d : Stencil) (g : Emulsion) : Emulsion :=
  fun x => g (x.1, x.2.1, x.2.2 + d.gloss x.2.1)

variable [k : Params]

namespace Calibration

variable {s : Screen} {d : RepresentativeSequence Stencil} (h : Calibration s d)
include h

theorem ray_rep (a) : SMRep (fun i => (d i).ray a) (tone s a) := by
  refine SMRepOn.pi fun j => ?_
  change SMRep (fun i p => (d i).K j * (d i).project a (WithLp.toLp 2 p))
    (fun p => s.K j * (s.axis a ⬝ᵥ hor p))
  simp only [project_eq, dotProduct, Fin.sum_univ_two]
  exact (.mul (.const (h.K j)) (.add
    (.mul (.const (h.axis a 0)) (SMRepOn.id.proj 0))
    (.mul (.const (h.axis a 1)) (SMRepOn.id.proj 1))))

theorem gloss_rep : SMRep (fun i => (d i).gloss) s.gloss := by
  refine SMRepOn.sum fun a _ => ?_
  have r : SMRep (fun i (p : Grid) => (d i).L a (p 2)) (fun p : AsymptoticVector3 => s.L a (p 2)) :=
    (h.L a).comp_univ (SMRepOn.id.proj 2)
  exact (sm_cstep.comp_univ (r.add r).neg).smul (h.ray_rep a)

theorem rephase_rep {g : RepresentativeSequence Emulsion} {f} (r : SMRep g (envelope s f)) :
    SMRep (fun i => (d i).rephase (g i)) f :=
  (r.comp_univ (SMRepOn.id.fst.prodMk (SMRepOn.id.snd.fst.prodMk
    (SMRepOn.id.snd.snd.add (h.gloss_rep.comp_univ SMRepOn.id.snd.fst))))).congr
    (fun x _ => by simp only [envelope, add_sub_cancel_right, Prod.mk.eta])

end Calibration

namespace Crisp

variable {i} {d : Stencil} (h : Crisp i d)
include h

theorem gloss_smooth : ContDiff ℝ ∞ d.gloss := by
  have w (a) := (h.L a).smooth
  unfold gloss
  fun_prop

theorem rephase_smooth {g : Emulsion} (r : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (d.rephase g) :=
  r.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.add (h.gloss_smooth.comp contDiff_snd.fst))))

theorem gloss_ray {p} (hw : d.wide p ≤ 0.8) :
    d.gloss p = d.ray (d.lane (p 2)) p := by
  obtain ⟨lo, hi⟩ := h.lanes hw
  rw [gloss, Finset.sum_eq_single_of_mem _ (Finset.mem_univ (d.lane (p 2))) ?_,
    Real.smoothTransition.one_of_one_le, one_smul]
  · exact le_trans (by norm_num : (1 : ℝ) ≤ -(-0.8 + -0.8)) (by gcongr)
  · intro b _ ne
    have w := le_trans (by norm_num : (0 : ℝ) ≤ 0.8) (hi b ne)
    rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr (add_nonneg w w)), zero_smul]

end Crisp
end Stencil

end

open Stencil
open scoped Tariff

/-! ## Exact constraints for the draft -/

/-- Same angles modulo periods; convention as in Forge.Cyclic. -/
def ModOne (a b : ChamberPackets.Ang) :=
  ∀ i, ∃ n : ℤ, a i = b i + n

theorem ModOne.add {a b} (h : ModOne a b) (c) : ModOne (a + c) (b + c) := by
  intro i
  obtain ⟨n, e⟩ := h i
  exact ⟨n, by rw [Pi.add_apply, Pi.add_apply, e, add_right_comm]⟩

/-- Times in the same tail. -/
def Tail (T t u : ℝ) :=
  (T < t ∧ T < u) ∨ (t < -T ∧ u < -T)

/-- Basic footprint of a representative g. -/
structure Border (d : Stencil) (b T R : ℝ) (g : Emulsion) : Prop where
  cut {x} : g x ≠ 0 → ‖x.2.1‖ ≤ R
  tail {t u} : Tail T t u → ∀ p, g (t, p) = g (u, p)
  loop (t p) {α β} : ModOne α β → g (t, p, α) = g (t, p, β)
  quiet (t p) : b < d.A p → ∀ α β, g (t, p, α) = g (t, p, β)

def Sparse (d : Stencil) (b : ℝ) (g : Emulsion) :=
  ∀ x, b < d.A x.2.1 → g x = 0

def Flush (d : Stencil) (b r : ℝ) (g : Emulsion) :=
  ∀ t (p q : Grid), b < d.A p → b < d.B p → b < d.A q → b < d.B q →
    p 2 = q 2 → ‖p - q‖ ≤ r → ∀ α β, g (t, p, α) = g (t, q, β)

/-- Fractional part. -/
def residue (α : ChamberPackets.Ang) := fun i => Int.fract (α i)

lemma residue_eq {α β} (h : ModOne α β) : residue α = residue β := by
  funext i
  obtain ⟨n, e⟩ := h i
  rw [residue, residue, e, Int.fract_add_intCast]

lemma residue_mod (α) : ModOne α (residue α) :=
  fun _ => ⟨_, (Int.fract_add_floor _).symm⟩

variable [Scale]

theorem residue_poly (α : RepresentativeSequence ChamberPackets.Ang) :
    PolyGrowth (fun i => residue (α i)) :=
  (PolyGrowth.const (1 : ℝ)).mono <| holds_of_all fun _ => by
    rw [norm_one]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ =>
      (Real.norm_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)

variable [k : Params]

abbrev hop (i : ℕ) := (fee 900 i)⁻¹

/-- Footprint with special effects (optional Col constraints). -/
structure Finish (d : Stencil) (b T R r : ℝ) (g : Emulsion)
    (s : Screen) (f : Pt → 𝓡) : Prop extends Border d b T R g where
  sparse : Dead s f → Sparse d b g
  blank : f = 0 → g = 0
  flush : Level s f → Flush d b r g

structure Draft (d : Stencil) (s : Screen) (f : Pt → 𝓡)
    (i) (T : ℝ) (g : Emulsion) : Prop
    extends Finish d (-0.84) T (fee 620 i) (hop i) g s f where
  bound (x) : ‖g x‖ ≤ fee 878 i
  meas : Measurable g

end PressureFeedback.VR

end

noncomputable section

namespace PressureFeedback.VR

/-! ## Snapping near-equal values to exact equality

We have to lift a boundedly supported stream function, locally
constant in the horizontal coordinates where both apertures are off
(`Level`; the field we want is its curl). Lifting from Col gives
equality to rapid error across edges (pairs of nearby points in this
zone on the same axial slice). We need exact equality, even for zones
of complicated shape and with large connected components.

Here is a scalar tool: given a real field f of bounded support,
collapse the intervals between f-values of any two points of a set
at distance ≤ r. If the f-differences are ≤ δ, the nontrivial
intervals are covered by balls of radius 2δ about f-values from a single
r-net on the set (just need to net the part in the supporting ball).
Thus collapsing them costs a volumetric factor times O(δ). This
works for snapping all scalar values -- not just those of f -- and
fixes zero.
-/

namespace Snap

open _root_.MeasureTheory intervalIntegral Set Metric

variable {E : Type} [NormedAddCommGroup E] (S : Set E) (r : ℝ) (f : E → ℝ)

-- region of threshold values crossed by edges (omit zero edges)
def lost :=
  closure {t | ∃ x ∈ S, f x ≠ 0 ∧ ∃ y ∈ S, ‖x - y‖ ≤ r ∧ t ∈ uIcc (f x) (f y)}

def snap (u : ℝ) : ℝ :=
  ∫ t in 0..u, (lost S r f)ᶜ.indicator 1 t

lemma measurable : MeasurableSet (lost S r f) := isClosed_closure.measurableSet

lemma integrable (a b : ℝ) :
    IntervalIntegrable ((lost S r f)ᶜ.indicator (1 : ℝ → ℝ)) volume a b :=
  intervalIntegrable_iff.mpr
    ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator (measurable ..).compl)

lemma continuous : Continuous (snap S r f) := continuous_primitive (integrable S r f) 0

lemma smaller (u : ℝ) : ‖snap S r f u‖ ≤ |u| := by
  unfold snap
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  intro t _
  rw [indicator]
  split <;> simp

variable {S r} {x y : E}

lemma edge (hx : x ∈ S) (hy : y ∈ S) (d : ‖x - y‖ ≤ r) :
    snap S r f (f x) = snap S r f (f y) := by
  by_cases e : f x = f y
  · rw [e]
  have h : uIcc (f x) (f y) ⊆ lost S r f := by
    intro t ht
    apply subset_closure
    by_cases ne : f x ≠ 0
    · exact ⟨x, hx, ne, y, hy, d, ht⟩
    push Not at ne
    rw [ne] at e
    exact ⟨y, hy, Ne.symm e, x, hx, by rwa [norm_sub_rev], by rwa [uIcc_comm]⟩
  have z : EqOn ((lost S r f)ᶜ.indicator (1 : ℝ → ℝ)) (fun _ => 0) (uIcc (f x) (f y)) :=
    fun _ ht => indicator_of_notMem (not_not_intro (h ht)) _
  rw [snap, snap, ← integral_add_adjacent_intervals (integrable ..) (integrable _ _ _ (f x) (f y)),
    intervalIntegral.integral_congr z, intervalIntegral.integral_zero, add_zero]

variable (S r)

lemma drift (u : ℝ) :
    |u - snap S r f u| = volume.real (lost S r f ∩ uIoc 0 u) := by
  have q : (∫ _ in 0..u, (1 : ℝ)) = u := by simp
  have e : u - snap S r f u = ∫ t in 0..u, (lost S r f).indicator 1 t := by
    nth_rw 1 [← q]
    rw [snap, ← intervalIntegral.integral_sub intervalIntegrable_const (integrable ..),
      indicator_compl]
    simp
  rw [e, abs_integral_eq_abs_integral_uIoc, integral_indicator_one (measurable ..),
    measureReal_restrict_apply (measurable ..), abs_of_nonneg measureReal_nonneg]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S r f} {R δ : ℝ}

lemma error (hR : 0 ≤ R) (hr : 0 < r) (hδ : 0 ≤ δ)
    (support : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ R)
    (hop : ∀ x ∈ S, f x ≠ 0 → ∀ y ∈ S, ‖x - y‖ ≤ r → dist (f x) (f y) ≤ δ)
    (u : ℝ) :
    |u - snap S r f u| ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E * (2 * (δ + δ)) := by
  obtain ⟨A, card, sub, net⟩ := exists_norm_net S hR hr
  let cover := ⋃ z ∈ A, closedBall (f z) (δ + δ)
  have compact : IsCompact cover :=
    A.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall ..
  have bound : lost S r f ⊆ cover := by
    refine closure_minimal ?_ compact.isClosed
    rintro t ⟨x, hx, ne, y, hy, d, ht⟩
    obtain ⟨z, hz, nz⟩ := net x hx (support x hx ne)
    refine mem_iUnion₂.mpr ⟨z, hz, (dist_triangle t (f x) (f z)).trans (add_le_add ?_
      (hop x hx ne z (sub hz) nz))⟩
    rw [dist_comm]
    exact (Real.dist_left_le_of_mem_uIcc ht).trans (hop x hx ne y hy d)
  rw [drift]
  refine (measureReal_mono (inter_subset_left.trans bound) compact.measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  simpa only [Real.volume_real_closedBall (add_nonneg hδ hδ), Finset.sum_const,
    nsmul_eq_mul] using mul_le_mul_of_nonneg_right card (show 0 ≤ 2 * (δ + δ) by positivity)

end Snap

/-! ## Laying the ground

An intermediate stage where we snap for Level but do not yet
enforce periodicity, quiet or time-tail constancy. We only need
to snap at angle zero.

To ensure measurability, use a sampled time and also group axial
slices (by a rapid partition), so there are only countably many
snapping functions.
-/

open Analysis.AsymptoticField Set Filter Stencil
open scoped FastCol Cache Tariff

variable [Scale] [k : Params]

/-- Quiet for both apertures. -/
def edgeZone (d : Stencil) (p : Grid) :=
  -0.84 < d.A p ∧ -0.84 < d.B p

structure Ground (i) (g : Emulsion) : Prop where
  cut {x} : g x ≠ 0 → ‖x.2.1‖ ≤ fee 620 i
  bound (x) : ‖g x‖ ≤ fee 878 i
  meas : Measurable g

def FlatGround (i) (d : Stencil) (g : Emulsion) :=
  ∀ t (p q : Grid), edgeZone d p → edgeZone d q →
    p 2 = q 2 → ‖p - q‖ ≤ hop i →
    g (t, p, 0) = g (t, q, 0)

namespace Ground

open GBlur TopologicalSpace

section
variable (i : ℕ) (d : Stencil) (g : Emulsion)

def slice (k : ℕ) :=
  {p | edgeZone d p ∧ slot i (p 2) = k}

def snap (x : Cellulose) : ℝ :=
  Snap.snap (slice i d (slot i (x.2.1 2))) (hop i)
    (fun p => g (sample i x.1, p, 0)) (g (sample i x.1, x.2))

lemma safe (h : Ground i g) : Ground i (snap i d g) := by
  have b x : ‖snap i d g x‖ ≤ ‖g (sample i x.1, x.2)‖ := Snap.smaller ..
  refine ⟨fun ne => (h.cut (norm_pos_iff.mp ((norm_pos_iff.mpr ne).trans_le (b _))) : _),
    fun x => (b x).trans (h.bound _), ?_⟩
  let rule (k : ℕ × ℕ) := Snap.snap (slice i d k.2) (hop i)
    (fun p => g (denseSeq ℝ k.1, p, 0))
  have m : Measurable (fun x : (Grid × ChamberPackets.Ang) × ℕ × ℕ =>
      rule x.2 (g (denseSeq ℝ x.2.1, x.1))) :=
    measurable_from_prod_countable_left fun k =>
      (show Continuous (rule k) from Snap.continuous ..).measurable.comp
        (h.meas.comp ((measurable_const (a := denseSeq ℝ k.1)).prodMk measurable_id))
  have k : Measurable (fun x : Cellulose => (x.2, slot i x.1, slot i (x.2.1 2))) := by fun_prop
  exact (m.comp k : _)

lemma flat : FlatGround i d (snap i d g) := by
  intro t p q hp hq z e
  simp only [snap, z]
  exact Snap.edge (fun p => g (sample i t, p, 0)) ⟨hp, congrArg _ z⟩ ⟨hq, rfl⟩ e

end

variable [Separated k]
variable {s : Screen} {f : Pt → 𝓡}

theorem crude (e : Expose s f) :
    ∃ g, RepOn g f univ ∧ ∀ i, Ground i (g i) := by
  obtain ⟨g, r, h⟩ := GBlur.bounded_represents (a := k.B 878) e.reg.ni
    (fun x => (e.size x).trans_lt (by trop [])) Represents.zero
    (fun _ => norm_zero.trans_le (scalePower_pos ..).le)
    (fun i => {x | ‖x.2.1‖ < fee 620 i})
    (fun _ => measurableSet_lt (by fun_prop) measurable_const)
    (fun _ x rx ne => rx.snd.fst.eventually_lt ((e.cut x ne).trans_lt (by trop [])))
  exact ⟨g, r, fun i => ⟨fun ne => le_of_lt ((h i).2.2 _ ne), (h i).2.1, (h i).1⟩⟩

variable {d : RepresentativeSequence Stencil} (cal : Calibration s d) (lvl : Level s f)
variable {g : RepresentativeSequence Emulsion} (r : RepOn g f univ) (h : ∀ i, Ground i (g i))
include cal lvl r h

omit [Separated k] in
/-- Rapid error across edges at every moderate time. -/
lemma edges {t₀} {t : 𝓡} (ht : Represents t₀ t) (a) :
    Ev i, ∀ p q, edgeZone (d i) p → slot i (p 2) = slot i (q 2) →
      g i (t₀ i, p, 0) ≠ 0 → ‖p - q‖ ≤ hop i →
      ‖g i (t₀ i, p, 0) - g i (t₀ i, q, 0)‖ ≤ scalePower a i := by
  refine holds_all.mpr fun P => holds_all.mpr fun Q =>
    holds_imp.mpr fun zone => holds_imp.mpr fun z => holds_imp.mpr fun ne =>
    holds_imp.mpr fun e => ?_
  have small : P - Q ≼ scalePower (-k.B 900) :=
    Growth.of_le_scalePower (by rwa [scalePower_neg])
  have poly : PolyGrowth P :=
    polyGrowth_iff_le_scalePower.mpr ⟨_, ne.mono fun i n => ((h i).cut n : _)⟩
  obtain ⟨p, hp⟩ := poly_iff_represents (X := AsymptoticVector3) |>.mp poly
  obtain ⟨q, hq⟩ := poly_iff_represents (X := AsymptoticVector3) |>.mp
    (show PolyGrowth Q by simpa using poly.sub small.polyGrowth)
  have A : -0.84 ≤ s.A p := (Represents.ofScientific ..).neg.le (cal.A.repOn trivial hp)
    (zone.mono fun _ h => h.1.le)
  have B : -0.84 ≤ s.B p := (Represents.ofScientific ..).neg.le (cal.B.repOn trivial hp)
    (zone.mono fun _ h => h.2.le)
  have zp : p 2 = q 2 :=
    ((sample_represents (hp 2)).congr (z.mono fun _ => congrArg (denseSeq ℝ))).eq
      (sample_represents (hq 2))
  have eq := lvl t p q A B zp
    (by simpa only [Real.exp_neg] using (hp.sub hq).norm_le_exp_iff.mpr small) 0 0
  exact rapid_iff_le_scalePower.mp (((r trivial (ht.prod (hp.prod Represents.zero))).eq_iff
    (r trivial (ht.prod (hq.prod Represents.zero)))).mp eq) a

lemma preserves : RepOn (fun i => snap i (d i) (g i)) f univ := by
  intro x₀ x _ hx
  have t := sample_represents hx.fst
  refine (r trivial (t.prod hx.snd)).congr_rapid (rapid_iff_le_scalePower.mpr fun a => ?_)
  filter_upwards [eventually_funded, edges cal lvl r h t (a - k.B 901)] with i hi e
  rw [Pi.sub_apply, norm_sub_rev, snap]
  refine (Snap.error (R := fee 620 i) (δ := scalePower (a - k.B 901) i)
    (by bank []) (by bank []) (scalePower_pos ..).le
    (fun _ _ ne => ((h i).cut ne : _))
    (fun p hp ne q hq le => e p q hp.1 (hp.2.trans hq.2.symm) ne le) _).trans ?_
  rw [show Module.finrank ℝ Grid = 3 by simp [Grid], scalePower_sub, Pi.div_apply]
  bank [scalePower_pos a i]

omit lvl r h in
theorem lay (e : Expose s f) :
    ∃ g, RepOn g f univ ∧ ∀ i, Ground i (g i) ∧ (Level s f → FlatGround i (d i) (g i)) := by
  obtain ⟨g, r, h⟩ := crude e
  by_cases l : Level s f
  · exact ⟨_, preserves cal l r h, fun i => ⟨(h i).safe _ _ _, fun _ => flat _ _ _⟩⟩
  · exact ⟨_, r, fun i => ⟨h i, fun m => (l m).elim⟩⟩

end Ground

variable {s : Screen} {f : Pt → 𝓡}

/-! ## Rendering: finally, periodize and enforce quiet -/

theorem Expose.wrapped (e : Expose s f) (t p) {α₀ α} (h : Represents α₀ α) :
    ∃ β, Represents (fun i => residue (α₀ i)) β ∧ f (t, p, β) = f (t, p, α) := by
  obtain ⟨β, hr⟩ := poly_iff_represents (X := Ang) |>.mp (residue_poly α₀)
  have off j : (α - β) j ∈ cInt :=
    ⟨fun i => ⌊α₀ i j⌋, ((h.sub hr) j).congr
      (holds_of_all fun i => sub_eq_iff_eq_add'.mpr (Int.fract_add_floor _).symm)⟩
  have n : NearlyInternal (fun b => f (t, p, b)) :=
    e.reg.ni.after ((NearlyInternalOn.const _).prod ((NearlyInternalOn.const _).prod .id))
  have per j : Function.Periodic (fun b => f (t, p, b)) (Pi.single j 1) :=
    fun b => by simpa using e.loop (t, p, b) (by simp) j
  exact ⟨_, hr, by simpa using (periodic_cInt_pi_one n per off β).symm⟩

theorem Boxed.clamps (h : Boxed f) :
    ∃ T, ∀ t y, f (max (-T) (min t T), y) = f (t, y) := by
  obtain ⟨l, L⟩ := h.left
  obtain ⟨r, R⟩ := h.right
  let T := max (-l) r
  have lo : -T ≤ l := (neg_le_neg (le_max_left ..)).trans_eq (neg_neg _)
  refine ⟨T, fun t y => Eq.trans (b := f (min t T, y)) ?_ ?_⟩
  · rcases le_total (-T) (min t T) with e | e
    · rw [max_eq_right e]
    · rw [max_eq_left e, L _ lo, L _ (e.trans lo)]
  · rcases le_total t T with e | e
    · rw [min_eq_left e]
    · rw [min_eq_right e, R _ (le_max_right ..), R _ ((le_max_right ..).trans e)]

namespace Draft

open Classical in
def render (s : Screen) (f : Pt → 𝓡) (g : Emulsion) (d : Stencil) (T : ℝ) (x : Cellulose) :=
  if f = 0 then 0 else
    if -0.84 < d.A x.2.1 then
      if Dead s f then 0 else g (ChamberPackets.clip (-T) T x.1, x.2.1, 0)
    else g (ChamberPackets.clip (-T) T x.1, x.2.1, residue x.2.2)

lemma render_represents {d : RepresentativeSequence Stencil} (cal : Calibration s d)
    (e : Expose s f) {g : RepresentativeSequence Emulsion} (r : RepOn g f univ)
    {T₀ T} (hT : Represents T₀ T) (clip : ∀ t y, f (max (-T) (min t T), y) = f (t, y)) :
    RepOn (fun i => render s f (g i) (d i) (T₀ i)) f univ := by
  classical
  intro x₀ x _ hx
  unfold render
  by_cases zero : f = 0
  · simpa [zero] using Represents.zero (X := 𝓡)
  simp only [ite_eq_right zero]
  let t := max (-T) (min x.1 T)
  have time : Represents (fun i => ChamberPackets.clip (-(T₀ i)) (T₀ i) (x₀ i).1) t :=
    hT.neg.max (hx.fst.min hT)
  rw [show f x = f (t, x.2.1, x.2.2) from (clip _ _).symm]
  by_cases q : Ev i, -0.84 < (d i).A (x₀ i).2.1
  · have a : -0.84 ≤ s.A x.2.1 :=
      (Represents.ofScientific ..).neg.le (cal.A.repOn trivial hx.snd.fst) (q.mono fun _ => le_of_lt)
    have c := lt_of_lt_of_le (by norm_num : (-0.9 : 𝓡) < -0.84) a
    by_cases m : Dead s f
    · simp only [ite_eq_left m]
      rw [m (t, x.2.1, x.2.2) c]
      exact Represents.zero.congr (q.mono fun _ h => (ite_eq_left h).symm)
    rw [e.hush trivial trivial c x.2.2 0]
    simp only [ite_eq_right m]
    exact (r trivial (time.prod (hx.snd.fst.prod Represents.zero))).congr
      (q.mono fun _ h => (ite_eq_left h).symm)
  · obtain ⟨β, hβ, eq⟩ := e.wrapped t x.2.1 hx.snd.snd
    rw [← eq]
    exact (r trivial (time.prod (hx.snd.fst.prod hβ))).congr
      ((holds_not.mpr q).mono fun _ h => (ite_eq_right h).symm)

omit [Scale] k in
lemma tail_clip {T t u} (h : Tail T t u) :
    ChamberPackets.clip (-T) T t = ChamberPackets.clip (-T) T u := by
  unfold ChamberPackets.clip
  rcases h with ⟨l, r⟩ | ⟨l, r⟩
  · rw [min_eq_right l.le, min_eq_right r.le]
  · rw [max_eq_left ((min_le_left ..).trans l.le), max_eq_left ((min_le_left ..).trans r.le)]

lemma rendered {i} {d : Stencil} (a : Measurable d.A)
    {g} (gr : Ground i g) (flat : Level s f → FlatGround i d g)
    (T) :
    Draft d s f i T (render s f g d T) where
  meas := by
    unfold render ChamberPackets.clip residue
    split
    · exact measurable_const
    change Cellulose → ℝ at g
    have m := gr.meas
    refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ (by fun_prop)
    split <;> fun_prop
  bound x := by
    unfold render
    have z : ‖(0 : ℝ)‖ ≤ fee 878 i := norm_zero.trans_le (scalePower_pos ..).le
    split_ifs <;> first | exact z | exact gr.bound _
  cut {x} hx := by
    unfold render at hx
    split_ifs at hx <;> first | exact (hx rfl).elim | exact (gr.cut hx : _)
  tail ht p := by simp only [render, tail_clip ht]
  loop t p _ _ eq := by simp only [render, residue_eq eq]
  quiet _ _ a _ _ := by simp only [render, ite_eq_left a]
  sparse m _ a := by simp [render, a, m]
  blank z := by funext x; simp [render, z]
  flush lvl t p q ap bp aq bq z e α β := by
    have eq τ := flat lvl τ _ _ ⟨ap, bp⟩ ⟨aq, bq⟩ z e
    simp only [render, ite_eq_left ap, ite_eq_left aq, eq]

variable [Separated k]

public theorem make {d : RepresentativeSequence Stencil} (cal : Calibration s d) (e : Expose s f) :
    ∃ g T, RepOn g f univ ∧ PolyGrowth T ∧ (Ev i, Draft (d i) s f i (T i) (g i)) := by
  obtain ⟨g, r, h⟩ := Ground.lay cal e
  obtain ⟨T, cl⟩ := e.toBoxed.clamps
  obtain ⟨T₀, hT⟩ := exists_represents T
  refine ⟨_, T₀, render_represents cal e r hT cl, hT.poly, ?_⟩
  exact cal.crisp.mono fun i c => rendered c.A.smooth.continuous.measurable (h i).1 (h i).2 (T₀ i)

end Draft
end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
