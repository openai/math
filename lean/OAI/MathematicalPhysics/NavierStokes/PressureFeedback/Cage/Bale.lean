module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Asset
public import OAI.Analysis.ODE.CompleteFlow.Definition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
import OAI.Analysis.Calculus.JetBounds.Inverse
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields

/-!
# Entrance chart and pushforward (III RW, RZ.n1)

For the real wall paste we choose labels after getting raw placements
on the flat workspace: label by **actual entrance position**.
This is crucial for high derivatives: we want even the passive parts
to be cheap for the wall evolution, though they aren't cheap at all
for differentiation in flat labels.

Ordinary analysis over ℝ here (and in Loom). Under price and geometry
hypotheses on our two flat shots (full and muted), we prepare

* a camera chart using the full zero-offset entrance;
* a vorticity sheet, pushed along the full zero-offset placements;
* the formula for wall positions. These are to be pasted from
  a fallback flow (cheaply covering a larger workspace) and the flat
  shots (giving exact agreement through the camera core).

`Measure` verifies the hypotheses by Col analysis; `WeftStep` does
further Col analysis (estimating **through** this sharp chart and
paste); `Loom` finishes the raw geometry from these bounds.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Cage

open Set Filter ChamberPackets
open scoped ContDiff Topology FastVector

/-! ## Flat workspace and shots -/

/-- Data available on a single real index. Flat masks and shots,
time interval (called the play), seal and wall workspace radius. -/
structure Bale where
  p : CostBounds
  v : VR.Asset
  a : ℝ
  b : ℝ
  D : ℝ → R3 → ℝ
  r : ℝ

namespace Bale

variable (s : Bale)

abbrev play := Icc s.a s.b

/-- In wall labels (= entrance positions). -/
abbrev work := Metric.closedBall (0 : R3) (1.8 * s.r)

abbrev center (t : ℝ) := clip s.a s.b t

/-- Two active sets; all vorticity lives at level zero. -/
abbrev live (j) := s.v.A.zone j ∪ s.v.B.zone j

/-- Part of a flat spacetime field, keeping time and offset fixed. -/
abbrev still (y : ℝ × World → R3) (t : ℝ) (β : Ang) := fun x => y (t, x, β)

/-- Nominal placements, from flat labels. -/
def y (t) := still s.v.full.Y t 0

/-- The open region to read the flat shots on.
All taper levels we weave with are inside this region. -/
def spare := {x | s.v.C.mark x < 0.66}

/-- For pasting to the wall workspace we use the larger collars
of the flat workspace, beyond even the last nest-level 1000.
Through that level, these are all one:

* `cut 8` in the wall position blend;
* `cut 10` to extend wall ↔ flat coordinates.

`cut m` switches between markers `(m - 1)/20` and `m/20`. -/
def cut (m : ℝ) (x : R3) := Real.smoothTransition (m - 20 * s.v.C.mark x)

abbrev baseCost := s.p.a 878.1
abbrev coarse := (s.p.V ^ (0.01 : ℝ))⁻¹

local notation "Dx" => fderiv ℝ

/-- Prices for a shot on spare (strain measures relative change of
the frame), with unscaled higher derivatives through the two active sets. -/
structure Price (z : VR.Shot) (t : ℝ) (β : Ang) (x : R3) : Prop where
  det : 0.9 ≤ (Dx (still z.Y t β) x).det
  jac : ‖Dx (still z.Y t β) x‖ ≤ s.baseCost
  inv : ‖(Dx (still z.Y t β) x).inverse‖ ≤ s.baseCost
  strain : ‖Dx (still z.dot t β) x * (Dx (still z.Y t β) x).inverse‖ ≤ s.p.S ^ (1.10 : ℝ)
  vorticity : ‖Dx (still z.Y t β) x (z.η (x, β))‖ ≤ s.p.S ^ (1.10 : ℝ)
  active : x ∈ s.live 1000 →
    JetBoundAt 801 1 1 (still z.Y t β) x s.baseCost ∧
    JetBoundAt 801 1 1 (still z.dot t β) x s.baseCost ∧
    JetBoundAt 801 1 1 (slice z.η β) x s.baseCost

/-- Frames at an offset. -/
structure Pair (t : ℝ) (β : Ang) (x : R3) : Prop where
  full : s.Price s.v.full t β x
  mute : s.Price s.v.mute t β x
  det : JetBoundAt 800 1 1 (fun z => (Dx (still s.v.full.Y t β) z).det - 1) x (s.p.V ^ 100)⁻¹

/-- Spatial credentials at one time. -/
structure Cue (t : ℝ) : Prop where
  frame (β) {x} : x ∈ s.spare → s.Pair t β x
  coarse : JetBoundOn 801 1 s.coarse (s.y t) s.spare s.baseCost
  inj : InjOn (s.y t) s.spare
  home {x} : x ∈ s.spare → ‖s.y t x‖ ≤ s.p.low 420 ∧ 0.98 ≤ s.D t (s.y t x)

/-- Flat-shot credentials including location.
Through all of spare the placement has at least the
coarse radius `V^(-0.01)` for its derivatives.
It's this rough regularity which the change to wall labels will absorb. -/
structure Measured : Prop where
  start : 0 < s.a
  plays : s.a < s.b
  stop : s.b < 2
  radius : s.r ∈ Icc (s.p.low 420) s.p.S
  ready : s.p.Ready
  ok : s.v.Ok s.p
  inner : JetBoundOn 801 1 1 (s.cut 8) s.spare s.baseCost
  outer : JetBoundOn 801 1 1 (s.cut 10) s.spare s.baseCost
  cue {t} : t ∈ s.play → s.Cue t

/-! ## The spare collar

Around the last label nests we still have room for the tapers, with
the nominal shot a genuine embedding. A few consequences for
compact sets and pushes.
-/

variable {s}

lemma Cue.price {t} (c : s.Cue t) {x} (hx : x ∈ s.spare) :
    s.Price s.v.full t 0 x :=
  (c.frame 0 hx).full

lemma Price.det_ne {z t β x} (p : s.Price z t β x) :
    (Dx (still z.Y t β) x).det ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) p.det).ne'

lemma Cue.iso {t} (c : s.Cue t) {x} (hx : x ∈ s.spare) :
    (Dx (s.y t) x).IsInvertible :=
  mat_isInvertible.mpr (c.price hx).det_ne

namespace Measured

variable (h : s.Measured)
include h

lemma begin_play : s.a ∈ s.play := left_mem_Icc.mpr h.plays.le

lemma entrance : s.Cue s.a := h.cue h.begin_play

lemma mark : Continuous s.v.C.mark := h.ok.window.C.smooth.continuous

lemma isOpen : IsOpen s.spare := isOpen_lt h.mark continuous_const

lemma plaque_compact {r : ℝ} (hr : r ≤ 0.8) : IsCompact {x | s.v.C.mark x ≤ r} :=
  (isCompact_closedBall (0 : R3) (s.p.a 650)).of_isClosed_subset
    (isClosed_le h.mark continuous_const)
    (fun x hx => mem_closedBall_zero_iff.mpr (h.ok.window.bound x ((mem_ofPred.mp hx).trans hr)))

lemma smooth (t) : ContDiff ℝ ∞ (s.y t) :=
  h.ok.full.smooth.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

/-! ## Label patch collars -/

private lemma nests : (s.v.camera s.p 0 0 0 0 0).FlatOk :=
  h.ok.window.flat ..

lemma inner_outer : s.live 0 ⊆ s.live 1000 :=
  h.nests.cabins_mono (by norm_num)

lemma outer_core : s.live 1000 ⊆ s.v.C.zone 1000 :=
  h.nests.cabins_inside le_rfl (by norm_num)

lemma inner_core : s.live 0 ⊆ s.v.C.zone 1000 :=
  h.inner_outer.trans h.outer_core

lemma core_mark {x} (hx : x ∈ s.v.C.zone 1000) : s.v.C.mark x ≤ 0.3 :=
  h.ok.window.C.high (right_mem_Icc.mpr (by norm_num)) hx

lemma core_spare : s.v.C.zone 1000 ⊆ s.spare :=
  fun _ hx => (h.core_mark hx).trans_lt (by norm_num)

lemma inner_compact : IsCompact (s.live 0) :=
  h.nests.compact.of_isClosed_subset (h.nests.cabins_closed 0) h.inner_core

lemma inner_spare : s.live 0 ⊆ s.spare :=
  h.inner_core.trans h.core_spare

end Measured

section
variable {E : Type*} [NormedAddCommGroup E]

/-- Transport along placement and extend by zero. -/
def push (s : Bale) (t : ℝ) (f : R3 → E) : R3 → E :=
  Function.extend (s.spare.domRestrict (s.y t)) (s.spare.domRestrict f) 0

namespace Measured

variable (h : s.Measured)
include h

lemma read_push {t} (ht : t ∈ s.play) (f : R3 → E) :
    EqOn (s.push t f ∘ s.y t) f s.spare :=
  fun _ hx => (h.cue ht).inj.injective.extend_apply (s.spare.domRestrict f) 0 ⟨_, hx⟩

variable [NormedSpace ℝ E]

lemma pushed {t} (ht : t ∈ s.play) {f : R3 → E} (hf : ContDiffOn ℝ ∞ f s.spare)
    {K} (hK : IsCompact K) (hs : K ⊆ s.spare)
    (hKf : ∀ x ∈ s.spare, f x ≠ 0 → x ∈ K) :
    ContDiff ℝ ∞ (s.push t f) ∧ tsupport (s.push t f) ⊆ s.y t '' K :=
  have g := contDiff_restrict_extend h.isOpen (by simp) (h.smooth t).contDiffOn
    (fun _ => (h.cue ht).iso) hf (fun _ hx _ hy e => congrArg f ((h.cue ht).inj hx hy e))
    (hK.image (h.smooth t).continuous).isClosed (image_mono hs)
    (fun x hx n => mem_image_of_mem _ (hKf x hx n))
  ⟨g.1, g.2.2⟩

end Measured
end

/-!
## Eulerian push

At each fixed play time, push the compact launch by the embedding
on spare (use descent for smoothness). Clamp times outside play.
Divergence via the real Piola theorem.
-/

/-- Exactly push the two-form by each nominal shot.
We only need pointwise-in-time credentials here. -/
structure Sheet (s : Bale) (w : ℝ → R3 → R3) : Prop where
  fixed (t) : w (s.center t) = w t
  smooth (t) : ContDiff ℝ ∞ (w t)
  closed (t) : coordDivergence (w t) = 0
  support {t} : t ∈ s.play → tsupport (w t) ⊆ s.y t '' (s.live 0)
  push {t x} : t ∈ s.play → x ∈ s.spare →
    w t (s.y t x) =
      (Dx (s.y t) x).det⁻¹ • Dx (s.y t) x (s.v.full.η (x, 0))

lemma Measured.sheet (h : s.Measured) : ∃ w, s.Sheet w := by
  let v := slice s.v.full.η 0
  have hv : ContDiff ℝ ∞ v := h.ok.full.smooth_eta.comp (contDiff_id.prodMk contDiff_const)
  have live : Lives s.v.full.η (s.live 0) := (h.ok.slate 0 0 0 0 0 0 0 0 0 0 0 0 0).live
  let J t := Dx (s.y t)
  let f t x := (J t x).det⁻¹ • J t x (v x)
  have sub := h.inner_spare
  have det {t} (ht : t ∈ s.play) (x) (hx : x ∈ s.spare) : (J t x).det ≠ 0 :=
    ((h.cue ht).price hx).det_ne
  have smooth {t} (ht : t ∈ s.play) : ContDiffOn ℝ ∞ (f t) s.spare :=
    have hj : ContDiff ℝ ∞ (J t) := (h.smooth t).fderiv_right (by simp)
    ((contDiff_det.comp hj).contDiffOn.inv (det ht)).smul (hj.clm_apply hv).contDiffOn
  have support (t x) (_ : x ∈ s.spare) (hx : f t x ≠ 0) : x ∈ s.live 0 := by
    by_contra n
    have e : v x = 0 := live x n 0
    exact hx (by simp [f, e])
  have pushed {t} (ht : t ∈ s.play) := h.pushed ht (smooth ht)
    h.inner_compact sub (support t)

  have c (t) : s.center t ∈ s.play := clip_mem h.plays.le _
  refine ⟨fun t => s.push (s.center t) (f (s.center t)), ?_, fun t => (pushed (c t)).1, ?_, ?_, ?_⟩
  · intro t
    exact congrArg (fun r => s.push r (f r)) (clip_eq (c t))
  · exact fun t => coordDivergence_of_push h.isOpen ((h.smooth _).of_le (by decide)) (det (c t))
      ((pushed (c t)).1.differentiable (by simp))
      ((pushed (c t)).2.trans (Set.image_mono sub)) (fun _ hx => h.read_push (c t) (f _) hx)
      (h.ok.full.closed 0)
  · intro t ht
    simpa only [center, clip_eq ht] using (pushed ht).2
  · intro t x ht hx
    simp only [center, clip_eq ht]
    exact h.read_push ht (f _) hx

/-! ## Entrance chart

For the entrance we need both directions as global maps, suitable
for sharp estimates on camera packets. Extend both directions
using `cut 10`. Pasting can then be done on a slightly smaller
collar, with `cut 8` for the edge.
-/

section
variable (s)

/-- Entrance chart from flat labels, tapered. -/
def e (x) := s.cut 10 x • s.y s.a x

/-- Chart back from wall labels. -/
def back := s.push s.a (fun x => s.cut 10 x • x)

/-- Weight of the patch in the paste. -/
def edge := s.push s.a (s.cut 8)

/-- Completing the camera, still free to set its weights. -/
def camera := s.v.camera s.p s.e s.back s.edge s.r
end

/-- Patch collar (flat coordinates). -/
abbrev lip (s : Bale) := {x | s.v.C.mark x ≤ 0.4}

lemma lip_spare : s.lip ⊆ s.spare :=
  fun _ hx => (mem_ofPred.mp hx).trans_lt (by norm_num)

namespace Measured

section
variable (h : s.Measured)
include h

lemma taper (m) : ContDiff ℝ ∞ (s.cut m) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul h.ok.window.C.smooth))

omit h in
lemma cut_support {x m} (hx : s.cut m x ≠ 0) : s.v.C.mark x ≤ m / 20 :=
  le_of_not_gt fun g => hx (Real.smoothTransition.zero_of_nonpos (by linarith only [g]))

lemma cut_zero {x m} (hx : m / 20 < s.v.C.mark x) : s.cut m =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.mark.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  exact of_not_not fun n => hz.not_ge (cut_support n)

lemma cut_one {x m} (hx : s.v.C.mark x < (m - 1) / 20) : s.cut m =ᶠ[𝓝 x] 1 := by
  filter_upwards [h.mark.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  exact Real.smoothTransition.one_of_one_le (by linarith only [show s.v.C.mark z < _ from hz])

lemma core_lip : s.v.C.zone 1000 ⊆ s.lip :=
  fun _ hx => (h.core_mark hx).trans (by norm_num)

lemma core_taper {x} (hx : x ∈ s.v.C.zone 1000) : s.cut 8 =ᶠ[𝓝 x] 1 :=
  h.cut_one ((h.core_mark hx).trans_lt (by norm_num))

private lemma wide {x} (hx : x ∈ s.lip) : s.cut 10 =ᶠ[𝓝 x] 1 :=
  h.cut_one ((mem_ofPred.mp hx).trans_lt (by norm_num))

lemma entrance_eq {x} (hx : x ∈ s.lip) : s.e =ᶠ[𝓝 x] s.y s.a := by
  filter_upwards [h.wide hx] with z hz
  rw [e, hz, Pi.one_apply, one_smul]

lemma core_eq {x} (hx : x ∈ s.v.C.zone 1000) : s.e =ᶠ[𝓝 x] s.y s.a :=
  h.entrance_eq (h.core_lip hx)

lemma port {x} (hx : x ∈ s.lip) : s.back ∘ s.y s.a =ᶠ[𝓝 x] id := by
  filter_upwards [h.isOpen.eventually_mem (lip_spare hx), h.wide hx] with z here hz
  exact (h.read_push h.begin_play _ here).trans (by simp [hz])

lemma port_core {x} (hx : x ∈ s.v.C.zone 1000) : s.back ∘ s.e =ᶠ[𝓝 x] id :=
  ((h.core_eq hx).fun_comp s.back).trans (h.port (h.core_lip hx))

lemma read_edge {x} (hx : x ∈ s.spare) : s.edge (s.y s.a x) = s.cut 8 x :=
  h.read_push h.begin_play _ hx

end

/-!
## Sharp chart estimates

We push the two tapered fields (scalar edge; label position) through
the entrance shot. The entrance may be very noisy in higher derivatives
through the passive region, but the pushforward costs are still affordable:

* through one derivative, measure everything at unit scale;
* for the higher derivatives use quantitative jet descent at smaller
  widths. We still have enormous slack over the budgeted width for
  the camera ($V^{-1}$); use it when tightening estimates
  on the first derivative at that final width.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev width (p : CostBounds) := (p.V ^ (0.1 : ℝ))⁻¹

private structure Coat (p : CostBounds) (f : R3 → E) (x : R3) : Prop where
  unit : JetBoundAt 1 1 1 f x (p.a 879)
  wide : JetBoundAt 402 1 (width p) f x (p.a 879)

section

variable {p : CostBounds} [p.Ready] {f : R3 → E}

private lemma Coat.zero {x} (h : f =ᶠ[𝓝 x] 0) : Coat p f x :=
  ⟨(JetBoundAt.zero.congr h).weaken (by spend []), (JetBoundAt.zero.congr h).weaken (by spend [])⟩

private lemma to_sharp (h : JetBoundOn 401 1 p.V⁻¹ f univ (p.a 879.1)) :
    Sharp p 400 f (p.a 880) :=
  (h.holder convex_univ ⟨by norm_num, by norm_num⟩ (by spend [])).weaken (by spend [])

private lemma sharp (h : ∀ x, Coat p f x) : Sharp p 400 f (p.a 880) :=
  to_sharp fun x _ => ((h x).wide.mono (by decide) le_rfl (by spend [])).weaken (by spend [])

private lemma sharp_grad (h : ∀ x, Coat p f x) :
    Sharp p 400 (Dx f) (p.a 880) := by
  refine to_sharp fun x _ => ?_
  have a := ((h x).unit.fderiv (k := 0) zero_lt_one).norm_le
  have b := (h x).wide.fderiv (k := 401) (by spend [])
  simp only [max_self, Real.rpow_one] at a b
  exact (b.tighten (by spend []) (by spend [])).weaken (by spend [a])

end

section
variable (h : s.Measured) [s.p.Ready]
include h

private lemma unit {x} (hx : x ∈ s.spare) :
    JetBoundAt 1 1 1 (s.y s.a) x (s.p.a 878.2) := by
  refine ⟨((h.smooth _).of_le (by simp)).contDiffAt, ?_⟩
  rw [jetNorm_one]
  have j : ‖Dx (s.y s.a) x‖ ≤ s.baseCost := (h.entrance.price hx).jac
  spend [(h.entrance.home hx).1, j]

private lemma coat_e (x) : Coat s.p s.e x := by
  by_cases hx : x ∈ s.spare
  · have c := h.outer x hx
    exact ⟨((c.order (by decide)).smul (unit h hx)).weaken (by spend []),
      (((c.shrink (by spend [])).smul (h.entrance.coarse x hx)).mono
        (by decide) le_rfl (by spend [])).weaken (by spend [])⟩
  · refine Coat.zero ?_
    have hz : 0.66 ≤ s.v.C.mark x := not_lt.mp hx
    filter_upwards [h.cut_zero (m := 10) (lt_of_lt_of_le (by norm_num) hz)] with z h0
    simp [e, h0]

private lemma descend {g : R3 → E} {x} (hx : x ∈ s.spare)
    (hj : JetBoundAt 801 1 1 (g ∘ s.y s.a) x (s.p.a 878.2)) :
    Coat s.p g (s.y s.a x) := by
  have c := h.entrance
  have inv := (c.price hx).inv
  constructor
  · exact (JetBoundAt.left_of_comp (by decide) (unit h hx) (c.iso hx)
      (inv.trans (by spend [])) (by spend []) (hj.order (by decide))).weaken (by spend [])
  · exact ((JetBoundAt.left_shrink (s := (s.p.V ^ (0.05 : ℝ))⁻¹) (by decide) le_rfl
      (c.coarse x hx) (c.iso hx) inv
      (by spend []) (by spend []) (by spend []) (by spend []) (hj.shrink (by spend []))).order
      (by decide)).weaken (by spend [])

private lemma hang {m} (hm : m < 0.66)
    {f : R3 → E} (hf : ContDiff ℝ ∞ f) (hj : JetBoundOn 801 1 1 f s.spare (s.p.a 878.2))
    (hs : ∀ x, f x ≠ 0 → s.v.C.mark x ≤ m) :
    let g := s.push s.a f
    ContDiff ℝ ∞ g ∧
      tsupport g ⊆ s.y s.a '' {x | s.v.C.mark x ≤ m} ∧ ∀ z, Coat s.p g z := by
  intro g
  obtain ⟨smooth, supp⟩ := h.pushed h.begin_play hf.contDiffOn
    (h.plaque_compact (hm.le.trans (by norm_num)))
    (fun _ hx => lt_of_le_of_lt hx hm) (fun x _ => hs x)
  have eq := h.read_push h.begin_play f
  refine ⟨smooth, supp, fun z => ?_⟩
  by_cases hz : z ∈ tsupport g
  · obtain ⟨x, hx, rfl⟩ := supp hz
    have i : x ∈ s.spare := lt_of_le_of_lt hx hm
    exact descend h i ((hj x i).congr (eq.eventuallyEq_of_mem (h.isOpen.mem_nhds i)))
  · exact Coat.zero (notMem_tsupport_iff_eventuallyEq.mp hz)

end

private lemma edge_actual {x} (hx : s.cut 8 x ≠ 0) : x ∈ s.lip :=
  (cut_support hx).trans (by norm_num)

variable (h : s.Measured)
include h

private lemma edge_data :
    ContDiff ℝ ∞ s.edge ∧ tsupport s.edge ⊆ s.y s.a '' s.lip ∧ ∀ z, Coat s.p s.edge z :=
  letI := h.ready
  hang h (m := 0.4) (by norm_num) (h.taper 8) (h.inner.weaken (by spend [])) (fun _ => edge_actual)

/-- Everything touched by the patch is seen in the chart. -/
lemma hem : tsupport s.edge ⊆ s.y s.a '' s.lip :=
  (edge_data h).2.1

/-- This camera has its sharp chart. -/
lemma chart (w) : (s.camera w).ChartOk := by
  let := h.ready
  obtain ⟨se, supp, ce⟩ := edge_data h
  obtain ⟨sg, _, cg⟩ := hang h (f := fun x => s.cut 10 x • x) (m := 0.5) (by norm_num)
    ((h.taper 10).smul contDiff_id)
    (fun x hx =>
      have xm : s.v.C.mark x < 0.66 := hx
      ((h.outer x hx).smul JetBoundAt.id).weaken
        (by spend [h.ok.window.bound x (xm.le.trans (by norm_num))]))
    (fun x n => (cut_support (m := 10) (fun e => n (by rw [e, zero_smul]))).trans (by norm_num))
  refine ⟨?_, ?_, ?_, (h.taper 10).smul (h.smooth s.a), sg, se, sharp_grad (coat_e h),
    sharp_grad cg, sharp ce, ⟨le_trans (by spend []) h.radius.1, h.radius.2⟩, ?_⟩
  · exact fun _ hx => (h.port_core hx).eq_of_nhds
  · intro z hz
    change s.e (s.back z) = z
    obtain ⟨x, hx, rfl⟩ := supp (subset_closure hz)
    have b : s.back (s.y s.a x) = x := (h.port hx).eq_of_nhds
    rw [b, (h.entrance_eq hx).eq_of_nhds]
  · intro x hx
    change s.edge (s.e x) = 1
    rw [(h.core_eq hx).eq_of_nhds, h.read_edge (h.core_spare hx)]
    exact (h.core_taper hx).eq_of_nhds
  · intro x hx
    change ‖s.e x‖ ≤ 1.4 * s.r
    rw [(h.core_eq hx).eq_of_nhds]
    exact (h.entrance.home (h.core_spare hx)).1.trans
      (h.radius.1.trans (le_mul_of_one_le_left (by spend [h.radius.1]) (by norm_num)))

end Measured

/-! ## Pasting across the chart -/

section
variable (s)

/-- The spatial blend. -/
def overlay (base patch : R3 → R3) (x : R3) : R3 :=
  base x + s.edge x • (patch (s.back x) - base x)

lemma outside (base patch : R3 → R3) {x} (hx : x ∉ tsupport s.edge) :
    s.overlay base patch =ᶠ[𝓝 x] base := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  simp [overlay, hz]
end

namespace Measured

variable (h : s.Measured)
include h

/-- Exact formula even on the transition, by the nested tapers. -/
lemma read (base patch) {x} (hx : x ∈ s.spare) :
    s.overlay base patch (s.y s.a x) =
      base (s.y s.a x) + s.cut 8 x • (patch x - base (s.y s.a x)) := by
  rw [overlay, h.read_edge hx]
  by_cases n : s.cut 8 x = 0
  · simp [n]
  · have b : s.back (s.y s.a x) = x := (h.port (edge_actual n)).eq_of_nhds
    rw [b]

lemma through (p q) {x} (hx : x ∈ s.v.C.zone 1000) :
    s.overlay p q ∘ s.y s.a =ᶠ[𝓝 x] q := by
  filter_upwards [h.isOpen.eventually_mem (h.core_spare hx), h.core_taper hx] with y hy c
  rw [Function.comp_apply, h.read p q hy, c, Pi.one_apply, one_smul, add_sub_cancel]

lemma initial : s.overlay id (s.y s.a) = id := by
  funext x
  by_cases hx : x ∈ tsupport s.edge
  · obtain ⟨p, hp, rfl⟩ := h.hem hx
    rw [h.read _ _ (lip_spare hp)]
    simp
  exact (s.outside _ _ hx).eq_of_nhds

end Measured

variable (s)

/-- Paste the flat shot through the extended entrance inverse.
Outside, use a workspace flow. -/
def blend (base : ℝ → R3 → R3) (patch : ℝ × World → R3)
    (t : ℝ) (z : World) : R3 :=
  s.overlay (base t) (still patch t z.2) z.1

variable (U : ℝ → R3 → R3)

def paste (z : VR.Shot) :=
  s.blend (flow U s.a) z.Y

def pasteDot (z : VR.Shot) :=
  s.blend (fun t => U t ∘ flow U s.a t) z.dot

abbrev wall (t : ℝ) := slice (s.paste U s.v.full t) 0
abbrev tangent (t : ℝ) := slice (s.pasteDot U s.v.full t) 0

/-- Prices on nominal wall placements. The workspace is fixed in
entrance labels. Compare with the nominal Eulerian velocity
`v` (the representative used here need not be globally compact).
These will follow from spatial Col alignment. -/
structure WallPrice (s : Bale) (U v : ℝ → R3 → R3) (t : ℝ) (x : R3) : Prop where
  inside : 0.17 ≤ s.D t (s.wall U t x)
  residual : ‖v t (s.wall U t x) - s.tangent U t x‖ ≤ (s.p.big 5000)⁻¹
  position : JetBoundAt 800 1 1 (s.wall U t) x (s.p.a 879)
  tangent : JetBoundAt 800 1 1 (s.tangent U t) x (s.p.a 879)
  det : JetBoundAt 800 1 1 (fun y => (Dx (s.wall U t) y).det - 1) x (s.p.big 5000)⁻¹
  inv : ‖(Dx (s.wall U t) x).inverse‖ ≤ s.p.a 879
  strain :
    ‖Dx (s.tangent U t) x * (Dx (s.wall U t) x).inverse‖ ≤ s.p.S ^ (1.10 : ℝ)

end Bale

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes
