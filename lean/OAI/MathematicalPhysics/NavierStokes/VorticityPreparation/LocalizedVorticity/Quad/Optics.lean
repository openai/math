module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quadratic.PlanarKernelsInAnisotropicFrame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths
public import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.NormEstimates.Triangle

/-! # Instantaneous optical geometry

These estimates apply both on a raw excursion of the quadratic
lens and on the delivered trajectory. We work within a wide label
region, and more locally around the site centers.

In a deep position, the scaled physical directions in cell space
almost lie in the slicing (horizontal) plane; they are nearly
constant along it. We define a comparison matrix with these
properties exact, and estimate its error.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens Quadratic
open scoped StrokePay PocketPay FastVector

section

/-- Coarse budget for all principal geometric bounds. -/
abbrev cap (p : Cell) := p.E ^ (1e-10 : ℝ)

/-- Jet scale for the optical fields. -/
abbrev res (p : Cell) := p.E ^ (-0.21 : ℝ)

/-- Our jet scale for calculations within cells.
A little smaller than necessary, to allow applying
smooth functions on variable domains. -/
abbrev scale (p : Cell) := p.E ^ (-0.25 : ℝ)

open LogProfile in
/-- Extra budget for estimates in the quadratic stroke:
interpolation, mass normalization, area, the rounded log and
its bump, and procurement of a compact impulse. -/
class Cash (p : Cell) : Prop extends PocketCash p where
  interp : 1 ≤ interpCost 1 ∧ interpCost 1 ≤ p.N
  paid : Pair.paid (cap p)
  vol : area ≤ cap p
  rounded : JetBoundOn 6 1 1 primitive (Icc 0 2) (cap p)
  high : ∀ t : ℝ, 0 ≤ t → ‖blob t‖ ≤ cap p
  drum : impulseC ≤ fee p.N ∧ shellC 3 * newtonC ≤ fee p.N

/-- The instantaneous assumptions we need to compare to
the slice model. -/
structure Photo (p : Cell) (R : ℝ) (q : Depth) (F : Motion) (t : ℝ) : Prop
    extends q.Ordered where
  vertical : q.axes (unitVec 2) = unitVec 2
  range : R ∈ Icc 1 (cap p)
  round : q.d = q.e
  limit : p.h * q.m ≤ cap p * p.E ^ (0.2 : ℝ)
  forward : ∀ x, ‖x‖ ≤ R → ‖q.njac F t x‖ ≤ cap p
  jet : ∀ x, ‖x‖ ≤ R →
    JetBoundAt 6 2 (cap p * q.m)⁻¹ (q.ninv F t) x (cap p)
  lateral {x y : R3} : ‖x‖ ≤ R → ‖y‖ ≤ R → q.axes.symm x 2 = q.axes.symm y 2 →
    ‖q.ninv F t x - q.ninv F t y‖ ≤ cap p * (q.e * ‖x - y‖)

variable {p : Cell} {R : ℝ} {q : Depth} {F : Motion} {t : ℝ}

lemma Photo.of_basic {S P}
    (hv : q.axes (unitVec 2) = unitVec 2) (hr : R ∈ Icc 1 (cap p))
    (hs : 0 < S ∧ S ≤ cap p) (hp : P ≤ cap p)
    (hb : q.Basic S (closedBall 0 R) F t) (hq : q.Safe p .quad P)
    (hj : ∀ x, ‖x‖ ≤ R → JetBoundAt 6 2 (S * q.m)⁻¹ (q.ninv F t) x S)
    (hE : 0 ≤ p.E) :
    Photo p R q F t where
  toOrdered := hq.toOrdered
  vertical := hv
  range := hr
  round := hq.round (.inr rfl)
  limit := (hq.quad_m rfl).trans (by gcongr)
  forward x hx := (hb.nj x (mem_closedBall_zero_iff.mpr hx)).trans hs.2
  jet x hx := ((hj x hx).shrink (by pay [hs, hq.toOrdered.pos_m])).weaken hs.2
  lateral hx hy he :=
    (hb.lateral hq.toOrdered (convex_closedBall ..)
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy) he).trans
        (mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hq.toOrdered.pos_e.le (norm_nonneg _)))

lemma Photo.germ {G : Motion} {u}
    (h : Photo p R q F t) (hg : ∀ x, ‖x‖ ≤ R → G u =ᶠ[𝓝 x] F t) :
    Photo p R q G u := by
  have hn (x) (hx : ‖x‖ ≤ R) : q.ninv G u =ᶠ[𝓝 x] q.ninv F t := by
    filter_upwards [(hg x hx).eventuallyEq_nhds] with y hy
    rw [Depth.ninv, Depth.ninv, Depth.B_eq_of_germ hy]
  refine
    { h with
      forward := ?_
      jet := fun x hx => (h.jet x hx).congr (hn x hx)
      lateral := ?_ }
  · intro x hx
    have hd : G.D u x = F.D t x := (hg x hx).fderiv_eq
    rw [Depth.njac, hd]; exact h.forward x hx
  · intro x y hx hy he
    rw [(hn x hx).self_of_nhds, (hn y hy).self_of_nhds]
    exact h.lateral hx hy he

/-- Ratio of nominal diffusion length to the short dimension of
a cell. -/
abbrev θ (p : Cell) (q : Depth) := (p.V * p.h * q.d)⁻¹

/-- Scale factor in the interaction calculation. Like
the pulled velocity in cell units. -/
abbrev κ (p : Cell) (q : Depth) := p.unit / q.d ^ 2

def deep (p : Cell) (q : Depth) := p.E ^ (-100 : ℝ) ≤ p.h * q.m

/-- Cell to label map. -/
def cell (p : Cell) (c x : R3) := c + p.h • x

def axis (z : ℝ) : R3 := z • unitVec 2

@[simp] lemma norm_axis (z) : ‖axis z‖ = |z| := by simp [axis, norm_smul]

@[simp] lemma axis_height (z) : axis z 2 = z := by simp [axis]

lemma smooth_cell (p c) : ContDiff ℝ ∞ (cell p c) :=
  contDiff_const.add ((contDiff_const (c := p.h)).smul contDiff_id)

lemma axis_le (x : R3) : ‖axis (x 2)‖ ≤ ‖x‖ :=
  (norm_axis _).le.trans (PiLp.norm_apply_le x 2)

def Site (R : ℝ) (c : R3) := ‖c‖ ≤ R / 4

variable {c x : R3}

lemma Site.buffer [Cash p] (hc : Site R c) (hr : 1 ≤ R) (hx : ‖x‖ ≤ p.E ^ 100) :
    ‖cell p c x‖ ≤ R / 2 := by
  unfold Site at hc
  unfold cell
  pay [hc, hr, hx]

/-- Vertical and horizontal projection. -/
def tower : Mat 3 3 := outer (unitVec 2) (unitVec 2)
def plane : Mat 3 3 := up.comp hor

lemma tower_apply (x) : tower x = axis (x 2) := by
  rw [tower, outer_apply, dot_unitVec_left]
  rfl

lemma plane_add_tower : plane + tower = 1 :=
  ContinuousLinearMap.ext fun v => by
    rw [add_apply, tower_apply]
    exact pt_hor v

lemma plane_apply (x) : plane x = x - axis (x 2) :=
  (eq_sub_iff_add_eq).mpr (by rw [← tower_apply, ← add_apply, plane_add_tower]; rfl)

lemma plane_bound : ‖plane‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun x =>
    (norm_up (hor x)).le.trans (norm_hor _)

lemma tower_bound : ‖tower‖ ≤ 1 := by simp [tower, norm_outer]

lemma smooth_axis : ContDiff ℝ ∞ axis := contDiff_id.smul contDiff_const

/-- Raw horizontal slice frame on the axis. -/
def screen (F : Motion) (t z : ℝ) : Mat 3 3 :=
  plane * F.B t (axis z)

/-- Exact inverse times d, and its horizontal model,
in cell coordinates centered at c. -/
def exactFrame (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (x : R3) :=
  q.d • F.B t (cell p c x)

def modelFrame (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (x : R3) :=
  q.d • screen F t ((cell p c x) 2)

/-- Uncrushed matrix: coordinates rotated back to label axes. -/
def level (q : Depth) (F : Motion) (t : ℝ) (x : R3) :=
  (q.axes : Mat 3 3) * q.ninv F t x

lemma smooth_screen (F) :
    ContDiff ℝ ∞ (Function.uncurry (screen F)) :=
  contDiff_const.mul (F.smooth_B.comp (contDiff_fst.prodMk (smooth_axis.comp contDiff_snd)))

namespace Photo

variable (h : Photo p R q F t)
include h

lemma axes_height (x : R3) : q.axes x 2 = x 2 := by
  rw [← dot_unitVec_right, ← h.vertical, dot_eq_inner, LinearIsometryEquiv.inner_map_map,
    ← dot_eq_inner, dot_unitVec_right]

lemma axes_symm_height (x : R3) : q.axes.symm x 2 = x 2 := by
  rw [← h.axes_height, LinearIsometryEquiv.apply_symm_apply]

private lemma horiz :
    q.d • (plane * q.stretch) = plane * (q.axes : Mat 3 3) := by
  have aux (i : Fin 3) : q.d • plane (q.stretch (unitVec i)) = plane (q.axes (unitVec i)) := by
    rw [Depth.stretch_unitVec, map_smul]
    by_cases hi : i = 2
    · subst i
      rw [h.vertical, plane_apply]
      simp [axis]
    have he : q.scale i = q.d := by
      fin_cases i
      · rfl
      · exact h.round.symm
      · exact (hi rfl).elim
    rw [he, smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]
  exact mat_ext (fun i j => congrArg (fun x : R3 => x i) (aux j))

private lemma vert :
    tower * q.stretch = q.m⁻¹ • tower :=
  ContinuousLinearMap.ext fun x => by
    rw [mul_apply_eq_comp, smul_apply, tower_apply, tower_apply, Depth.stretch_apply,
      h.axes_height, matDiag_apply, Depth.scale_two, axis, axis, smul_smul]

lemma level_plane (x : R3) :
    q.d • (plane * F.B t x) = plane * level q F t x := by
  rw [level, ← mul_assoc, ← h.horiz, smul_mul_assoc, mul_assoc,
    h.toOrdered.stretch_mul_ninv]

private lemma tower_part (x : R3) :
    q.d • (tower * F.B t x) = (q.d * q.m⁻¹) • (tower * q.ninv F t x) := by
  rw [← h.toOrdered.stretch_mul_ninv, ← mul_assoc, h.vert, smul_mul_assoc, smul_smul]

lemma level_bound {x : R3} (hx : ‖x‖ ≤ R) : ‖level q F t x‖ ≤ cap p :=
  (norm_mul_le ..).trans (by simpa using (h.jet _ hx).norm_le)

lemma level_regular {x : R3} (hx : ‖x‖ ≤ R) :
    ∃ A : Mat 3 3, ‖A‖ ≤ cap p ∧ level q F t x * A = 1 := by
  refine ⟨q.njac F t x * (q.axes.symm : Mat 3 3), (norm_mul_le ..).trans
    (by rw [q.axes.symm.norm_toContinuousLinearMap, mul_one]; exact h.forward x hx), ?_⟩
  rw [level, mul_assoc, ← mul_assoc (q.ninv F t x), h.toOrdered.ninv_mul_njac, one_mul]
  exact ContinuousLinearMap.ext (fun x => q.axes.apply_symm_apply x)

lemma facts :
    0 < q.d ∧ 1 ≤ q.m ∧ q.d * q.d * q.m = 1 ∧
    p.h * q.m ≤ cap p * p.E ^ (0.2 : ℝ) :=
  ⟨h.pos, h.one_le, h.round.symm ▸ h.det, h.limit⟩

variable [Cash p]

lemma diffusion : 0 < θ p q ∧ θ p q ≤ p.E ^ (-1.399 : ℝ) := by
  constructor <;> pay [h.facts]

lemma coupling : 0 < κ p q ∧ κ p q ≤ p.E ^ (-2.849 : ℝ) := by
  constructor <;> pay [h.facts]

lemma shallow (hs : ¬deep p q) :
    θ p q ≤ p.E ^ (-50 : ℝ) ∧ κ p q ≤ p.E ^ (-100 : ℝ) := by
  constructor <;> pay [h.facts, lt_of_not_ge hs]

private lemma pull_jet (b : R3) (L : Mat 3 3) (hL : ‖L‖ ≤ p.h)
    (hx : ‖b + L x‖ ≤ R) :
    JetBoundAt 6 1 (res p) (fun y => q.d • F.B t (b + L y)) x (cap p) := by
  have eq (u : R3) :
      q.d • F.B t u = (q.d • q.stretch) * q.ninv F t u := by
    rw [smul_mul_assoc, h.toOrdered.stretch_mul_ninv]
  simp_rw [eq]
  refine ((JetBoundAt.const _).mul (((h.jet _ hx).lower 1).pull L
    (by pay [hL, h.facts]))).weaken ?_
  rw [norm_smul]
  pay [h.toOrdered.norm_stretch, h.pos]

lemma exact_jet (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 100) :
    JetBoundAt 6 1 (res p) (exactFrame p c q F t) x (cap p) :=
  h.pull_jet c (p.h • 1)
    (by rw [norm_smul, norm_one]; pay)
    ((hc.buffer h.range.1 hx).trans (by pay [h.range.1]))

lemma model_jet (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 100) :
    JetBoundAt 6 1 (res p) (modelFrame p c q F t) x (cap p) := by
  have eq (y) : axis (cell p c y 2) = tower c + (p.h • tower) y := by
    rw [← tower_apply, cell, map_add, map_smul, smul_apply]
  unfold modelFrame screen
  simp_rw [eq, ← mul_smul_comm]
  refine ((JetBoundAt.const _).mul (h.pull_jet _ _ (by rw [norm_smul]; pay [tower_bound]) ?_)).weaken
    (by pay [plane_bound])
  rw [← eq]
  exact (axis_le _).trans ((hc.buffer h.range.1 hx).trans (by pay [h.range.1]))

private lemma value_error (hd : deep p q) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖q.d • F.B t x - q.d • screen F t (x 2)‖ ≤ p.E ^ (-2000 : ℝ) := by
  let y := axis (x 2)
  have he : q.d • F.B t x - q.d • screen F t (x 2) =
      plane * ((q.axes : Mat 3 3) * (q.ninv F t x - q.ninv F t y)) +
        (q.d * q.m⁻¹) • (tower * q.ninv F t x) := by
    rw [mul_sub, mul_sub, sub_add_eq_add_sub, ← h.tower_part]
    change _ = plane * level q F t x + _ - plane * level q F t y
    rw [← h.level_plane, ← h.level_plane, ← smul_add, ← add_mul, plane_add_tower, one_mul]
    rfl
  rw [he]
  have hy : ‖y‖ ≤ R := (axis_le x).trans hx
  have hl := h.lateral hx hy (by rw [h.axes_symm_height, h.axes_symm_height, axis_height])
  unfold deep at hd
  refine (norm_add_le ..).trans ?_
  rw [norm_smul]
  pay [hd, h.facts, h.range.2, hx, hy, h.round, hl, (h.jet x hx).norm_le,
    plane_bound, q.axes.norm_toContinuousLinearMap, tower_bound]

lemma error (hd : deep p q) (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 99) :
    JetBoundAt 3 1 (res p) (exactFrame p c q F t - modelFrame p c q F t) x
      (p.E ^ (-900 : ℝ)) := by
  have hbuf : ∀ y ∈ closedBall x (res p), ‖y‖ ≤ p.E ^ 100 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    pay [hx, hy, norm_le_norm_sub_add y x]
  have hjet : JetBoundOn (2 * 3) 1 (res p)
      (exactFrame p c q F t - modelFrame p c q F t)
      (closedBall x (res p)) (cap p + cap p) := fun y hy =>
    (h.exact_jet hc (hbuf y hy)).sub (h.model_jet hc (hbuf y hy))
  exact (hjet.interp_half (by pay) (fun y hy =>
    h.value_error hd ((hc.buffer h.range.1 (hbuf y hy)).trans (by pay [h.range.1])))).weaken
      (by pay [Cash.interp (p := p)])

end Photo
end

/-! ## Proxy residual calculus

For the quadratic stroke comparison. In a cell coordinate
system, compare two instantaneous evaluations of the passive
equation RHS. The model calculation uses a nominal packet, and
the drift should be predicted to some accuracy; the evaluation
using actual velocity and noise is on the more accurate proxy
packet (nominal plus corrections).
-/

section

def quench (Y : Fin 3 → VF) (U : VF) (x : R3) :=
  ∑ j, lieBracket (Y j) (lieBracket (Y j) U) x

/-- Diffusion and drift action, i.e., right side of the vorticity
transport in labels. The vectors Y, D are in the same units as space. -/
def act (ν : ℂ) (Y : Fin 3 → VF) (D U : VF) (x : R3) :=
  ν • quench Y U x + lieBracket U D x

variable {p : Cell} [Cash p] {x : R3} {Y Y₀ : Fin 3 → VF} {U U₀ : VF}

private lemma sum_bound
    (hy : ∀ j, JetBoundAt 2 1 (scale p) (Y j) x (p.E ^ (-1.39 : ℝ)))
    (hu : JetBoundAt 2 1 (scale p) U x (p.E ^ (0.01 : ℝ))) :
    ‖quench Y U x‖ ≤ 1 := by
  have hr : 0 < scale p := by pay
  have hj j := ((hy j).order (show 0 + 1 ≤ _ by decide)).lieBracket ((hy j).lieBracket hu hr) hr
  have hs := JetBoundAt.sum_fin fun j => hj j
  exact hs.norm_le.trans (by pay)

private lemma sum_close
    (hy₀ : ∀ j, JetBoundAt 2 1 (scale p) (Y₀ j) x (p.E ^ (-1.391 : ℝ)))
    (hy : ∀ j, JetBoundAt 2 1 (scale p) (Y j) x (p.E ^ (-1.39 : ℝ)))
    (he : ∀ j, JetBoundAt 2 1 (scale p) (Y j - Y₀ j) x (p.E ^ (-40 : ℝ)))
    (hu₀ : JetBoundAt 2 1 (scale p) U₀ x (p.E ^ (0.009 : ℝ)))
    (hu : JetBoundAt 2 1 (scale p) (U - U₀) x (p.E ^ (-2.27 : ℝ))) :
    ‖quench Y U x - quench Y₀ U₀ x‖ ≤ p.E ^ (-4 : ℝ) := by
  have hr : 0 < scale p := by pay
  have h1 j : JetBoundAt 1 1 (scale p) (lieBracket (Y j) U - lieBracket (Y₀ j) U₀) x
      (p.E ^ (-3.4 : ℝ)) :=
    (JetAt.lie_error (hy j) hu₀ (he j) hu hr).weaken (by pay)
  have h2 j := JetAt.lie_error ((hy j).order (show 0 + 1 ≤ _ by decide))
    ((hy₀ j).lieBracket hu₀ hr) ((he j).order (by decide)) (h1 j) hr
  have hs := JetBoundAt.sum_fin fun j => h2 j
  rw [quench, quench, ← Finset.sum_sub_distrib]
  exact hs.norm_le.trans (by pay)

lemma act_compare {ν : ℂ} {D D₀ : VF} {ε : ℝ}
    (hv : ‖ν - 1‖ ≤ p.δ)
    (hy₀ : ∀ j, JetBoundAt 2 1 (scale p) (Y₀ j) x (p.E ^ (-1.391 : ℝ)))
    (he : ∀ j, JetBoundAt 2 1 (scale p) (Y j - Y₀ j) x (p.E ^ (-40 : ℝ)))
    (hu₀ : JetBoundAt 2 1 (scale p) U₀ x (p.E ^ (0.009 : ℝ)))
    (he' : JetBoundAt 2 1 (scale p) (U - U₀) x (p.E ^ (-2.27 : ℝ)))
    (hd₀ : JetBoundAt 1 1 (scale p) D₀ x (p.E ^ (-2.84 : ℝ)))
    (hd : JetBoundAt 1 1 (scale p) (D - D₀) x ε) (hε : p.E ^ (-4 : ℝ) ≤ ε) :
    ‖act ν Y D U x - act 1 Y₀ D₀ U₀ x‖ ≤ p.E ^ (0.28 : ℝ) * ε := by
  have hy j : JetBoundAt 2 1 (scale p) (Y j) x (p.E ^ (-1.39 : ℝ)) := by
    rw [← sub_add_cancel (Y j) (Y₀ j)]
    exact ((he j).add (hy₀ j)).weaken (by pay)
  have hu : JetBoundAt 2 1 (scale p) U x (p.E ^ (0.01 : ℝ)) := by
    rw [← sub_add_cancel U U₀]
    exact (he'.add hu₀).weaken (by pay)
  have hj := (JetAt.lie_error (hu.order (show 0 + 1 ≤ _ by decide))
    hd₀ (he'.order (by decide)) hd (by pay)).norm_le
  rw [Pi.sub_apply] at hj
  rw [act, act, add_sub_add_comm, one_smul, ← sub_add_cancel ν 1, add_smul, one_smul, add_sub_assoc]
  pay [sum_close hy₀ hy he hu₀ he', sum_bound hy hu, hε, hj, hv]

/-! ## Change of coordinates -/

omit [Cash p] in
lemma act_germ (ν) {D D₀ : VF} (hy : ∀ j, Y j =ᶠ[𝓝 x] Y₀ j)
    (hd : D =ᶠ[𝓝 x] D₀) (hu : U =ᶠ[𝓝 x] U₀) :
    act ν Y D U x = act ν Y₀ D₀ U₀ x := by
  have he : quench Y U x = quench Y₀ U₀ x :=
    Finset.sum_congr rfl fun j _ => lieBracket_op.congr (hy j)
      (eventuallyEq_trAdv (hu := (hy j)) lieBracket_op hu)
  rw [act, act, he, lieBracket_op.congr hu hd]

omit [Cash p] in
lemma act_blank (ν Y D) (hu : U =ᶠ[𝓝 x] 0) : act ν Y D U x = 0 := by
  rw [act_germ ν (fun _ => EventuallyEq.refl ..) (EventuallyEq.refl ..) hu]
  simp [act, quench, lieBracket_op.zero_right, lieBracket_op.zero_left]

/-- Cell velocity chart. -/
def here (p : Cell) (c : R3) (U : VF) (x : R3) :=
  p.h⁻¹ • U (cell p c x)

private lemma lie_cell (p : Cell) (c : R3) (V U : VF) (x) :
    lieBracket (V ∘ cell p c) (U ∘ cell p c) x = p.h • lieBracket V U (cell p c x) := by
  refine (lieBracket_op.comp_smul (fun y => V (c + y)) (fun y => U (c + y)) p.h x).trans ?_
  rw [lieBracket_op.comp_add_left]; rfl

private lemma lie_here (c : R3) (V U : VF) :
    lieBracket (here p c V) (U ∘ cell p c) = lieBracket V U ∘ cell p c := by
  have hh : 0 < p.h := by pay
  have h : here p c V = (↑(p.h⁻¹) : ℂ) • (V ∘ cell p c) := funext fun y => by
    rw [here, Pi.smul_apply, Complex.coe_smul]; rfl
  funext y
  rw [h, lieBracket_op.const_smul_left_pi, Pi.smul_apply, lie_cell, Complex.coe_smul, smul_smul,
    inv_mul_cancel₀ hh.ne', one_smul]
  rfl

lemma act_cell (ν Y D U c x) :
    act ν Y D U (cell p c x) =
      act ν (fun j => here p c (Y j)) (here p c D) (U ∘ cell p c) x := by
  rw [act, act, lieBracket_skew (U ∘ cell p c), lie_here, lieBracket_skew U D, quench, quench]
  simp_rw [lie_here]
  rfl

end

/-! ## Diffusion model

The leading label diffusion contribution in a quadratic stroke,
in site coordinates. Defined via the slice model rather than
the exact frame.
-/

/-- Approximate noise vector fields in cells. -/
def mist (p : Cell) (c : R3) (F : Motion) (j : Fin 3) (t : ℝ) (x : R3) :=
  (p.V * p.h)⁻¹ • screen F t (cell p c x 2) (unitVec j)

/-- Leading diffusion action on W. -/
def smear (p : Cell) (W : R3 → R3) (c : R3) (F : Motion) (t : ℝ) (x : R3) :=
  ∑ j, lieBracket (mist p c F j t) (lieBracket (mist p c F j t) W) x

lemma smooth_mist (p c F j) : ContDiff ℝ ∞ (Function.uncurry (mist p c F j)) := by
  have hh := (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).contDiff.comp (smooth_cell p c)
  have hs := (smooth_screen F).comp (contDiff_fst.prodMk (hh.comp contDiff_snd))
  have hj := hs.clm_apply (contDiff_const (c := unitVec j))
  exact (contDiff_const (c := (p.V * p.h)⁻¹)).smul hj

variable {p : Cell} {c : R3} {F : Motion} {W : R3 → R3}

lemma smooth_smear (p c F) (h : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (Function.uncurry (smear p W c F)) := by
  have hW : ContDiff ℝ ∞ (Function.uncurry (fun _ : ℝ => W)) := h.comp contDiff_snd
  have hu j := smooth_mist p c F j
  have h2 j := contDiff_uncurry_trAdv (hu := (hu j)) lieBracket_op
      (contDiff_uncurry_trAdv (hu := (hu j)) lieBracket_op hW (by simp)) (k := ∞) (by simp)
  have h3 := ContDiff.sum (s := Finset.univ) fun j _ => h2 j
  exact h3

lemma smear_zero {x} (hx : x ∉ tsupport W) (p c F t) : smear p W c F t x = 0 := by
  exact Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport (fun h =>
    hx (lieBracket_op.tsupport_right (lieBracket_op.tsupport_right h)))

namespace Photo

variable [Cash p] {R : ℝ} {q : Depth} {t : ℝ} (h : Photo p R q F t)
include h

omit [Cash p] in
lemma mist_eq (j) : mist p c F j t =
    fun x => θ p q • modelFrame p c q F t x (unitVec j) := by
  funext x
  rw [mist, modelFrame, smul_apply, smul_smul, θ, mul_inv (p.V * p.h), mul_assoc,
    inv_mul_cancel₀ h.pos.ne', mul_one]

lemma mist_jet {x} (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 100) (j) :
    JetBoundAt 6 1 (scale p) (mist p c F j t) x (θ p q * cap p) := by
  rw [h.mist_eq]
  have col := ((h.model_jet hc hx).shrink (s := scale p) (by pay)).map_of_le_one _
    (norm_apply_unitVec_le ℝ R3 j)
  exact (col.const_smul _).weaken (by rw [Real.norm_of_nonneg h.diffusion.1.le])

lemma smear_estimate (hw : Shape p.N W) (hc : Site R c) :
    JetBoundOn 4 1 (scale p) (smear p W c F t) univ
      (θ p q ^ 2 * p.E ^ (0.51 : ℝ)) := by
  intro x _
  have hd := h.diffusion
  by_cases hx : x ∈ tsupport W
  · have hsmall := mem_closedBall_zero_iff.mp (hw.support hx)
    have hv : 0 < scale p := by pay
    have hi := (hw.jet x trivial).shrink (s := scale p) (by pay)
    have hj j := h.mist_jet hc (x := x) (by pay) j
    exact (JetBoundAt.sum_fin fun j =>
      ((hj j).order (by decide)).lieBracket ((hj j).lieBracket hi hv) hv).weaken (by pay)
  · refine (JetBoundAt.zero.congr ?_).weaken (by pay)
    filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hx] with y hy
    exact smear_zero hy _ _ _ _

lemma smear_jet (hw : Shape p.N W) (hc : Site R c) :
    JetBoundOn 4 1 (scale p) (smear p W c F t) univ (p.E ^ (-2.28 : ℝ)) :=
  (h.smear_estimate hw hc).weaken (by pay [h.diffusion])

end Photo

/-- The model uses only germ of motion at this slice reference. -/
lemma smear_germ {G : Motion} {t u x}
    (h : F t =ᶠ[𝓝 (axis (cell p c x 2))] G u) :
    smear p W c F t x = smear p W c G u x := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hax : Continuous (fun y => axis (cell p c y 2)) :=
    smooth_axis.continuous.comp ((EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).continuous.comp
      (smooth_cell p c).continuous)
  have hm : mist p c F j t =ᶠ[𝓝 x] mist p c G j u := by
    filter_upwards [hax.continuousAt.eventually h.eventuallyEq_nhds] with y hy
    rw [mist, mist, screen, screen, Depth.B_eq_of_germ hy]
  exact lieBracket_op.congr hm (eventuallyEq_trAdv (hu := hm) lieBracket_op (EventuallyEq.refl _ W))

end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
