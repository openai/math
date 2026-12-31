module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory

/-! # Harmonic readings and transfer: interface

Use `[HarmTheory] [HarmFrame]` for the readings, and add `[HarmShift]`
for re-expansion results.

* Velocity averages in Paper III, §"Harmonic coefficients as velocity
  averages". Normal equations, exactness on potential flows.
* Exterior consistency.
* Solenoidal extension across the inner ball (extension proposition,
  exterior summand).
* Exterior expansion for decaying potential flows (Paper II,
  harmonic matching).
* Re-expanding exterior jets at shifted centers; polynomial dependence.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace

namespace SolidHarmonic.VJet

open scoped FastNormed FastVector FastRealJet

/-! ### Reading properties

Recall that `fit` is the ball reading by averages, `read` its
central-reading variant (`center = true`) or `fit` itself
(`center = false`); `readOut` is the exterior shell reading.
-/

class Kernels : Prop where
  contDiff_fitKernel (d) : ContDiff ℝ ∞ (fitKernel d)
  contDiff_outKernel (d) : ContDiff ℝ ∞ (outKernel d)
  fitKernel_zero (d) {x : R3} (hx : 3 / 4 ≤ ‖x‖) : fitKernel d x = 0
  outKernel_zero (d) {x : R3} (hx : ‖x‖ ≤ 11 / 10 ∨ 19 / 10 ≤ ‖x‖) : outKernel d x = 0

export Kernels (contDiff_fitKernel contDiff_outKernel fitKernel_zero outKernel_zero)

structure ReadBound (d : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  fit_le {v : R3 → R3} {A : ℝ}
      (h : ∀ x ∈ closedBall (0 : R3) 1, ‖v x‖ ≤ A) :
    ‖fit d v‖ ≤ C * A
  readOut_le {v : R3 → R3} {A : ℝ} (h : ∀ x ∈ shell, ‖v x‖ ≤ A) :
    ‖readOut d v‖ ≤ C * A
  read_le (center) {v : R3 → R3} {A : ℝ}
      (h : ∀ x ∈ closedBall (0 : R3) 1, ‖v x‖ ≤ A) (h' : ‖fderiv ℝ v 0‖ ≤ A) :
    ‖read d center v‖ ≤ C * A

def readC (d : ℕ) : ℝ := Classical.epsilon (ReadBound d)

class Reading : Prop where
  readBound (d : ℕ) : ReadBound d (readC d)

  fit_congr (d) {v w : R3 → R3} (h : EqOn v w (closedBall 0 1)) : fit d v = fit d w
  fit_smul (d) (a : ℝ) (v) : fit d (a • v) = a • fit d v
  fit_add (d) {v w : R3 → R3}
      (hv : ContinuousOn v (closedBall 0 1)) (hw : ContinuousOn w (closedBall 0 1)) :
    fit d (v + w) = fit d v + fit d w

  readOut_congr (d) {v w} (h : EqOn v w shell) : readOut d v = readOut d w
  readOut_smul (d) (a : ℝ) (v) : readOut d (a • v) = a • readOut d v
  readOut_add (d) {v w : R3 → R3} (hv : ContinuousOn v shell) (hw : ContinuousOn w shell) :
    readOut d (v + w) = readOut d v + readOut d w

  read_congr (d center) {v w : R3 → R3} (h : EqOn v w (closedBall 0 1)) :
    read d center v = read d center w
  read_smul (d center) (a : ℝ) (v) : read d center (a • v) = a • read d center v
  read_add (d center) {v w : R3 → R3}
      (hv : ContinuousOn v (closedBall 0 1)) (hw : ContinuousOn w (closedBall 0 1))
      (hv' : DifferentiableAt ℝ v 0) (hw' : DifferentiableAt ℝ w 0) :
    read d center (v + w) = read d center v + read d center w

  continuousOn_fit (d) {T : Type} [TopologicalSpace T] {S : Set T} {v : T → R3 → R3}
      (hv : ContinuousOn (Function.uncurry v) (S ×ˢ closedBall 0 1)) :
    ContinuousOn (fun t => fit d (v t)) S
  continuousOn_readOut (d) {T : Type} [TopologicalSpace T] {S : Set T} {v : T → R3 → R3}
      (hv : ContinuousOn (Function.uncurry v) (S ×ˢ shell)) :
    ContinuousOn (fun t => readOut d (v t)) S
  continuousOn_read (d c) {T : Type} [TopologicalSpace T] {S : Set T} {v : T → R3 → R3}
      (hv : ContinuousOn (Function.uncurry v) (S ×ˢ closedBall 0 1))
      (hv' : ContinuousOn (fun t => fderiv ℝ (v t) 0) S) :
    ContinuousOn (fun t => read d c (v t)) S

export Reading (readBound fit_congr fit_smul fit_add readOut_congr readOut_smul readOut_add
  read_congr read_smul read_add)
export Reading (continuousOn_fit continuousOn_readOut continuousOn_read)

@[simp] theorem read_false (d) (v) : read d false v = fit d v := rfl

theorem read_true (d) (v) (i : Fin (d + 1)) :
    read d true v i = if i.1 ≤ 1 then taylor d v 0 i else fit d v i := rfl

theorem read_true_eval_zero (d) (v) : (read d true v).eval 0 = v 0 := by
  rw [eval_zero_pt, read_true, ite_eq_left (by simp), ← eval_zero_pt, eval_taylor_zero_pt]

section

variable [Reading] {v w : R3 → R3}

theorem readC_pos (d) : 0 < readC d := (readBound d).pos

theorem norm_fit_le (d) {A : ℝ}
    (hv : ∀ x ∈ closedBall 0 1, ‖v x‖ ≤ A) :
    ‖fit d v‖ ≤ readC d * A :=
  (readBound d).fit_le hv

@[simp] theorem fit_zero (d) : fit d 0 = 0 := by
  simpa using fit_smul d 0 0

theorem fit_neg (d) (v) : fit d (-v) = -fit d v := by
  simpa using fit_smul d (-1) v

theorem fit_sub (d) (hv : ContinuousOn v (closedBall 0 1)) (hw : ContinuousOn w (closedBall 0 1)) :
    fit d (v - w) = fit d v - fit d w := by
  rw [sub_eq_add_neg, fit_add d hv hw.neg, fit_neg, sub_eq_add_neg]

theorem norm_readOut_le (d) {A : ℝ}
    (hv : ∀ x ∈ shell, ‖v x‖ ≤ A) :
    ‖readOut d v‖ ≤ readC d * A :=
  (readBound d).readOut_le hv

@[simp] theorem readOut_zero (d) : readOut d 0 = 0 := by
  simpa using readOut_smul d 0 0

theorem readOut_neg (d) (v) : readOut d (-v) = -readOut d v := by
  simpa using readOut_smul d (-1) v

theorem readOut_sub (d) (hv : ContinuousOn v shell) (hw : ContinuousOn w shell) :
    readOut d (v - w) = readOut d v - readOut d w := by
  rw [sub_eq_add_neg, readOut_add d hv hw.neg, readOut_neg, sub_eq_add_neg]

theorem norm_read_le (d c) {A : ℝ}
    (hv : ∀ x ∈ closedBall 0 1, ‖v x‖ ≤ A) (hv' : ‖fderiv ℝ v 0‖ ≤ A) :
    ‖read d c v‖ ≤ readC d * A :=
  (readBound d).read_le c hv hv'

@[simp] theorem read_zero (d c) : read d c 0 = 0 := by
  simpa using read_smul d c 0 0

end

/-! ### Projection: normal equations, interior exactness and exterior consistency -/

class Projection : Prop where
  fit_iff {d} {v : R3 → R3} (hv : ContinuousOn v (closedBall 0 1)) (j : VJet d) :
    fit d v = j ↔ ∀ k : VJet d,
      (∫ x, ballWeight x * ⟪v x - j.eval x, k.eval x⟫) = 0
  readOut_iff {d} {v : R3 → R3} (hv : ContinuousOn v shell) (j : VJet d) :
    readOut d v = j ↔ ∀ k : VJet d,
      (∫ x, shellWeight x * ⟪v x - j.outer x, k.outer x⟫) = 0
  fit_eval {d} (j : VJet d) (e : ℕ) : fit e j.eval = cut e j
  readOut_outer {d} (j : VJet d) (e : ℕ) : readOut e j.outer = cut e j

  fit_taylor (d) {v} (hv : IsPotentialOn v (ball 0 1)) : fit d v = taylor d v 0
  read_rescale (d c) {v} {p : R3} {r : ℝ} (hr : 0 < r) (hv : IsPotentialOn v (ball p r)) :
    read d c (fun x => v (p + r • x)) = scale r (taylor d v p)

  outAt_scale (d) {v} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
      (hv : IsPotentialOn v {x | r < ‖x‖}) :
    outAt d R v = scaleOut (R / r) (outAt d r v)
  readOut_of_expansion {d} {v} (hv : IsPotentialOn v {x | 1 < ‖x‖}) (j : VJet d)
      (h : (fun x => v x - j.outer x) =o[cobounded R3] (fun x => ‖x‖⁻¹ ^ (d + 3))) :
    readOut d v = j

export Projection (fit_iff readOut_iff fit_eval readOut_outer)
export Projection (fit_taylor read_rescale)
export Projection (outAt_scale readOut_of_expansion)

theorem read_taylor [Projection] (d c) {v} (hv : IsPotentialOn v (ball 0 1)) :
    read d c v = taylor d v 0 := by
  cases c
  · exact fit_taylor _ hv
  · funext i
    simp [read_true, fit_taylor _ hv]

theorem read_eval [Regular] [Projection] {d} (j : VJet d) (e c) :
    read e c j.eval = cut e j := by
  rw [read_taylor _ _ (fun x _ => j.pot_eval x), taylor_eval]

theorem inAt_taylor [Projection] (d) {v} {r : ℝ} (hr : 0 < r) (hv : IsPotentialOn v (ball 0 r)) :
    inAt d r v = scale r (taylor d v 0) := by
  simpa [inAt] using read_rescale d false hr hv

/-! ### Exterior filling -/

class Filling : Prop where
  contDiff_fillL (d) (r) : ContDiff ℝ ∞ (fillL (d := d) r)
  fillL_zero (d) {r} (hr : 0 < r) {x} (hx : ‖x‖ ≤ r / 2) : fillL (d := d) r x = 0
  fillL_outer (d) {r} (hr : 0 < r) {x} (hx : r ≤ ‖x‖) : fillL (d := d) r x = outerL x
  coordDivergence_fill {d} (j : VJet d) (r x) : coordDivergence (j.fill r) x = 0
  extension_bound (d) (R : ℝ) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    (∀ k, JetBoundOn k 2 r (evalL (d := d)) (closedBall 0 2) C) ∧
    (∀ k, JetBoundOn k 2 r (fillL (d := d) R) univ C)

export Filling (contDiff_fillL fillL_zero fillL_outer coordDivergence_fill extension_bound)

theorem fill_zero [Filling] {d} (j : VJet d) {r} (hr : 0 < r) {x} (hx : ‖x‖ ≤ r / 2) :
    j.fill r x = 0 := by
  rw [fill, fillL_zero d hr hx]
  rfl

theorem fill_outer [Filling] {d} (j : VJet d) {r} (hr : 0 < r) {x} (hx : r ≤ ‖x‖) :
    j.fill r x = j.outer x := by
  rw [fill, fillL_outer d hr hx]
  rfl

end SolidHarmonic.VJet

namespace SolidHarmonic

class HarmFrame : Prop where
  kernels : VJet.Kernels
  reading : VJet.Reading
  projection : VJet.Projection
  filling : VJet.Filling

attribute [instance] HarmFrame.kernels HarmFrame.reading HarmFrame.projection HarmFrame.filling

end SolidHarmonic

/-! ### Exterior tail and transfer

Decay assumption is automatic for velocity from compact solenoidal
vorticity. We can normalize the exterior domain by matching radius 1.
-/

namespace SolidHarmonic.VJet

open scoped FastNormed FastVector FastRealJet

/-- Potential flow exterior to `r`, decaying at least cubically. -/
structure Decays (v : R3 → R3) (r : ℝ) : Prop where
  pot : IsPotentialOn v {x | r < ‖x‖}
  decay : v =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ 3)

section
variable [IsPotentialAt.Basic] {v w : R3 → R3} {r : ℝ}

theorem Decays.add (hv : Decays v r) (hw : Decays w r) :
    Decays (fun x => v x + w x) r :=
  ⟨fun x hx => (hv.pot x hx).add (hw.pot x hx), hv.decay.add hw.decay⟩

theorem Decays.smul (hv : Decays v r) (a : ℝ) :
    Decays (fun x => a • v x) r :=
  ⟨fun x hx => (hv.pot x hx).smul a, hv.decay.const_smul_left a⟩

end

/-- Constant for the truncated exterior expansion. Measurement need not be
at exactly the inner radius `s`, and can be reported in other length units.
We bound against the size of `v` at one point of a sphere. -/
def TailBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ {v s r t}, 0 < s → s ≤ r → 0 < t → Decays v s →
    ∃ y, ‖y‖ = s * (6 / 5) ∧ ∀ x, 2 * s ≤ ‖x‖ →
      ‖v x - (readOutAt d r t v).outer (t⁻¹ • x)‖ ≤ C * ‖v y‖ * (s / ‖x‖) ^ (d + 4)

end SolidHarmonic.VJet

namespace SolidHarmonic

open scoped FastNormed FastVector FastRealJet
open VJet

/-- Exterior expansion and shifting. -/
class HarmShift : Prop where
  decays_outer {d} (j : VJet d) : Decays j.outer 0
  decays_shift {v r R} (hv : Decays v r) {p} (h : ‖p‖ + r ≤ R) :
    Decays (fun x => v (p + x)) R
  exterior_tail (d) : ∃ C : ℝ, 0 < C ∧ TailBound d C
  expansion {r : ℝ} {v} (hr : 0 < r) (hv : Decays v r) (d : ℕ) :
    (fun x => v x - (readOutAt d r 1 v).outer x)
      =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ (d + 4))
  /-- A homogeneous exterior vacuum field is already a finite jet. -/
  outer_homogeneous {v} (hv : IsPotentialOn v {0}ᶜ) {k d : ℕ} (hk : k ≤ d)
      (h : ∀ r : ℝ, 0 < r → ∀ x, v (r • x) = r⁻¹ ^ (k + 3) • v x) :
    ∃ j : VJet d, EqOn v j.outer {0}ᶜ

  read_shift (d) {r R : ℝ} (hr : 0 < r) {v} (hv : Decays v r)
      {p} (hR : ‖p‖ + r ≤ R) :
    readOutAt d R 1 (fun x => v (p + x)) =
      translateOut p (readOutAt d r 1 v)

  read_outer_shift {d} (j : VJet d) (e) {p : R3} {R} (hR : ‖p‖ < R) :
    readOutAt e R 1 (fun x => j.outer (p + x)) =
      translateOut p (cut e j)
  expansion_translateOut {d} (j : VJet d) (p : R3) :
    (fun x => j.outer (p + x) - (translateOut p j).outer x)
      =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ (d + 4))

  translateOut_cut {d} (j : VJet d) {e} (h : e ≤ d) (p) :
    cut e (translateOut p j) = translateOut p (cut e j)
  scaleOut_translateOut {d} (j : VJet d) {r : ℝ} (hr : 0 < r) (p) :
    scaleOut r (translateOut (r • p) j) = translateOut p (scaleOut r j)

  contDiff_translateOut (d) : ContDiff ℝ ∞ (translateOut (d := d))
  poly_translateOut (d) : HarmProof.PolyJet d (translateOut (d := d))

namespace VJet

export HarmShift (decays_outer decays_shift exterior_tail expansion outer_homogeneous read_shift
  read_outer_shift expansion_translateOut translateOut_cut scaleOut_translateOut
  contDiff_translateOut poly_translateOut)

/-! ### Transfers for matching -/

theorem eval_down [Translation] {d} (j : VJet d) (n p x) :
    (down n p j).eval x = n⁻¹ • j.eval (p + n⁻¹ • x) := by
  rw [down, smul_apply, ContinuousLinearMap.comp_apply, eval, map_smul,
    ← eval, eval_scale, eval_translate]

@[simp] theorem readInAt_self (d) {r : ℝ} (hr : r ≠ 0) (v) :
    readInAt d r r v = inAt d r v := by
  simp [readInAt, hr]

@[simp] theorem readOutAt_self (d) {r : ℝ} (hr : r ≠ 0) (v) :
    readOutAt d r r v = outAt d r v := by
  simp [readOutAt, hr]

theorem readOutAt_outer [Projection] {d} (j : VJet d) (e) {r : ℝ} (hr : 0 < r) (s) :
    readOutAt e r s j.outer = scaleOut s (cut e j) := by
  rw [readOutAt, outAt, ← funext (outer_scaleOut j hr), readOut_outer, cut_scaleOut,
    scaleOut_scaleOut, mul_div_cancel₀ _ hr.ne']

end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
