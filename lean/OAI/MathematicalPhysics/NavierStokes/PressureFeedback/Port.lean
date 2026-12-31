module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DualNumberCell
public import OAI.Analysis.AsymptoticField.GaugeSpace.LayerEstimates
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Comparison in one cell

Paper III RF. We bundle together the residual and the two transfers.
The actual computation `result` is nonlinear and has infinite series.
Near zero stress it's close to the frozen computation `frozen`. The
latter has a Taylor expansion with derivative `linear`.

Here we derive corresponding facts for their **first variations**. We
work in the dual-number ring; quantitatively the variation then lives
in a module and can use its own gauge (for example, growth factor paid
for probe modes). This allows quantitative RF comparison directly at
the full gain, without a smallness assumption on the input variation.

The main one-cell bootstrap step is `respond` below.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback
open FirstVariation DifferentialLayer LayerSplice

namespace FirstVariation

variable {A : Type} [CommRing A] [Algebra ℚ A] (c : Cell A)

/-- Linearization of `frozen` on whole inputs, used when stress is zero. -/
def linear (x : Inputs A) : Inputs A → Outputs A :=
  lin c x.1 x.2.2.2.1

theorem linear_add (x y z : Inputs A) :
    linear c x (y + z) = linear c x y + linear c x z :=
  lin_add ..

theorem linear_sub (x y z : Inputs A) :
    linear c x (y - z) = linear c x y - linear c x z := by
  rw [eq_sub_iff_add_eq, ← linear_add, sub_add_cancel]

theorem linear_smul {c : Cell A}
    (l : c.Laws) {a} (ha : c.slow a) (ht : c.dt a = 0) (x y : Inputs A) :
    linear c x (a • y) = a • linear c x y :=
  lin_smul l ha ht _ _ _

private theorem linear_eq {x : Inputs A} (hx : x.2.1 = 0) (y : Inputs A) :
    linear c x y = var (frozen c.dual (both x y)) :=
  (LayerSplice.var_frozen c hx y).symm

/-- Nominal launch and potential do not affect the first variation. -/
theorem var_result_cov [TopologicalSpace (Tgt A)] (F S m m' v pot pot') (y : Inputs A) :
    var (result c.dual (both (F, S, m, v, pot) y)) =
      var (result c.dual (both (F, S, m', v, pot') y)) :=
  rfl

/-- Mixed term. The inputs are in a square:
`x` unperturbed, `y` its variation,
`s` a perturbation, `t` its variation.
The output similarly represents the double variation. -/
def square (x y s t : Inputs A) : Outputs A :=
  var (linear c.dual (both x y) (both s t))

end FirstVariation

namespace Gauge

variable {A : Type} [AddCommGroup A] {g : Gauge A} {p : ℝ}

theorem Full.ins (h : g.Full) : g.ins.Full :=
  h.defo.prod (h.mat3.prod (h.vec.prod h.state))

private theorem Separated.outs (h : g.Separated) : g.outs.Separated :=
  h.defo.prod (h.mat3.prod h.state)

/-- Put input bounds into a scaled dual gauge. -/
private theorem combine {h : Gauge A} (d : ℝ) {x y : Inputs A}
    (hx : g.ins.B x p) (hy : h.ins.B y (p + d)) :
    (g.dual (h.shift d)).ins.B (both x y) p :=
  ⟨Gauge.dual_defo.mpr ⟨hx.1, hy.1⟩, Gauge.dual_mat3.mpr ⟨hx.2.1, hy.2.1⟩,
   Gauge.dual_vec.mpr ⟨hx.2.2.1, hy.2.2.1⟩, Gauge.dual_state.mpr ⟨hx.2.2.2, hy.2.2.2⟩⟩

/-- Extract the first variation. -/
private theorem extract {h : Gauge A} {d} {z : Outputs (Tgt A)}
    (hz : (g.dual (h.shift d)).outs.B z p) :
    h.outs.B (var z) (p + d) :=
  ⟨(Gauge.dual_defo.mp hz.1).2, (Gauge.dual_mat3.mp hz.2.1).2, (Gauge.dual_state.mp hz.2.2).2⟩

end Gauge

namespace FirstVariation

/-- A frozen pivot estimate. -/
def Coercive {A : Type} [CommRing A] [Algebra ℚ A] (c : Cell A) (F : Defo A) (v : Vec A)
    (h : Gauge A) (cost : ℝ) (Y : State A) :=
  ∀ ⦃r⦄, h.state.B (c.pivot F v Y) r → h.state.B Y (r + cost)

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]

/-- Assumptions for two gauges in one cell. -/
structure Admissible (c : Cell A) (g h : Gauge A) (p gap : ℝ) : Prop where
  ring : c.Good g p gap
  mod : c.ModuleGood g h p gap
  sep : 100 * p < gap

/-- Bounded inputs with no stress contribution. -/
structure Center (g : Gauge A) (x : Inputs A) (p : ℝ) : Prop where
  zero : x.2.1 = 0
  size : g.ins.B x p

omit [IsUltrametricDist A] [Algebra ℚ A] in
theorem Center.add {g : Gauge A} {x s : Inputs A} {p r}
    (hx : Center g x p) (hs : Center g s r) (hr : r ≤ p) :
    Center g (x + s) p :=
  ⟨by simp [hx.zero, hs.zero], hx.size.add (hs.size.mono hr)⟩

/-- Closeness of nominal inputs (launch and potential irrelevant). -/
structure Near (g : Gauge A) (a x : Inputs A) (r : ℝ) : Prop where
  F : g.defo.B (a - x).1 r
  S : g.mat3.B (a - x).2.1 r
  v : g.vec.B (a - x).2.2.2.1 r

/-- Throughput for a bootstrap step. -/
structure Response (h : Gauge A) (v : Inputs A) (z : Outputs A) (D η : ℝ) : Prop where
  emit : h.outs.B z (D + η)
  improve :
    h.defo.B v.1 (D - 4 * η) → h.mat3.B v.2.1 (D - 4 * η) → h.vec.B v.2.2.1 (D - 4 * η) →
    h.ins.B v (D - η)

namespace Admissible

variable {c : Cell A} {g h : Gauge A} {p gap : ℝ} (G : Admissible c g h p gap)
include G

theorem nn : 0 ≤ p := G.ring.nn

theorem normLike : h.NormLike := G.mod.equiv

private theorem dual (d) :
    c.dual.HasEstimates (g.dual (h.shift d)) p gap :=
  (G.ring.dual (G.mod.shift d)).estimates G.sep

variable {x s y : Inputs A} {r d : ℝ}

private theorem normalize (hy : h.ins.B y d) :
    h.ins.B y (p + d) :=
  hy.mono (le_add_of_nonneg_left G.nn)

variable [CompleteSpace A]

/-- Module gauge bound on the frozen linearization. -/
theorem bound (hx : Center g x p) (hy : h.ins.B y d) :
    h.outs.B (linear c x y) (100 * p + d) := by
  rw [linear_eq c hx.zero]
  exact Gauge.extract ((G.dual d).still_bound
    (Gauge.combine d hx.size (G.normalize hy)))

private theorem thaw {w : Inputs A} (hx : Center g x p) (hr : r ≤ p)
    (hw : g.ins.B (w - x) r) (hy : h.ins.B y d) :
    h.outs.B (var (frozen c.dual (both w y)) - linear c x y) (r + 100 * p + d) := by
  rw [linear_eq c hx.zero, ← var_sub]
  refine Gauge.extract ((G.dual d).still_lip
    (Gauge.combine d ((hw.mono hr).of_sub hx.size) (G.normalize hy))
    (Gauge.combine d hx.size (G.normalize hy)) ?_)
  have e : (both w y - both x y : Inputs (Tgt A)) = both (w - x) 0 :=
    stereo_ext (by simp) (by simp)
  rw [e]
  exact Gauge.combine d hw h.ins.zero

/-- Perturbing the nominal inputs. -/
theorem change_center (hx : Center g x p) (hs : Center g s r) (hr : r ≤ p)
    (hy : h.ins.B y d) :
    h.outs.B (linear c (x + s) y - linear c x y) (r + 100 * p + d) := by
  rw [linear_eq c (hx.add hs hr).zero]
  refine G.thaw hx hr ?_ hy
  simpa using hs.size

private theorem mixed {t : Inputs A}
    (hx : Center g x p) (hs : Center g s r) (hr : r ≤ p)
    (hy : h.ins.B y d) (zy : y.2.1 = 0) (ht : h.ins.B t (r + d)) :
    h.outs.B
      (linear c (x + s) (y + t) - linear c x y - square c x y s t)
      (r + r + 100 * p + d) := by
  have e : (both (x + s) (y + t) - both x y : Inputs (Tgt A)) = both s t :=
    stereo_ext (by simp) (by simp)
  rw [linear_eq c (hx.add hs hr).zero, linear_eq c hx.zero, square,
    ← var_sub, ← var_sub, ← e]
  refine Gauge.extract ((G.dual d).still_err hr ?_
    (Gauge.combine d hx.size (G.normalize hy)) ?_)
  · simp [hx.zero, zy]
  · rw [e]
    exact Gauge.combine d hs.size ht

/-- With zero nominal perturbation, the mixed term is the ordinary
linearization of the variation of that perturbation. This is algebraic;
we prove it by sending the module size to zero, since we already have the
second order estimate. -/
private theorem square_zero (hx : Center g x p) (zy : y.2.1 = 0) (t : Inputs A) :
    linear c x t = square c x y 0 t := by
  apply sub_eq_zero.mp
  apply Gauge.Separated.outs G.normLike.separated
  intro v
  obtain ⟨b, ht⟩ := Gauge.Full.ins G.normLike.full t
  obtain ⟨a, hy⟩ := Gauge.Full.ins G.normLike.full y
  obtain ⟨r, hr, r₁, r₂⟩ : ∃ r, r ≤ p ∧ r ≤ b - a ∧ r ≤ v - b - 100 * p :=
    ⟨_, min_le_left .., (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  have hs : Center g 0 r := ⟨rfl, g.ins.zero⟩
  have h₀ := G.mixed (d := b - r) hx hs hr (hy.mono (by tiny_linarith only [r₁])) zy
    (ht.mono (by tiny_linarith only))
  rw [add_zero, linear_add, add_sub_cancel_left] at h₀
  exact h₀.mono (by tiny_linarith only [r₂])

/-- The first-order change of the linearization itself, expressed by
a mixed term. It is convenient for the applications to write the latter
as a difference, for *arbitrary* `t`. -/
theorem mixed_err
    (hx : Center g x p) (hs : Center g s r) (hr : r ≤ p)
    (hy : h.ins.B y d) (zy : y.2.1 = 0) (t : Inputs A) :
    h.outs.B
      (linear c (x + s) y - linear c x y - (square c x y s t - linear c x t))
      (r + r + 100 * p + d) := by
  rw [G.square_zero hx zy t]
  have e : square c x y s t - square c x y 0 t = square c x y s 0 := by
    unfold square
    rw [← var_sub, ← linear_sub]
    have : (both s t - both 0 t : Inputs (Tgt A)) = both s 0 :=
      stereo_ext (by simp) (by simp)
    rw [this]
  rw [e]
  simpa only [add_zero] using G.mixed hx hs hr hy zy h.ins.zero

theorem mixed_bound
    (hx : Center g x p) (hs : Center g s r) (hr : r ≤ 0)
    (hy : h.ins.B y d) (zy : y.2.1 = 0) (t : Inputs A) :
    h.outs.B (square c x y s t - linear c x t) (r + 100 * p + d) := by
  have le := hr.trans G.nn
  apply Gauge.B.of_sub _ (G.change_center hx hs le hy)
  exact (G.mixed_err hx hs le hy zy t).symm.mono (by tiny_linarith only [hr])

variable {u : Inputs (Tgt A)}

/-- Comparison with the actual variation. -/
private theorem linearize_near (hx : Center g x p) (hr : r ≤ p) (hr' : -gap ≤ r)
    (hu : Near g (base u) x r) (hy : h.ins.B (var u) d) :
    h.outs.B (var (result c.dual u) - linear c x (var u)) (r + 100 * p + d) := by
  let a := base u
  let w : Inputs A := (a.1, a.2.1, x.2.2.1, a.2.2.2.1, x.2.2.2.2)
  have hw : g.ins.B (w - x) r := ⟨hu.F, hu.S, g.vec.refl, hu.v, g.refl⟩
  have e : var (result c.dual u) = var (result c.dual (both w (var u))) := by
    nth_rw 1 [← both_self u]
    exact var_result_cov c a.1 a.2.1 a.2.2.1 _ _ _ _ _
  rw [e]
  have aw := Gauge.combine d ((hw.mono hr).of_sub hx.size) (G.normalize hy)
  refine Gauge.B.trans ?_ (G.thaw hx hr hw hy)
  rw [← var_sub]
  exact Gauge.extract (((G.dual d).readout_gap aw).mono (by gcongr))

/-- One step of error improvement in one cell.

`u` is an actual input solving the residual equation. `y` is a trial variation
based at `x + s`, a center perturbed by a seed; the actual *nominal* variables
are very close to this base. `D` bounds input errors; `η` is the improvement.

Thus the outgoing errors are bounded by `D + η`.
And if incoming errors (deformation, stress, launch) are already sufficiently
small, all input errors improve to `D - η`. -/
theorem respond {M D η : ℝ}
    (fee : 100 * p ≤ η) (m₀ : 0 ≤ M) (gap_ok : M + 5 * η ≤ gap)
    (hx : Center g x p) (hs : Center g s (-4 * η))
    (hy : h.ins.B y (D + M))
    (near : Near g (base u) (x + s) (-M - 5 * η))
    (res : (var (result c.dual u)).2.2 = 0)
    (trial : h.state.B (linear c (x + s) y).2.2 (D - 4 * η))
    (inverse : Coercive c x.1 x.2.2.2.1 h p (var u - y).2.2.2)
    (hv : h.ins.B (var u - y) D) :
    Response h (var u - y)
      (var (result c.dual u) - linear c (x + s) y) D η := by
  let v := var u - y
  let z := var (result c.dual u) - linear c (x + s) y
  have nn := G.nn
  have le : -4 * η ≤ p := by tiny_linarith
  have cheap : D - 4 * η ≤ D - 3 * η := by tiny_linarith
  have lin : h.outs.B (z - linear c x v) (D - 3 * η) := by
    refine Gauge.B.trans ?_ ((G.change_center hx hs le hv).mono (by tiny_linarith))
    unfold z
    rw [linear_sub, sub_sub_sub_cancel_right]
    exact (G.linearize_near (hx.add hs le) (by tiny_linarith) (by tiny_linarith) near
      ((hv.mono (le_add_of_nonneg_right m₀)).of_sub hy)).mono (by tiny_linarith)
  constructor
  · exact (lin.mono (by tiny_linarith)).of_sub ((G.bound hx hv).mono (by tiny_linarith))
  intro dF dS dm
  have a : D - 4 * η ≤ D - η := by tiny_linarith
  refine ⟨dF.mono a, dS.mono a, dm.mono a, ?_⟩
  -- Remove residual of trial.
  have rz : h.state.B z.2.2 (D - 4 * η) :=
    (res.symm ▸ h.state.zero).sub trial
  have r := lin.2.2.symm.of_sub (rz.mono cheap)
  -- Remove incoming errors; then this is precisely the frozen pivot.
  let t : Inputs A := (v.1, v.2.1, v.2.2.1, 0)
  have ht : h.ins.B t (D - 4 * η) := ⟨dF, dS, dm, h.state.zero⟩
  refine (inverse (r := D - 3 * η) ?_).mono (by tiny_linarith)
  change h.state.B (linear c x (0, 0, 0, v.2.2.2)).2.2 _
  rw [← show v - t = (0, 0, 0, v.2.2.2) by simp [t, Prod.ext_iff], linear_sub]
  exact r.sub ((G.bound hx ht).2.2.mono (by tiny_linarith))

end Admissible

end FirstVariation

/-!
## Paying for the potential

The angular homotopy suffices to get the potential estimate
in frozen computations, in particular in a pivot estimate testing
the velocity.
-/

namespace DifferentialLayer.Cell.FastHom

variable {A : Type} [CommRing A] {c : Cell A} {h : Gauge A} {r q : ℝ}

/-- Changing just the potential entry. -/
private theorem pack_swap (l : c.Laws) (m v d a) :
    c.frozen.pack m v d a - c.frozen.pack m v d 0 = (-DifferentialLayer.grad c.b a, c.avg a) := by
  rw [Cell.pack, Cell.pack, grad_zero, sub_zero, map_zero, add_zero]
  refine Prod.ext ?_ (add_sub_cancel_left ..)
  dsimp only [Prod.fst_sub]
  rw [add_sub_add_left_eq_sub]
  funext i
  change c.osc (_ - c.b i a) - c.osc _ = -c.b i a
  rw [Cell.osc_sub, sub_right_comm, sub_self, zero_sub, Cell.osc, l.avg_b, sub_zero]

/-- Recover potential from packed residual. -/
theorem potential (f : c.FastHom h q) (l : c.Laws) (nn : 0 ≤ q)
    {m v d a} (fee : h.state.B (c.frozen.pack m v d 0) r)
    (res : h.state.B (c.frozen.pack m v d a) r) :
    h.B a (r + q) := by
  have low := res.sub fee
  rw [pack_swap l] at low
  obtain ⟨R, cost, _, comm, e⟩ := f
  apply Gauge.B.of_sub _ (low.2.mono (le_add_of_nonneg_right nn))
  change h.B (c.osc a) _
  rw [← e a]
  refine h.sum_bound (fun i _ => ?_)
  rw [← comm i i a]
  refine cost i ?_
  rw [← neg_neg (c.b i a)]
  exact (low.1 i).neg

end DifferentialLayer.Cell.FastHom

namespace FirstVariation

/-- A frozen estimate on velocity (before recovering the potential). -/
def Velocity {A : Type} [CommRing A] [Algebra ℚ A]
    (c : Cell A) (F v) (h : Gauge A) (cost) (Y : State A) :=
  ∀ r, h.state.B (c.pivot F v Y) r → h.vec.B Y.1 (r + cost)

namespace Admissible

variable {A : Type} [NormedCommRing A] [Algebra ℚ A] [IsUltrametricDist A]
  [CompleteSpace A]
variable {c : Cell A} {g h : Gauge A} {u gap q : ℝ}

theorem coercive (G : Admissible c g h u gap)
    (f : c.FastHom h q) (nn : 0 ≤ q)
    {F v} (frame : g.defo.B F u) (vel : g.vec.B v u)
    {Y : State A} {cost fee}
    (velocity : Velocity c F v h cost Y)
    (cost0 : 0 ≤ cost) (le : 100 * u + cost + q ≤ fee) :
    Coercive c F v h fee Y := by
  intro r res
  have low := velocity _ res
  refine ⟨low.mono (by tiny_linarith only [le, G.nn, nn]), ?_⟩
  have center : Center g (F, 0, 0, v, 0) u :=
    ⟨rfl, frame, Gauge.zero _, Gauge.zero _, vel, Gauge.zero _⟩
  have input : h.ins.B (0, 0, 0, Y.1, 0) (r + cost) :=
    ⟨Gauge.zero _, Gauge.zero _, Gauge.zero _, low, Gauge.zero _⟩
  exact (DifferentialLayer.Cell.FastHom.potential f G.ring.toLaws nn (G.bound center input).2.2
    (res.mono (by tiny_linarith only [cost0, G.nn]))).mono (by tiny_linarith only [le])

end Admissible

-- Avoid expensive reductions when applying the estimates to concrete cells.
attribute [irreducible] linear

end FirstVariation
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
