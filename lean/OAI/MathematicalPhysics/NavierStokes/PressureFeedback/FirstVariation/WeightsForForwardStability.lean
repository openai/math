module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Port
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Waves
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindowAndAmplitudeBounds
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Weights for forward stability

Paper III RF. Budgets are exponents; weights, also exponents, are
offsets to what we allow. A larger weight means a weaker test. In
the logarithmic language, our wavelength is `-k` and the gain
through the final pair is `gain`.

* `mean` pays for the late scale of the variation returning from
  the final pair: in stress variables the conversion from physical
  size is `2*k`. By adding small buffers that vary with the layer
  we can make transmission to **both** neighboring layers cheap.
* `window` at the pair uses `mean` for the **average in probe**,
  and handles the entire oscillatory part with the single growing
  weight `tau + ... + rise`.
* The nominal variables use the same probe decomposition, but with
  zero weight for the mean, and no growth. The weights must be
  chosen carefully so that the variations behave like a normed
  module over this ring (see `window_good`).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FirstVariation

open Analysis.AsymptoticField Expo DifferentialLayer SymbolAlgebra

section
variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {D : Dom I}

abbrev plain (D : Dom I) := Gauge.norm (A D)

theorem amp_product {w : Rise} : Gauge.Product (plain D) (A.amp w) (A.amp w) :=
  ⟨fun _ _ _ _ ha hb => Gauge.B.amp_mul_left hb ha⟩

theorem plain_product : Gauge.Product (plain D) (plain D) (plain D) := by
  simpa only [A.amp_zero] using (amp_product (D := D) (w := 0))

theorem smul_ins {r s : ℝ} {w : Rise} {a : A D} {x : LayerSplice.Inputs (A D)} (ha : (plain D).B a r)
    (hx : (A.amp w).ins.B x s) :
    (A.amp w).ins.B (a • x) (r + s) :=
  let p := amp_product (D := D) (w := w)
  ⟨p.smul_defo ha hx.1, p.smul_mat3 ha hx.2.1,
   p.smul_vec ha hx.2.2.1, p.smul_state ha hx.2.2.2⟩

end

abbrev J : ℕ := 16
abbrev Ang := Fin 19
abbrev probe : Ang := 18
abbrev Layer := Fin (J + 1)

section
variable [p : Params]

abbrev solverGap := p.B 824

def k (i : Layer) : ℝ := Wtop + i.val * Wgap

abbrev last : Layer := Fin.last J

/-- Log seed amplitude. -/
abbrev tau : ℝ := k last - gain / 2

/-- Gain in bootstrap step. -/
abbrev margin := p.B 815

/-- Accuracy targeted (in final gauges). -/
abbrev target := p.B 817

/-- Early level buffers grow in the direction of increasing frequency. -/
def buffer (i : Layer) : ℝ := 10 * margin + i.val * (10 * margin)

/-- Standard probe weight for nominal variables. -/
abbrev seam := tau + 5 * margin

abbrev pad := tau + 1000 * margin

/-- Alternative pricing: use this fictitious constant growth,
so every window has equal mean and oscillation prices. -/
abbrev flat := buffer last - pad

theorem spacing [Separated p] (i : Layer) :
    Wtop ≤ k i ∧ k i ≤ Wmax ∧ 10 * margin ≤ buffer i ∧ buffer i ≤ 500 * margin := by
  have hi : (i.val : ℝ) ≤ 40 := by
    exact_mod_cast le_trans i.isLt.le (by decide : J + 1 ≤ 40)
  have h (x : ℝ) (hx : 0 ≤ x) : 0 ≤ i.val * x ∧ i.val * x ≤ 40 * x :=
    ⟨by positivity, mul_le_mul_of_nonneg_right hi hx⟩
  simp only [k, buffer]
  obtain ⟨a, b⟩ := h Wgap (by lintrop [])
  obtain ⟨c, d⟩ := h (10 * margin) (by lintrop [])
  refine ⟨by lintrop [a], by lintrop [b], by lintrop [c], by lintrop [d]⟩

theorem next (i : Fin J) :
    k i.succ = k i.castSucc + Wgap ∧
    buffer i.succ = buffer i.castSucc + 10 * margin := by
  simp [k, buffer, add_mul, add_assoc]

theorem flat_bounds [Separated p] : 0 ≤ flat ∧ flat ≤ gain / 2 :=
  ⟨by lintrop [spacing last], by lintrop [spacing last]⟩

theorem seam_nonpos [Separated p] : seam ≤ 0 := by lintrop [spacing last]

variable [Scale] {D : Dom Ang}

/-- Context for comparison. We use only the quantitative placement
of the levels and the bounds and causality of the growth exponent,
not its specific profile. -/
structure Arena (D : Dom Ang) where
  stack : DifferentialLayer.Stack (A D) J
  rise : Rise
  wall : ℝ
  regime : wall = seam ∨ (wall = 0 ∧ rise = fun _ _ => flat)
  good : A.GoodWeight D rise
  range : ∀ x ∈ D.W, ∀ t ∈ D.U, 0 ≤ rise t x ∧ rise t x ≤ gain
  wave (i : Layer) : stack.ell i.castSucc = A.const (cpowN (-k i))
  freq (i : Layer) : stack.ei i.castSucc = A.const ((cpowN (-k i))⁻¹)
  solid {r} : r ≤ 0 → stack.Good (A.probe probe r) fee solverGap
  moduleGood {W : A.Window} {r} (h : W.Good D r) (i) :
    (stack.cell i).ModuleGood (A.probe probe r) (W.gauge probe) fee solverGap
  final_avg (x) : (stack.cell last).avg x = (stack.cell last).avg (A.avg probe x)
  avg_quiet (x) : A.Indep probe ((stack.cell last).avg x)
  quiet : (stack.cell last).Inv1 (A.Indep probe)

namespace Arena

variable (H : Arena D)

abbrev tight := A.probe (D := D) probe H.wall

def mean (i : Layer) : Rise :=
  fun t x => if H.rise t x ≤ gain / 2 then buffer i else 2 * k i + 2000 * margin - buffer i

/-- Extra intermediate weight used for second-order remainders.
It needs to lie between the early and late weights in various senses;
it's a convenient way to capture the gain in mixed terms even through
the transition. -/
def half : Rise :=
  fun t x => H.rise t x / 2 + (if H.rise t x ≤ gain / 2 then 0 else blank / 4)

def window (i : Layer) : A.Window where
  mean := H.mean i
  osc := if i = last then fun t x => H.rise t x + pad else H.mean i

/-- The gauge for variations on layer i. -/
abbrev meter (i : Layer) := (H.window i).gauge (D := D) probe

abbrev low (i : Layer) := A.amp (D := D) (H.mean i)

variable [Separated p]

theorem mean_good (i : Layer) : A.GoodWeight D (H.mean i) :=
  H.good.comp (jump (by lintrop [spacing i]))

theorem half_good : A.GoodWeight D H.half :=
  H.good.comp (f := fun r => r / 2 + (if r ≤ gain / 2 then 0 else blank / 4))
    (fun _ _ h => add_le_add (by gcongr) (jump (by lintrop []) h))

omit [Separated p] in
theorem meter_eq {i : Layer} (hi : i ≠ last) : H.meter i = H.low i := by
  unfold meter low window
  rw [ite_eq_right hi, A.amp_eq_gauge _ probe]

end Arena

/-- Exponent inequalities for our weights, by cases early/late.
Arguments: the arena, then any needed extra linear hypotheses.
On goals universally quantified over t, ht, x, hx.
Includes the bounds on the rise.
Unfolds `window` for the final layer or for the mean. -/
scoped macro "rf_rates " ar:term:max " [" hs:term,* "]" : tactic =>
  `(tactic|
    (intro t ht x hx
     have bounds := Arena.range $ar x hx t ht
     by_cases h : Arena.rise $ar t x ≤ gain / 2 <;>
       (try simp only [Arena.window, last, ↓reduceIte, Arena.mean,
         Arena.half, after, h, Pi.zero_apply]) <;>
       (try replace h := lt_of_not_ge h) <;>
       lintrop [bounds, h, $hs,*]))

variable [Separated p]

namespace Arena

variable (H : Arena D)

theorem wall_edges : seam ≤ H.wall ∧ H.wall ≤ 0 := by
  rcases H.regime with h | ⟨h, _⟩ <;> rw [h] <;> simp [seam_nonpos]

theorem window_good (i : Layer) : (H.window i).Good D H.wall := by
  by_cases hi : i = last
  · subst i
    rcases H.regime with h | ⟨h, flat⟩
    · rw [h]
      refine ⟨H.mean_good last, ?_, ?_, ?_⟩
      · unfold window
        rw [ite_eq_left rfl]
        exact H.good.comp (monotone_id.add_const _)
      · rf_rates H [spacing last]
      · rf_rates H [spacing last]
    · have e : (fun t x => H.rise t x + pad) = H.mean last := by
        unfold mean
        rw [flat]
        funext t x
        exact (sub_add_cancel _ _).trans (ite_eq_left flat_bounds.2).symm
      rw [h, window, ite_eq_left rfl, e]
      exact (H.mean_good last).window le_rfl
  · unfold window
    rw [ite_eq_right hi]
    exact (H.mean_good i).window H.wall_edges.2

theorem stack_good : H.stack.Good H.tight fee solverGap :=
  H.solid H.wall_edges.2

theorem meter_ok (i : Layer) :
    Admissible (H.stack.cell i) H.tight (H.meter i) fee solverGap where
  ring := H.stack_good.cell i
  mod := H.moduleGood (H.window_good i) i
  sep := by lintrop []

theorem amp_ok (i : Layer) {w} (hw : A.GoodWeight D w) :
    Admissible (H.stack.cell i) (plain D) (A.amp w) fee solverGap := by
  unfold plain
  rw [← A.probe_zero probe, A.amp_eq_gauge w probe]
  exact ⟨(H.solid le_rfl).cell i, H.moduleGood (hw.window le_rfl) i, by lintrop []⟩

theorem plain_ok (i : Layer) :
    Admissible (H.stack.cell i) (plain D) (plain D) fee solverGap := by
  simpa only [A.amp_zero] using
    (H.amp_ok i (w := 0) (A.goodWeight_const ..))

end Arena

end

/-! ## Moving estimates between weights -/

variable [Scale] {D : Dom Ang} {g h : Gauge (A D)} {r s : ℝ}

/-- Carry bounds from one gauge to another. -/
def Carry (g : Gauge (A D)) (r : ℝ) (h : Gauge (A D)) (s : ℝ) :=
  ∀ ⦃x⦄, g.B x r → h.B x s

section
variable (f : Carry g r h s)
include f

theorem Carry.vec {x} (hx : g.vec.B x r) : h.vec.B x s :=
  fun i => f (hx i)

theorem Carry.state {x} (hx : g.state.B x r) : h.state.B x s :=
  ⟨f.vec hx.1, f hx.2⟩

theorem Carry.mat {x} (hx : g.mat3.B x r) : h.mat3.B x s :=
  fun i => f.vec (hx i)

theorem Carry.defo {x} (hx : g.defo.B x r) : h.defo.B x s :=
  ⟨f.mat hx.1, f.mat hx.2⟩

theorem Carry.ins {x} (hx : g.ins.B x r) : h.ins.B x s :=
  ⟨f.defo hx.1, f.mat hx.2.1, f.vec hx.2.2.1, f.state hx.2.2.2⟩

omit f

/-- Carry with an extra requirement; especially crossing between
window gauges and ordinary weights on quantities quiet for probe. -/
def CarryOn (P : A D → Prop) (g : Gauge (A D)) (r : ℝ) (h : Gauge (A D)) (s : ℝ) :=
  ∀ ⦃x⦄, g.B x r → P x → h.B x s

variable {P : A D → Prop} (k : CarryOn P g r h s)
include k

theorem CarryOn.vec {x} (hx : g.vec.B x r) (px : DifferentialLayer.VPred P x) : h.vec.B x s :=
  fun i => k (hx i) (px i)

theorem CarryOn.state {x} (hx : g.state.B x r) (px : DifferentialLayer.SPred P x) : h.state.B x s :=
  ⟨k.vec hx.1 px.1, k hx.2 px.2⟩

theorem CarryOn.mat {x} (hx : g.mat3.B x r) (px : DifferentialLayer.MPred P x) : h.mat3.B x s :=
  fun i => k.vec (hx i) (px i)

theorem CarryOn.defo {x} (hx : g.defo.B x r) (px : DifferentialLayer.DPred P x) : h.defo.B x s :=
  ⟨k.mat hx.1 px.1, k.mat hx.2 px.2⟩

end

variable {w v : Rise} {W : A.Window}

/-- Moving an amplitude bound by a pointwise exponent inequality. -/
theorem slide
    (le : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w t x ≤ s + v t x) :
    Carry (A.amp (D := D) w) r (A.amp v) s :=
  fun _ h => Gauge.B.amp_change h le

theorem enter
    (le : ∀ t ∈ D.U, ∀ x ∈ D.W, r ≤ s + w t x) :
    Carry (plain D) r (A.amp w) s :=
  fun _ h => A.amp_of_norm h le

theorem leave
    (le : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w t x ≤ s) :
    Carry (A.amp w) r (plain D) s :=
  fun _ h => Gauge.B.amp_to_norm h le

theorem enter_window
    (lm : ∀ t ∈ D.U, ∀ x ∈ D.W, r ≤ s + W.mean t x)
    (lo : ∀ t ∈ D.U, ∀ x ∈ D.W, r ≤ s + W.osc t x) :
    Carry (plain D) r (W.gauge probe) s :=
  fun _ h => Gauge.B.window_of_amp (enter lm h) (enter lo h)

theorem slide_window
    (lm : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w t x ≤ s + W.mean t x)
    (lo : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w t x ≤ s + W.osc t x) :
    Carry (A.amp (D := D) w) r (W.gauge probe) s :=
  fun _ h => Gauge.B.window_of_amp (slide lm h) (slide lo h)

theorem enter_quiet :
    CarryOn (A.Indep probe) (A.amp (D := D) W.mean) r (W.gauge probe) r := by
  intro x hx q
  rw [A.window_iff, A.osc_eq, q, sub_self]
  exact ⟨hx, Gauge.zero _⟩

theorem leave_quiet :
    CarryOn (A.Indep probe) (W.gauge (D := D) probe) r (A.amp W.mean) r := by
  intro x hx q
  rw [← q]
  exact (A.window_iff.mp hx).1

/-! ## Wavelength scales -/

namespace Arena

variable [p : Params] (H : Arena D)

/-- Multiply physical stress (or late return variable) by this to
convert to layer units. -/
abbrev scale (i : Layer) := H.stack.ei i.castSucc ^ 2

theorem scale_bound (i : Layer) :
    (plain D).B (H.scale i) (2 * k i) := by
  rw [scale, sq, two_mul]
  have e : (plain D).B (H.stack.ei i.castSucc) (k i) := by
    change ‖H.stack.ei i.castSucc‖ ≤ Real.exp (k i)
    rw [H.freq, A.norm_const, norm_inv, norm_cpowN, Real.exp_neg, inv_inv]
  exact plain_product.mul e e

theorem ell_bound (i : Layer) :
    (plain D).B (H.stack.ell i.castSucc ^ 2) (-(2 * k i)) := by
  have e : (plain D).B (H.stack.ell i.castSucc) (-k i) := by
    change ‖H.stack.ell i.castSucc‖ ≤ Real.exp (-k i)
    rw [H.wave, A.norm_const, norm_cpowN]
  rw [sq, two_mul, neg_add_rev]
  exact plain_product.mul e e

variable [Separated p]

theorem cancel_scale (i : Layer) :
    H.stack.ell i.castSucc ^ 2 * H.scale i = 1 := by
  rw [scale, ← mul_pow, H.stack_good.inv, one_pow]

theorem linear_scale (i : Layer) (x y : LayerSplice.Inputs (A D)) :
    linear (H.stack.cell i) x (H.scale i • y) =
      H.scale i • linear (H.stack.cell i) x y := by
  have G := H.stack_good
  have cst : H.stack.Const (H.scale i) := Stack.Structure.const_pow G.toStructure (G.ei i.castSucc) 2
  have t : (H.stack.cell i).dt (H.scale i) = 0 := by rw [G.dt]; exact cst.dt
  exact linear_smul (G.laws i) (Stack.Structure.const_slow G.toStructure i cst) t _ _

end Arena

/-! ## Price of seed -/

/-- Insert the seed at just the final layer, to perturb the nominal center. -/
def seedAt (b : Stack.Seed (A D)) (i : Layer) : LayerSplice.Inputs (A D) :=
  (0, 0, b.only i)

variable {b : Stack.Seed (A D)}

theorem seedAt_last :
    seedAt b last = (0, 0, b.cov, b.state) := by
  simp [seedAt, last, Stack.Seed.only]

theorem seedAt_zero {i : Layer} (hi : i ≠ last) : seedAt b i = 0 := by
  unfold seedAt Stack.Seed.only
  rw [ite_eq_right hi]
  rfl

variable [p : Params] (seed : SeedOK (k last) b)
include seed

theorem SeedOK.plain (i : Layer) : Center (plain D) (seedAt b i) (tau + fee) := by
  by_cases hi : i = last
  · rw [hi, seedAt_last]
    exact ⟨rfl, Gauge.zero _, Gauge.zero _, seed.m_le, seed.X_le⟩
  rw [seedAt_zero hi]
  exact ⟨rfl, Gauge.zero _⟩

theorem SeedOK.tight [Separated p] (H : Arena D) (i : Layer) :
    Center H.tight (seedAt b i) (-4 * margin) :=
  let le : tau + fee ≤ -4 * margin + H.wall := by lintrop [H.wall_edges]
  ⟨rfl, Carry.ins (fun _ h => A.probe_of_norm (h.mono le) H.wall_edges.2) (seed.plain i).size⟩

end PressureFeedback.FirstVariation

end

end OAI.MathematicalPhysics.NavierStokes
