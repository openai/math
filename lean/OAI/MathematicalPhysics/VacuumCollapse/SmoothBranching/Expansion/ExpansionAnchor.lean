module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The pin detuning test at an approximate metric

For the route around the neutral source (Ai2.2); also used for the crease
construction. See `Detunes` for the test, `Anchored` for the timelike path,
`Arcs` for the stronger conclusion used in the crease case.

## Manuscript correspondence

Here is the relation of `PinGap` to the ticket choices in Ai1, Ib1 and
to permissible choice of approximate metric; it also describes the
motivation for the shape/scaling/quantifiers of any assumption of
`Detunes`.

* `g₀` is the normalized limiting station metric in E (expansion
  time); `pin t` is the spatial position of the pin at time t. Thus
  with K a fixed closed annulus around the pin (or the whole E annulus)
  and P the period, the station-level conditions `pos` through
  `null` come from the geometry and regularity of the limiting station
  and pin.
* Take `d i` to be the detuning in Ib1 (positive comparable to
  1/year-index) of the ticket for cycle `i.2` of launch `i.1`.
  In artificial future periods if used, freeze tickets at the terminal
  one. As year-index tends to infinity on `deep`, this gives `small`.
* In the Hb3.1 bridge chart of that ticket with both side variables
  zero, take the path on the ticket null ray starting with longitudinal
  coordinate 0. Use its spatial position on `[0,P]` (naturally
  defined on a neighborhood by the same flow) for `p i`. This gives
  `cd`; convergence to the limiting pin in C¹, hence `tends`,
  follows from the regularity/convergence of tickets, bridge charts
  and null ODE. The scaling in `almost` follows if the normalized
  approximate metric tracks the cycle ticket in C⁰ through the whole
  cycle with o(d) error, since the ray tangents are bounded and exactly
  null on the tickets. Such accuracy suffices even for `slack` if
  δ = o(d). In particular errors polynomially small in wavelength as
  in Ai2 are more than adequate for both bounds.
* Write `Xᵢ(a)` for spatial position at the *start* of the cycle with
  longitudinal coordinate a (and side variables still zero). By Hb3.1
  we have `p i P = Xᵢ(d i)`. Since Xᵢ converges in C¹ to its limiting
  version X,
  `Xᵢ(d i) = Xᵢ(0) + d i • X'(0) + o(d i)`.
  By the negligible differences between consecutive tickets, including
  chart quantities (Ib1.2), Xᵢ(0) differs from the next cycle's value by
  `o(d i)`. Thus take `w = -X'(0)` in `gap`. The chart coorientation
  convention of Ib1.1 gives `gain`.

`AnchorAPI.arcs` uses a displacement lemma from crease construction to
exploit this displacement with favorable pairing, and obtain joined
timelike paths for the actual metric. In Ai2 this timelike anchor allows
the null graph construction to run without having to first locate the
actual generator near the pin.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion

set_option autoImplicit false

noncomputable section
open Filter Set Topology
open scoped Matrix.Norms.Elementwise

/-- Timelike anchor path near the pin; right derivative to allow seams.
`g` is the actual metric family, typically in normalized variables. -/
def Anchored (g : ℕ → V 4 → Mat 4 4) (pin : ℝ → V 3) : Prop :=
  ∃ a : ℕ → ℝ → V 3, Tendsto (fun it => dist (a it.1 it.2) (pin it.2)) deepTime (𝓝 0) ∧
    ∀ᶠ i in atTop, Continuous (a i) ∧ ∀ t, ∃ v, HasDerivWithinAt (a i) v (Ici t) t ∧
      bil (g i (tx t (a i t))) (tx 1 v) (tx 1 v) < 0

/-- Stronger conclusion: one timelike arc per cycle, joined at seams. -/
structure ArcFamily (P : ℝ) (K : Set (V 3)) (pin : ℝ → V 3) (g : ℕ → V 4 → Mat 4 4)
    (q : ℕ × ℤ → ℝ → V 3) : Prop where
  pos : 0 < P
  periodic_pin : Function.Periodic pin P
  close : ∀ ε > 0, ∀ᶠ i in deep, ∀ t ∈ Icc 0 P, dist (q i t) (pin t) < ε
  good : ∀ᶠ n in atTop, ∀ k, q (n, k) P = q (n, k + 1) 0 ∧ ∀ t ∈ Icc 0 P,
    ContDiffAt ℝ 1 (q (n, k)) t ∧ q (n, k) t ∈ interior K ∧
      bil (g n (tx (k * P + t) (q (n, k) t))) (tx 1 (deriv (q (n, k)) t))
        (tx 1 (deriv (q (n, k)) t)) < 0

def Arcs (P : ℝ) (K : Set (V 3)) (pin : ℝ → V 3) (g : ℕ → V 4 → Mat 4 4) : Prop :=
  ∃ q, ArcFamily P K pin g q

namespace Anchor

/-- Velocity lift to spacetime. -/
def vel (p : ℝ → V 3) (t : ℝ) : V 4 := tx 1 (deriv p t)

/-- Each path is very nearly null, and returns to the next starting point
with a longitudinal surplus in the pairing with the tangent. -/
structure PinGap (P : ℝ) (K : Set (V 3)) (g₀ : V 4 → Mat 4 4) (pin : ℝ → V 3)
    (proto : ℕ → V 4 → Mat 4 4) (δ : ℕ → ℝ → ℝ)
    (p : ℕ × ℤ → ℝ → V 3) (d : ℕ × ℤ → ℝ) (w : V 3) : Prop where
  pos : 0 < P
  cd_pin : ContDiff ℝ 1 pin
  periodic_pin : Function.Periodic pin P
  loc : ∀ t ∈ Icc 0 P, pin t ∈ interior K
  lorentz : ∀ t ∈ Icc 0 P, Lorentz (g₀ (tx t (pin t)))
  null : ∀ t ∈ Icc 0 P, bil (g₀ (tx t (pin t))) (vel pin t) (vel pin t) = 0
  small : Tendsto d deep (𝓝[>] 0)
  cd : ∀ᶠ i in deep, ∀ t ∈ Icc 0 P, ContDiffAt ℝ 1 (p i) t
  tends : ∀ t ∈ Icc 0 P, Tendsto (fun z => (p z.1 z.2, deriv (p z.1) z.2))
    (deep ×ˢ 𝓝[Icc 0 P] t) (𝓝 (pin t, deriv pin t))
  almost : ∀ t ∈ Icc 0 P, Tendsto (fun z =>
    bil (proto z.1.1 (tx (z.1.2 * P + z.2) (p z.1 z.2))) (vel (p z.1) z.2) (vel (p z.1) z.2)
      / d z.1) (deep ×ˢ 𝓝[Icc 0 P] t) (𝓝 0)
  slack : ∀ t ∈ Icc 0 P, Tendsto (fun z => δ z.1.1 (z.1.2 * P + z.2) / d z.1)
    (deep ×ˢ 𝓝[Icc 0 P] t) (𝓝 0)
  gap : Tendsto (fun i => (d i)⁻¹ • (p (i.1, i.2 + 1) 0 - p i P)) deep (𝓝 w)
  gain : bil (g₀ (tx P (pin P))) (vel pin P) (tx 0 w) < 0

end Anchor

/-- Pin detuning test. See `Anchor.PinGap`. -/
def Detunes (P : ℝ) (K : Set (V 3)) (g₀ : V 4 → Mat 4 4) (pin : ℝ → V 3)
    (proto : ℕ → V 4 → Mat 4 4) (δ : ℕ → ℝ → ℝ) : Prop :=
  ∃ p d w, Anchor.PinGap P K g₀ pin proto δ p d w

class AnchorAPI : Prop where
  arcs {P : ℝ} {K : Set (V 3)} {g₀ : V 4 → Mat 4 4} {pin : ℝ → V 3}
    {proto : ℕ → V 4 → Mat 4 4} {δ : ℕ → ℝ → ℝ}
    (hd : Detunes P K g₀ pin proto δ)
    (g : ℕ → V 4 → Mat 4 4)
    (ht : ∀ t ∈ Icc 0 P, TendsCAt 1 deep
      (fun i y => g i.1 (tx (i.2 * P + y 0) (sp y))) g₀ (tx t (pin t)))
    (he : ∀ᶠ i in deepTime, ∀ x ∈ K,
      ‖g i.1 (tx i.2 x) - proto i.1 (tx i.2 x)‖ ≤ δ i.1 i.2) :
    Arcs P K pin g

namespace Detunes
export AnchorAPI (arcs)
end Detunes

theorem Arcs.anchored {P : ℝ} {K : Set (V 3)} {pin : ℝ → V 3} {g : ℕ → V 4 → Mat 4 4}
    (h : Arcs P K pin g) : Anchored g pin := by
  obtain ⟨q, hq⟩ := h
  refine ⟨fun n => cycleGlue P (fun k => q (n, k)), ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply (eventually_deepTime_Ico hq.pos).mpr
    filter_upwards [hq.close ε hε] with i hi
    intro t ht
    rw [cycleGlue_mul_add _ _ ht, dist_zero_right, Real.norm_of_nonneg dist_nonneg,
      add_comm, hq.periodic_pin.int_mul i.2]
    exact hi t (Ico_subset_Icc_self ht)
  filter_upwards [hq.good] with n hn
  refine ⟨continuous_cycleGlue hq.pos (fun k t ht =>
    ((hn k).2 t ht).1.continuousAt.continuousWithinAt) (fun k => (hn k).1), fun t => ?_⟩
  have hd := (hn (cycle P t)).2 _ (Ico_subset_Icc_self (phase_mem hq.pos t))
  rw [cycle_add_phase] at hd
  refine ⟨_, ?_, hd.2.2⟩
  have ha := (hd.1.differentiableAt one_ne_zero).hasDerivAt
  refine HasDerivWithinAt.congr_of_eventuallyEq ?_ (cycleGlue_right hq.pos _ t) rfl
  exact (ha.comp_sub_const t _).hasDerivWithinAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion
