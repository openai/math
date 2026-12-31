module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Milieu fronts (EOpt.2)

The common construction of straight fronts in the tail cases:
mild sectors (short and long crossings) and narrow arcs.
From a tail site with some domain tests we will produce a
successful request with controlled output.

This file has the interface and some shared arithmetic in
good climates. `RoadAPI` has the result (`writings`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open Function Set Filter Topology Gauge Wedge
open Ep (K rates rimWidth)
open scoped Accelerate

variable [Epoch]

/-- Useful estimates on a few parameters (for the raw front construction). -/
class Climate : Prop where
  κ : 0 < rates.κ
  weights (i) : 0 < αs rates i ∧ αs rates i ≤ 0.01
  rim_large (x : ℝ) : Ev (x ≤ rimWidth)
  rim : K.Mag 0 rimWidth
  shade : K.g.Dom Ep.shutter⁻¹ (light .interior)

abbrev Tiny {E : Type} [Norm E] (x : ℋ E) : Prop :=
  ¬ordinary.Dom (1 : ℋ ℝ) ‖x‖

/-! ## Dusk estimates -/

section
open scoped Dominance Price
variable {j : Task} {a s t : ℋ ℝ}

omit [Epoch] in
theorem deep_tiny {w d : ℋ ℝ} (h : Deep w d) : Tiny d :=
  cv_zero_iff.mp (by simpa using h 0)

omit [Epoch] in
theorem deep_pow {w d : ℋ ℝ} (h : Deep w d) (hd : Ev (0 < d)) {u : ℝ} (hu : 0 < u) :
    Tiny (d ^ u * w) := by
  obtain ⟨n, hn⟩ := exists_nat_gt u⁻¹
  have hp : 1 < n * u := by price
  have hz : Tiny ((d ^ u * w)^n) := by
    dominance only [hd, hp, deep_tiny h, cv_zero_iff.mp (h n)]
  dominance only [hz]

theorem d_pos (j : Task) (a t : ℋ ℝ) : Ev (0 < j.d a t) := by
  evt []
  unfold Task.d
  split
  · exact Real.exp_pos _
  · exact zero_lt_one

theorem d_comparable (j : Task) (a : ℋ ℝ) (h : ordinary.Dom (s - t) 1) :
    ordinary.Dom (j.d a s) (j.d a t) := by
  obtain ⟨y, hy⟩ := h.exists_cv
  have he : ordinary.Dom (Real.exp (rates.κ * (s - t))) 1 :=
    Cv.dom ((tendsto_const_nhds (x := rates.κ)).mul hy).rexp
  unfold Task.d
  split
  · have heq : Ev (depth rates a s = Real.exp (rates.κ * (s - t)) * depth rates a t) := by
      evt []
      unfold depth
      rw [← Real.exp_add]
      ring_nf
    dominance only [heq, he]
  · exact .refl

variable [Climate]

theorem width_ge (j : Task) : Ev (1 ≤ j.N) := by
  unfold Task.N
  split
  · exact Climate.rim_large 1
  · exact .all le_rfl

theorem width_mag (j : Task) : K.Mag 0 j.N := by
  unfold Task.N
  split
  · exact Climate.rim
  · dominance only

theorem d_mono (j : Task) (a : ℋ ℝ) (h : Ev (s ≤ t)) :
    ordinary.Dom (j.d a s) (j.d a t) := by
  unfold Task.d
  split
  · apply Dom.of_le
    unfold depth
    evt [h]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h a) Climate.κ.le)).trans
      (le_abs_self _)
  · exact .refl

/-- The time is deep in the tail, but the inverse depth is still paid
by our coarse fee. -/
structure Dusk (j : Task) (a t : ℋ ℝ) : Prop where
  tail : j.tail
  deep : Deep j.N (j.d a t)
  depth : K.g.Dom (j.d a t)⁻¹ j.heavy

omit [Climate] in
theorem Dusk.small (h : Dusk j a t) : Ev (0 < j.d a t) ∧ Tiny (j.d a t) :=
  ⟨d_pos .., deep_tiny h.deep⟩

theorem ti_pos (j : Task) (a t : ℋ ℝ) (i) : Ev (0 < j.ti a t i) := by
  evt [d_pos j a t, width_ge j] with hp h
  unfold Task.ti
  split
  · positivity
  · exact zero_lt_one

theorem ti_order (i) (h : ordinary.Dom (j.d a s) (j.d a t)) :
    ordinary.Dom (j.ti a s i) (j.ti a t i) := by
  unfold Task.ti
  split
  · dominance only [d_pos j a s, d_pos j a t, h, Climate.weights i]
  · exact .refl

theorem Dusk.ti (h : Dusk j a t) (i) :
    ordinary.Dom (j.ti a t i) (j.d a t ^ (0.48 : ℝ)) ∧
    ordinary.Dom (j.d a t ^ (0.5 : ℝ)) (j.ti a t i) := by
  have hn := deep_pow h.deep (d_pos j a t) (u := 0.01) (by norm_num)
  simp only [Task.ti, ite_eq_left h.tail]
  constructor <;> dominance only [Climate.weights i, hn, h.small,
    width_ge j, show Ev (0 < j.N) from (width_ge j).mono fun x => zero_lt_one.trans_le x]

theorem weak_range : 0 < weak ∧ weak ≤ 0.001 := by
  unfold weak
  constructor <;> linarith only [Climate.weights 0]

end

/-! ## The domain tests -/

variable {j : Task} (o : Office .interior j) (v : ℋ Site) (V : ℋ (Set (X 4)))
    (s : ℋ Shape) (I : ℋ (Set ℝ)) (m e w : ℋ ℝ)

/-- Narrow lane, radius w available around the central axis curve.
The hem only asks for sections in a much thinner corridor. -/
structure Thin (j : Task) (v : ℋ Site) (V : ℋ (Set (X 4)))
    (s : ℋ Shape) (m e w : ℋ ℝ) : Prop where
  kind : j = .narrow
  active : Ev (v.active = true)
  room : Ev (∀ q : X 4, q 0 ∈ Icc m e → dist (X.tail q) (v.ray 0 (q 0)).1 ≤ w →
    q ∈ V)
  reach : Ev (∀ x ∈ hem .interior j v s, |x 0| ≤ w^2 ∧ ‖side j v s x‖ ≤ w^2)

/-- Sector lane. Angular half-width w in original comoving units;
cleared up to 2w (permit up to 10w). -/
structure Wide (j : Task) (v : ℋ Site) (V : ℋ (Set (X 4)))
    (s : ℋ Shape) (m e w : ℋ ℝ) (c : ℋ (X 2)) : Prop where
  kind : j.mild
  center : Ev (dist v.y c ≤ 3*w)
  deep (t : ℋ ℝ) : Ev (t ∈ Icc m e) → Deep w⁻¹ (j.d v.a t)
  room : Ev (∀ q : X 4, q 0 ∈ Icc m e → |q 1| ≤ 0.55 * j.N →
    dist (X.tail (X.tail q)) c ≤ 2*w → q ∈ V)
  extra (q : ℋ (X 4)) : Ev (q 0 ∈ Icc m e ∧ |q 1| ≤ 0.55 * j.N ∧
      dist (X.tail (X.tail q)) c ≤ 10*w) →
    Permit .interior j v.a q
  reach : Ev (∀ x ∈ hem .interior j v s, |x 0| ≤ 0.54 ∧
    dist (v.y + side j v s x) c ≤ 1.9*w)

/-- Cleared for tail fronts. Shape has all domain parameters,
but the actual map s.q is irrelevant. Available time interval
[m,e] must include the hem of the working domain (m is the seed
time). I is any larger set of times for the axes.
-/
structure Lane : Prop extends Venue o v V, TailAxis j v I where
  valid : Valid o
  span : Ev (m ≤ e ∧ Icc m e ⊆ I)
  open_dom : Ev (IsOpen s.dom)
  times : Ev (∀ x ∈ hem .interior j v s, s.lag + x 1 ∈ Icc m e)
  growth (t : ℋ ℝ) : Ev (t ∈ Icc m e) → K.g.Dom (Real.exp |t - s.mark|) j.heavy
  quick (t : ℋ ℝ) : Ev (t ∈ Icc m e) → j.quick → ordinary.Dom (t - s.lag) 1
  margin : Margin w
  small : Tiny w
  route : Thin j v V s m e w ∨ ∃ c, Wide j v V s m e w c

/-- Success for the shaped front. -/
structure Done : Prop extends Request o v V s where
  settled (x : ℋ (X 4)) : Ev (x ∈ s.dom) → j = .wide → Settled v.a s x
  steep (x : ℋ (X 4)) : Ev (x ∈ s.dom) → j = .short → Steep v.a s x
  /-- For close-to-wide estimates. Clock exact by Straight. -/
  close (x : ℋ (X 4)) : Ev (x ∈ s.dom) →
    ordinary.Dom (s.q x 1 - j.N * x 0) 1 ∧
    ordinary.Dom (X.tail (X.tail (s.q x)) - (v.y + side j v s x))
      (j.d v.a (s.lag + x 1) ^ (0.67 : ℝ))
  dusk (x : ℋ (X 4)) : Ev (x ∈ s.dom) → Dusk j v.a (s.lag + x 1)

/-- Rule for filling in the map field, using seed time m. -/
structure Writer where
  formula : ℋ (Task → Site → Shape → ℝ → X 4 → X 4)

def Writer.draw (W : Writer) [Cur] (j : Task) (v : Site) (s : Shape) (m : ℝ) : Shape :=
  { s with q := W.formula j v s m }

def Writer.OK (W : Writer) : Prop :=
  ∀ {j : Task} {o : Office .interior j} {v : ℋ Site} {V : ℋ (Set (X 4))}
    {s : ℋ Shape} {I : ℋ (Set ℝ)} {m e w : ℋ ℝ},
    Lane o v V s I m e w →
    Extended (o.panel v (W.draw j v s m)) →
    Done o v V (W.draw j v s m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu
