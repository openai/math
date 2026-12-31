module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Wedge: convex comparison

Numerical part of the mesh-piece argument (`wedge:hull`). The result
`hull_transfer` uses only finite tests on positive-primitive length profiles,
and a hypothesis transporting readings from ultralimits of convex combinations
with the same profile.
-/

@[expose] public section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

noncomputable section
universe u v

/-- Finite convex combinations with positive weights. -/
structure Blend (X : Type v) where
  ι : Type u
  [fin : Fintype ι]
  pt : ι → X
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  sum : ∑ i, w i = 1

attribute [instance] Blend.fin

def Blend.eval {X : Type v} (B : Blend X) (f : X → ℝ) : ℝ :=
  ∑ i, B.w i * f (B.pt i)

variable {T : Type u} {X : Type v}

/-- Point-selection hypothesis for finite linear combinations of observations.
Here `T` indexes PP tests and `X` indexes endpoint readings at the fixed disk.
The strict form allows ε-optimizers through arbitrary filter steps. -/
def CanSelect (obs : T → X → ℝ) (O : T → ℝ) : Prop :=
  ∀ (s : Finset T) (f : (s → ℝ) →ₗ[ℝ] ℝ) (a : ℝ),
    a < f (fun t => O t) → ∃ x, a < f (fun t => obs t x)

variable {obs : T → X → ℝ} {O : T → ℝ}

lemma CanSelect.exists_blend (h : CanSelect obs O) (s : Finset T) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Blend.{u} X, ∀ t ∈ s, dist (B.eval (obs t)) (O t) < ε := by
  let S : Set (s → ℝ) := range (fun x t => obs t x)
  let o : s → ℝ := fun t => O t
  have ho : o ∈ closure (convexHull ℝ S) := by
    by_contra hn
    obtain ⟨f, a, hs, ha⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ..).closure isClosed_closure hn
    obtain ⟨x, hx⟩ := h s f.toLinearMap a ha
    exact (hs _ (subset_closure (subset_convexHull _ S ⟨x, rfl⟩))).not_ge hx.le
  obtain ⟨z, hz, hεz⟩ := Metric.mem_closure_iff.1 ho ε hε
  obtain ⟨ι, _, y, w, hy, _, hw, hs, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hz
  choose x hx using (fun i => hy (mem_range_self i))
  let B : Blend X := { ι := ι, pt := x, w := w, pos := hw, sum := hs }
  refine ⟨B, fun t ht => ?_⟩
  rw [dist_comm]
  have hp := (dist_le_pi_dist _ _ (⟨t, ht⟩ : s)).trans_lt hεz
  simp_rw [Finset.sum_apply, ← hx] at hp
  exact hp

/-- The reading also lies in the closed convex hull of point readings.
We state this as membership in every containing closed convex set. The reading can
be one coordinate at a time (e.g. real, imaginary parts of weak tests).

`hcmp` needs only one extra ultralimit, on a size-`u` set, with an escape map to ℕ.
It compares a mesh-piece reading to limits of finite blends *only when* all the PP
tests agree in the limit. -/
lemma hull_transfer
    (h : CanSelect obs O) {read : X → ℝ} {r : ℝ}
    (hcmp : ∀ {I : Type u} (U : Ultrafilter I), (∃ n : I → ℕ, Tendsto n U atTop) →
      ∀ B : I → Blend.{u} X,
      (∀ t, Tendsto (fun i => (B i).eval (obs t)) U (𝓝 (O t))) →
      Tendsto (fun i => (B i).eval read) U (𝓝 r))
    {s : Set ℝ} (hs : IsClosed s) (hc : Convex ℝ s) (hall : ∀ x, read x ∈ s) :
    r ∈ s := by
  classical
  let U : Ultrafilter (Finset T × ℕ) := .of atTop
  choose B hB using fun i : Finset T × ℕ =>
    h.exists_blend i.1 (show (0 : ℝ) < 1 / (i.2 + 1 : ℝ) by positivity)
  have he : Tendsto Prod.snd U.toFilter atTop := by
    apply tendsto_atTop.2
    intro n
    apply Ultrafilter.of_le atTop
    filter_upwards [eventually_ge_atTop (∅, n)] with i hi
    exact hi.2
  have hobs (t : T) : Tendsto (fun i => (B i).eval (obs t)) U (𝓝 (O t)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    apply Ultrafilter.of_le atTop
    filter_upwards [eventually_ge_atTop ({t}, n)] with i hi
    refine (hB i t (hi.1 (Finset.mem_singleton_self t))).trans (lt_of_le_of_lt ?_ hn)
    gcongr
    exact hi.2
  refine hs.mem_of_tendsto (hcmp U ⟨_, he⟩ B hobs) (.of_forall fun i => ?_)
  exact hc.sum_mem (fun j _ => ((B i).pos j).le) (B i).sum (fun _ _ => hall _)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
