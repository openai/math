module

public import OAI.NumberTheory.Langlands.Digit.WideMotion
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.Digit.Closure

/-!
# Cost convergence and uniformity of the fronds bound

Outside finitely many residue branches per index, chosen independently
of tolerance, as in `:T:disk`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine Filter Topology MeasureTheory

variable {p : ℕ} [Fact p.Prime] {s : Scale}
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {U : Tilt p (Cp p) → OShell p D}

theorem fronds_uniform (h : BranchMovesOn s S V U) {z : K} (hz : pt z ∈ V) :
    ∀ᶠ d in buds z, ∃ e : ℕ → ℝ, Tendsto e s.l (𝓝 0) ∧
      ∀ᶠ i in s.l, ∀ᶠ y in d.fronds,
      (physical p (D i)).rank (U y i) (U z i) / ((s.n i : ℝ)^2 * s.M i) ∈ Set.Icc 0 (e i) := by
  classical
  filter_upwards [h.fronds z hz] with d hd
  let P i (k : ℕ) := ∀ᶠ y in d.fronds,
    (physical p (D i)).rank (U y i) (U z i) / ((s.n i : ℝ)^2 * s.M i) ≤ 1 / (k + 1)
  have p_ev k : ∀ᶠ i in s.l, P i k := hd _ (by positivity)
  let f i := Nat.findGreatest (P i) (s.n i)
  have hf : Tendsto f s.l atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [p_ev k, s.tends.eventually (eventually_ge_atTop k)] with i hi hn
    exact Nat.le_findGreatest hn hi
  refine ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat.comp hf, ?_⟩
  filter_upwards [p_ev 0, s.pos] with i hi hm
  have pf : P i (f i) := Nat.findGreatest_spec (Nat.zero_le _) hi
  refine pf.mono (fun y hy => ⟨div_nonneg ?_ (by positivity), hy⟩)
  have hg X Y : 0 ≤ (physical p (D i)).gap X Y :=
    integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
  exact add_nonneg (hg ..) (hg ..)

theorem cost_convergence [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
    (hr : s.FiniteRate D) (h : BranchMovesOn s S V U) {z : K} (hz : pt z ∈ V) :
    Tendsto (fun i => (physical p (D i)).cost (U z i) / ((s.n i : ℝ)^2 * s.M i))
      s.l (𝓝 ((s.geom p D).cost (U z))) := by
  have := Digit.api
  have : s.Rate D := ⟨hr⟩
  obtain ⟨a,b,_,_,hs⟩ := h.shows
  exact Scale.tendsto_cost ⟨a, b, hs.mono fun _ hi =>
    ⟨hi.showsOn.presented.isShell hz, hi.showsOn.betweenOn hz⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
