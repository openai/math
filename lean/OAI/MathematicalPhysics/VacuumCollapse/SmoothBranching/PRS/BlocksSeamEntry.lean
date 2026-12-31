module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse

/-!
# Paired cap seam solver: target

PRS I.D. On a controlled pair path from vacuum to two small-rate sides
(the anchor), construct the effective cap solutions for slow passage
in either direction. They are regular even while passing through
the low-regularity part of the path.

* `Match`: seam matching for two solutions at time s.
* `Track`: what a cap solution does.
* `Trip`, `API`: inputs and outputs for the solver.

This interface stops in the EF charts (through a collar beyond the
seam on both sides); sewing and placements are separate steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open Sphere

namespace Pair

variable (p : Pair) (i : Bool)

/-- Scale at the seam in the center-normalized gauge. -/
def offset : ℝ := (p.rad i).R (p.m i)

/-- Normalize so at y = 0 (seam) we have R = 1. New s equals
old s plus log(offset). -/
def shift : Radial where
  q y := (p.rad i).q (y + p.m i)
  k y := (p.rad i).k (y + p.m i)
  R y := (p.rad i).R (y + p.m i) / p.offset i
  l y := (p.rad i).l (y + p.m i)
  f y z := p.offset i * (p.rad i).f (y + p.m i) z

end Pair

namespace Seam

/-- Matching at the seam (y=0 in each chart). q is positive there.
Both orders of the two sides will be used. -/
structure Match (p p' : Pulse) (s : ℝ) : Prop where
  q : p'.q (s,0) = p.q (s,0)
  R : p'.R (s,0) = p.R (s,0)
  k : p.k (s,0) + p'.k (s,0) =
    -deriv (fun t => p.q (t,0)) s / p.q (s,0)
  l : p'.l (s,0) = p.P (s,0) / p.q (s,0)
  f : ∀ z, 0 < z →
    p'.f (s,0) (2 * p.q (s,0) / z) = p.f (s,0) z

/-- Tracking, at low order. -/
structure Low (p : Pulse) (r : Radial) (s y δ : ℝ) : Prop where
  q : |p.q (s,y) - r.q y| ≤ δ
  k : |p.k (s,y) - r.k y| ≤ δ
  dk : |Pulse.dy p.k (s,y) - deriv r.k y| ≤ δ
  R : |p.R (s,y) - r.R y| ≤ δ
  l : |p.l (s,y) - r.l y| ≤ δ
  P : |p.P (s,y) - r.P y| ≤ δ

def NearJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f g : E → ℝ) (x : E) (δ : ℝ) : Prop :=
  ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x‖ ≤ δ

structure High (n : ℕ) (p p' : Pulse) (s y δ : ℝ) : Prop where
  q : NearJet n p.q p'.q (s,y) δ
  k : NearJet n p.k p'.k (s,y) δ
  R : NearJet n p.R p'.R (s,y) δ
  l : NearJet n p.l p'.l (s,y) δ
  P : NearJet n p.P p'.P (s,y) δ
  gas : ∀ u, NearJet n p.gas p'.gas ((s,y),u) δ

/-- Both pulses for the cap. Inner: early high regularity with
exponential convergence toward the anchor and late vacuum plateau.
Outer: early vacuum limit only in low regularity (gas confined to
near the horizon), but late agreement with the anchor exactly. -/
structure Track (n : ℕ) (inner : Bool) (B η Z : ℝ)
    (g : ℝ → Pair) (pace δ : ℝ) (w : Bool → Pulse) : Prop where
  regular : ∀ i s, ∀ y ∈ Icc (-B) η, (w i).Regular n (s,y)
  positive : ∀ i s, ∀ y ∈ Icc (-B) η, (w i).Positive (s,y)
  solves : ∀ i s, ∀ y ∈ Icc (-B) η, (w i).Solves 1 (s,y)
  support : ∀ i s, ∀ y ∈ Icc (-B) η, (w i).Support Z (s,y)
  matching : ∀ i s, Match (w i) (w (!i)) s
  collar : ∀ i s, ∀ y ∈ Icc (-η) η, 0 < (w i).q (s,y) ∧
    ∀ u ≤ η, (w i).gas ((s,y),u) = 0
  vacuum : ∀ i s, ∀ y ∈ Icc (-B) η, y + (g (pace*s)).m i ≤ -3.5 →
    ∀ u, (w i).gas ((s,y),u) = 0
  low : ∀ i s, ∀ y ∈ Icc (-B) η,
    Low (w i) ((g (pace*s)).shift i) s y δ
  late : ∀ᶠ s in atTop, ∀ i, ∀ y ∈ Icc (-B) η,
    (w i).Same ((g 1).shift i).pulse (s,y) (s,y)
  early : ∀ ε, 0 < ε → ∀ᶠ s in atBot, ∀ i, ∀ y ∈ Icc (-B) η,
    Low (w i) ((g 0).shift i) s y ε
  early_high : inner = true → ∃ σ : ℝ, 0 < σ ∧
    ∀ᶠ s in atBot, ∀ i, ∀ y ∈ Icc (-B) η,
      High n (w i) (((g 0).shift i).pulse) s y (Real.exp (σ*s))
  early_vac : inner = false →
    ∀ ε, 0 < ε → ∀ᶠ s in atBot, ∀ i, ∀ y ∈ Icc (-B) η,
      ε ≤ |y + (g 0).m i - (g 0).c i| → ∀ u, (w i).gas ((s,y),u) = 0

structure Trip (test : Pair.Test) (G : ℝ → Pair)
    (n : ℕ) (T : ℝ) (inner : Bool) (ξ : ℝ → ℝ) : Prop where
  columns : ColumnsGood test
  stair : Pair.Stair test G
  order : 4 ≤ n
  far : 0 < T
  anchor : (G T).Distinguished test
  small : ∀ i, (G T).Small i (n+20)
  smooth : ContDiff ℝ ∞ ξ
  early : ∀ t, t ≤ 0 → ξ t = if inner then T else 0
  late : ∀ t, 1 ≤ t → ξ t = if inner then 0 else T

/-- Solve through a collar; collar width and gas support bound
can be chosen before precision and pace. -/
class API : Prop where
  exists_track {test : Pair.Test} {G : ℝ → Pair}
      {n : ℕ} {T : ℝ} {inner : Bool} {ξ : ℝ → ℝ} {B : ℝ} :
    Trip test G n T inner ξ → 1 ≤ B →
    ∃ η ∈ Ioo (0:ℝ) 0.1, ∃ Z, 0 < Z ∧
      ∀ δ, 0 < δ → ∀ᶠ pace in 𝓝[>] (0:ℝ),
        ∃ w, Track n inner B η Z (G ∘ ξ) pace δ w

end Seam

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
