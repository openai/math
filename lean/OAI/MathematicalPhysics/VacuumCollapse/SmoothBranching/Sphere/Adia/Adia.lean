module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse

/-!
# Adiabatic passage between similarity profiles

See SB Io1.2 and CLK S4–7. The contract `Adia.API` supplies two exact
radial solutions, in opposite orientations. In a late region of each
solution the fields agree exactly with a prescribed self-similar shot;
the early region has the strip and corner estimates for constructing the
conformal ends. Along their spacelike edges (the seam) the solutions have
matching data.

We use this simpler matching formulation instead of joining the coordinate
systems near the seam: each end can be built in a single chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

structure Leg where
  p : Pulse
  left : ℝ
  edge : ℝ → ℝ
  margin : ℝ

namespace Leg

variable (l : Leg)

/-- Segment (including margins) in the radial variable y. -/
def seg (s : ℝ) : Set ℝ := Icc (l.left - l.margin) (l.edge s + l.margin)

/-- At the early end the edge is constant, all gas lies in an interior
strip where k is uniformly negative, and q has strict opposite signs
outside. In particular there is a uniform vacuum margin along the edge.
-/
def Early : Prop :=
  ∃ b low high c : ℝ, l.left < low ∧ low < high ∧ high < b ∧ 0 < c ∧
    ∀ᶠ s in atBot, l.edge s = b ∧
      ∀ y ∈ l.seg s,
        (y ∈ Icc low high → l.p.k (s,y) ≤ -c) ∧
        (y ≤ low → l.p.q (s,y) ≤ -c) ∧
        (high ≤ y → c ≤ l.p.q (s,y)) ∧
        (∀ u, l.p.gas ((s,y),u) ≠ 0 → y ∈ Icc low high)

structure Good (n : ℕ) : Prop where
  cd_edge : ContDiff ℝ n l.edge
  margin_pos : 0 < l.margin
  width : ∀ s, l.left < l.edge s
  regular : ∀ s, ∀ y ∈ l.seg s, l.p.Regular n (s,y)
  solves : ∀ s, ∀ y ∈ l.seg s, l.p.Solves 1 (s,y)
  positive : ∀ s, ∀ y ∈ l.seg s, l.p.Positive (s,y)
  bounds : ∃ M : ℝ, 0 < M ∧ ∀ s, ∀ y ∈ l.seg s,
    |l.p.q (s,y)| ≤ M ∧ |l.p.k (s,y)| ≤ M ∧ |Pulse.dy l.p.k (s,y)| ≤ M ∧
    l.p.R (s,y) ∈ Icc M⁻¹ M ∧ l.p.l (s,y) ∈ Icc M⁻¹ M ∧ l.p.P (s,y) ∈ Icc M⁻¹ M ∧
    l.p.Support M (s,y)
  left_sign : ∀ s, l.p.q (s,l.left) < 0
  edge_sign : ∀ s, deriv l.edge s < l.p.q (s,l.edge s)
  early : l.Early

end Leg

structure Pair where
  I : Leg
  E : Leg
  shift : ℝ → ℝ

namespace Pair

variable (a : Pair)

/-- I time s matched with E time shift s along the seam. -/
def onI (s : ℝ) : ℝ × ℝ := (s, a.I.edge s)
def onE (s : ℝ) : ℝ × ℝ := (a.shift s, a.E.edge (a.shift s))

/-- Squared length along seam in I product metric, divided by two. -/
def d (s : ℝ) : ℝ := a.I.p.q (a.onI s) - deriv a.I.edge s

/-- Matching of extrinsic and intrinsic geometry and of gas along seam.
Here E edge has constant radial coordinate. -/
structure Match (s : ℝ) : Prop where
  q : (deriv a.shift s)^2 * a.E.p.q (a.onE s) = a.d s
  k : deriv a.shift s * a.E.p.k (a.onE s) + a.I.p.k (a.onI s) =
    deriv (deriv a.shift) s / deriv a.shift s - deriv a.d s / a.d s
  R : a.E.p.R (a.onE s) = Real.exp (s - a.shift s) * a.I.p.R (a.onI s)
  l : a.E.p.l (a.onE s) = deriv a.shift s / a.d s * a.I.p.P (a.onI s)
  P : a.E.p.P (a.onE s) = a.d s / deriv a.shift s * a.I.p.l (a.onI s)
  f : ∀ z, 0 < z → a.E.p.f (a.onE s) (2 * a.d s / (deriv a.shift s * z)) =
    Real.exp (a.shift s - s) * a.I.p.f (a.onI s) z

/-- Late seam location on each side is constant and charts there agree
with their self-similar models. Parameter `b` locates seam in E chart. -/
structure Good (n : ℕ) (shot : Shot) (lo b : ℝ) : Prop where
  goodI : a.I.Good n
  goodE : a.E.Good n
  leftI : a.I.left = -4
  leftE : lo < a.E.left - a.E.margin ∧ a.E.left < shot.h
  gapI : shot.h + a.I.margin < b
  gapE : b + a.E.margin < shot.Y - shot.c
  core : ∀ s y, y ≤ -4 → a.I.p.Same Pulse.flat (s,y) (s,y)
  edgeE : ∀ s, a.E.edge s = b
  cd_shift : ContDiff ℝ n a.shift
  deriv_shift : ∀ s, deriv a.shift s ∈ Ioo (1/2) 2
  onto : Function.Surjective a.shift
  seam : ∀ s, a.Match s
  lateI : ∀ᶠ s in atTop, a.I.edge s = shot.Y - b ∧ a.shift s = s - shot.w (shot.Y - b) ∧
    ∀ y ≤ a.I.edge s + a.I.margin, a.I.p.Same shot.I.pulse (s,y) (s,y)
  lateE : ∀ᶠ s in atTop, ∀ y ∈ a.E.seg s,
    a.E.p.Same shot.E.pulse (s,y) (s,y)

end Pair

class API : Prop where
  passage : ∀ {m n : ℕ} {shot : Shot} {F : ℝ → Shot} {lo : ℝ}, m + 10 ≤ n →
    Shot.Rolling n shot F lo → ∀ᶠ b in 𝓝[>] shot.h, ∃ a : Pair, a.Good m shot lo b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia
