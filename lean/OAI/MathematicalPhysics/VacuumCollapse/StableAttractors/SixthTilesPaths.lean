module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# The path hypotheses

Input to the tile method (Outer.2), also used in EUltra and EXUltra.

* `Rays`: triangular short-step estimate in ray-adapted forms,
  with diagonal prices and frequency control on jumping chains.
  No differentiability needed of the growth potentials: just a modulus
  of spatial/phase continuity at the jump scale. The `Bridge` shows how
  to use smoother inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Tiles

open Fourth.Ultra
open Ray (freq)
open scoped Real Matrix Matrix.Norms.Elementwise

abbrev Phase := Ray.Phase 3
abbrev Node := ℝ × Phase
abbrev Block := Fin 3

def lf (z : Phase) := Real.log (Ray.freq z)

/-- Compare position, direction and log length (at nonzero frequencies). -/
def gap (z w : Phase) :=
  max (dist (Ray.dir z) (Ray.dir w)) |lf z - lf w|

variable {ι : Type} [Fintype ι]

def eqn (s : Setup ι) : Wave.LinearEq ι := s.base

def flow (s : Setup ι) (e : Bool) :=
  Wave.traj (eqn s).prin e

/-- Wave displacement transport, in the half-density convention. -/
def transfer [DecidableEq ι] (s : Setup ι) (e : Bool) :=
  Wave.transport (eqn s) e

/-- Zone in the chosen central cell, at nonzero frequency. -/
def GoodAt (k : ℝ) (s : Setup ι) (t : ℝ) (z : Phase) :=
  0 < freq z ∧ ‖z.1‖ ≤ π ∧ Ray.event t z ∈ Zone k s

/-- An unbroken ray step through the zone. -/
structure Flight (k : ℝ) (s : Setup ι) (e : Bool) (t t' : ℝ) (z : Phase) : Prop where
  len : t' - t ∈ Set.Icc (1/k) (2/k)
  start : GoodAt k s t z
  through : ∀ r ∈ Set.Icc t t', GoodAt k s r (flow s e t r z)

/-- One step, then a jump at equal time. -/
structure Hop (k : ℝ) (s : Setup ι) (e : Bool) (a b : Node) : Prop where
  flight : Flight k s e a.1 b.1 a.2
  finish : GoodAt k s b.1 b.2
  near : gap (flow s e a.1 b.1 a.2) b.2 ≤ k ^ (-20 : ℝ)

abbrev Reach (k : ℝ) (s : Setup ι) (e : Bool) :=
  Relation.ReflTransGen (Hop k s e)

/-- Quadratic forms on displacement amplitudes, and log growth potentials. -/
structure Frame (ι : Type) where
  form : Bool → Block → ℝ → Phase → Matrix ι ι ℝ
  pot : Bool → Block → ℝ → Phase → ℝ

def Frame.q (F : Frame ι) (e : Bool) (b : Block) (t : ℝ) (z : Phase)
    (u : ι → ℝ) : ℝ :=
  u ⬝ᵥ (F.form e b t z *ᵥ u)

variable [DecidableEq ι]

/-- One-step triangular bound; larger blocks may feed smaller ones.
Allow also a tiny cross-block remainder. -/
def Tri (k : ℝ) (s : Setup ι) (F : Frame ι) (e : Bool) (b : Block)
    (t t' : ℝ) (z : Phase) : Prop :=
  let z' := flow s e t t' z
  let rate := F.pot e b t' z' - F.pot e b t z
  rate ≤ Real.log k ∧
  ∀ u, F.q e b t' z' (transfer s e t t' z *ᵥ u) ≤
    Real.exp (2 * rate) * F.q e b t z u +
    k ^ (4 : ℝ) * (∑ c, if b < c then F.q e c t z u else 0) +
    k ^ (-1000 : ℝ) * (u ⬝ᵥ u)

/-- Seminorms (block quadratic forms), jointly positive and continuous
at small scales; prices vary little on jumps; one-step bound. -/
structure Frame.Good (F : Frame ι) (k : ℝ) (s : Setup ι) : Prop where
  forms : ∀ e t z, GoodAt k s t z → ∀ b,
    ‖F.form e b t z‖ ≤ k ∧
    (F.form e b t z).transpose = F.form e b t z ∧
    ∀ u, 0 ≤ F.q e b t z u
  cover : ∀ e t z, GoodAt k s t z → ∀ u,
    u ⬝ᵥ u ≤ k * ∑ b, F.q e b t z u
  close : ∀ e t z w, GoodAt k s t z → GoodAt k s t w →
    gap z w ≤ k ^ (-1200 : ℝ) →
    ∀ b, ‖F.form e b t z - F.form e b t w‖ ≤ k ^ (-1000 : ℝ)
  jump : ∀ e t z w, GoodAt k s t z → GoodAt k s t w →
    gap z w ≤ k ^ (-20 : ℝ) →
    ∀ b, |F.pot e b t z - F.pot e b t w| ≤ k ^ (-10 : ℝ)
  step : ∀ e b t t' z, Flight k s e t t' z → Tri k s F e b t t' z

/-- Path control to horizon `W log k`. -/
def Rules (k : ℝ) (s : Setup ι) (F : Frame ι) (l : Lane) (sharp : Bool) (W ε : ℝ) : Prop :=
  ∀ e a b, Reach k s e a b →
    b.1 - a.1 ≤ W * Real.log k →
    (∀ j, F.pot e j b.1 b.2 - F.pot e j a.1 a.2 ≤
      l.diagonal * (b.1 - a.1) + Real.log k) ∧
    lf b.2 - lf a.2 ≤ l.freq * (b.1 - a.1) + (l.toll + 1) * Real.log k ∧
    (sharp = true → lf b.2 - lf a.2 ≤ ε * Real.log k)

end Tiles
end

namespace Fourth.Ultra

open Tiles

/-- The ray input. Profiles apply on any fixed multiple of log k. We allow
an extra unit power on the lane's frequency estimate (in addition to its
stated toll); this free unit contributes to universal endpoint cost in
the product estimate. When `sharp`, also require the separate no-frequency-growth
(up to subpowers) for the sharp-cap assertion. -/
def Rays {ι : Type} [Fintype ι] [DecidableEq ι] (k : Scale)
    (s : ℋ (Setup ι)) (l : Lane) (sharp : Bool) : Prop :=
  ∃ F : ℋ (Tiles.Frame ι),
    Ev (F.Good k.val s) ∧
    ∀ W : ℝ, 0 < W → ∀ ε : ℝ, 0 < ε →
      Ev (Rules k.val s F l sharp W ε)

end Fourth.Ultra

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
