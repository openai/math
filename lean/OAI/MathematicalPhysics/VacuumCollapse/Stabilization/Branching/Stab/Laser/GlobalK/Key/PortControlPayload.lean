module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Demand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key

/-!
# Pinned macro response: local interface

This is the controller function used in Hl4 (and the corresponding K
construction of [V]). In addition to the whole-chamber solve, we use a
localized version with a past vanishing condition. Both have a common
through-node message:

* an emission density, related to a phase increment by a local device law;
* a smooth wave and a correction with polar singularity, solving with
  emitted source and readable on rays right up to their vertices.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances

variable (K : Key) (i : Fin K.count)

open Classical in
/-- Emission in acceleration coordinates, fundamental outgoing lane. -/
def emission (Z : Label → ℝ) (x : V 4) : Ten ℝ :=
  if K.fleet.On i .out (K.fleet.label x) x then
    (K.fleet.flux i x * Z (K.fleet.label x)) • EAlg.Reduced.emit (K.base x) (K.fleet.k x)
  else 0

/-- Phase increment from incoming seam section to vertex. -/
def readShort (w : MeanFn) (l : Label) : ℝ :=
  Sky.increment K.fleet.g (Sky.variation K.base w) (K.fleet.sky i l) (K.fleet.seam i .back)

def Edible (w : MeanFn) (l : Label) : Prop :=
  Sky.Edible K.fleet.g (Sky.variation K.base w) (K.fleet.sky i l) (K.fleet.seam i .back)

structure Pole (δ r : Hy ℝ) (p : Hy MeanFn) : Prop where
  axis : Polar.Axis K.ω.sub K.fleet.maxT (p ∘ K.fleet.chart i)
  support : Ev (Function.support p ⊆ K.fleet.hole i)
  tiny (x : Hy (V 4)) : Ev (p x ≠ 0) → Near (𝓝 (K.fleet.node i).event) x
  edible : Ev (∀ l ∈ duty δ r, K.Edible i p l)

/-- Through-node wave and its simple density source. -/
structure Visit (T : ℝ) (δ r : Hy ℝ) (F w p : Hy MeanFn) (Z : Hy (Label → ℝ)) : Prop where
  regular : BoundedOn K.ω.sub (K.fleet.diamond i (15 * K.fleet.L)) w
  pole : K.Pole i δ r p
  emits : Emits K.ω.sub δ r Z
  edible : Ev (∀ l ∈ duty δ r, K.Edible i w l)
  eqn : Ev (∀ x ∈ K.fleet.diamond i T, sp (K.fleet.toChart i x) ≠ 0 →
    K.L (w + p) x = F x + K.emission i Z x)

/-- Local retarded solve through a diamond. The offset `y` here can be
taken from a short reading as well. `τ` is in chamber time. -/
def Pocket (δ r : Hy ℝ) (dev : Hy Device) : Prop :=
  ∀ (T : ℝ), K.Range T →
    ∀ (h τ : Hy ℝ), Ev (|h| ≤ 8) → Near (𝓝 (K.fleet.node i).time) τ →
    ∀ (F : Hy MeanFn), Tame K.ω.sub F →
      Ev (Function.support F ⊆ K.fleet.diamond i (15 * K.fleet.L)) →
      Ev (∀ x : V 4, x 0 ≤ τ → F x = 0) →
    ∀ (y : Hy (Label → ℝ)), Offset K.ω.sub y →
      Ev (∀ l ∈ duty δ r, K.fleet.clock i l.1 ≤ τ → y l = 0) →
    ∃ (w p : Hy MeanFn) (Z : Hy (Label → ℝ)),
      K.Visit i T δ r F w p Z ∧
      Ev (∀ x : V 4, x 0 ≤ τ → w x = 0 ∧ p x = 0) ∧
      Ev (∀ l ∈ duty δ r, K.fleet.clock i l.1 ≤ τ → Z l = 0) ∧
      Ev (Device.Demands dev h δ r Z (y + K.readShort i (w + p)))

variable {K i} {l : Label} {w v : MeanFn}

lemma Edible.add (hw : K.Edible i w l) (hv : K.Edible i v l) : K.Edible i (w + v) l := by
  rw [Edible, map_add]
  exact Sky.Edible.add hw hv

lemma Edible.smul (hw : K.Edible i w l) (c : ℝ) : K.Edible i (c • w) l := by
  rw [Edible, map_smul]
  exact Sky.Edible.smul hw c

lemma readShort_add (hw : K.Edible i w l) (hv : K.Edible i v l) :
    K.readShort i (w + v) l = K.readShort i w l + K.readShort i v l := by
  rw [readShort, map_add]
  exact Sky.increment_add hw hv

lemma readShort_smul (K : Key) (i : Fin K.count) (c : ℝ) (w : MeanFn) (l : Label) :
    K.readShort i (c • w) l = c * K.readShort i w l := by
  rw [readShort, map_smul]
  exact Sky.increment_smul ..

variable (K i)

lemma emission_add (Z W : Label → ℝ) :
    K.emission i (Z + W) = K.emission i Z + K.emission i W := by
  classical
  funext x
  simp only [Pi.add_apply, emission]
  split
  · rw [mul_add, add_smul]
  · rw [add_zero]

lemma emission_smul (c : ℝ) (Z : Label → ℝ) :
    K.emission i (c • Z) = c • K.emission i Z := by
  classical
  funext x
  simp only [Pi.smul_apply, emission]
  split
  · rw [smul_eq_mul, mul_left_comm, mul_smul]
  · rw [smul_zero]

lemma Core.emission_on {K : Key} {i : Fin K.count} (h : K.Core) (Z : Label → ℝ)
    {l : Label} {x : V 4} (hx : K.fleet.On i .out l x) :
    K.emission i Z x = (K.fleet.flux i x * Z l) • EAlg.Reduced.emit (K.base x) (K.fleet.k x) := by
  rw [emission, h.geometry.on_label hx, ite_eq_left hx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
