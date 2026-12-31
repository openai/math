module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.SystemDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn

/-!
# The far upgrade on the tail: interface

For CLK W5d. We assume a strengthening of `SystemAPI` on regularity
of the packed variables. This is used when linearizing at the model
and starting at the gate. We ask for an actual frame and estimates
on the tail corresponding to the strong weights of the system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff

open Coord.CurvatureFn (J2 j2)

/-- Metric derivatives through order three and frame through order one. -/
abbrev SoftJet := ℝ × J2 4 × (Fin 4 → J2 4) × Mat 2 2 × (Fin 4 → Mat 2 2)

def softJet (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) : SoftJet :=
  (z 0, j2 K z, fun i => pd i (j2 K) z, E z, fun i => pd i E z)

/-- Reformulation of input regularity. The factor of η furnishes tier
decay, and also the extra powers on a regular reference except that in
some slots one should use vanishing of the smooth factor there too. -/
def Profile.Soft {ι : Type} (P : Profile ι) (pack : Packing ι) : Prop :=
  ∀ i, ∃ (a : ℕ) (u : SoftJet → ℝ),
    P.tier i ≤ a ∧
    (∀ o : SoftJet, Shape o.2.1.1 o.1 → ContDiffAt ℝ ∞ u o) ∧
    (∀ (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4), 0 < z 0 → Framed 5 K E z →
      pack K E z i = η (z 0) ^ a * u (softJet K E z)) ∧
    (P.r i ≤ a ∨
      P.r i ≤ a + 16 ∧
      (∀ K E z, RegularBoundary K E z → u (softJet K E z) = 0))

namespace Model

def SharpTail {ι : Type} (P : Profile ι) (pack : Packing ι)
    (K : V 4 → Mat 4 4) (G T : ℝ) : Prop :=
  ∃ E : V 4 → Mat 2 2,
    (∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < T → ‖sp (sp z)‖ < 2 →
      Framed 60 K E z) ∧
    ∃ T' < T, ∃ C : ℝ, 0 < C ∧ ∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < T' →
      ‖sp (sp z)‖ < 2 →
      ∀ i, cnorm 20 (fun w => pack K E w i) z ≤ C * η (z 0) ^ P.tier i

class TailAPI : Prop where
  step {ι : Type} [Fintype ι] {P : Profile ι} {pack : Packing ι} :
    P.Good true → P.Supports pack → P.Soft pack →
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ {T} {F : Form} {h : V 4 → Mat 4 4},
      Regular F → Tests F → Gate F G h →
      (∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioc 0 G → t x < T → StripVac 100 h x) →
      ∀ b, SharpTail P pack (localMetric b h) G T

end Model

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
