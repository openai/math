module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Metric Set Symp
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- $C^k$ small with strict margin. -/
def Small (k : ℕ) (K : Set E) (ε : ℝ) (f : E → F) : Prop :=
  ∃ δ < ε, ∀ᶠ x in 𝓝ˢ K, CBound k f x δ

/-! ## Gate tests -/

/--
Patch data, maps prescribed from the g parametrizations to the h parametrizations.
Also a pair of box embeddings on which we will test access.
We include the boxes; in positive dimension unused boxes can be placed arbitrarily far away.
All patch data hold on neighborhoods (see `PatchEmb`; injectivity need only be tested
on the compact as it then holds on a neighborhood).
Accuracy/order are additional test parameters.

`D` is for the free coordinates, `A` aiming.
-/
structure GateTest (d : ℕ) where
  ι : Type
  [finite : Finite ι]
  K : ι → Set (PC d)
  g : ι → PC d → PC d
  h : ι → PC d → PC d
  inputs : Patches (std d) K g
  outputs : Patches (std d) K h
  D : Set (Rn d)
  A : Set (Rn d)
  D_compact : IsCompact D
  A_compact : IsCompact A
  D_convex : Convex ℝ D
  A_convex : Convex ℝ A
  D_nhds : D ∈ 𝓝 0
  A_nhds : A ∈ 𝓝 0
  exit : PC d → PC d
  entry : PC d → PC d
  exit_patch : PatchEmb (std d) (D ×ˢ A) exit
  entry_patch : PatchEmb (std d) (D ×ˢ A) entry
  exit_disjoint (i) : Disjoint (exit '' (D ×ˢ A)) (g i '' K i)
  entry_disjoint (i) : Disjoint (entry '' (D ×ˢ A)) (h i '' K i)

attribute [instance] GateTest.finite

namespace GateTest

variable {d : ℕ}

/-- false = forward/exit, true = backward/entry -/
def box (G : GateTest d) : Bool → PC d → PC d
  | false => G.exit
  | true => G.entry

/-- $C^k$ accuracy of a map on the prescribed patches, in patch parametrizations. -/
def Matches (G : GateTest d) (k : ℕ) (ε : ℝ) (f : PC d → PC d) : Prop :=
  ∀ i, Small k (G.K i) ε (f ∘ G.g i - G.h i)

/-- For a globally defined system, return test with chart and a common positive iterate. -/
def Return {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : GateTest d) (k : ℕ) (ε : ℝ) (Ω : Bil E) (T : E → E) (C : PC d ≃ E) : Prop :=
  (∃ a > 0, IsChart (std d) Ω C a) ∧
  ∃ n : ℕ, 0 < n ∧ G.Matches k ε (C.symm ∘ T^[n] ∘ C)

end GateTest

/-! ## Disk access -/

/-- Uniform finite access to an arc from any of a class of disks, using the map `target`.
The time is independent of the disk.
We control the reparametrization too, and ensure we only use points
of norm less than `δ` in the domain of `target`.
-/
def DiskAccess (T target : PC 2 → PC 2) (δ : ℝ) (γ : ℝ → PC 2) : Prop :=
  ∃ r > 0, ∀ η : ℝ, 0 < η →
  ∃ n : ℕ, 0 < n ∧
  ∀ e : Rn 2 → PC 2,
    (∀ x ∈ closedBall 0 δ, CBound 1 (fun y => e y - (0, y)) x (δ / 3)) →
    ∃ k : ℝ → Rn 2, ∀ t ∈ closedBall 0 r,
      ‖k t‖ < δ ∧ CBound 1 k t δ ∧ ‖e (k t)‖ < δ ∧
      CBound 1 (T^[n] ∘ target ∘ e ∘ k - γ) t η

/-!
## Tests for constructing access

Instead of assuming access via an auxiliary saddle of every rescaled system,
we keep finite strips through all the rescalings. They are described by
one aiming function, depending on the free position in the entrance box
**and** the desired target position in relative units.
This simplifies the uses of hyperbolic persistence/inclination. Composing through
the sequence of doublings will just use backward contraction, one link at a time.
-/

namespace U

/-- Position test domain, in normalized coordinates. -/
def target : Set Q := closedBall 0 (1 / 100)

/-- Default tolerance on normalized output. -/
def hitTol : ℝ := 10⁻¹ ^ (6 : ℕ) -- 10^-6

/-- Exit/entry access for a map already composed with an entrance box at one end
and a target normalization at the other.
The position miss need not be exactly zero. -/
def Hits (D : Set (Rn 2)) (ε δ : ℝ) (F : PC 2 → P4) : Prop :=
  ∃ a : Rn 2 × Q → Rn 2,
    Small 1 (D ×ˢ target) ε a ∧
    Small 1 (D ×ˢ target) δ (fun z => F (z.1, a z) - (z.2, 0))

/-- Boundary-data domain: first position allowed a small miss. -/
def window : Set P4 := closedBall 0 (11 / 1000) ×ˢ target

/-- The momentum demanded at the beginning of one step, as a function of the two positions,
has a dominant linear variation with the first position. After preconditioning it is
`x + remainder(x,z)`, with remainder small at zero and strictly contracting. -/
def Incoming (p : P4 → Q) : Prop :=
  ∃ A : Q →L[ℝ] Q,
    Function.Injective A ∧ ‖A‖ ≤ 4 ∧
    ‖A (p 0)‖ ≤ 1 / 10000 ∧
    let R : P4 → Q := fun z => A (p z) - z.1
    ∀ᶠ z in 𝓝ˢ window, ContDiffAt ℝ 1 R z ∧ ‖fderiv ℝ R z‖ ≤ 86 / 100

/-- Test for one step out to larger positions. With δ the desired tolerance. -/
def Step (δ : ℝ) (L : P4 → P4) : Prop :=
  ∃ p P : P4 → Q,
    Incoming p ∧
    Small 1 window (δ / 2) P ∧
    ∀ᶠ z in 𝓝ˢ window, L (z.1, p z) = (z.2, P z)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
