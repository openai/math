module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.GraphBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseObstructionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI

/-!
# More on the creased horizon

Conclusions of Ia2.1 on the generators and creases, last cut and trapped
surfaces, complementing `CreasedConclusion`. These pertain to the **full**
horizon of the example, not just its smooth panels.

* `g` physical, on the extension `P` of the maximal development `M`.
* `H = P ∩ frontier M`, the physical horizon.
* `h` conformal, `F` sky, `B` ordinary completion, `D` extended completion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

@[expose] public section

open Filter Set Topology

variable {N : Mfd 4}

namespace History

/-- A physical null generator arriving at `x` on the last cut.
We look only at its final portion, from an arbitrary phase point
`p` on, in future orientation. -/
structure Arrival (g : Lor N) (P H : Set N) (p : Tangent N) (x : N) : Prop where
  base : p.base ∈ P
  ne : p.vec ≠ 0
  causal : g.IsCausal p
  null : g.normSq p = 0
  horizon : ∀ t ∈ g.life P p ∩ Ici 0, g.pos P p t ∈ H
  pos : Tendsto (g.pos P p) (upperEnd (g.life P p)) (𝓝 x)

/-- Limiting terminal velocity, using -1/t as parameter (`t` physical
affine parameter going to +∞). -/
def Terminal (g : Lor N) (P : Set N) (p : Tangent N) (x : N) (v : V 4) : Prop :=
  Tendsto (fun t : ℝ => t ^ 2 • g.flow P p t) atTop (𝓝 ⟨x, v⟩)

/-- Two distinct incoming generator directions at infinity. -/
def Fold (g : Lor N) (P H : Set N) (x : N) : Prop :=
  ∃ p q v w, Arrival g P H p x ∧ Arrival g P H q x ∧
    Terminal g P p x v ∧ Terminal g P q x w ∧ ¬ SameRay ℝ v w

noncomputable def corner (F : Sky N) (B : Set N) (θ : sph 2) : N :=
  F.e (F.cut B θ, θ)

/-- Specifically about the **last cut**. We include both its optical
label and its Bondi time; Lipschitz for chord distance (sup norm).
Each arriving ray is future complete with transverse terminal velocity. -/
structure CornerFacts (g : Lor N) (P H : Set N) (h : Lor N) (B : Set N)
    (F : Sky N) : Prop where
  lipCut : ∃ K, LipschitzWith K (F.cut B)
  lipLast : ∃ K, LipschitzWith K (F.last B)
  arrival : ∀ θ, ∃ p, Arrival g P H p (corner F B θ)
  terminal : ∀ θ p,
    let x := corner F B θ
    Arrival g P H p x →
      Ici 0 ⊆ g.life P p ∧
      ∃ v, Terminal g P p x v ∧ h.causal x v ∧
        bil (h.mat x) v v = 0 ∧ F.dΩ x ⬝ᵥ v < 0
  crease : ∃ θ, Fold g P H (corner F B θ)
  nondiff : ∀ θ, Fold g P H (corner F B θ) →
    (¬ ∃ L, HasJacAt (sph 2) line (F.cut B) L θ) ∧
    (¬ ∃ L, HasJacAt (sph 2) line (F.last B) L θ)

end History

open History

structure Historical (g : Lor N) (M P H : Set N) (h : Lor N) (B D : Set N)
    (F : Sky N) : Prop where
  corners : CornerFacts g P H h B F
  lipHorizon : ∀ x ∈ H, ∃ C : GraphBox P M, x ∈ C.e.source
  incoming : ∀ x ∈ H, ∃ v, g.Incoming H x v
  blackNear : ∀ x, g.CreaseAt H x → ∀ᶠ y in 𝓝 x, y ∈ M →
    ∀ q ∈ B \ M, ¬ h.Causal B y q
  noTrap : ∀ S i, g.WeakTrap P S i → ∀ x, ∀ q ∈ D \ P, ¬ h.Causal D (i x) q

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
