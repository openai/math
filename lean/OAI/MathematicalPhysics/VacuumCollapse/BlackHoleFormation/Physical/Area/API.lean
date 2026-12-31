module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# Horizon area inputs; area proofs contract
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} (g : Lor M) (U E : Set M)

/-- Achronal horizon with future complete generators, and compact sections. -/
structure Horizon : Prop where
  subset : E ⊆ U
  achronal : ∀ x ∈ E, ∀ y ∈ E, ¬ g.Chron U x y
  generators : ∀ x ∈ E, ∃ p : Tangent M,
    p.base = x ∧ g.IsCausal p ∧ p.vec ≠ 0 ∧ g.normSq p = 0 ∧
      ∀ t : ℝ, 0 ≤ t → g.Lives U p t ∧ g.pos U p t ∈ E
  compact : ∀ S, Slice g U S → IsCompact (S ∩ E)

/-- Weaker variant, not requiring generator completeness. -/
structure HorizonW : Prop where
  subset : E ⊆ U
  closed : closure E ∩ U ⊆ E
  achronal : ∀ x ∈ E, ∀ y ∈ E, ¬ g.Chron U x y
  more : ∀ x ∈ E, ∃ y ∈ E, x ≠ y ∧ g.Causal U x y
  compact : ∀ S, Slice g U S → IsCompact (S ∩ E)

/-- E locally regular hypersurface. -/
def Level (x : M) : Prop :=
  ∃ f : M → ℝ, CdAt M line 4 f x ∧ jac M line f x ≠ 0 ∧
    ∀ᶠ z in 𝓝 x, z ∈ E ↔ f z = 0

/-- Regular late cut. -/
structure Cut (D : Set (sph 2)) (c : sph 2 → M) : Prop where
  domain : IsOpen D
  mem : MapsTo c D E
  separated : ∀ x ∈ D, ∀ y ∈ D, g.Causal U (c x) (c y) → x = y
  cd : ∀ x ∈ D, CdAt (sph 2) M 3 c x
  pos : ∀ x ∈ D, 0 < densitySq g c x
  level : ∀ x ∈ D, Level E (c x)

/-- Regular late cuts approx. Kerr area density, capturing every generator from given compact. -/
def Late (k : sph 2 → Mat 2 2) : Prop :=
  ∀ K ⊆ E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (D : Set (sph 2)) (c : sph 2 → M), Cut g U E D c ∧ Dᶜ.Subsingleton ∧
      K ⊆ g.past U (c '' D) ∧
      ∀ x ∈ D, |densitySq g c x - (k x).det| ≤ ε

class API : Prop where
  cofinal {M : Mfd 4} {g : Lor M} {U S : Set M} :
    g.Regular ∞ U → g.Cauchy U S → Cofinal g U
  visible {M : Mfd 4} {g : Lor M} {U V : Set M} {n : News} :
    g.Retarded U n → g.PastSet U V →
      (∀ S, Slice g U S → IsCompact (S \ V)) → ∃ S, Slice g U S ∧ S ⊆ V
  small {M : Mfd 4} {g : Lor M} {U E : Set M} :
    g.Regular ∞ U → HorizonW g U E → MiddleUpper g U E
  area {M : Mfd 4} {g : Lor M} {U E S : Set M} {k : sph 2 → Mat 2 2} :
    g.Vacuum ∞ U → g.Cauchy U S → Horizon g U E → Late g U E k → EndArea g U E k

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
