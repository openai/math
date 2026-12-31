module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.Embark
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffNear

/-!
# Perturbing a compact AP family

Stability when perturbing the old starting face, in particular when
chopping. On some band around the starting advanced time, the shear
of each family must still agree with its respective old solution.

We also state individual agreement with the old solution (the seam),
smooth extendibility at scri, and approximability of the late part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank

set_option autoImplicit false
@[expose] public section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

/-- Shear agreement with the collar. -/
def DockAt (T : Tank) (e : Embark) (r : ℝ) (S : Beam) : Prop :=
  ∀ v ∈ Embark.band T.a r, ∀ q : Q, q ≠ 0 → S (v, q) = e.S (v, q)

def Dock (T : Tank) (e : Embark) (r : ℝ) (c : Param → Chest) : Prop :=
  ∀ᶠ z in 𝓝ˢ params, T.DockAt e r (c z).S

/-- Agreement in the spacetime AP field near the face, uniform in parameters. -/
def Seam (T : Tank) (e : Embark) (c : Param → Chest) : Prop :=
  ∃ δ > 0, ∀ᶠ z in 𝓝ˢ params,
    ∀ p ∈ e.ribbon T.a δ, T.a ≤ p.v → p.w ≤ T.W T.a + δ → (c z).u p = e.u p

/-- Existence of an extension smooth at scri, for an individual family member. -/
def Coat (T : Tank) (Z : ℝ) (c : Chest) : Prop :=
  ∃ u : Pt → State, IsEquiv u ∧ ∀ p ∈ (T.box Z).base, ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ u q ∧ (T.a ≤ q.v → 0 ≤ q.w → u q = c.u q)

namespace Stability

/-- Admissible shear family at a parameter. -/
structure Data (T : Tank) (e : Embark) (r : ℝ) (S : Param → Beam) (z : Param) : Prop where
  dock : T.DockAt e r (S z)
  live : Live T.L (S z) (Ici T.a)
  cd : ∀ p : Sky, T.a ≤ p.1 → p.2 ≠ 0 →
    ContDiffAt ℝ ∞ (Function.uncurry S) (z, p)
  tail : ∀ p : Sky, p.1 ∈ Icc 0 1 → p.2 ≠ 0 →
    ContDiffAt ℝ ∞ (fun x : Param × Sky => tail (S x.1) x.2) (z, p)

end Stability

/-- A perturbation of admissible inputs. -/
structure Change (T : Tank) (n : ℕ) (r : ℝ) (e : Embark) (c : Param → Chest)
    (E : ℕ → Embark) (S : ℕ → Param → Beam) : Prop where
  good : ∀ᶠ i in atTop, (E i).Good n T.a r
  conv : Embark.Conv n T.a E e
  data : ∀ᶠ y in atTop ×ˢ 𝓝ˢ params, Stability.Data T (E y.1) r (S y.1) y.2
  tends : StrongNear n atTop (fun i => Function.uncurry (S i))
    (fun x => (c x.1).S x.2) (params ×ˢ {p | T.a ≤ p.1 ∧ p.2 ≠ 0})

/-- The resulting perturbation conclusion. Ordinary convergence at positive
depth; at scri above the corner we have convergence on pullback by a power. -/
structure Reply (T : Tank) (k : ℕ) (Z : ℝ) (c : Param → Chest)
    (E : ℕ → Embark) (S : ℕ → Param → Beam) (d : ℕ → Param → Chest) : Prop where
  shear : ∀ i z, (d i z).S = S i z
  runs : ∀ᶠ i in atTop, T.Runs k Z (E i).inlet (d i)
  tends : StrongNear k atTop (fun i x => (d i x.1).u x.2) (fun x => (c x.1).u x.2)
    (params ×ˢ {p ∈ (T.box Z).set | 0 < p.w})
  power : ∃ m : ℕ, 0 < m ∧ Even m ∧
    ∀ x ∈ params ×ˢ {p : Pt | p.power m ∈ (T.box Z).set ∧ T.a < p.v},
    TendsCAt k atTop (fun i y => (d i y.1).u (y.2.power m)) (fun y => (c y.1).u (y.2.power m)) x

class PerturbAPI : Prop where
  change (k : ℕ) : ∃ n, k + 2 ≤ n ∧
    ∀ {T : Tank} {Z r : ℝ} {e : Embark} {c : Param → Chest} {E S},
      e.Good n T.a r → T.Runs n Z e.inlet c → T.Dock e r c →
      T.Change n r e c E S → ∃ d, T.Reply k Z c E S d
  seam {T : Tank} {Z r : ℝ} {e : Embark} {c : Param → Chest} :
    e.Good 2 T.a r → T.Runs 2 Z e.inlet c → T.Dock e r c → T.Seam e c
  improve (k : ℕ) : ∃ n, k + 2 ≤ n ∧
    ∀ {T : Tank} {Z r : ℝ} {e : Embark} {c : Param → Chest},
      e.Good n T.a r → T.Runs n Z e.inlet c → T.Dock e r c →
      ∀ z ∈ params, T.Coat Z (c z) ∧ Chest.Approx k Z (c z)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank
