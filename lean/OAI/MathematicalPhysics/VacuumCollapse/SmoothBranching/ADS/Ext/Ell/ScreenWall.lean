module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Germ

/-!
# Boundary calculations at the Schwarzschild screen

ADS qscreen, stationary inverse. Facts about the operator in `Ell.Boundary`, including
its role in the elliptic estimate. We work with through-screen fields (for derivatives)
but the equation and Hölder bounds only need to hold up to the closed boundary.

* `BoundaryAlgebra`: projection, linearity, data bounds.
* `BoundaryTheory`: convergence, local Schauder estimate through the screen
  at the boundary-condition orders (i.e. data measured at the indicated regularities),
  and smoothness for solutions with smooth data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Ax Chart Engine
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Face

/-- Smoothness of the rows of a datum. -/
def Polished {k : Rank} (d : Door k) : Prop :=
  Smooth d.1 ∧ Smooth d.2.1 ∧ Smooth d.2.2.1

theorem OK.polished {k} {d : Door k} (h : OK k d) : Polished d :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Tangential projections. -/
structure Projections (n : S2) : Prop where
  cut_add (u v) : cut n (u+v) = cut n u + cut n v
  cut_smul (c : ℝ) (u) : cut n (c • u) = c • cut n u
  cut_symm ⦃u : M₄⦄ : u.IsSymm → (cut n u).IsSymm
  cut_idem (u) : cut n (cut n u) = cut n u
  cut_gam : cut n (gam n) = gam n
  tr_add (u v) : tr n (u+v) = tr n u + tr n v
  tr_smul (c : ℝ) (u) : tr n (c • u) = c * tr n u
  tr_cut (u) : tr n (cut n u) = tr n u
  tr_gam : tr n (gam n) = 3
  tf_add (u v) : tf n (u+v) = tf n u + tf n v
  tf_smul (c : ℝ) (u) : tf n (c • u) = c • tf n u
  tf_symm ⦃u : M₄⦄ : u.IsSymm → (tf n u).IsSymm
  cut_tf (u) : cut n (tf n u) = tf n u
  tr_tf (u) : tr n (tf n u) = 0
  tf_gam : tf n (gam n) = 0
  tf_cut (u) : tf n (cut n u) = tf n u
  tf_idem (u) : tf n (tf n u) = tf n u

end Face

open Face

class BoundaryAlgebra : Prop where
  proj (n) : Projections n
  kin_add (h h' : V 4 → M₄) (l v l' v') :
    kin (h+h') (l+l') (v+v') = kin h l v + kin h' l' v'
  kin_smul (h : V 4 → M₄) (c l v) :
    kin (c • h) (c*l) (c*v) = c • kin h l v

  trace_exists :
    ∃ T : S2 → ((M₄ × (Fin 4 → M₄)) →L[ℝ] (M₄ × V 4)),
      Smooth T ∧
      ∀ (n : S2) (h : V 4 → M₄), DifferentiableAt ℝ h (pt n) →
        T n (h (pt n), fun i => pd i h (pt n)) = (bend h n, B h (pt n))
  B_add {h h' : V 4 → M₄} {n} :
    DifferentiableAt ℝ h (pt n) → DifferentiableAt ℝ h' (pt n) →
    B (h+h') (pt n) = B h (pt n) + B h' (pt n)
  B_smul {h : V 4 → M₄} {n} :
    DifferentiableAt ℝ h (pt n) → ∀ c : ℝ,
    B (c • h) (pt n) = c • B h (pt n)
  bend_add {h h' : V 4 → M₄} {n} :
    DifferentiableAt ℝ h (pt n) → DifferentiableAt ℝ h' (pt n) →
    bend (h+h') n = bend h n + bend h' n
  bend_smul {h : V 4 → M₄} {n} :
    DifferentiableAt ℝ h (pt n) → ∀ c : ℝ,
    bend (c • h) n = c • bend h n

  bc_add {k : Rank} {R} {u u' : V 4 → k.R} :
    GoodR R → SWeak k R u → SWeak k R u' → ∀ a a',
    bc k (u+u') (a+a') = bc k u a + bc k u' a'
  bc_smul {k : Rank} {R} {u : V 4 → k.R} :
    GoodR R → SWeak k R u → ∀ a (c : ℝ),
    bc k (c • u) (c • a) = c • bc k u a
  bc_polished {k : Rank} {R} {u : V 4 → k.R} :
    GoodR R → SOK k R u → ∀ a, Polished (bc k u a)
  bc_congr {k : Rank} {R} {u u' : V 4 → k.R} :
    GoodR R → SWeak k R u → SWeak k R u' → Set.EqOn u u' (screenDom R) →
    ∀ a, bc k u a = bc k u' a

  ok_zero (k) : OK k 0
  ok_add {k} {d d' : Door k} : OK k d → OK k d' → OK k (d+d')
  ok_smul {k} {d : Door k} : OK k d → ∀ c : ℝ, OK k (c • d)
  bound_mono {k α C C'} {d : Door k} : Bound k α C d → C ≤ C' → Bound k α C' d
  bound_add {k α C C'} {d d' : Door k} : Bound k α C d → Bound k α C' d' →
    Polished d → Polished d' → Bound k α (C+C') (d+d')
  bound_smul {k α C} {d : Door k} : Bound k α C d → Polished d →
    ∀ c : ℝ, Bound k α (|c| * C) (c • d)
  bound_zero (k α) : Bound k α 0 0
  exists_bound {k α} {d : Door k} : Polished d → Goodα α → ∃ C, Bound k α C d

namespace Face

export BoundaryAlgebra (proj kin_add kin_smul B_add B_smul bend_add bend_smul
  bc_add bc_smul bc_polished bc_congr)

alias OK.zero := BoundaryAlgebra.ok_zero
alias OK.add := BoundaryAlgebra.ok_add
alias OK.smul := BoundaryAlgebra.ok_smul
alias Bound.mono := BoundaryAlgebra.bound_mono
alias Bound.add := BoundaryAlgebra.bound_add
alias Bound.smul := BoundaryAlgebra.bound_smul
alias Bound.zero := BoundaryAlgebra.bound_zero
alias Polished.exists_bound := BoundaryAlgebra.exists_bound

open Ultra Ell.Reg

/-- Convergence to a limiting datum, including at varying points. -/
def NearDoor {k} (d : Hy (Door k)) (v : Door k) : Prop :=
  Halo v.2.2.2 d.2.2.2 ∧
    ∀ n : S2, ∀ m : Hy S2, Halo n.1 m.1 →
      Halo (v.1 n) (d.1 m) ∧ Halo (v.2.1 n) (d.2.1 m) ∧
      Halo (v.2.2.1 n) (d.2.2.1 m)

/-- A point and the portion of its halo on the domain. -/
def collar (R : Hy ℝ) (x : V 4) (y : Hy (V 4)) : Prop :=
  Halo x y ∧ Ev (y ∈ screenDom R)

end Face

open Ultra Ell.Reg

class BoundaryTheory : Prop where
  /-- Continue a field through the boundary, given domain-only regularity. -/
  extend {k : Rank} {d : ℕ∞ω} {u : V 4 → k.R} :
    d ≤ ∞ → ContDiffOn ℝ d u (screenDom 0) →
    (∀ x ∈ screenDom 0, k.Symm (u x)) →
    (∀ x ∈ screenDom 0, StationaryAt u x) →
    (∀ x ∈ screenDom 0, k.pull inversion (u (inversion *ᵥ x)) = u x) →
    ∃ v, SRegular k d 0 v ∧ Set.EqOn v u (screenDom 0)

  /-- Convergence of jets at the screen implies convergence of the data. -/
  bc_near {k : Rank} {R : Hy ℝ} {u : Hy (V 4 → k.R)} {v : V 4 → k.R} :
    Ev (GoodR R) → Ev (SWeak k R u) → SWeak k 0 v →
    (∀ x : V 4, srad x = 3 → ∀ y : Hy (V 4), Halo x y → Ev (srad y = 3) →
      Halo (jetTwo v x) (jetTwo u y)) →
    ∀ a : Hy Aux, ∀ b : Aux, Halo b a → NearDoor (bc k u a) (bc k v b)

  /-- Local boost at a screen point. -/
  boost {k : Rank} {α : ℝ} {R : Hy ℝ} {u f : Hy (V 4 → k.R)} {a : Hy Aux} {x : V 4} :
    Goodα α → Ev (GoodR R) → Ev (SOK k R u) → Ev (SEq k R u f) →
    Ev (Face.Bound k α 1 (bc k u a)) → ‖a‖ ≲ 1 → srad x = 3 →
    (∀ y : Hy (V 4), collar R x y → ‖u y‖ ≲ 1) →
    HC α 0 (collar R x) f 1 →
    HC α 2 (collar R x) u 1

  /-- Smoothness for a solution; modifies it on the wrong side if needed. -/
  upgrade {k : Rank} {α p C : ℝ} {u f : V 4 → k.R} {a : Aux} :
    Goodα α → GoodP p → SWeak k 0 u → SBdX α p 0 C u →
    SOK k 0 f → SEq k 0 u f → Polished (bc k u a) →
    ∃ v : V 4 → k.R, SOK k 0 v ∧ Set.EqOn v u (screenDom 0) ∧
      SBdX α p 0 C v ∧ SEq k 0 v f ∧ bc k v a = bc k u a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
