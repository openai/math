module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Basic

/-!
# Cartan Yang–Mills operator

Definitions used for the incoming radiation theorem. As in §N of CLK we prepare
characteristic data, solve reduced hyperbolic equations from the cone, then propagate
the constraints. To economize on variables and geometry we use an alternative regular
conformal system: the tractor connection itself satisfies Yang–Mills in conformal
vacuum. The direct characteristic preparation and constraint propagation are both
done for this system. There is no divided Weyl unknown.

Here everything is in coordinates and in a fixed compact tractor gauge (see `Cartan.Basic`).
`ym A` is the Yang–Mills current. `reduced A s` adds the gauge-fixing term, still parametrized
by an arbitrary adjoint field `s`; the wave reduction will take `s` of Lorenz type relative
to a reference coframe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

variable (A : Conn)

def gInv (x : V 4) : Mat 4 4 := (metric (A x))⁻¹

def Gamma : V 4 → T3 4 :=
  Coord.christ (fun y => metric (A y))

/-- Covariant derivative for endomorphisms. -/
def adD (s : V 4 → Mat 6 6) (x : V 4) (i : Fin 4) : Mat 6 6 :=
  pd i s x + A x i * s x - s x * A x i

/-- Derivative on tractor and spacetime slots together. -/
def nablaF (x : V 4) (i j k : Fin 4) : Mat 6 6 :=
  pd i (F A) x j k + A x i * F A x j k - F A x j k * A x i -
    (∑ l, Gamma A x l i j • F A x l k) -
    (∑ l, Gamma A x l i k • F A x j l)

/-- Yang–Mills current. -/
def ym (x : V 4) (k : Fin 4) : Mat 6 6 :=
  ∑ i, ∑ j, gInv A x i j • nablaF A x i j k

/-- Reduced Yang–Mills operator with a gauge-fixing term. -/
def reduced (s : V 4 → Mat 6 6) (x : V 4) (k : Fin 4) : Mat 6 6 :=
  ym A x k + adD A s x k

/-- Auxiliary three-form for the normality subsidiary system. Equals the exterior
derivative of K (using tractor connection). -/
def dK (x : V 4) (i j k : Fin 4) : V 6 :=
  F A x j k *ᵥ e (A x) i +
    F A x k i *ᵥ e (A x) j +
    F A x i j *ᵥ e (A x) k

class YMAPI : Prop where
  bianchi {A : Conn} {x : V 4}
      (ha : Regular A 2 x) (i j k : Fin 4) :
    nablaF A x i j k + nablaF A x j k i + nablaF A x k i j = 0

  ym_cd {A : Conn} {x : V 4} (ha : Regular A ∞ x) :
    ContDiffAt ℝ ∞ (ym A) x

  ym_skew {A : Conn} {x : V 4} (ha : Regular A 2 x) (i : Fin 4) :
    skew (ym A x i)

  reduced_skew {A : Conn} {x : V 4} {s : V 4 → Mat 6 6}
      (ha : Regular A 2 x) (hs : DifferentiableAt ℝ s x)
      (sk : ∀ᶠ y in 𝓝 x, skew (s y)) (i : Fin 4) :
    skew (reduced A s x i)

  reduced_congr {A B : Conn} {x : V 4} {s t : V 4 → Mat 6 6}
      (hab : A =ᶠ[𝓝 x] B) (hst : s =ᶠ[𝓝 x] t) :
    reduced A s x = reduced B t x

  reduced_pullback {A : Conn} {x : V 4} {s : V 4 → Mat 6 6} {f : V 4 → V 4}
      (hf : ContDiffAt ℝ 3 f x) (hd : (jacmat f x).det ≠ 0)
      (ha : Regular A 2 (f x)) (hs : DifferentiableAt ℝ s (f x)) :
    reduced (pullback A f) (s ∘ f) x = pullback (reduced A s) f x

  reduced_boost {A : Conn} {x : V 4} {s : V 4 → Mat 6 6} {h : Mat 6 6} {d : ℝ}
      (ha : Regular A 2 x) (hs : DifferentiableAt ℝ s x)
      (hi : hᵀ * tau * h = tau) (hx : h *ᵥ X = d • X) (i : Fin 4) :
    reduced (fun y j => h * A y j * h⁻¹) (fun y => d ^ 2 • (h * s y * h⁻¹)) x i =
      d ^ 2 • (h * reduced A s x i * h⁻¹)

  /-- Yang–Mills follows from normality and a parallel tractor (where it gives
  a physical scale). Also holds at boundary points by density. -/
  ym_vanish {A : Conn} {x : V 4} {I : V 4 → V 6}
      (ha : Regular A 2 x)
      (hx : x ∈ closure (interior {y | Normal A y ∧ ContDiffAt ℝ 2 I y ∧
        D A I y = 0 ∧ pair (I y) X ≠ 0})) :
    ym A x = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
