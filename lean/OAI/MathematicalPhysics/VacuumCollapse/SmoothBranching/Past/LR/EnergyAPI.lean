module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API

/-!
# The interior vector-field argument: energy interface

This file separates out the energy argument,
in a setting of generic wave and Hardy fields. The main hypothesis
`response` says that on a slice with pointwise gradient estimates at
a few orders below the top, the system has certain structure:

* metric perturbations from flat are sufficiently good for energy
  estimates;
* the forcing terms satisfy pointwise bounds for every field, even
  after commutation through top order, allowing a loss from those
  fields themselves and their gradients. (This loss will ultimately
  be absorbed in the spacetime estimate.)

There are also estimates initially and in a boundary collar; we can
also impose a sector with an outflow edge.

Under these hypotheses, `Energy.Estimate` gives pointwise gradient bounds
throughout (losing three orders).

In `wide` mode we have rough data on the collar; in `leg` mode we need
better estimates in the interior. These modes use different currents
and accordingly have some different technical hypotheses on powers
of weights, metric, and data bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ### Basic geometry -/

/-- Tangential vector. -/
def tangent (i : Fin 3) (p : V 4) : V 4 :=
  tx (n p i) (Pi.single i 1)

/-- Good derivative. -/
def X {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : V 4 → E) (p : V 4) : E :=
  pd i.succ f p + n p i • pd 0 f p

/-- The slab is `region` intersected with nonnegative superlevel set of `φ`.
This last condition is used to set an optional outflow wall. -/
structure Slab where
  a : ℝ
  b : ℝ
  φ : V 4 → ℝ

def Slab.here (s : Slab) (p : V 4) : Prop :=
  region s.a s.b p ∧ 0 ≤ s.φ p

def nearEdge (p : V 4) : Prop :=
  t p - 2 ≤ rad (sp p)

/-- Transversality to radial lines on slices, and conormal first
derivative control. -/
structure Sector (s : Hy Slab) : Prop where
  smooth : Ev (∀ p, region s.a s.b p → ContDiffAt ℝ 1 s.φ p)
  upper {p : Hy (V 4)} : Ev (s.here p) → Ev (s.φ p ≤ 1) → ∀ i, Z i s.φ p ≲ 1
  lower : ∃ c : ℝ, 0 < c ∧ Ev (∀ p, s.here p → s.φ p ≤ 1 →
    c ≤ Q p * (grad s.φ p ⬝ᵥ tx 0 (n p)))

/-- The negative gradient is timelike with consistent orientation.
`A` is inverse principal matrix. -/
def outflow (A : Mat 4 4) (dφ : V 4) : Prop :=
  bil A dφ dφ < 0 ∧ 0 < bil A (Pi.single 0 1) dφ

namespace Energy

/-! ### Systems -/

inductive Mode | wide | leg
  deriving DecidableEq

/-- Monomial cost, a constant times two powers. -/
structure Cost where
  c : ℝ
  α : ℝ
  β : ℝ

def Cost.atPair (w : Cost) (t₀ q : ℝ) : ℝ :=
  w.c * t₀ ^ w.α * q ^ w.β

def Cost.val (w : Cost) (p : V 4) : ℝ :=
  w.atPair (t p) (Q p)

/-- Powers in suitable ranges. They will give both exponents on
wave energy weights strictly negative. -/
structure Cost.WaveOk (w : Cost) (m : Mode) (z : ℝ) : Prop where
  pos : 0 < w.c
  t_range : 2 + 2 * w.α ∈ Set.Icc (2 * z) 2
  Q_range : (if m = .leg then 2 else 1) + 2 * w.β ∈ Set.Icc (2 * z) 2

structure Cost.HardyOk (w : Cost) (z : ℝ) : Prop where
  pos : 0 < w.c
  Q_lower : z ≤ w.β

structure System (ι ρ : Type) where
  slab : Slab
  σ : ℝ → ℝ
  A : V 4 → Mat 4 4
  wave : ι → V 4 → ℝ
  hardy : ρ → V 4 → ℝ
  waveCost : ι → Cost
  hardyCost : ρ → Cost

variable {ι ρ : Type}

section
variable (s : System ι ρ)

def System.d (i : ι) : V 4 → ℝ :=
  (s.waveCost i).val

def System.e (i : ρ) : V 4 → ℝ :=
  (s.hardyCost i).val

end

/-! ### Local estimates -/

/-- Small perturbation with a gain in the longitudinal component.
In Leg we ask also for a gain in the components with just one such
slot. -/
structure Small (m : Mode) (z : Hy ℝ) (p : Hy (V 4)) (b : Hy (Mat 4 4)) : Prop where
  size : ‖b‖ ≲ z ^ 3
  two : bil b (η p) (η p) ≲ z ^ 3 * θ p
  one : m = .leg → ‖b *ᵥ η p‖ ≲ z ^ 3 * Real.sqrt (θ p)

/-- Metric and first derivative estimates that suffice for our currents. -/
structure Coeff (m : Mode) (z : Hy ℝ) (p : Hy (V 4)) (A : Hy (V 4 → Mat 4 4)) : Prop where
  val : Small m z p (A p - eta 4)
  scale : Small m z p (Z 0 A p)
  der (i : Fin 4) : Real.sqrt (θ p) * ‖pd i A p‖ ≲ z ^ 3 / t p
  two (i : Fin 4) : bil (pd i A p) (η p) (η p) ≲ z ^ 3 / t p
  div_est : (∑ i, (pd i A p *ᵥ η p) i) ≲ z ^ 3 / t p

/-- Incoming wave data for both modes and both initial and collar uses.
Costs include slack in the small factor `z`. -/
structure WaveData (m : Mode) (z : Hy ℝ) (p : Hy (V 4)) (d : Hy ℝ) (u : Hy (V 4 → ℝ)) :
    Prop where
  der (i : Fin 4) : pd i u p ≲ z ^ 3 * d
  val : m = .leg → u p ≲ z ^ 3 * d * Q p
  scale : m = .leg → Z 0 u p ≲ z ^ 3 * d * Q p
  good : (m = .leg ∨ Ev (nearEdge p)) →
    ∀ i : Fin 3, X i u p ≲ z ^ 3 * d * Real.sqrt (θ p)

/-- Lower order bounds used in the response hypothesis and then
obtained throughout. -/
def Low (s : Hy (System ι ρ)) (N : ℕ) (p : Hy (V 4)) : Prop :=
  ∀ (i : ι) (I : List (Fin 4)), I.length ≤ N - 3 →
    ∀ a : Fin 4, pd a (Zpow I (s.wave i)) p ≲ s.d i p

/-- The loss `l` measures normalized size of wave gradients,
with extra weight for good derivatives, and Hardy field values. -/
structure High (s : Hy (System ι ρ)) (N : ℕ) (p : Hy (V 4)) (l : Hy ℝ) : Prop where
  one : Ev (1 ≤ l)
  der (i : ι) (I : List (Fin 4)) : I.length ≤ N →
    ∀ a : Fin 4, pd a (Zpow I (s.wave i)) p ≲ l * s.d i p
  good (i : ι) (I : List (Fin 4)) : I.length ≤ N →
    ∀ a : Fin 3, X a (Zpow I (s.wave i)) p ≲ l * Real.sqrt (θ p) * s.d i p
  val (i : ρ) (I : List (Fin 4)) : I.length ≤ N →
    Zpow I (s.hardy i) p ≲ l * s.e i p

/-- Response estimates: principal matrix control and forcing bounds. -/
structure Response (s : Hy (System ι ρ)) (N : ℕ) (m : Mode) (p : Hy (V 4)) : Prop where
  coeff : Coeff m (s.σ (t p)) p s.A
  wave {l : Hy ℝ} : High s N p l → ∀ (i : ι) (I : List (Fin 4)), I.length ≤ N →
    wavePrincipal (s.A p) (Zpow I (s.wave i)) p ≲
      l * (s.σ (t p)) ^ 3 * s.d i p / t p
  hardy {l : Hy ℝ} : High s N p l → ∀ (i : ρ) (I : List (Fin 4)), I.length ≤ N →
    ∀ a : Fin 4,
      pd a (Zpow I (s.hardy i)) p ≲ l * (s.σ (t p)) ^ 3 * s.e i p / Q p

/-! ### The estimate -/

structure Regular (s : System ι ρ) (N : ℕ) (p : V 4) : Prop where
  symm : ∀ᶠ q in 𝓝 p, (s.A q).IsSymm
  coeff : ContDiffAt ℝ 1 s.A p
  wave (i : ι) : ContDiffAt ℝ ↑(N + 2 : ℕ) (s.wave i) p
  hardy (i : ρ) : ContDiffAt ℝ ↑(N + 2 : ℕ) (s.hardy i) p

structure Valid (s : Hy (System ι ρ)) (N : ℕ) (m : Mode) : Prop where
  order : 3 ≤ N
  late : Near atTop s.slab.a
  sector : Sector s.slab
  wall : Ev (∀ p, s.slab.here p → s.slab.φ p ≤ 1 → outflow (s.A p) (grad s.slab.φ p))
  regular : Ev (∀ p, s.slab.here p → Regular s N p)
  weights : Ev (∀ r ∈ Set.Icc s.slab.a s.slab.b, 0 < s.σ r ∧
    (∀ i, (s.waveCost i).WaveOk m (s.σ r)) ∧
    (∀ i, (s.hardyCost i).HardyOk (s.σ r)))
  small {r : Hy ℝ} : Ev (r ∈ Set.Icc s.slab.a s.slab.b) →
    s.σ r ≺ 1 ∧ s.σ r * Real.log r ≲ 1
  wave {p : Hy (V 4)} : Ev (s.slab.here p) → Ev (t p = s.slab.a ∨ nearEdge p) →
    ∀ (i : ι) (I : List (Fin 4)), I.length ≤ N →
      WaveData m (s.σ (t p)) p (s.d i p) (Zpow I (s.wave i))
  hardy {p : Hy (V 4)} : Ev (s.slab.here p) → Ev (nearEdge p) →
    ∀ (i : ρ) (I : List (Fin 4)), I.length ≤ N →
      Zpow I (s.hardy i) p ≲ (s.σ (t p)) ^ 3 * s.e i p
  response {p : Hy (V 4)} : Ev (s.slab.here p) →
    (∀ q : Hy (V 4), Ev (s.slab.here q) → Ev (t q = t p) → Low s N q) →
    Response s N m p

class Estimate : Prop where
  low {ι ρ : Type} [Fintype ι] [Fintype ρ] {s : Hy (System ι ρ)} {N : ℕ} {m : Mode} :
    Valid s N m → ∀ p : Hy (V 4), Ev (s.slab.here p) → Low s N p

end Energy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
