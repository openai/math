module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Interface for axial reduction

Specification of the conclusions, packaging circuits and compatibility
results for the three systems, with readings for WKB applications.
See `Axial.Reduction` for an instance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

open ER Circuit
open scoped Topology

@[expose] public section

variable {ι V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coupling term of a twin system. `A` denotes its coefficients
(pulled back to optical coordinates; typically with extensions). -/
def Ops.couple (O : Ops (X 4 → V)) {k : Shape} (A : Wave.LinearEq k.Idx) :
    Coupling k (X 4 → V) :=
  fun h i x =>
    let p := (A x).p
    ((∑ a, ∑ b, p.c a b • O.reg a.succ (O.reg b.succ (h i)) x) +
      ∑ a, (2 * p.d a) • O.reg a.succ (O.reg 0 (h i)) x) +
    ∑ d, ∑ j, (A x).low d i j • (d.elim (h j) (fun a => O.reg a (h j))) x

/-- A field in the regular chart, C² and identified locally with one in
the box (where we use the field-index-first convention instead). -/
structure Rel (B : Box) (x : X 4) [Fintype ι]
    (u : X 4 → ι → V) (h : ι → X 4 → V) : Prop where
  c2 : CAt 2 u (B.y x)
  eq : ∀ i, h i =ᶠ[𝓝 x] fun z => u (B.y z) i

/-- Coefficients of failure of the vacuum assumptions. -/
def defects : Set Coef :=
  {c | ∃ i, Agree c.val (fun B x => B.error (B.y x) i)}

/-- A coefficient class useful around the reading collars. -/
inductive Basic : Coef → Prop
  | tagged {k} {c : Coef} : c.In k → Basic c
  | inv : Basic (Coef.mk _ .depth_inv)
  | mul {a b} : Basic a → Basic b → Basic (a * b)
  | add {a b} : Basic a → Basic b → Basic (a + b)

/-- Order on the field argument and budget for coefficients, for WKB
estimates. Loss is order × frequency exponent + budget × coefficient price.
Both signed (starting at circuit zero allows arbitrarily negative budget). -/
inductive OrderCost : ℤ → ℤ → Circuit ι → Prop
  | zero n r : OrderCost n r 0
  | var i : OrderCost 0 0 (var i)
  | add {n r x y} : OrderCost n r x → OrderCost n r y → OrderCost n r (x + y)
  | neg {n r x} : OrderCost n r x → OrderCost n r (-x)
  | mul {n r c x} : Basic c → OrderCost n r x → OrderCost n r ((ops ι).mul c x)
  | pay {n r x} (c : Coef) :
      OrderCost n r x → OrderCost n (r + (c.cost+1)) ((ops ι).mul c x)
  | reg i {n r x} : OrderCost n r x → OrderCost (n+1) r ((ops ι).reg i x)
  | der i {n r x} : OrderCost n r x → OrderCost (n+1) r ((ops ι).der i x)
  | sol {m} (A : DMat m) (i) {n r x} :
      (∀ j, OrderCost n r (x j)) → OrderCost (n-1) r ((ops ι).sol A x i)
  | mono {n r p s x} : OrderCost n r x → n ≤ p → r ≤ s → OrderCost p s x

/-- Sharp order (no coefficient charge). -/
abbrev Ordered (n) (t : Circuit ι) := OrderCost n 0 t

/-- Regular components of a frame vector (as complex numbers). -/
def basis (B : Box) (x : X 4) (a : Fin 4) : Four ℂ :=
  fun i => CF.fr a i B x

/-- Agreement of a circuit implementation of the single wave operator with
the actual regular-coordinate operator. -/
def Represents {k : Shape} (P : Plan k) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {O : Ops (X 4 → V)} {B U}, O.On B U → ∀ {x}, x ∈ U →
    ∀ {u h}, Rel B x u h →
    ∀ i, P.phys O h i x = Twin.single (B.wave k) u (B.y x) i

/-- The compatibility and reading conclusions of the reduction.

* All shapes: the plan gives the true operator and a two-way reduction
  (modulo defects) as specified in `Axial.Plan`.
* Standalone auxiliary shapes: encoder especially simple.
* Reduced shape: encoded variables are constraint, shear, and a gauge
  vector of order -1, as follows:
  - `c_eq`: local reading of the actual constraint variation.
  - `lie_eq`: a circuit acts as the pure gauge operator.
  - `axial`: subtract that pure gauge for the encoded vector. Encoded
    shear is the TT screen part of the result divided by depth. Moreover
    the D-row can also be represented by circuits.
  - Further unconditional certificates: row zero (thus we achieve axial
    gauge); on pure gauge data, gauge vector recovered and shear zero.

Here the local readings are stated for fields that come with regular
coordinate representations as in `Rel`.
-/
structure Reduction (plan : (k : Shape) → Plan k) where
  phys {k} : Represents (plan k)
  forward (k) : (plan k).Forward defects
  backward (k) : (plan k).Backward defects

  aux_c {M : Type} [AddCommGroup M] (O : Ops M) (h) :
    (plan .c).enc O h 0 = h
  aux_x {M : Type} [AddCommGroup M] (O : Ops M) (h) :
    (plan .x).enc O h 0 = h

  /-- Pure gauge operator. -/
  lieOp : IdS → Circuit (Fin 4)
  /-- D-rows in axial gauge. -/
  row : Fin 4 → Circuit IdS

  z_order (i) : Ordered (-1) ((plan .red).encoder 2 i)

  c_eq {O : Ops (X 4 → ℂ)} {B U} : O.On B U → ∀ {x}, x ∈ U →
    ∀ {u : X 4 → Ten ℂ} {h}, Rel B x u h →
    ∀ i, (plan .red).enc O h 0 i x = B.frozen.linCℂ B.g u (B.y x) i

  lie_eq {O : Ops (X 4 → ℂ)} {B U} : O.On B U → ∀ {x}, x ∈ U →
    ∀ {v : X 4 → Four ℂ} {z}, Rel B x v z →
    ∀ i, O.eval z (lieOp i) x = B.frozen.Jℂ B.g v (B.y x) i

  axial {O : Ops (X 4 → ℂ)} {B U} : O.On B U → ∀ {x}, x ∈ U →
    ∀ {u : X 4 → Ten ℂ} {h}, Rel B x u h →
    ∀ {v : X 4 → Four ℂ}, Rel B x v ((plan .red).enc O h 2) →
    let r := u (B.y x) - B.frozen.Jℂ B.g v (B.y x)
    (∀ a, O.eval h (row a) x = Raw.bil r (basis B x 0) (basis B x a)) ∧
    (∀ i, (plan .red).enc O h 1 i x =
      Raw.readTT (fun a => basis B x (screen a)) r i / B.depth x)

  row_zero (a) : Fault ∅ ∅ (row a)
  pure_z (i : Fin 4) : Fault ∅ ∅ ((plan .red).enc (ops _) lieOp 2 i - var i)
  pure_q (i) : Fault ∅ ∅ ((plan .red).enc (ops _) lieOp 1 i)

end

private def trivialPlan (k : Shape) : Plan k where
  diag _ := {
    direct := 0
    mild := 0
    tail := 0
    fits_mild _ := .zero _
    fits_tail _ := .zero _
  }
  feeder := 0
  decoder := 0
  encoder := 0
  operator := 0

/-- A fixed choice of axial plan for each shape.
See `reduction` in `Axial.Reduction` for its properties. -/
public def design : (k : Shape) → Plan k :=
  letI : Nonempty ((k : Shape) → Plan k) := ⟨trivialPlan⟩
  Classical.epsilon fun p => Nonempty (Reduction p)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
