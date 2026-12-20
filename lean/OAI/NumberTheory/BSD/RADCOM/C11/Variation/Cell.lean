module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Unary
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Compare
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Defs

/-!
# Variational cell

Data/laws on a complete rank lattice with quaternionic probes.
Intended for one column frame in a column-chart system on all words.

* `Cell`, `Base`: structural ingredients independent of endpoint height
  and centering.
* `Fit`, `Dual`: additional conditions involving β, Euler, and centering.
* `Success`: EI and vertical-horizontal comparison.
* `Cylinder`: relating several cells at specific probes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open scoped RealInnerProductSpace
open OAI.NumberTheory.HeckeWeil.AR

/-- Vertical and horizontal degrees. -/
structure Cell (L : Type*) (D : Type) where
  d : Deg L (HMat D)
  h : QCol D → Deg L ℝ

namespace Cell

variable {L : Type*} {D : Type} (c : Cell L D)

/-- Evaluate in vertical degree. -/
abbrev probe (x : QCol D) := c.d.map fun g => g.quad x

/-- Pair with vertical degree. -/
abbrev test (Y : HMat D) := c.d.map fun g => ⟪g, Y⟫

abbrev realify [Fintype D] [DecidableEq D] (β : Beta) := c.d.map β.realify

variable [RankLat L]

structure Base : Prop where
  ebase : c.d.EBase
  closed : c.d.EClosed
  full (x) : (c.h x).Full
  reg (x) {U} : c.d.Reg U → (c.h x).Reg U
  agree (x) {U} : c.d.Reg U → (c.h x).deg U = (c.d.deg U).quad x
  continuous {ι : Type} [Fintype ι] {p : Pens ι L} :
    p.Nonneg → (∀ i, c.d.Reg (p.tgt i)) → ∀ t : ℝ,
    Continuous fun x => (c.h x).P p t
  scale {ι : Type} [Fintype ι] {p : Pens ι L} :
    p.Nonneg → (∀ i, c.d.Reg (p.tgt i)) → ∀ x t {s : ℝ}, 0 < s →
    (c.h (s • x)).P (p.scale (s^2)) (s^2*t) = s^2 * (c.h x).P p t

structure Fit (β : Beta) : Prop where
  top : c.d.deg ⊤ = 0
  lower (x) : (c.h x).slope.Lower (-(β.val⁻¹ * ‖x‖^2))
  upper (x) : (c.h x).slope.Upper (β.val⁻¹ * ‖x‖^2)

def Dual (β : Beta) (e : QEuler D) : Prop :=
  C10.DualVar β.val⁻¹ (fun x Y => e x.cov Y) c.test c.h ⊥ ⊤

/-- A horizontal variant with the same pressure tests used in comparison. -/
structure Variant (x : QCol D) (H : Deg L ℝ) : Prop where
  full : H.Full
  top : H.deg ⊤ = (c.h x).deg ⊤
  pressure {ι : Type} [Fintype ι] {p : Pens ι L} :
    p.Nonneg → (∀ i, c.d.Reg (p.tgt i)) → ∀ t, H.P p t = (c.h x).P p t

structure Success [Fintype D] [DecidableEq D] (β : Beta) (e : QEuler D) : Prop where
  ei : (c.realify β).EIGood (β.qe e)
  compare (x : QCol D) {H : Deg L ℝ} {vis : Set L} : c.Variant x H →
    vis ⊆ closure {U | c.d.Reg U} →
    (c.probe x).Compare H vis β.val (e x.cov x.cov)

variable {M N : Type*} {E I : Type}

/-- Cylinder map with a centred rank-one spectator.

`A` and `B` will be the selection matrices for left and spectator coordinates. -/
structure Cylinder (r : Cell M E) (w : Cell N I) [RankLat M] [RankLat N]
    (A : QMat D I) (B : QMat E I) (f : L → N) : Prop where
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  inf (U V) : f (U ⊓ V) = f U ⊓ f V
  sup (U V) : f (U ⊔ V) = f U ⊔ f V
  len_eq (U) : len (f U) = len U
  reg {U} : c.d.Reg U → w.d.Reg (f U)
  degree {U} : c.d.Reg U → ∀ x, (w.d.deg (f U)).quad x = (c.d.deg U).quad (A * x)
  vertical {ι : Type} [Fintype ι] {p : Pens ι L} {Y : HMat D} :
    p.Nonneg → (∀ i, c.d.Reg (p.tgt i)) → 0 ≤ Y → ∀ t,
    (w.test (Y.pull A)).P (p.map f) t = (c.test Y).P p t
  horizontal {ι : Type} [Fintype ι] {p : Pens ι L} :
    p.Nonneg → (∀ i, c.d.Reg (p.tgt i)) → ∀ x,
    ((w.h x).penalize (p.map f)).slope =
      ((c.h (A * x)).penalize p).slope * (r.h (B * x)).slope

end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
