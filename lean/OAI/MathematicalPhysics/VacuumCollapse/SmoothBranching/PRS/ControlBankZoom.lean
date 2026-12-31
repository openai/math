module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# The equation at a zoom

Near the vertices we work in a separate chart for each through-packet.
Use the canonical (`EAlg.Reduced`) encoding there. The changes of chart
and unknown between the chamber and zoom charts are affine; this is
critical to matching through *all* the stages of deletion, calibration
and continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Way
open scoped VacuumCollapse.Extensions.Matrix

open Matrix WJ EAlg House
open Render (VField)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open Control Cyl

/-! ## Equation -/

variable (W : Way)

/-- Exterior coordinate structure. -/
def bank (d : VField) : Bank.Mint :=
  ⟨W.g, d⟩

variable (d : VField) (i : UnitID)

/-- Pull setting and stress to the zoom chart.
Factored out a zoom length *overall*. -/
def zoomCoeff : X → Reduced.Param :=
  Reduced.params
    (fun z => pullS (W.basis i) 0
      (outS i.origin d (W.bank d).calib (W.blow i z)))
    (fun z => sigma (W.basis i *ᵥ z))
    (fun z => W.ζ i • (stressMat (W.basis i) *ᵥ
      lensStress (putAt i.origin) (W.bank d).baseStress (W.blow i z)))
    0

def zoomParam (z : X) : Reduced.Param :=
  if ‖z‖ ≤ 1 then W.ζ i • W.zoomCoeff d i z else 0

def zoomP (z : X) : LC SymIx ℝ :=
  Reduced.form.lin (W.zoomParam d i z, j2 (W.zoomBase i) z)

/-! ## Lifts -/

def affineLink (B : M) : N :=
  samples fun u =>
    (B 1 1 ^ 2)⁻¹ • (pullMat B *ᵥ Reduced.dBody u) + Reduced.size u • Reduced.scale

/-- From chamber amplitudes; linear part of change to zoom variables. -/
def H : N := affineLink (W.basis i)

/-- From exterior amplitudes on the tile. -/
def link (z : X) : N :=
  W.H i * House.outL i.origin W.g (W.blow i z)

/-- Lift chamber increment. -/
def load (f : Fabric) : Fabric :=
  fun z => W.H i *ᵥ f (W.blow i z)

/-- Lift chamber acceleration. -/
def acc (f : Fabric) : Fabric :=
  fun z => W.span i ^ 2 • W.load i f z

/-- Cartesian event. -/
def here (z : X) : X :=
  putAt i.origin (W.blow i z)

/-- Lift exterior increment. -/
def liftU (u : Fabric) : Fabric :=
  fun z => W.link i z *ᵥ u (W.here i z)

/-- Lift exterior wave. -/
def liftV (v : X × ℝ → G) (z : X × ℝ) : G :=
  W.link i z.1 *ᵥ v (W.here i z.1, z.2)

def liftPhi (φ : X → ℝ) (z : X) : ℝ :=
  φ (W.here i z)

/-- Lift exterior acceleration. -/
def liftR (f : Fabric) : Fabric :=
  fun z => W.span i ^ 2 • W.liftU i f z

/-- Lift exterior eikonal. -/
def liftSe (e : X → ℝ) (z : X) : ℝ :=
  W.span i ^ 2 * e (W.here i z)

/-! ## Absolute smallness at focus -/

/-- Finitary narrowness condition used in calibration. -/
def TinyWarranty (n k : ℕ) : Prop :=
  ∀ i, W.has i →
    0 < W.w i ∧
    (∃ A : ℝ, 1 ≤ A ∧ W.w i * A^k ≤ 1 / (n+1 : ℝ) ∧
      ‖W.basis i‖ + ‖(W.basis i)⁻¹‖ ≤ A ∧
      ∀ b y, rad (sp y) ≤ 0.139 →
        ContDiffAt ℝ ∞ (outP b W.g d) y ∧
        jnorm k (outP b W.g d) y ≤ A) ∧
    ∀ z, ‖z‖ < 1 → jnorm k (W.zoomParam d i) z ≤ W.w i / (n+1 : ℝ)

open Ultra

/-- Angular width of a packet tiny relative to the raw operator;
equation parameters tiny even compared to the width. -/
structure Tiny (W : Hy Way) (d : Hy VField) : Prop where
  price (i : Hy UnitID) (hi : Ev (W.has i)) :
    ∃ A : Hy ℝ, Ev (1 ≤ A) ∧ (∀ m : ℕ, W.w i * A^m ≺ 1) ∧
      ‖W.basis i‖ + ‖(W.basis i)⁻¹‖ ≲ A ∧
      ∀ (b : Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.139) →
        SmoothJetAt Budget.base A (outP b W.g d) y
  small (i : Hy UnitID) (hi : Ev (W.has i)) (z : Hy (V 4))
    (hz : Ev (‖z‖ < 1)) (m : ℕ) : jnorm m (W.zoomParam d i) z ≺ W.w i

end Way
end

namespace Control.Bank

open Cyl Ultra
open Render (VField)
open scoped ContDiff

/-- Compact provision and asymptotic reading of the narrowness criterion. -/
class TinyAPI : Prop where
  warranty (n k : ℕ) {p : ℕ} (hp : 0 < p)
      {g : Fabric} (hg : IsCd (k+3 : ℕ) g) (good : Good g)
      (slice : ∀ b y, rad (sp y) ≤ 0.139 → Sliced (gout b g y))
      {d : VField} (hd : IsCd (k+3 : ℕ) d)
      {W : Hy Way} {t : Hy VField}
      (ng : (cdGauge (k+3)).Tendsto (fun i => (@W i).g) uf g)
      (nd : (cdGauge (k+3)).Tendsto @t uf d)
      (eg : Ev (Echo p W.g ∧ IsCd ∞ W.g)) (ed : Ev (Echo p t ∧ IsCd ∞ t))
      (loc : ∀ i : Hy UnitID, Ev (W.has i) →
        Ev (rad (sp (W.event i)) ≤ 0.10 ∧ 0 < W.w i) ∧ W.w i ≺ 1) :
    Ev (W.TinyWarranty t n k)

  tiny {n k : Hy ℕ} (hn : ∀ m : ℕ, Ev (m ≤ n)) (hk : ∀ m : ℕ, Ev (m ≤ k))
      {W : Hy Way} {t : Hy VField} (h : Ev (W.TinyWarranty t n k)) :
    Way.Tiny W t

end Control.Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
