module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Price bounds and safety of normalization

At a raw station, and at small displacements used in constructing its
modulated histories. Level-one, hence within a subpower allowance
compared with the actual large frequency. Pointwise chamber
formulations are intentional: the fields can accrue weights or twists,
or have poor bounds outside the aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Control.Bank
open scoped VacuumCollapse.Extensions.Matrix

open Matrix WJ EAlg House
open Render (VField)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open Cyl Ultra

local notation "L₁" => Budget.level 1
local notation "Jets" => SmoothJetAt (Budget.level 1) 1
local notation "J" => QForm.Args Param SymIx
local notation "Cd" => ContDiffAt ℝ ∞

/-! ## Fiber neighborhood -/

open Function (uncurry)

def tripleBack (z : Cell × Charge × G) : N :=
  backing z.1 z.2.1 z.2.2

/-- Safety margin in the fiber model. -/
structure Margin (p : Hy Param) (u : Hy G) : Prop where
  sound : Ev (Sound p u)
  near_code : ∃ v : Hy G, Ev (Reduced.Good v) ∧ NearStd 1 v (encode p.frame u)
  psym : Jets Reduced.psym (encode p.frame u)
  decoding : Jets (uncurry decode) (p.cell, u)
  grad : Jets (uncurry gradDecode) (p.cell, u)
  back : Jets tripleBack (p.cell, p.charge, u)
  encoding : Jets (uncurry encode) (p.frame, u)
  link : Jets (uncurry link) (p.frame, u)
  via : Jets (uncurry via) (p, u)
  a : Jets qform.a (p, u)
  viaInv : Jets (fun z : Param × G => (Bank.via z.1 z.2)⁻¹) (p, u)
  ratio_jets : Jets (uncurry ratio) (p, u)
  ratio_lb : 1 ≲[L₁] ratio p u

/-- Level-one price reserve at a raw parameter. -/
structure Reserve (p : Hy Param) : Prop where
  near : ∃ q : Hy Param, Ev (Sound q 0) ∧ NearStd 1 q p
  margin {u : Hy G} (hu : ‖u‖ ≺[L₁] 1) : Margin p u
  halo {B : Budget} (hb : L₁ ≤ B)
      {ξ : Hy Cov} (hξ : ‖ξ‖ ≲[B] 1)
      {z : Hy J} (hz : ‖z - ((0, p, 0), ξ, 0)‖ ≺[B] 1) :
    SmoothJetAt B 1 qform.Del z ∧ SmoothJetAt B 1 Eik z

/-! ## Raw equation estimates -/

section

variable (m : Hy Mint) (b : Hy Bool) (y : Hy (V 4))

/-- Price quote at a chamber point. -/
structure Quote : Prop extends Reserve (Mint.par m b y) where
  here : Ev (m.Here b y)
  frame : Jets (m.frame b) y
  base : Jets (m.base b) y
  par : Jets (m.par b) y
  T : Jets (m.T b) y
  Tinv : Jets (fun t => (m.T b t)⁻¹) y
  via : Jets (m.via b) y
  viaInv : Jets (fun t => (m.via b t)⁻¹) y
  D : Jets (m.D b) y
  Dinv : Jets (fun t => (m.D b t)⁻¹) y
  localOp : Jets (m.localOp b) y
  damping : ‖m.d (putAt b y)‖ ≲[L₁] 1

open Render (gravLin rj1)

local notation "x" => putAt b y
local notation "e" => putAt b

/-- Estimates for the Cartesian stress conversion. -/
structure Restore : Prop where
  back {u : Hy Fabric} (sm : ‖u x‖ ≺[L₁] 1) :
    ‖m.back u x‖ ≲[L₁] 1
  pay {B : Budget} (hb : L₁ ≤ B) {u : Hy Fabric} (sm : ‖u x‖ ≺[B] 1) :
    ‖m.via b y * (outM b (m.metric u) y * m.back u x) - 1‖ ≺[B] 1
  core (hy : Ev (rad (sp y) ≤ 0.121))
      {u : Hy Fabric} (sm : ‖u x‖ ≺[L₁] 1) :
    Ev (outM b (m.metric u) y * m.back u x = m.T b y)
  /-- No need to budget derivatives here. -/
  dresid {B : Budget} (hb : L₁ ≤ B)
      {u h : Hy Fabric} {β γ : Hy VField} {τ : Hy Fabric}
      (hu : Ev (Cd u x)) (hh : Ev (Cd h x))
      (hβ : Ev (Cd β x)) (hγ : Ev (Cd γ x))
      (sm : ‖u x‖ ≺[L₁] 1) (poly : ‖h x‖ ≲[B] 1)
      (goodC : ‖rj1 (gau m.d (m.metric u) + (m.calib + β)) x‖ ≺[B] 1)
      (goodR : ‖form.resid (m.param b β τ y, j2 (u ∘ e) y)‖ ≺[B] 1)
      (r : Hy Fabric) :
    (let g := m.metric u
     let k := m.dMetric u h
     let z := (m.param b β τ y, j2 (u ∘ e) y)
     ‖(gravLin g k x + cut m.d g (lin m.d g k + γ) x - r x) -
       m.back u x *ᵥ fderiv ℝ form.resid z (dp b γ r y, j2 (h ∘ e) y)‖) ≺[B] 1

end

/-! ## Cylindrical bounds -/

/-- Decode fields with the given budget. -/
structure Paid (B : Budget) (m : Hy Mint) (u : Hy Fabric) : Prop where
  metric : CdAll B (m.metric u)
  metric_cd (hu : Ev (IsCd ∞ u)) : Ev (IsCd ∞ (m.metric u))
  back : CdAll B (m.back u)
  back_cd (hu : Ev (IsCd ∞ u)) : Ev (IsCd ∞ (m.back u))
  dMetric {h : Hy Fabric} (hh : CdAll B h) : CdAll B (m.dMetric u h)
  dMetric_cd (hu : Ev (IsCd ∞ u)) {h : Hy Fabric} (hh : Ev (IsCd ∞ h)) :
    Ev (IsCd ∞ (m.dMetric u h))

/-- Negligible change of the raw data. -/
structure Fade (B : Budget) (m' m : Hy Mint) : Prop where
  cell : CdTiny B (m'.cell - m.cell)
  par (b : Hy Bool) {y : Hy X} (hy : Ev (rad (sp y) ≤ 0.139)) :
    JetTinyAt B (m'.par b - m.par b) y

/-- All the raw reserves at a station. -/
structure Safe (m : Hy Mint) (p : Hy ℕ) : Prop where
  domain : Ev m.Domain
  echo : Ev (m.Echo p)
  cell : CdAll L₁ m.cell
  charge : CdAll L₁ charge
  chamber (b : Hy Bool) {y : Hy X} (hy : Ev (rad (sp y) ≤ 0.139)) :
    Quote m b y
  paid {B : Budget} (hb : L₁ ≤ B) {u : Hy Fabric} (hu : CdAll B u)
    (sm : ∀ x : Hy X, ‖u x‖ ≺[L₁] 1) : Paid B m u
  fade {B : Budget} (hb : L₁ ≤ B) {m' : Hy Mint}
    (hg : CdTiny B (m'.g - m.g)) (hd : CdTiny B (m'.d - m.d)) : Fade B m' m

def deposit (D : Desk) : Hy Mint :=
  ⟨D.base, D.d⟩

class SafeAPI : Prop where
  safe {D : Desk} (h : D.RawOK) : Safe (deposit D) D.p
  restore {m : Hy Mint} {b : Hy Bool} {y : Hy X} (q : Quote m b y) : Restore m b y

  dp_jets {B : Budget} (hb : L₁ ≤ B) {a : Hy ℝ}
      {β : Hy VField} {τ : Hy Fabric} {b : Hy Bool} {y : Hy X}
      (hy : Ev (rad (sp y) ≤ 0.139))
      (hβ : SmoothJetAt B a (β ∘ putAt b) y)
      (hτ : SmoothJetAt B a (τ ∘ putAt b) y) :
    SmoothJetAt B a (dp b β τ) y

  gust {D : Desk} (h : D.RawOK)
      {R : Bool → Hy (X → ℝ)} (c : Desk.Cover R)
      {u : Hy Fabric} (hu : CdPoly D.K u) (he : Ev (Echo D.p u))
      (sm : ∀ x : Hy X, ‖u x‖ ≺[Budget.subpow 0 D.K] 1)
      (weight : ∀ (b : Bool) (y : Hy X), Ev (rad (sp y) ≤ 0.139) →
        R b y * ‖Render.rj1 u (putAt b y)‖ ≺[Budget.subpow 0 D.K] 1) :
    D.Gust ((deposit D).metric u) R

export SafeAPI (dp_jets)

namespace Quote
export SafeAPI (restore)
end Quote

end Control.Bank
end

namespace House.Desk.RawOK
export Control.Bank.SafeAPI (safe)
end House.Desk.RawOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
