module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoom

/-!
# Affine zoom compatibility

On a single packet's zoom diamond we work exclusively with its zoom
equation. Here are the laws transporting equations and test data across
the seam. In particular the gains of `span^2` on acceleration and
eikonal are essential to the payload matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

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

open Stab.Laser Cyl Control Control.Bank

local notation "Cd" => ContDiffAt ℝ ∞
local notation "PhaseFn" => (X → ℝ)
local notation "Wave" => (X × ℝ → G)

namespace Way

variable (W : Way) (d : VField) (i : UnitID)

/-- Focus in core; elementary consequence of the way geometry package. -/
structure Effective : Prop where
  domain : (W.bank d).Domain
  w_pos : 0 < W.w i
  core (z) : ‖z‖ < 1 → rad (sp (W.blow i z)) ≤ 0.121

/-- Zoom metric history (in canonical encoding). -/
def fullU (u : Fabric) : Fabric :=
  W.zoomBase i + W.liftU i u

def zoomArgs (p : ℝ) (u : Fabric) (φ : PhaseFn) (v : Wave) (x : X × ℝ) :
    QForm.Args Reduced.Param SymIx :=
  ((p, W.zoomParam d i x.1, j2 (W.fullU i u) x.1),
    jCov (W.liftPhi i φ) x.1, jFast (W.liftV i v) x)

def incArgs (u : Fabric) (φ : PhaseFn) (v : Wave) (x : X × ℝ) :
    QForm.Args Reduced.Param SymIx :=
  ((0, 0, j2 (W.liftU i u) x.1), jCov (W.liftPhi i φ) x.1, jFast (W.liftV i v) x)

/-- Definitionally `GlobalK.eik`. -/
def zoomEik (p : G × X) : ℝ :=
  symb (Reduced.psym p.1) p.2

/-- Definitionally `GlobalK.dEik`. -/
def zoomDEik (p : G × X) : G × X →L[ℝ] ℝ :=
  fderiv ℝ zoomEik p

variable (z : V 4)

local notation "B" => W.basis i
local notation "L₀" => W.link i z
local notation "S" => W.span i
local notation "b" => i.origin
local notation "e" => putAt i.origin
local notation "m" => W.bank d
local notation "x" => W.here i z
local notation "y" => W.blow i z
local notation "v₀" => W.base i.origin (W.blow i z)
local notation "v₁" => W.zoomBase i z
local notation "P" => Mint.par m b y

/-- Canonical and exterior equations zoom exactly. -/
structure ZoomLaws : Prop where
  at_blow : (m).Here b y
  H_det : (W.H i).det ≠ 0
  link_det : (L₀).det ≠ 0
  here_cd : Cd (W.here i) z
  link_cd : Cd (W.link i) z
  zoomParam_cd : Cd (W.zoomParam d i) z
  good : Reduced.Good v₁
  raw_resid : Reduced.form.resid (W.zoomParam d i z, j2 (W.zoomBase i) z) = 0

  /- Canonical chamber to zoom -/
  decode (k) : fderiv ℝ Reduced.decode v₁ (W.H i *ᵥ k) =
    pull (fderiv ℝ Reduced.decode v₀ k) B
  emit (ξ) : Reduced.emit v₁ (Bᵀ *ᵥ ξ) =
    B 0 0 ^ 2 • (W.H i *ᵥ Reduced.emit v₀ ξ)
  pairTT (a c) : pairTT v₁ (cmul (W.H i) a) (cmul (W.H i) c) = pairTT v₀ a c
  lorOK_basis (ξ a) : lorOK v₁ (Bᵀ *ᵥ ξ) (cmul (W.H i) a) ↔ lorOK v₀ ξ a
  lorOK_phase {φ : PhaseFn} (hφ : Cd φ y) (a) :
    lorOK v₁ (grad (φ ∘ W.blow i) z) (cmul (W.H i) a) ↔ lorOK v₀ (grad φ y) a
  load {u : Fabric} (hu : ContDiffAt ℝ 2 u y) :
    (W.zoomP d i z).resid (j2 (W.load i u) z) =
      W.acc i (fun t => (outP b W.g d t).resid (j2 u t)) z

  /- Exterior to zoom -/
  fullU_good {u : Fabric} (s : Sound P (u x)) : Reduced.Good (W.fullU i u z)

  resid {u : Fabric} (hu : Cd u x) (s : Sound P (u x)) :
    Reduced.form.resid (W.zoomParam d i z, j2 (W.fullU i u) z) =
      S^2 • (L₀ *ᵥ form.resid (P, j2 (u ∘ e) y))
  dresid {u h : Fabric} (hu : Cd u x) (s : Sound P (u x)) (hh : Cd h x) :
    fderiv ℝ Reduced.form.resid (W.zoomParam d i z, j2 (W.fullU i u) z)
        (0, j2 (W.liftU i h) z) =
      S^2 • (L₀ *ᵥ fderiv ℝ form.resid (P, j2 (u ∘ e) y) (0, j2 (h ∘ e) y))

  baseLin {u : Fabric} (hu : Cd u x) :
    (W.zoomP d i z).resid (j2 (W.liftU i u) z) = W.liftR i ((m).baseLin u 0 0) z
  transport {φ : PhaseFn} (hφ : Cd φ x) {u : Fabric} (hu : Cd u x) :
    (W.zoomP d i z).transport (jCov (W.liftPhi i φ) z) (j1 (W.liftU i u) z) =
      S^2 • (L₀ *ᵥ ((m).localOp b y).transport (jCov (φ ∘ e) y) (j1 (u ∘ e) y))
  bil {φ ψ : PhaseFn} (hφ : Cd φ x) (hψ : Cd ψ x) :
    bil (Reduced.psym v₁) (grad (W.liftPhi i φ) z) (grad (W.liftPhi i ψ) z) =
      S^2 * bil (qform.a (P, 0)) (grad (φ ∘ e) y) (grad (ψ ∘ e) y)
  drift {φ : PhaseFn} (hφ : Cd φ x) (k : G) :
    symb (fderiv ℝ Reduced.psym v₁ (L₀ *ᵥ k)) (grad (W.liftPhi i φ) z) =
      S^2 * symb (fderiv ℝ qform.a (P, 0) (0, k)) (grad (φ ∘ e) y)

  modulated {p u φ v θ} (h : Regular u φ v 0 x θ)
      (s : (m).Open b p u v y θ) :
    let j := (m).args b p u φ v 0 0 (y,θ)
    Reduced.qform.Del (W.zoomArgs d i p u φ v (z,θ)) =
        S^2 • (L₀ *ᵥ qform.Del j) ∧
      zoomEik (W.fullU i u z, grad (W.liftPhi i φ) z) = S^2 * Eik j
  dmodulated {p u φ v θ} (h : Regular u φ v 0 x θ)
      (s : (m).Open b p u v y θ)
      {k ψ w} (g : Regular k ψ w 0 x θ) :
    let j := (m).args b p u φ v 0 0 (y,θ)
    let dj := dargs b k ψ w 0 0 (y,θ)
    Reduced.qform.dDel (W.zoomArgs d i p u φ v (z,θ)) (W.incArgs i k ψ w (z,θ)) =
        S^2 • (L₀ *ᵥ qform.dDel j dj) ∧
      zoomDEik (W.fullU i u z, grad (W.liftPhi i φ) z)
        (W.liftU i k z, grad (W.liftPhi i ψ) z) = S^2 * dEik j dj

end Way

class Control.Bank.ZoomAPI : Prop where
  laws {W : Way} {d i} (h : W.Effective d i) {z} (hz : ‖z‖ < 1) :
    W.ZoomLaws d i z

namespace Way.Effective
export Control.Bank.ZoomAPI (laws)
end Way.Effective

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
