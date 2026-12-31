module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.Analysis.AsymptoticField.MovingDomain


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback
open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

section
open NonlinearStack

namespace PolarPhase

/-!
## Phase roster: indices and polar axes

Units: Cartesian volume labels; angles of period 1, carrier phase
gradient measured here **before dividing by the slot wavelength**;
polar coordinates in radial-volume and **radians**, not turns.
-/

section
variable [Scale] [p : Params]

/-- Price of a priority on the log-price schedule. -/
abbrev pr (q : ℚ) : ℝ := Real.exp (p.B q)

/-- A quantity of norm `pr q`. -/
abbrev unitAt (q : ℚ) : 𝓡 := cpowN (p.B q)

/-! ## Polar coordinates on annuli -/

namespace Polar

/-- Axial direction. Also the axial covector. -/
abbrev Z : AsymptoticVector3 := asymptoticUnitVec 2

/-- Rotation field (azimuth vector). -/
abbrev D (x : AsymptoticVector3) := O2.spin x

/-- Radial volume. -/
def rad (x : AsymptoticVector3) := (x 0 ^ 2 + x 1 ^ 2) / 2

/-- Differential of radial volume (Cartesian row form). -/
def dr (x : AsymptoticVector3) : AsymptoticVector3 := inj2 (hor x)

/-- Radial volume vector. -/
def R (x : AsymptoticVector3) := (2 * rad x)⁻¹ • dr x

/-- Differential of the azimuth (Cartesian row form). -/
def dφ (x : AsymptoticVector3) := (2 * rad x)⁻¹ • D x

/-- Put a polar covector onto Cartesian coordinates. -/
def cov (x u : AsymptoticVector3) : AsymptoticVector3 := u 0 • dr x + u 1 • dφ x + u 2 • Z

/-- Cartesian vector for a vector in polar coordinates. -/
def vec (x v : AsymptoticVector3) : AsymptoticVector3 := v 0 • R x + v 1 • D x + v 2 • Z

def toCart (q : AsymptoticVector3) : AsymptoticVector3 :=
  let a := csqrt (2 * q 0)
  ![a * ccos (q 1), a * csin (q 1), q 2]

open Classical in
def phi (x : AsymptoticVector3) : 𝓡 :=
  epsilon fun t => toCart ![rad x, t, x 2] = x

/-- Based on a choice of azimuth; can use it modulo angular period. -/
def coord (x : AsymptoticVector3) : AsymptoticVector3 := ![rad x, phi x, x 2]

def shift (x v : AsymptoticVector3) := toCart (coord x + v)

/-- Admissible annulus footprint. -/
def zone : Set AsymptoticVector3 := {x | ‖hor x‖ ∈ Icc (pr 290)⁻¹ (pr 290)}

end Polar
end

/-! ## Slots -/

abbrev ES := Fin 11
abbrev PS := Fin 6

/-- Slots of the combined schedule. -/
abbrev Joint := Fin 17

namespace E

def weak (j : Fin 5) : ES := ⟨2 * j.val + 2, by omega⟩
def strong (j : Fin 4) : ES := ⟨2 * j.val + 3, by omega⟩

lemma cases {M : ES → Prop} (m : M 0) (c : M 1)
    (w : ∀ j, M (weak j)) (s : ∀ j, M (strong j)) (i : ES) : M i := by
  fin_cases i
  exact m
  exact c
  exact w 0
  exact s 0
  exact w 1
  exact s 1
  exact w 2
  exact s 2
  exact w 3
  exact s 3
  exact w 4

end E

abbrev embE (i : ES) : Joint := Fin.castAdd 6 i
abbrev embP (i : PS) : Joint := Fin.natAdd 11 i

/-- Function of joint slot, defined by cases. -/
def append {M : Type*} (e : ES → M) (p : PS → M) : Joint → M :=
  @Fin.addCases 11 6 (fun _ => M) e p

lemma cases {M : Joint → Prop} (e : ∀ i, M (embE i)) (p : ∀ i, M (embP i)) (i : Joint) :
    M i := @Fin.addCases 11 6 M e p i

@[simp] lemma append_embE {M : Type*} (e : ES → M) (p : PS → M) (i : ES) :
    append e p (embE i) = e i := by simp [append, embE]

@[simp] lemma append_embP {M : Type*} (e : ES → M) (p : PS → M) (i : PS) :
    append e p (embP i) = p i := by simp [append, embP]

/-! ## Carrier angles and their assigned slots -/

/-- E angles. Slot 0 marker; 1 circle; then weak and strong interleaved.
Every non-marker has a second angle; last weak also a tilt. -/
inductive KE
  | main (i : ES)
  | key (j : Fin 10)
  | tilt
  deriving DecidableEq, Fintype

/-- P angles. One per slot; probe slots also key; ordinary clock
a second angle (`tilt`); ordinary probe two more for the direction-dependent slope grids. -/
inductive KP
  | main (i : PS)
  | keyI  -- isolated probe
  | tilt  -- ordinary clock
  | key   -- ordinary probe
  | base
  | mixed
  deriving DecidableEq, Fintype

abbrev K := KE ⊕ KP

def E.slot : KE → ES
  | .main i => i
  | .key j => j.succ
  | .tilt => 10

def P.slot : KP → PS
  | .main i => i
  | .keyI => 1
  | .tilt => 4
  | .key | .base | .mixed => 5

def EP.slot : K → Joint
  | .inl k => embE (E.slot k)
  | .inr k => embP (P.slot k)

@[simp] lemma E.slot_main (i) : E.slot (.main i) = i := rfl

@[simp] lemma P.slot_main (i) : P.slot (.main i) = i := rfl

variable [Scale] [p : Params]

open Polar

namespace E

/-- E-session frame in Cartesian labels. Orientation negative. -/
def frame (x : AsymptoticVector3) : GramTriple := ((Z, -R x), D x)

/-- Inverse slope grid mesh for E. -/
def meshInv : 𝓡 := cceil (unitAt 329.5)
abbrev ε : 𝓡 := (unitAt 401)⁻¹
abbrev α : 𝓡 := (unitAt 365)⁻¹

/-- Covectors in polar coordinates, in wavelength units. -/
def wave : KE → AsymptoticVector3
  | .main _ => -asymptoticUnitVec 0
  | .key _ => meshInv⁻¹ • (Z - ε • asymptoticUnitVec 0)
  | .tilt => α • asymptoticUnitVec 1

/-- Emission modes. Key parameter j; tilt selector c at last weak. -/
def mode (i : ES) (j c : 𝓡) (k : KE) : 𝓡 :=
  if slot k = i then match k with
    | .main _ => 1
    | .key _ => -j
    | .tilt => c
  else 0

end E

namespace P

/-- Grid denominator in P. -/
def B : 𝓡 := cceil (unitAt 360)
abbrev α : 𝓡 := (B ^ 3)⁻¹

/-- Spacing. -/
def Δ : 𝓡 := cceil (cpowN (0.98 * p.B 360)) / B

/-- Shared direction (radial + azimuth). -/
def A (x : AsymptoticVector3) := R x + D x

/-- Actual P frame for the angle recipes (negative orientation). -/
def frame (c : 𝓡) (x : AsymptoticVector3) : GramTriple :=
  ((A x + α • Z, Z), D x + c • A x)

/-- Clock covector k₀ in polar coordinates. -/
def k₀ : AsymptoticVector3 := Z - α • asymptoticUnitVec 0
def β : AsymptoticVector3 := asymptoticUnitVec 1 - asymptoticUnitVec 0

/-- Covectors in polar coordinates. -/
def wave : KP → AsymptoticVector3
  | .main i =>
    if i = 1 ∨ i = 5 then asymptoticUnitVec 0
    else if i = 3 then k₀ - α • β
    else k₀
  | .keyI | .key => Δ • k₀
  | .tilt => α • β
  | .base => β
  | .mixed => (Δ * α) • β

/-- Emission modes. Key parameter j used on probes; frame selector
c on ordinary clock and ordinary probe. -/
def mode (i : PS) (j c : 𝓡) (k : KP) : 𝓡 :=
  if slot k = i then match k with
    | .main _ => 1
    | .keyI | .key => j
    | .tilt => c
    | .base => -c
    | .mixed => c * j
  else 0

end P

def EP.wave : K → AsymptoticVector3 := Sum.elim E.wave P.wave


/-! ## A polar phase schedule -/

/-- Numerical plan independent of workspace or aperture. -/
structure Plan (I : Type) (J : ℕ) where
  slot : I → Slot J
  wave : I → AsymptoticVector3
  terms : Terms J
  dx : AsymptoticVector3
  da : I → 𝓡

namespace Plan

variable {I : Type} {J : ℕ} (s : Plan I J)

abbrev waveLength (k : I) := s.terms.ell (s.slot k).castSucc

def atPhase (q : AsymptoticVector3) (k : I) : 𝓡 := (s.waveLength k)⁻¹ * (s.wave k ⬝ᵥ q)
def theta (x : AsymptoticVector3) := s.atPhase (Polar.coord x)

def grad (k : I) (x : AsymptoticVector3) := (s.waveLength k)⁻¹ • Polar.cov x (s.wave k)

def banner (W core : Set AsymptoticVector3)
    (gate : Slot J → (I → 𝓡) → Set (Banner.Z I)) : Banner I J where
  W := W
  core := core
  gate := gate
  slot := s.slot
  ell := s.terms.ell
  theta := s.theta
  grad := s.grad
  dx := s.dx
  da := s.da

/-- Shape of a banner from this plan. -/
structure Uses (b : Banner I J) : Prop where
  slot : b.slot = s.slot
  ell : b.ell = s.terms.ell
  theta : b.theta = s.theta
  grad : b.grad = s.grad
  dx : b.dx = s.dx
  da : b.da = s.da

omit p in
lemma uses (W core : Set AsymptoticVector3) (gate) : s.Uses (s.banner W core gate) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Plan

/-- Horizontal/vertical static cap. -/
def spatial (h z : ℚ) : AsymptoticVector3 := ![unitAt h, unitAt h, unitAt z]

theorem norm_spatial (h z : ℚ) (i : Fin 3) :
    ‖spatial h z i‖ = if i = 2 then pr z else pr h := by
  fin_cases i <;> exact norm_cpowN _

/-- Adjust frequency without changing its valuation, to make the
pass around the annulus an integer number of periods. The undivided
azimuthal coefficient should be an integer multiple of `pitch`. -/
def wavelength (pitch : 𝓡) (w : ℝ) : 𝓡 :=
  2 * cpi * pitch / cceil (pitch * cpowN w)

/-! ## The P schedule -/

namespace P

/-- Minus log wavelength. Includes dummy last. -/
def w (i : Node 5) : ℝ := p.B 480 + i.val * p.B 470

def ell (i : Node 5) : 𝓡 := wavelength ((B ^ 4)⁻¹) (w i)

/-- Angular bandwidth common to all P angles (in either schedule). -/
abbrev rate : 𝓡 := cpowN (2.55 * p.B 360)

def gap (i : Node 5) : ℝ := (7 - i.val : ℝ) * p.B 465.5

def terms : Terms 5 where
  ell := ell
  w := w
  p _ := p.B 462
  q := p.B 462
  a := gap
  h i := gap i.castSucc

def plan : Plan KP 5 where
  slot := slot
  wave := wave
  terms := terms
  dx := spatial 435 440
  da _ := rate

end P

/-! ## The combined schedule -/

namespace E

/-- Auction priority rows, cheap to expensive:
angular bandwidth, local crew expense, slot expense,
relative wavelength, gap precision. -/
structure Row where
  da : ℚ
  crew : ℚ
  pay : ℚ
  rel : ℚ
  gap : ℚ

def row (i : ES) : Row := match i.val with
  | 0 => ⟨398.8, 398.9, 399, 399.3, 399.7⟩
  | 1 => ⟨398.2, 398.25, 398.3, 398.5, 398.7⟩
  | 2 => ⟨390.5, 390.6, 390.8, 391.5, 392⟩
  | 3 => ⟨386.5, 386.6, 387, 388, 389⟩
  | 4 => ⟨384.5, 384.6, 384.8, 385.5, 386⟩
  | 5 => ⟨380.5, 380.6, 381, 382, 383⟩
  | 6 => ⟨378.5, 378.6, 378.8, 379.5, 380⟩
  | 7 => ⟨374.5, 374.6, 375, 376, 377⟩
  | 8 => ⟨372.5, 372.6, 372.8, 373.5, 374⟩
  | 9 => ⟨368.5, 368.6, 369, 370, 371⟩
  | _ => ⟨366.5, 366.6, 366.8, 367.5, 368⟩

abbrev w (i : ES) : ℝ := p.B 430 - p.B (row i).rel

def ell (i : ES) : 𝓡 := wavelength α (w i)

abbrev rate (i : ES) : 𝓡 := unitAt (row i).da

end E

namespace EP

/-- Splice, at node before the first P slot. -/
def splice {M : Type*} (e : ES → M) (p : Node 5 → M) : Node 16 → M :=
  @Fin.addCases 11 7 (fun _ => M) e p

abbrev pNode (j : Node 5) : Node 16 := Fin.natAdd 11 j

section

omit [Scale] p

lemma nodeCases {M : Node 16 → Prop}
    (e : ∀ i, M (embE i).castSucc) (p : ∀ i, M (pNode i)) (i : Node 16) : M i :=
  @Fin.addCases 11 7 M e p i

lemma splice_E {M : Type*} (e : ES → M) (p : Node 5 → M) (i : ES) :
    splice e p (embE i).castSucc = e i :=
  @Fin.addCases_left 11 7 (fun _ => M) _ _ i

lemma splice_P {M : Type*} (e : ES → M) (p : Node 5 → M) (i : Node 5) :
    splice e p (pNode i) = p i :=
  @Fin.addCases_right 11 7 (fun _ => M) _ _ i

end

def pGap (i : Node 5) : ℝ :=
  if i = 0 then p.B 366 else (7 - i.val : ℝ) * p.B 364.01

def gap : Node 16 → ℝ :=
  splice (fun i => p.B (E.row i).gap) pGap

def terms : Terms 16 where
  ell := splice E.ell P.ell
  w := splice E.w P.w
  p := append (fun i => p.B (E.row i).pay) (fun _ => p.B 363)
  q := p.B 363
  a := gap
  h i := gap i.castSucc

def plan : Plan K 16 where
  slot := slot
  wave := wave
  terms := terms
  dx := spatial 407 412
  da := Sum.elim (fun k => E.rate (E.slot k)) (fun _ => P.rate)

/-! Pricing rewrites into the separate rosters. -/

lemma ell_E (i : ES) : terms.ell (embE i).castSucc = E.ell i := splice_E ..
lemma ell_P (j : Node 5) : terms.ell (pNode j) = P.ell j := splice_P ..

lemma w_E (i : ES) : terms.w (embE i).castSucc = E.w i := splice_E ..
lemma w_P (j : Node 5) : terms.w (pNode j) = P.w j := splice_P ..

lemma p_E (i : ES) : terms.p (embE i) = p.B (E.row i).pay := by simp [terms]
lemma p_P (i : PS) : terms.p (embP i) = p.B 363 := by simp [terms]

lemma a_E (i : ES) : terms.a (embE i).castSucc = p.B (E.row i).gap := by
  simp [terms, gap, splice_E]
lemma a_P (j : Node 5) : terms.a (pNode j) = pGap j := by
  simp [terms, gap, splice_P]

omit [Scale] p in
lemma node_embP (i : PS) : (embP i).castSucc = pNode i.castSucc := rfl
omit [Scale] p in
lemma succ_embP (i : PS) : (embP i).succ = pNode i.succ := rfl

lemma len_E (k : KE) : plan.waveLength (.inl k) = E.ell (E.slot k) :=
  ell_E _

lemma len_P (k : KP) : plan.waveLength (.inr k) = P.plan.waveLength k :=
  ell_P (P.slot k).castSucc

lemma theta_P (x : AsymptoticVector3) (k : KP) : plan.theta x (.inr k) = P.plan.theta x k := by
  rw [Plan.theta, Plan.atPhase, len_P]
  rfl

lemma grad_P (k : KP) : plan.grad (.inr k) = P.plan.grad k := by
  funext x
  rw [Plan.grad, len_P]
  rfl

end EP
end PolarPhase

/-!
## EP/P surface assumptions

The angular roster in a workspace, assumed a wide annular patch.
Only the basic gate shape here; stronger conditions in Kit. No actual aperture
design needed here.

Also name the EP yaw substituting the E angles, retaining the P
angles in symbol form.
-/

open MovingDomain

variable [Scale] [p : Params]

namespace PolarPhase

/-- Active workspace: inside the polar zone, thick, with an inset core constraint. -/
structure Annulus (W core : Set AsymptoticVector3) : Prop where
  region : OpenRep W
  ne : W.Nonempty
  zone : W ⊆ Polar.zone
  height : ∀ x ∈ W, ‖x 2‖ ≤ pr 290
  thick : ∀ x ∈ W, Metric.ball x (pr 300)⁻¹ ⊆ W
  core_open : IsOpen (W \ core)
  inset : Inset W core

variable {I : Type} {J : ℕ}

/-- Plan realized in such a workspace; not yet a license to the solvers. -/
structure Surface (s : Plan I J) (b : Banner I J) : Prop
    extends uses : s.Uses b where
  annulus : Annulus b.W b.core
  gates : b.Gates

/-! Projection EP expressions to P-only: use unshifted E angles. -/

open SymbolAlgebra

def projectAngles (x : AsymptoticVector3) (θ : KP → 𝓡) : K → 𝓡 :=
  Sum.elim (fun k => EP.plan.theta x (.inl k)) θ

def projectZ (z : Banner.Z KP) : Banner.Z K := (z.1, projectAngles z.1 z.2)
def project (q : Pt KP) : Pt K := (q.1, projectZ q.2)

/-- Embedding E-angle vectors in EP by zero on P. -/
def eAngles (a : KE → 𝓡) : K → 𝓡 := Sum.elim a 0

/-- Embedding P-angle vectors in EP by zero on E. -/
def pAngles (a : KP → 𝓡) : K → 𝓡 := Sum.elim 0 a

/-- Compatible surfaces for transport. Same workspace; P gates
on projected yaw. -/
structure Paired (b : Banner K 16) (b' : Banner KP 5) : Prop where
  ep : Surface EP.plan b
  rp : Surface P.plan b'
  space : b'.W = b.W
  gate {z i a} : z ∈ b'.S → z ∈ b'.gate i a → projectZ z ∈ b.gate (embP i) (pAngles a)

lemma projectAngles_theta (x : AsymptoticVector3) :
    projectAngles x (P.plan.theta x) = EP.plan.theta x := by
  funext k
  cases k with
  | inl => rfl
  | inr => exact (EP.theta_P ..).symm

lemma projectAngles_add (x) (θ a : KP → 𝓡) :
    projectAngles x (θ + a) = projectAngles x θ + pAngles a := by
  funext k
  cases k <;> simp [projectAngles, pAngles]

lemma Paired.theta {b b'} (h : Paired b b') (x : AsymptoticVector3) (ξ) :
    projectAngles x (b'.theta x + ξ) = b.theta x + pAngles ξ := by
  rw [h.rp.uses.theta, h.ep.uses.theta, projectAngles_add, projectAngles_theta]

end PolarPhase
end

/-!
## The two wave banners

Static choices of phases, wavelengths, gate constraints.
-/

open PressureFeedback NonlinearStack

variable [Scale]
namespace CoupledStages

/-- Common data of the E+P stages: through E (Ghost),
adding an isolated clock (Proto), and the full call (Duo).
The support marker here is that of Duo; in Ghost we
tighten it in the solver. -/
class StageGeometry where
  banner : Banner PolarPhase.K 16

export StageGeometry (banner)

end CoupledStages

namespace RP

/-- Playing P separately. After the assembled deployment
we evaluate E, then peel and re-solve P layers
in their own right. -/
class BannerID where
  banner : Banner PolarPhase.KP 5

export BannerID (banner)

end RP
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
