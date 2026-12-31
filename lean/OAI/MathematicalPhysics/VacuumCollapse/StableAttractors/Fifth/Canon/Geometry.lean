module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine

/-!
# Geometry and face program data near emission

Aligned centered coordinates; `v` is coordinate 1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open ER
open Ep (K)

/-- The ambient patch for emission estimates. -/
def World [Epoch] (x : ℋ (X 4)) : Prop :=
  K.Bd (-0.8 * Ep.l) x

/-- Nominal carrier eikonal and beam labels with chart inverse. -/
structure Sight where
  phi : X 4 → ℝ
  Y : X 4 → X 3
  back : X 3 × ℝ → X 4

namespace Sight

def atV (s : Sight) (x : X 4) (v : ℝ) := s.back (s.Y x, v)
def foot (s : Sight) (x : X 4) := s.atV x 0
def forward (s : Sight) (x : X 4) := (s.Y x, x 1)
def cov (s : Sight) : X 4 → X 4 := grad4 s.phi
def vec (s : Sight) (b : Base) (x : X 4) : X 4 :=
  (tensor b.g x).inv.mv (s.cov x)

end Sight

/-- Polarization frame: a null vector n with dφ(n)=1 and screen axes. -/
structure PolFrame where
  n : X 4 → X 4
  e : X 4 → Fin 2 → X 4

/-- Carrier-stripped metric amplitude and first derivatives. -/
abbrev FaceJet := Option (Fin 4) → Ten ℂ

abbrev Word (n : ℕ) := Fin n → Fin 3

/-- Differential polynomial response table, used through order d0. -/
abbrev FaceCoef := (n : ℕ) → Word n → X 4 → FaceJet

/-- Data of the row producing the wave. -/
structure Face where
  frame : PolFrame
  coef : FaceCoef

def FaceCoef.eval [Epoch] (c : FaceCoef) (s : Sight) (x : X 4)
    (J : X 3 → ℂ) : FaceJet :=
  ∑ n ∈ Finset.range (Ep.d0 + 1), ∑ α : Word n,
    pds (List.ofFn α) J (s.Y x) • c n α x

def faceJet (a : X 4 → Ten ℂ) (x : X 4) : FaceJet
  | none => a x
  | some i => pd i a x

/-- Positive helicity component: `a+ib` if TT coordinates are a,b. -/
def plus (e : Fin 2 → X 4) (h : Ten ℂ) : ℂ :=
  let v : Fin 4 → ℂ := fun i => e 0 i + Complex.I * e 1 i
  (∑ i, ∑ j, unpack h i j * v i * v j) / 2

def minus (e : Fin 2 → X 4) (h : Ten ℂ) : ℂ :=
  let v : Fin 4 → ℂ := fun i => e 0 i - Complex.I * e 1 i
  (∑ i, ∑ j, unpack h i j * v i * v j) / 2

/-! ## Input hypotheses -/

variable [Epoch]

structure Base.Sized (b : ℋ Base) (m : ℝ) : Prop where
  g : ∀ x : ℋ (X 4), World x → K.Sym Ep.z m b.g x
  a : ∀ x : ℋ (X 4), World x → K.Sym Ep.z m b.a x
  s : ∀ x : ℋ (X 4), World x → K.Sym Ep.z m b.s x
  lam : ∀ x : ℋ (X 4), World x → K.Sym Ep.z m b.lam x
  f : ∀ x : ℋ (X 4), World x → K.Sym Ep.z m b.f x

structure Base.Ok (b : ℋ Base) : Prop extends Base.Sized b 0 where
  metric : ∀ x : ℋ (X 4), World x → K.Lo 0 (tensor b.g x).det
  temporal : ∀ x : ℋ (X 4), World x → K.Lo 0 ((tensor b.g x).inv 0 0)
  units : ∀ x : ℋ (X 4), World x → K.Lo 0 (b.s x)

/-- Compatibility of s and gauge-supplied log gradient. -/
def Base.Scales (b : ℋ Base) : Prop :=
  ∀ x : ℋ (X 4), World x →
    K.Negl (grad4 b.s x - (2 * b.s x) • Raw.z (b.a x))

def Base.ScalesVar (b δ : ℋ Base) : Prop :=
  ∀ x : ℋ (X 4), World x →
    K.Negl (grad4 δ.s x - (2 * b.s x) • Raw.z (δ.a x)
      - (2 * δ.s x) • Raw.z (b.a x))

structure GFix.Sized (c : ℋ GFix) (m : ℝ) : Prop where
  v : ∀ x : ℋ (X 4), World x → K.Sym Ep.z m c.v x
  d : K.Bd m c.d

structure Sight.Ok (s : ℋ Sight) (b : ℋ Base) : Prop where
  phi_reg : ∀ x : ℋ (X 4), World x →
    K.g.Drift ⊤ s.phi x (fun _ => K.val ^ Ep.z) (K.val ^ (-Ep.z))
  Y_reg : ∀ x : ℋ (X 4), World x →
    K.g.Drift ⊤ s.Y x (fun _ => K.val ^ Ep.z) (K.val ^ (-Ep.z))
  back_reg : ∀ x : ℋ (X 4), World x →
    K.g.Drift ⊤ s.back (s.forward x) (fun _ => K.val ^ Ep.z) (K.val ^ (-Ep.z))
  eikonal : ∀ x : ℋ (X 4), World x →
    K.Negl (s.cov x ⬝ᵥ s.vec b x)
  along : ∀ x : ℋ (X 4), World x →
    K.Negl ((jac s.Y x).mv (s.vec b x))
  transverse : ∀ x : ℋ (X 4), World x → K.Lo 0 (s.vec b x 1)
  left_inv : ∀ x : ℋ (X 4), World x → Ev (s.back (s.forward x) = x)
  right_inv : ∀ x : ℋ (X 4), World x → ∀ v : ℋ ℝ, K.Bd (-0.8 * Ep.l) v →
    Ev (s.forward (s.atV x v) = (s.Y x, v))
  closed : ∀ x : ℋ (X 4), World x → ∀ v : ℋ ℝ, K.Bd (-0.8 * Ep.l) v →
    World (s.atV x v)

structure PolFrame.Ok (e : ℋ PolFrame) (b : ℋ Base) (s : ℋ Sight) : Prop where
  n_reg : ∀ x : ℋ (X 4), World x → K.Sym Ep.z 0 e.n x
  axes_reg : ∀ x : ℋ (X 4), World x → K.Sym Ep.z 0 e.e x
  norm : ∀ x : ℋ (X 4), World x → K.Negl (s.cov x ⬝ᵥ e.n x - 1)
  null : ∀ x : ℋ (X 4), World x → K.Negl ((tensor b.g x).bil (e.n x) (e.n x))
  frame : ∀ x : ℋ (X 4), World x → ∀ i j,
    K.Negl ((tensor b.g x).bil (e.e x i) (e.e x j) - if i = j then 1 else 0)
  ortho : ∀ x : ℋ (X 4), World x → ∀ i, K.Negl (s.cov x ⬝ᵥ e.e x i)
  ortho' : ∀ x : ℋ (X 4), World x → ∀ i,
    K.Negl ((tensor b.g x).bil (e.e x i) (e.n x))

/-- Regularity and small wrong-helicity component for face tables. -/
structure FaceCoef.Ok (d : ℋ FaceCoef) (e : ℋ PolFrame) (a bad : ℝ) : Prop where
  symm : ∀ (n : ℕ), n ≤ Ep.d0 → ∀ (α : Word n) (σ : Equiv.Perm (Fin n)),
    Ev (d n (α ∘ σ) = d n α)
  reg : ∀ x : ℋ (X 4), World x → ∀ (n : ℕ), n ≤ Ep.d0 → ∀ α,
    K.Sym Ep.z (a - 0.05 * Ep.m * n) (d n α) x
  minus_small : ∀ x : ℋ (X 4), World x → ∀ (n : ℕ), n ≤ Ep.d0 → ∀ α,
    K.Bd (bad - 0.05 * Ep.m * n) (minus (e.e x) (d n α x none))

structure Face.Ok (f : ℋ Face) (b : ℋ Base) (s : ℋ Sight) : Prop where
  pol : PolFrame.Ok f.frame b s
  coef : FaceCoef.Ok f.coef f.frame 0.005 (-0.87)
  plus_bound : ∀ x : ℋ (X 4), World x → ∀ (n : ℕ), n ≤ Ep.d0 → ∀ α,
    K.Bd (-0.05 * Ep.m * n) (plus (f.frame.e x) (f.coef n α x none))
  plus_lower : ∀ x : ℋ (X 4), World x →
    K.Lo 0 (plus (f.frame.e x) (f.coef 0 Fin.elim0 x none))

def Face.OkVar (f : ℋ Face) (δ : ℋ FaceCoef) : Prop :=
  FaceCoef.Ok δ f.frame 1.04 0.12

/-! ## Output data -/

/-- Leading positive calibration multiplier. -/
def M (s : Sight) (f : Face) (x : X 4) : ℂ :=
  plus (f.frame.e (s.foot x)) (f.coef 0 Fin.elim0 (s.foot x) none)

/-- Beam observations from the variation.

* `bias` real response to the constant input at the face (pick `bias 0` of
  one beam as common real reset);
* `p r x ξ` response polynomial with reset value `r`, at the foot of x.
  Includes both fast (at physical modulation frequency `ξ`, convention
  exp(i ξ·Y)) and bias; does NOT include `δY` contribution;
* `δY` label variation.
-/
structure Obs where
  bias : X 4 → ℝ
  p : ℝ → X 4 → X 3 → ℂ
  δY : X 4 → X 3

structure Obs.Ok (o : ℋ Obs) (s : ℋ Sight) : Prop where
  bias_reg : ∀ x : ℋ (X 4), World x → K.Sym (0.8 * Ep.l) 1.06 o.bias x
  p_reg : ∀ x : ℋ (X 4), World x → ∀ (r : ℋ ℝ), K.Bd 1.06 r →
    ∀ ξ : ℋ (X 3), K.Bd Ep.p ξ →
    K.Sym (0.8 * Ep.l) 1.1 (fun y => o.p r y ξ) x
  δY_reg : ∀ x : ℋ (X 4), World x → K.Sym (0.8 * Ep.l) 0.1 o.δY x
  foot : ∀ x : ℋ (X 4), World x →
    Ev (o.δY (s.foot x) = 0 ∧ ∀ r, o.p r (s.foot x) = o.p r x)
  poly : Ev (∀ r x, Poly.Map Ep.d0 (o.p r x))
  constant : Ev (∀ r x, o.p r x 0 = 2 * Complex.ofReal (o.bias x - r))

/-- Variables needed to compute the bias at the origin. -/
abbrev BiasInput := (Ten ℝ × ℝ) × (X 4 × Four (X 4) × ℝ) × FaceJet

def biasInput (δ : Base) (c : GFix) (df : FaceCoef) : BiasInput :=
  ((δ.g 0, δ.s 0), (c.v 0, grad4 c.v 0, c.d), df 0 Fin.elim0 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
