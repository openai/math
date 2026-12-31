module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs

/-!
# Principal symbols of the wave reduction

Explicit convention and algebraic specifications of the principal symbols.
They describe both the empty and the dressed operators, and will be used
for symbolic identities also with input geometries not tied to a specific
pump.

* `ASym I J`: a matrix parametrized by the point `q` on S³,
  the coframe matrix `e`, and the spacetime covector ζ, in right-invariant
  frame conventions. Used with `e` near identity and `ζ ≠ 0`.
* `KitSym`: the principal symbol data.
* `KitSymOK`: symbol regularity, reduction identities, symmetries.
  Compare ADS.

The relation to the operators is given separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Matrix Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology

/-! ### General conventions -/

abbrev ASym (I J : Type) :=
  S3 → Mat 4 4 → V 4 → Matrix J I ℂ

variable {I J : Type}

def CompactSym [Fintype I] [Fintype J] (m : ℝ) (a : ASym I J) : Prop :=
  ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q : S3, ∀ ζ : V 4, ζ ≠ 0 →
    ContDiffAt ℝ ∞
      (fun w : V 4 × Mat 4 4 × V 4 => a (sph.toSph w.1) w.2.1 w.2.2)
      (q.1, e, ζ) ∧
    (∀ r : ℝ, 0 < r → a q e (r • ζ) = (r ^ m) • a q e ζ)

def barFiber [Swap I] [Swap J] (u : Matrix J I ℂ) : Matrix J I ℂ :=
  .of fun j i => star (u (Swap.rev j) (Swap.rev i))

def viaWaveMat (_ : Reflection) := viaWave

def EquivariantSym [Fintype I] [Fintype J] [Swap I] [Swap J]
    (i : Reflection → S3 → Matrix I I ℂ)
    (j : Reflection → S3 → Matrix J J ℂ)
    (a : ASym I J) : Prop :=
  ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q : S3, ∀ ζ : V 4, ζ ≠ 0 →
    a q e (-ζ) = barFiber (a q e ζ) ∧ ∀ r : Reflection,
      let R := Reflection.rot4 q
      a q e ζ * i r q =
        j r q * a (r.space q) (R * e * Rᵀ) (R *ᵥ ζ)

/-! ### Symbol data -/

/-- Scalar half-wave dispersion (using the **metric**, not its inverse).
The principal covector has time component `ζ 0 = -τ`. -/
def dPi (g : Mat 4 4) (s : Sense) (ζ : V 4) : ℝ :=
  let h := rad (space ζ)
  freeDisp s (-ζ 0) h -
    (coneSwitch 0.82 0.91 s (-ζ 0) h) ^ 2 * (hroot g s (space ζ) - h)

def symPi : ASym WaveIx WaveIx := fun _ e ζ =>
  diagonal fun k => dPi (eᵀ * ESU.eta * e) k.1 ζ

class KitSym where
  symK : ASym Ix.State Ix.State
  symU : ASym WaveIx Ix.State
  symV : ASym WaveIx Ix.State
  symE : ASym Ix.State Ix.State
  /-- Symbol of `projectPhase`. Here the rows indexed by `Ix.a` have
  order −1; the other rows have order 0. Independent of `e`. -/
  symPhase : ASym Ix.State Ix.Phase

export KitSym (symK symU symV symE symPhase)

def symPhase0 [KitSym] : ASym Ix.State Ix.Phase := fun q e ζ =>
  .of fun j i => match j with
    | .inl _ => 0
    | .inr _ => symPhase q e ζ j i

def symConn [KitSym] : ASym Ix.State Ix.a := fun q e ζ =>
  .of fun j i => symPhase q e ζ (.inl j) i

/-! ### Symbol identities -/

def coneDiag (a b : ℝ) (ζ : V 4) : Matrix WaveIx WaveIx ℂ :=
  diagonal fun k => coneSwitch a b k.1 (-ζ 0) (rad (space ζ))

def singleTT (s : Sense) (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  senseMat s * ttMat ξ

/-- Algebraic identities of symbols at nonzero ζ. -/
structure SymbolFiber [KitSym] (q : S3) (e : Mat 4 4) (ζ : V 4) : Prop where
  k_herm : (symK q e ζ)ᴴ = symK q e ζ
  e_herm : (symE q e ζ)ᴴ = symE q e ζ
  u_cone : symU q e ζ * coneDiag 0.009 0.01 ζ = symU q e ζ
  v_cone : symV q e ζ * coneDiag 0.009 0.01 ζ = symV q e ζ
  u_tt : symU q e ζ * ttMat (space ζ) = symU q e ζ
  v_tt : symV q e ζ * ttMat (space ζ) = symV q e ζ
  reduction : symK q e ζ * symU q e ζ = symV q e ζ * symPi q e ζ
  reconstruction : symU q e ζ * (symV q e ζ)ᴴ + symE q e ζ * symK q e ζ = 1
  root (s : Sense) (h : ζ = rootCov (eᵀ * ESU.eta * e) s (space ζ)) :
    (symV q e ζ)ᴴ * symU q e ζ = singleTT s (space ζ)

class KitSymOK [KitSym] : Prop where
  k : CompactSym 0 symK
  u : CompactSym 0.5 symU
  v : CompactSym (-0.5) symV
  e : CompactSym 0 symE
  pi : CompactSym 1 symPi
  phase0 : CompactSym 0 symPhase0
  conn : CompactSym (-1) symConn
  symPhase_const (q : S3) (e : Mat 4 4) : symPhase q e = symPhase q 1
  k_equiv : EquivariantSym viaStateMat viaStateMat symK
  u_equiv : EquivariantSym viaWaveMat viaStateMat symU
  v_equiv : EquivariantSym viaWaveMat viaStateMat symV
  e_equiv : EquivariantSym viaStateMat viaStateMat symE
  pi_equiv : EquivariantSym viaWaveMat viaWaveMat symPi
  phase_equiv : EquivariantSym viaStateMat viaPhaseMat symPhase
  fiber : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q : S3, ∀ ζ : V 4, ζ ≠ 0 → SymbolFiber q e ζ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
