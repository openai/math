module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds

/-!
# Scalar generation principle for Beam

For a family of inputs to a cell solve, one can prove an invariant
about the output fields using only a few primitive operations.
Induct on a script generating the field. Include a `Ready` estimate
on the conclusion field as premise for the invariant: the hypothesis
will also be available for all subfields in derivations of the script.

Scalar versions, except tensor propagation (homogeneous and primitive).
Families have parameter in an arbitrary (possibly external) range,
inputs and fields internal; the scripts need not be internal.
See `ScriptAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
@[expose] public section

open Fifth ER

abbrev Scalar := Far.Charge → X 4 → ℂ

variable [Epoch]

/-- At x, all the cell tubes pass a label and time cap test.
A test with t ≥ y, but t = y required in interactions. -/
structure Labels (c : ℋ Cell) (x : ℋ (X 4)) (t y : ℝ) : Prop where
  view : (Cell.view c).has x
  hy : a ≤ y
  hyt : y ≤ t
  ht : t ≤ z
  iso : Ev (c.leg = none) → t = y
  sound (p : ℋ Port) (_ : Ev (c.Has p)) :
    Duct.Sound (c.tube p) (tensor g0) ((c.tube p).back x) t y

/-- A slow diagonal coefficient. Power size everywhere on the view.
At allowed points passing label tests, it is also a symbol, with
derivative cap matching duct geometry for labels and time derivatives. -/
def Gentle (c : ℋ Cell) (g : ℋ Scalar) : Prop :=
  ∃ b : ℝ, ∀ q : ℋ Far.Charge, Ev (q ∈ carrier.charges) →
    ∀ x : ℋ (X 4), (view c).has x →
    K.Bd b (g q x) ∧
    (K.Allowed carrier q x → ∀ t y : ℝ, Labels c x t y →
      K.g.Sym ⊤ (g q) x (fun _ => K.val ^ t) (K.val ^ b) ∧
      ∀ p : ℋ Port, Ev (c.Has p) →
        K.g.Sym ⊤ (g q ∘ (c.tube p).emb) ((c.tube p).back x)
          (Duct.cap t y) (K.val ^ b))

variable {T : Type}

/-- Moderate envelopes for sub-scripts, uniformly in the parameter domain `D`. -/
def Ready (c : ℋ Cell) (D : ℋ T → Prop) (u : ℋ (T → Scalar)) : Prop :=
  ∃ b : ℝ, ∀ t : ℋ T, D t → (view c).Env carrier 0.051 b (u t)

/-- Closeness for valuation limits. -/
def Close (c : ℋ Cell) (D : ℋ T → Prop) (n : ℕ) (u v : ℋ (T → Scalar)) : Prop :=
  ∀ t : ℋ T, D t → ∀ q : ℋ Far.Charge, Ev (q ∈ carrier.charges) →
    ∀ x : ℋ (X 4), (view c).has x → K.Bd (-n) (u t q x - v t q x)

def piece (u : Entry) (i : IdS) : Scalar := fun q x => u q x i

abbrev LFVal := Ten ℝ × Aux ℝ × Ten ℝ

variable (c : ℋ Cell) (D : ℋ T → Prop) (f : ℋ (T → LF))
  (load : ℋ (T → Feed) → Prop) (via : ℋ ((X 4 → ℂ) → X 4 → ℂ) → Prop)

/-- Derivation of a scalar family, with low inputs, given
trace loads, and available low operators. The parameters
`c D f load via` are fixed in all sub-scripts. -/
inductive Script : ℋ (T → Scalar) → Prop
  | one : Script (fun _ => carrier.pure 1)
  | input (L : LFVal →L[ℝ] ℂ) :
      Script (fun t => carrier.pure (fun x => L (f t x)))
  | feed {u : ℋ (T → Feed)} (hu : load u) (i : IdS) :
      Script (fun t => piece (c.liftIn (u t)) i)
  | add {u v : ℋ (T → Scalar)} (ru : Ready c D u) (rv : Ready c D v)
      (hu : Script u) (hv : Script v) :
      Script (fun t => u t + v t)
  | diag {u : ℋ (T → Scalar)} (ru : Ready c D u) (hu : Script u)
      {g : ℋ Scalar} (hg : Gentle c g) :
      Script (fun t => g * u t)
  | mul {u v : ℋ (T → Scalar)} (ru : Ready c D u) (rv : Ready c D v)
      (hu : Script u) (hv : Script v) :
      Script (fun t => carrier.mul K.val (u t) (v t))
  | diff {u : ℋ (T → Scalar)} (ru : Ready c D u) (hu : Script u)
      (i : Fin 4) :
      Script (fun t q => pd i (u t q))
  | tool {u : ℋ (T → Scalar)} (ru : Ready c D u) (hu : Script u)
      {P : ℋ ((X 4 → ℂ) → X 4 → ℂ)} (hp : via P) :
      Script (fun t => carrier.pure (P (u t .lf)))
  | flow {u : ℋ (T → Entry)}
      (ru : ∀ i : IdS, Ready c D (fun t => piece (u t) i))
      (hu : ∀ i : IdS, Script (fun t => piece (u t) i))
      (i : IdS) :
      Script (fun t => piece (c.primitive (u t)) i)
  | approx {u : ℕ → ℋ (T → Scalar)} {v : ℋ (T → Scalar)}
      (ru : ∀ n, Ready c D (u n)) (hu : ∀ n, Script (u n))
      (hc : ∀ n, Close c D n (u n) v) :
      Script v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
