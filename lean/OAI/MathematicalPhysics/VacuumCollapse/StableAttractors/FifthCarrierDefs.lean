module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Carrier complexes — Far.1

Arrays of modulated low-cap envelopes, in power calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Internal carrier data: phase includes K; radius encodes tube support as a subpower
condition; complexity enforces tightness as an infinitesimal condition.
Mask used to rule out spurious phase coincidences outside charge support. -/
structure Carrier (α : Type) where
  charges : Finset α
  lf : α
  flip : α → α
  phase : α → X 4 → ℝ
  radius : α → X 4 → ℝ
  complexity : α → ℝ
  mask : α → X 4 → ℝ

namespace Carrier

def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

variable {α : Type} (c : Carrier α)

def wave (q : α) (x : X 4) : ℂ :=
  cis (c.phase q x)

def grad (q : α) (x : X 4) : X 4 :=
  fun i => pd i (c.phase q) x

/-- Gradient defect for the merger p+r→q. -/
def defect (p r q : α) (x : X 4) : X 4 :=
  c.grad p x + c.grad r x - c.grad q x

/-- Residual wave factor if p and r merge into q. -/
def twist (p r q : α) (x : X 4) : ℂ :=
  cis (c.phase p x + c.phase r x - c.phase q x)

/-- Merger symbol selecting unique near-frequency output charge. The frequency cutoff
has radius comparable to K^(1/2); on legitimate input overlap it's in one plateau. -/
def merge (k : ℝ) (p r q : α) (x : X 4) : ℂ :=
  let ξ := c.defect p r q x
  let χ := Real.smoothTransition (2 - (ξ ⬝ᵥ ξ)/k)
  (↑(χ * c.mask q x) : ℂ) * c.twist p r q x

variable {E : Type} [NormedAddCommGroup E]

open Classical in
/-- Array with only low component. -/
def pure (u : X 4 → E) (q : α) : X 4 → E :=
  if q = c.lf then u else 0

variable [NormedSpace ℂ E]

/-- Physical field encoded by an array. -/
def realize (u : α → X 4 → E) (x : X 4) : E :=
  ∑ q ∈ c.charges, c.wave q x • u q x

/-- Lift partial derivative to arrays. -/
def diff (i : Fin 4) (u : α → X 4 → E) (q : α) (x : X 4) : E :=
  pd i (u q) x + (Complex.I * c.grad q x i) • u q x

/-- Lift a bilinear operation to arrays. -/
def zip {F G : Type} (k : ℝ) (B : F → G → E)
    (u : α → X 4 → F) (v : α → X 4 → G)
    (q : α) (x : X 4) : E :=
  ∑ p ∈ c.charges, ∑ r ∈ c.charges,
    c.merge k p r q x • B (u p x) (v r x)

end Carrier

variable {α : Type}

namespace Scale

variable (K : Scale) (c : ℋ (Carrier α))

/-- Legitimate charge support. -/
structure Allowed (q : ℋ α) (x : ℋ (X 4)) : Prop where
  mem : Ev (q ∈ c.charges)
  radius : K.Bd 0 (c.radius q x)
  tight (ε : ℝ) (_ : 0 < ε) : Ev (|c.complexity q| ≤ ε)

/-- Legitimate merger p+r→q. -/
structure Joins (p r q : ℋ α) (x : ℋ (X 4)) : Prop where
  left : K.Allowed c p x
  right : K.Allowed c r x
  out : K.Allowed c q x
  defect : K.Bd 0.5 (c.defect p r q x)

end Scale

namespace View

variable {K : Scale} (d : View K (X 4)) (c : ℋ (Carrier α))

/-- Carrier hypotheses: supports stable below scale K^(-.001); phases and cutoffs defined
at all points; gradient separation for distinct labels, including where mask active; and
mergers available with slowly varying gradient defect. δ sets the floor on envelope caps.

`grad_global`, `mask_global` apply view-wide, not necessarily outside it. -/
structure CarrierOK (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  small : δ ≤ 0.001
  count : K.Bd 0 (Nat.cast (R := ℝ) c.charges.card)
  low_mem : Ev (c.lf ∈ c.charges)
  phase_lf : Ev (c.phase c.lf = 0)
  flip (p : ℋ α) (_ : Ev (p ∈ c.charges)) :
    Ev (c.flip p ∈ c.charges ∧ c.flip (c.flip p) = p ∧ c.phase (c.flip p) = - c.phase p)
  phase (p : ℋ α) (_ : Ev (p ∈ c.charges)) (x : ℋ (X 4)) (_ : d.has x) :
    UCAt ⊤ (c.phase p) x
  grad_global (p : ℋ α) (_ : Ev (p ∈ c.charges)) :
    d.bare.Band 0 0.001 1.01 (c.grad p)
  mask_global (p : ℋ α) (_ : Ev (p ∈ c.charges)) :
    d.bare.Band 0 0.001 0 (c.mask p)
  low (x : ℋ (X 4)) (_ : d.has x) :
    K.Allowed c c.lf x
  flip_support (p : ℋ α) (x : ℋ (X 4)) (_ : d.has x) (_ : K.Allowed c p x) :
    K.Allowed c (c.flip p) x
  stable (p : ℋ α) (x y : ℋ (X 4)) (_ : d.has x) (_ : d.has y)
      (_ : K.Allowed c p x) (_ : K.Bd (-0.001) (y - x)) :
    K.Allowed c p y
  grad (p : ℋ α) (x : ℋ (X 4)) (_ : d.has x) (_ : K.Allowed c p x) :
    K.g.Sym ⊤ (c.grad p) x (fun _ => K.val ^ δ) K.val
  mask (p : ℋ α) (x : ℋ (X 4)) (_ : d.has x) (_ : K.Allowed c p x) :
    Ev (c.mask p =ᶠ[nhds x] 1)
  sep (p q : ℋ α) (x : ℋ (X 4)) (_ : d.has x) (_ : K.Allowed c p x)
      (_ : Ev (q ∈ c.charges)) (_ : Ev (p ≠ q)) (_ : ¬ Ev (c.mask q =ᶠ[nhds x] 0)) :
    K.Lo 1 (c.grad q x - c.grad p x)
  exists_join (p r : ℋ α) (x : ℋ (X 4)) (_ : d.has x)
      (_ : K.Allowed c p x) (_ : K.Allowed c r x) :
    ∃ q : ℋ α, K.Allowed c q x ∧
      K.g.Sym ⊤ (c.defect p r q) x (fun _ => K.val ^ δ) (K.val ^ δ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted envelope array estimate plus charge support; unused indices unconstrained. -/
structure Env (f b : ℝ) (u : ℋ (α → X 4 → E)) : Prop where
  band (q : ℋ α) (_ : Ev (q ∈ c.charges)) : d.Band 0 f b (u q)
  support (q : ℋ α) (_ : Ev (q ∈ c.charges)) :
    (d.restrict (fun x => ¬ K.Allowed c q x)).Null (u q)

def EnvNull (u : ℋ (α → X 4 → E)) : Prop :=
  ∀ q : ℋ α, Ev (q ∈ c.charges) → d.Null (u q)

end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
