module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Matrix.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Formulas implementing the ribbon linear operators

These definitions instantiate the deterministic algorithms in `Lin.API`.
First (Edge), the left parametrix near the normal cone, with Taylor subtraction.
Next (Para), quadratic propagation of each angular harmonic, via coherent states.
Integral formulas only need compact regions of integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open MeasureTheory
open Complex (I)
open Module (finrank)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def low (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

def lowBall {n : ℕ} (x : X n) : ℝ := low (x ⬝ᵥ x)

abbrev Idx (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (finrank ℝ E)

/-! ## Edge parametrix -/
namespace Edge

abbrev Symbol := X 4 → X 4 → ℂ

/-- Left quantization with displacement cutoff. -/
def op (χ : X 4 → ℝ) (b : Symbol) (f : X 4 → ℂ) (x : X 4) : ℂ :=
  ∫ y, Torus.ift (b x) (x - y) * (χ (x - y) * f y)

variable (s : Span)

/-- Localize source inside the chart and off the (very deep) start. -/
def gate (x : X 4) : ℝ :=
  low ((x 0 / (2 * s.r)) ^ 2) *
  lowBall (s.R0 ^ (0.2 : ℝ) • xx x) *
  low (s.lo + 3 - x 3)

/-- Displacement cutoff, at distances larger than the longest kernel scale by a power,
but smaller than chart margins. -/
def spatial (v : X 4) : ℝ :=
  lowBall ((4 * √s.R0) • v)

def nb : ℕ := ⌈Real.log (s.ℓ⁻¹ ^ 2) / Real.log 2⌉₊

def freq (k : ℕ) : ℝ := s.R0 * 2 ^ k

variable (a : X 4 → Mat 4)

/-- Parabolic normalized frequency. -/
def ζ (M : ℝ) (x ξ : X 4) : X 4 := fun i ↦ s.par x i * ξ i / M

def disc (M : ℝ) (x ξ : X 4) : ℝ := lowBall (ζ s M x ξ)

def ann (M : ℝ) (x ξ : X 4) : ℝ := disc s (M*2) x ξ - disc s M x ξ

def prin (x ξ : X 4) : ℝ := - (a x).bil ξ ξ

def tang (M : ℝ) (x ξ : X 4) : ℝ :=
  (ζ s M x ξ 0)^2 + (ζ s M x ξ 3)^2

def cone (M : ℝ) (x ξ : X 4) : ℝ :=
  low (4 * tang s M x ξ / (tang s M x ξ + (prin a x ξ / M^2)^2))

/-- Parametrix symbol at one band. -/
def param (M : ℝ) : Symbol := fun x ξ ↦
  Complex.ofReal (ann s M x ξ * cone s a M x ξ / prin a x ξ)

/-- Main term upon applying L to the parametrix. -/
def mainTerm (M : ℝ) : Symbol := fun x ξ ↦
  prin a x ξ * param s a M x ξ

def raw (f : X 4 → ℂ) (x : X 4) : ℂ :=
  ∑ k ∈ Finset.range (nb s), op (spatial s) (param s a (freq s k)) f x

def model (f : X 4 → ℂ) (x : X 4) : ℂ :=
  ∑ k ∈ Finset.range (nb s), op (spatial s) (mainTerm s a (freq s k)) f x

/-- Taylor subtraction to enforce grades near axis. -/
def tay (i : Fin 3) (h : X 4 → ℂ) (x : X 4) : ℂ :=
  let y := axisPt (axisKey x)
  lowBall (√s.R0 • xx x) •
    (if i = 0 then 0
     else h y + if i = 1 then 0 else ∑ j, xx x j • pd (tx j) h y)

variable [FiniteDimensional ℝ E] (g : Grades E)

def coord (i : Fin 3) (j : Idx E) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((Auer.proj E j).comp (g.cut i))

def embed (i : Fin 3) (j : Idx E) : ℂ →L[ℝ] E :=
  (g.cut i).comp ((Auer.incl E j).comp Complex.reCLM)

def gated (s : Span) (f : X 4 → E) (x : X 4) := gate s x • f x

/-- Input for edge step. -/
structure Sheet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Span
  g : Grades E
  L : Lin E
  f : X 4 → E

namespace Sheet

variable (B : Sheet E)

-- Complex scalar component families: source, raw field, Taylor subtraction, model.

def F (i : Fin 3) (j : Idx E) (x : X 4) :=
  coord B.g i j (gated B.s B.f x)
def H (i : Fin 3) (j : Idx E) := raw B.s B.L.a (B.F i j)
def Y (i : Fin 3) (j : Idx E) := tay B.s i (B.H i j)
def N (i : Fin 3) (j : Idx E) := model B.s B.L.a (B.F i j)

-- Recombine via projected embeddings.

def whole (D : Fin 3 → Idx E → X 4 → ℂ) (x : X 4) :=
  ∑ i, ∑ j, embed B.g i j (D i j x)

def h := B.whole B.H
def t := B.whole B.Y
def m := B.whole B.N
def q := B.m - gated B.s B.f - B.L.apply B.t
def error := B.L.apply B.h - B.m

end Sheet

/-- Edge response: metric, slow error, improved source. -/
def ans (L : Lin E) (f : X 4 → E) :
    (X 4 → E) × (X 4 → E) × (X 4 → E) :=
  let B : Sheet E := ⟨s, g, L, f⟩
  (B.h - B.t, B.q, B.error)

end Edge

/-! ## Paraxial evolution -/
namespace Para

open scoped Matrix

abbrev Vec := Fin 2 → ℂ
abbrev CM := Matrix (Fin 2) (Fin 2) ℂ

open scoped Matrix.Norms.Operator

-- Natural inclusions of real vectors and matrices.

def cv : X 2 →L[ℝ] Vec := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM

def cm : Mat 2 →L[ℝ] CM :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap (fun _ ↦ cv)

/-! ### Transfer blocks

Variables `(Y,ξ)` are in waist-width and reciprocal waist-width units.
For harmonic j we set h = B/j. The classical transfer is Quad.S conjugated by diag(h,1).
-/

abbrev Transfer := XP →L[ℝ] XP

/-- Image of center and momentum. -/
def push (h : ℝ) (S : Transfer) (a b : X 2) : XP :=
  ((S (a, h • b)).1, h⁻¹ • (S (a, h • b)).2)

def block (proj : XP →L[ℝ] X 2) (e : X 2 → XP) : Transfer →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap {
    toFun S i j := proj (S (e (Pi.single j 1))) i
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

def blockA : Transfer →L[ℝ] Mat 2 := block (.fst ℝ _ _) (fun x ↦ (x, 0))
def blockB : Transfer →L[ℝ] Mat 2 := block (.fst ℝ _ _) (fun x ↦ (0, x))
def blockC : Transfer →L[ℝ] Mat 2 := block (.snd ℝ _ _) (fun x ↦ (x, 0))
def blockD : Transfer →L[ℝ] Mat 2 := block (.snd ℝ _ _) (fun x ↦ (0, x))

def P (h : ℝ) (S : Transfer) : CM :=
  cm (blockA S) + I • h • cm (blockB S)

def Q (h : ℝ) (S : Transfer) : CM :=
  h⁻¹ • cm (blockC S) + I • cm (blockD S)

def Z (h : ℝ) (S : Transfer) : CM :=
  Q h S * (P h S)⁻¹

/-! ### Coherent propagation -/

def phase (h : ℝ) (S : Transfer) (a b Y : X 2) : ℂ :=
  let m := cv (push h S a b).1
  let n := cv (push h S a b).2
  let y := cv Y - m
  -- Linear term, Heisenberg phase, quadratic term
  (n ⬝ᵥ cv Y) - (n ⬝ᵥ m + cv b ⬝ᵥ cv a) / 2 + (y ⬝ᵥ (Z h S *ᵥ y)) / 2

def logRate (q : Quad) (h u r t : ℝ) : ℂ :=
  -(cm (q.L (u, t)) + (h • cm (q.M (u, t))) * Z h (q.S u r t)).trace / 2

def amp (q : Quad) (h u r t : ℝ) : ℂ :=
  Complex.exp (∫ τ in r..t, logRate q h u r τ)

/-- Initially, exp(i b·(Y−a)) exp(−|Y−a|²/2). -/
def packet (q : Quad) (h u r t : ℝ) (a b Y : X 2) : ℂ :=
  amp q h u r t * Complex.exp (I * phase h (q.S u r t) a b Y)

/-! ### Packet decomposition

Windows supported near each center. Truncate centers a to ‖a‖≤B² and momenta b
to ‖b‖≤2B; can then work with compact integrals throughout. -/

def window (x : X 2) : ℝ :=
  lowBall x / (∫ y : X 2, lowBall y)

def localize (f : X 2 → ℂ) (a x : X 2) : ℂ :=
  (Complex.exp (((x ⬝ᵥ x : ℝ) : ℂ) / 2) * window x) * f (a + x)

def weight (B : ℝ) (b : X 2) : ℂ := lowBall (B⁻¹ • b)

def term (q : Quad) (B h u r t : ℝ) (f : X 2 → ℂ) (a b Y : X 2) : ℂ :=
  packet q h u r t a b Y * (weight B b * Torus.ft (localize f a) b)

/-- Truncated evolution by coherent states. -/
def evolve (q : Quad) (B h u r t : ℝ) (f : X 2 → ℂ) (Y : X 2) : ℂ :=
  ∫ a in Metric.closedBall 0 (B^2), Torus.cvol 2 • ∫ b, term q B h u r t f a b Y

/-! ### Scalar fundamental -/

def cross (s : Span) (u : ℝ) (Y : X 2) : X 3 := Fin.cons u (s.ℓ • Y)

def evolveTube (q : Quad) (s : Span) (h r : ℝ) (b : X 3 → ℂ) (x : X 4) : ℂ :=
  evolve q s.B h (x 0) r (x 3) (fun Y ↦ b (cross s (x 0) Y)) (s.ℓ⁻¹ • xx x)

/-- Positive fundamental propagation consisting of quadratic scalar
evolution times scalar transport (D complex-linear). -/
def chief (H : Lead ℂ) (s : Span) (r : ℝ) (b : X 3 → ℂ) (x : X 4) : ℂ :=
  H.trans (x 0) r (x 3) 1 * evolveTube H.toQuad s s.B r b x

/-! ### Duhamel solver

Spatial profiles kept circle-free; a real oscillating response in E is represented
as a real linear map from ℂ to E applied to exp(i j ψ).
-/

abbrev Freq := Torus.Z 1

def modes (s : Span) : Finset Freq :=
  (isCompact_closedBall 0 s.B).finite_of_discrete.toFinset.erase 0

def tone (j : Freq) : ℝ := j 0

def wave (j : Freq) (ψ : ℝ) : ℂ :=
  Complex.exp (I * tone j * ψ)

/-- Real polarization (representation of complexified amplitude). -/
abbrev Pol (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℂ →L[ℝ] E

def twistL : ℂ →L[ℝ] (Pol E →L[ℝ] Pol E) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip.comp (ContinuousLinearMap.mul ℝ ℂ).flip

/-- Multiply polarization by complex `z`: precompose by `· * z`. -/
def twist (μ : Pol E) : ℂ →L[ℝ] Pol E :=
  (twistL (E := E)).flip μ

lemma twist_apply (μ : Pol E) (z w : ℂ) : twist μ z w = μ (w*z) := rfl

/-- Propagate complex profile b, polarized by L. -/
def emit (L : Pol E) (H : Lead E) (s : Span) (h r : ℝ) (b : X 3 → ℂ) (x : X 4) : Pol E :=
  twist ((H.trans (x 0) r (x 3)).comp L) (evolveTube H.toQuad s h r b x)

/-- Input for retarded paraxial solve. -/
structure Datum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  H : Lead E
  s : Span
  h0 : X 3 × ℝ → E
  f : X 4 × ℝ → E

variable [FiniteDimensional ℝ E]

def outC (i : Idx E) : Pol E :=
  (Auer.incl E i).comp Complex.reCLM

def inC (i : Idx E) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Auer.proj E i)

def coeff (i : Idx E) (j : Freq) (f : ℝ → E) : ℂ :=
  Torus.fc (fun ψ ↦ inC i (f (ψ 0))) j

def speed (s : Span) (j : Freq) : ℂ := 2 / s.lam * (I * tone j)

namespace Datum
variable (d : Datum E) (i : Idx E) (j : Freq)

/-- Effective coefficient of ∂t in the equation on the frequency. -/
def ν (x : X 4) : ℂ := d.H.a (axisKey x) * speed d.s j

-- Launch data.

def initial (y : X 3) : ℂ := coeff i j (fun ψ ↦ d.h0 (y, ψ))

def source (r : ℝ) (y : X 3) : ℂ :=
  let x := Fin.snoc y r
  (d.ν j x)⁻¹ * coeff i j (fun ψ ↦ d.f (x, ψ))

-- Response amplitudes.

def u := emit (outC i) d.H d.s (d.s.B / tone j) d.s.lo (d.initial i j)

def v (r : ℝ) := emit (outC i) d.H d.s (d.s.B / tone j) r (d.source i j r)

def response (x : X 4) : Pol E :=
  d.u i j x + ∫ r in d.s.lo..x 3, d.v i j r x

/-- Duhamel solution on oscillations. -/
def solve (z : X 4 × ℝ) : E :=
  ∑ i, ∑ j ∈ modes d.s, d.response i j z.1 (wave j z.2)

end Datum
end Para

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl
