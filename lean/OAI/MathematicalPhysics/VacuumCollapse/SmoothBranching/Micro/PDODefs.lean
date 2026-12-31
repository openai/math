module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Pseudodifferential calculus: conventions

Working on the unit torus. Variables `z = (x, ξ)`,
where ξ is angular frequency. We mostly use Weyl quantization `weyl`; left
quantization is `qt 0`.

Symbol bounds are stated for families in the ultrapower (see Ultra; `b`
specifies the budget of acceptable multiplicative losses). Includes
the classical statements of estimates as the case of constant families
and minimal budget. `RawSym` can assume just finitely many derivatives; `Symb`
means this for all **standard** orders. `OrdOp` expresses operator norm
bounds between all standard Sobolev orders with given shift.

Cf. V A3.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {I J K : Type}

/-- Phase space. -/
abbrev PS (n : ℕ) := V n × V n

/-- Matrix symbols acting from components `I` to components `J`. -/
abbrev MSym (n : ℕ) (I J : Type) := PS n → Matrix J I ℂ

/-! ## Symbol classes -/

def zoom (l r : ℝ) (z h : PS n) : PS n := (z.1 + l • h.1, z.2 + r • h.2)

def symZoom (ρ δ : ℝ) (z : PS n) : PS n → PS n :=
  zoom (brk z.2 ^ (-δ)) (brk z.2 ^ ρ) z

section

variable {E : Type*} [NormedAddCommGroup E]

/-- A pointwise order bound only at high frequencies. -/
def HighBd (b : Budget) (m : ℝ) (a : Hy (PS n → E)) : Prop :=
  ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ‖a z‖ ≲[b] brk z.2 ^ m

variable [NormedSpace ℝ E]

def px (i : Fin n) (a : PS n → E) (z : PS n) : E :=
  fderiv ℝ a z (Pi.single i 1, 0)

def pξ (i : Fin n) (a : PS n → E) (z : PS n) : E :=
  fderiv ℝ a z (0, Pi.single i 1)

/-- Symbol estimates on a region of phase space, optionally also periodicity
(always global; independent of the region). Jets through order `k`; `k = ⊤` means
*every standard* order. This is the common core of `RawSym`, `Symb` and `HighJet`. -/
structure SymOn (b : Budget) (doPer : Prop) (D : Hy (PS n) → Prop) (ρ δ m : ℝ)
    (k : ℕ∞) (a : Hy (PS n → E)) : Prop where
  periodic (hp : doPer) : Ev (∀ ξ, TPer fun x => a (x, ξ))
  jetAt (z : Hy (PS n)) (hz : D z) (j : ℕ) (hj : j ≤ k) :
    JetAt b j (brk z.2 ^ m) (fun h => a (symZoom ρ δ z h)) 0

/-- Periodic in `x` and S^m_{ρ,δ} bounds through order `k`. We implement the latter
by jet norms in rescaled boxes. -/
abbrev RawSym (b : Budget) (ρ δ m : ℝ) (k : ℕ∞) (a : Hy (PS n → E)) : Prop :=
  SymOn b True (fun _ => True) ρ δ m k a

abbrev Symb (b : Budget) (ρ δ m : ℝ) (a : Hy (PS n → E)) : Prop :=
  RawSym b ρ δ m ⊤ a

/-- Jet bounds only at high frequencies. -/
abbrev HighJet (b : Budget) (ρ δ m : ℝ) (k : ℕ∞) (a : Hy (PS n → E)) : Prop :=
  SymOn b False (fun z => 1 ≺[b] brk z.2) ρ δ m k a

/-- Parameter region with a full symbol calculus. -/
structure QTGood (ρ δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  lt : δ < ρ
  le : ρ ≤ 1

end

/-! ## Quantization -/

/-- Symbol Fourier coefficient, as function of frequency. -/
def xhat (a : MSym n I J) (α : Λ n) (ξ : V n) : Matrix J I ℂ :=
  manalyze (fun x => a (x, ξ)) α

def qtCenter (t : ℝ) (k l : Λ n) : V n :=
  freq l + t • freq (k - l)

def qtKernel (t : ℝ) : MSym n I J →ₗ[ℂ] (Λ n → Λ n → Matrix J I ℂ) where
  toFun a k l := xhat a (k - l) (qtCenter t k l)
  map_add' a c := by
    funext k l
    exact congrFun (map_add manalyze (fun x => a (x, _)) (fun x => c (x, _))) _
  map_smul' r a := by
    funext k l
    exact congrFun (map_smul manalyze r (fun x => a (x, _))) _

def qt [Fintype I] (t : ℝ) : MSym n I J →ₗ[ℂ] FOp n I J :=
  matK ∘ₗ qtKernel t

abbrev weyl [Fintype I] : MSym n I J →ₗ[ℂ] FOp n I J := qt (1/2)

def qtC (t : ℝ) : (PS n → ℂ) →ₗ[ℂ] Op (Λ n) (Λ n) :=
  scalarK ∘ₗ {
    toFun := fun a k l => analyze (fun x => a (x, qtCenter t k l)) (k - l)
    map_add' := fun a c => funext fun _ => funext fun _ =>
      congrFun (map_add analyze (fun x => a (x, _)) (fun x => c (x, _))) _
    map_smul' := fun r a => funext fun _ => funext fun _ =>
      congrFun (map_smul analyze r (fun x => a (x, _))) _
  }

abbrev weylC : (PS n → ℂ) →ₗ[ℂ] Op (Λ n) (Λ n) := qtC (1/2)

/-- Has estimates of operator order `m`. In this convention, `s` is always
the regularity on output. -/
def OrdOp (b : Budget) (m : ℝ) (T : Hy (FOp n I J)) : Prop :=
  ∀ s : ℝ, ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (Bd (vsob (s + m)) (vsob s) T C)

/-! ## Expansion terms -/

/-- Four real parameters describing frequency shifts linear in two
frequencies. -/
structure Mix where
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ

/-- Shifts for composing the `r` and `t` quantizations (left to right)
and returning an `h` quantization. -/
def Mix.comp (r t h : ℝ) : Mix :=
  ⟨r - h, 1 - h, -h, t - h⟩

def mixEntry [Fintype J] (σ : Mix) (α β : Λ n) (ξ : V n) (h : ℝ)
    (a : MSym n J K) (c : MSym n I J) : Matrix K I ℂ :=
  xhat a α (ξ + h • (σ.s • freq α + σ.t • freq β)) *
    xhat c β (ξ + h • (σ.u • freq α + σ.v • freq β))

section
variable {E F X : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [AddCommMonoid X] [Module ℂ X]

/-- Generalized bracket step: corresponds to differentiating
`mixEntry` in `h`. -/
def mixD (σ : Mix) (W : (PS n → E) → (PS n → F) → X)
    (a : PS n → E) (c : PS n → F) : X :=
  ∑ i : Fin n,
    ((σ.s / Complex.I) • W (px i (pξ i a)) c +
     (σ.t / Complex.I) • W (pξ i a) (px i c) +
     (σ.u / Complex.I) • W (px i a) (pξ i c) +
     (σ.v / Complex.I) • W a (px i (pξ i c)))

def mixIter (σ : Mix) (j : ℕ) (W : (PS n → E) → (PS n → F) → X) :
    (PS n → E) → (PS n → F) → X :=
  (mixD σ)^[j] W

end

section
variable [Fintype I] [Fintype J] [Fintype K]

/-- The symbol for the degree-`j` term. For composition use
`σ = Mix.comp r t h`. -/
def mixTerm (σ : Mix) (j : ℕ) (a : MSym n J K) (c : MSym n I J) : MSym n I K :=
  fun z => (j.factorial : ℂ)⁻¹ • mixIter σ j (fun f g => f z * g z) a c

def pbracket (a : MSym n J K) (c : MSym n I J) : MSym n I K :=
  fun z => ∑ i : Fin n, (pξ i a z * px i c z - px i a z * pξ i c z)

end

/-! ## Smoothing -/

open MeasureTheory

namespace Moll

def radius (n : ℕ) : ℝ := (8 * (n + 1 : ℝ))⁻¹

def IsKernel (k : PS n → ℝ) : Prop :=
  ContDiff ℝ ∞ k ∧ Function.support k ⊆ Metric.closedBall 0 (radius n) ∧
    (∫ y, k y) = (1 : ℝ)

/-- Small normalized bump; fixed for each dimension. -/
def kernel (n : ℕ) : PS n → ℝ :=
  Classical.epsilon IsKernel

def avg (ρ δ r : ℝ) : (PS n → ℂ) →ₗ[ℂ] (PS n → ℂ) :=
  LinearMap.pi fun z =>
    hintegral volume ∘ₗ
    diagOp (fun h => (kernel n h : ℂ)) ∘ₗ
    reindexOp (fun h => symZoom ρ δ z (r • h))

def raw (ρ δ : ℝ) (N : ℕ) : (PS n → ℂ) →ₗ[ℂ] (PS n → ℂ) :=
  ∑ i ∈ Finset.Icc 1 N, (-((-1 : ℂ) ^ i * N.choose i)) • avg ρ δ (i / (N : ℝ))

def refl : (PS n → ℂ) →ₗ[ℂ] (PS n → ℂ) :=
  reindexOp fun z => (z.1, -z.2)

end Moll

/-- Average with compact kernel on a small box at symbol scale; corrected by
a finite-difference formula to preserve jets below `N` (in the sense of reproducing
polynomials of degree less than `N`). Symmetrized under frequency reflection. -/
def mollC (ρ δ : ℝ) (N : ℕ) : (PS n → ℂ) →ₗ[ℂ] (PS n → ℂ) :=
  (2 : ℂ)⁻¹ • (Moll.raw ρ δ N + Moll.refl ∘ₗ Moll.raw ρ δ N ∘ₗ Moll.refl)

def moll (ρ δ : ℝ) (N : ℕ) : MSym n I J →ₗ[ℂ] MSym n I J where
  toFun a z := Matrix.of fun j i => mollC ρ δ N (fun y => a y j i) z
  map_add' a c := by
    funext z
    ext j i
    exact congrFun (map_add (mollC ρ δ N) (fun y => a y j i) (fun y => c y j i)) z
  map_smul' t a := by
    funext z
    ext j i
    exact congrFun (map_smul (mollC ρ δ N) t (fun y => a y j i)) z

/-! ## Elaboration cuts -/

attribute [irreducible] qt qtC mollC mixIter

/-! ## Main estimates -/

class QTAPI : Prop where

  /-- Fourier decay at the symbol's spatial scale. -/
  xhat_decay {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {ρ δ m : ℝ} {a : Hy (MSym n I J)}
      (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
      (α : Hy (Λ n)) (ξ : Hy (V n)) {D : ℝ} (hD : 0 ≤ D) :
    ‖xhat a α ξ‖ * brk (freq α) ^ D ≲[b] brk ξ ^ (m + δ * D)

  /-- Sobolev norm estimate, with no order loss. -/
  qt_order {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {ρ δ m : ℝ} {a : Hy (MSym n I J)}
      (ha : Symb b ρ δ m a) (good : QTGood ρ δ) (t : ℝ) :
    OrdOp b m (qt t a)

  /-- Composition with full asymptotic expansion, allowing three different
  quantizations. -/
  qt_comp {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {b : Budget} {ρ δ m l : ℝ} {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
      (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c) (good : QTGood ρ δ)
      (r t h : ℝ) (N : ℕ) :
    OrdOp b (m + l - N * (ρ - δ))
      ((qt r a ∘ₗ qt t c) - qt h (∑ j ∈ Finset.range N, mixTerm (.comp r t h) j a c))

  /-- Sharp Gårding. Only an upper bound at high frequencies is needed
  (and symbol estimates); no Hermitian hypothesis. -/
  garding {n : ℕ} {I : Type} [Fintype I]
      {b : Budget} {ρ δ m r : ℝ} {a : Hy (MSym n I I)}
      (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
      (hr : m - (ρ - δ) ≤ r)
      (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
        max 0 (star v ⬝ᵥ (a z *ᵥ v)).re ≲[b] brk z.2 ^ r * ‖v‖ ^ 2) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (∀ u, Fits (vsob (m/2)) u →
      ∀ R, Ball (vsob (r/2)) u R →
        (pair u (weyl a u)).re ≤ C * R ^ 2)

  /-- Interpolating to full symbol bounds if a better pointwise order is known.
  Costs an arbitrarily small derivative loss. -/
  improve {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {ρ δ ρ' δ' m l : ℝ} {a : Hy (PS n → E)}
      (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
      (bd : HighBd b l a) (hρ : ρ' < ρ) (hδ : δ < δ') :
    Symb b ρ' δ' l a

  /-- Interpolation between orders zero and two. -/
  half_gain {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {ρ δ m g : ℝ} {a : Hy (PS n → E)}
      (ha : HighJet b ρ δ m 2 a) (good : QTGood ρ δ)
      (bd : HighBd b (m - g) a) :
    HighJet b ρ δ (m - g / 2) 1 a

  moll_symbol {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {ρ δ ρ' δ' m : ℝ} {a : Hy (MSym n I J)}
      (ha : RawSym b ρ' δ' m 0 a) (good : QTGood ρ δ) (N : ℕ) :
    Symb b ρ δ m (moll ρ δ N a)

  /-- Agreement to an order depending on the smoothing margin and regularity.
  No low-frequency hypotheses needed for this conclusion. -/
  moll_error {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {ρ δ ρ' δ' m ε : ℝ} {a : Hy (MSym n I J)} {M N : ℕ}
      (ha : HighJet b ρ' δ' m N a) (good : QTGood ρ δ)
      (hρ : ρ + ε ≤ ρ') (hδ : δ' + ε ≤ δ) (hM : N ≤ M) :
    HighBd b (m - N * ε) (moll ρ δ M a - a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
