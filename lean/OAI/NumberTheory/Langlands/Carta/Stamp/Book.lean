module

public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.HilbRep.Sm
public import OAI.NumberTheory.Langlands.HaarDefs
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.BZTwist
public import OAI.NumberTheory.Langlands.MGL.Binary
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Stamp: displaying the Weil support of a generic representation

In this commentary we work over p-adic fields and take positive ranks.

This auxiliary verification surface lets a reader see local-Langlands information at the
level of theorem statements. It is based on Paper 6's `loc:main` and the familiar
characterization of LLC by factors. The Lean formalization of Paper 6's claims themselves
(e.g., constructing and characterizing LLC) does *not* use this path.

On irreducible **generic** representations, the Weil trace (in the WD picture) determines
the full local parameter; the goal here is to provide just enough to recognize that trace.
We give integral tests of the gamma factors for pairs of adjacent ranks,
using gamma on Weil representations calibrated via dimension-zero inductivity and Tate
integrals.

Use `b.Issued π t` in positive rank: the smooth vectors in π give an irreducible generic
representation with Weil trace t according to such a calibrated book b.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta.Stamp

open Langlands

open Filter _root_.MeasureTheory _root_.Topology

set_option autoImplicit false

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

open Langlands.LocalWeil (toGalois degree classGeom)

/-- Spelling out arithmetic foundations. -/
structure Arithmetic : Prop where
  closure : IsAlgClosure K (AlgClosure K)
  norm (x : K) : ‖algebraMap K (AlgClosure K) x‖ = ‖x‖
  absolute : ∃ v : AbsoluteValue (AlgClosure K) ℝ, ∀ x, v x = ‖x‖
  integers (x : K) : x ∈ integers K ↔ ‖x‖ ≤ 1
  residue : 1 < resCard K
  finite : 0 < absDegree K
  character : ∃ ψ : AddCharacter K, ψ ≠ 1
  prolong {L : Type} [Field L] (f : K →+* L) :
    ∃ g : ClosureHom K L, g.base = f
  embedding : IsClosedEmbedding (fun w => (toGalois K w, degree K w))
  frobenius : ∃ w, (degree K w).toAdd = 1 ∧ ∀ x : AlgClosure K, ‖x‖ ≤ 1 →
    ‖toGalois K w x - x ^ resCard K‖ < 1
  inertia (σ : AbsGal K) :
    (∃ w, toGalois K w = σ ∧ degree K w = 1) ↔
    (∀ x : AlgClosure K, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1)
  class_norm (w) :
    (modulus K (classGeom K w) : ℝ) = (resCard K : ℝ) ^ (degree K w).toAdd

variable {K L}

/-- This identifies a restriction map; use `commute` to pin down the class map. -/
structure Restriction (f : ClosureHom K L) (r : LocalWeil L →ₜ* LocalWeil K) : Prop where
  finite : f.base.Finite
  weil (w x) : f.bar (toGalois K (r w) x) = toGalois L w (f.bar x)
  commute (w) : classGeom K (r w) = f.base.normUnits (classGeom L w)

/-- Spelling out a few conventions used below. -/
structure Conventions (K : Type) [NontriviallyNormedField K] : Prop where
  borel (m : ℕ) [MeasurableSpace K] [BorelSpace K] :
    BorelSpace (MGL m K) ∧ BorelSpace Kˣ
  unip {m} (g : MGL m K) :
    g ∈ MGL.unip m K ↔ ∀ ⦃i j : Fin m⦄, j ≤ i →
      g.val i j = (1 : Matrix (Fin m) (Fin m) K) i j
  block {m} (g : MGL m K) (i j : Fin (m + 1)) :
    (MGL.embedUL (Nat.le_succ m) g).val i j =
      if h : i.val < m ∧ j.val < m then g.val ⟨i, h.1⟩ ⟨j, h.2⟩
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j
  long {m} (i j : Fin m) : (MGL.long m K).val i j = if i = j.rev then 1 else 0
  contra {m} (g : MGL m K) : (MGL.contragredient g).val = (g⁻¹).val.transpose
  simple {m} (g : MGL (m + 1) K) :
    MGL.simpleSum g = ∑ i : Fin m, g.val i.castSucc i.succ
  irred {m} (π : SmRep (MGL m K)) :
    π.Irred ↔ Nontrivial π ∧
      ∀ H : Submodule ℂ π, (∀ g v, v ∈ H → π.ρ g v ∈ H) → H = ⊥ ∨ H = ⊤
  sm {m} (π : HilbRep (MGL m K)) :
    ∃ i : π.sm →ₗ[ℂ] π, Function.Injective i ∧
      (∀ g v, i (π.sm.ρ g v) = π.ρ g (i v)) ∧
      ∀ w, w ∈ Set.range i ↔ ∀ᶠ g in 𝓝 1, π.ρ g w = w

/-- Foundational credentials. -/
structure Foundation : Prop where
  arithmetic (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    Arithmetic K ∧ Conventions K
  restriction {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]
    (f : ClosureHom K L) (h : Continuous f.base) : ∃ r, Restriction f r

/-! ## Gamma factors -/

def line (χ : LocalChar K) (w : LocalWeil K) : ℂ := χ (classGeom K w)

/-- X realizes induction from the character. -/
def FromLine (r : LocalWeil L →ₜ* LocalWeil K) (χ : LocalChar L)
    (X : FRep ℂ (LocalWeil K)) : Prop :=
  X.IsContinuous ∧
  ∃ e : X →ₗ[ℂ] (LocalWeil K → ℂ), Function.Injective e ∧
    (∀ F, F ∈ Set.range e ↔ ∀ w g, F (r w * g) = line χ w * F g) ∧
    ∀ h x g, e (X.ρ h x) g = e x (g * h)

/-- A genuine integral, of the given value. -/
def Integral {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) (z : ℂ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = z

/-- Use this for ψ nontrivial and G meromorphic to identify G as Tate gamma.
Haar normalization is certified by transforming one nonzero test twice. -/
def TateTest (ψ : AddCharacter K) (χ : LocalChar K) (G : ℂ → ℂ) : Prop :=
  ∀ [MeasurableSpace K] [BorelSpace K],
  ∃ (dx : Measure K) (μ : Measure Kˣ) (f g : K → ℂ),
    dx.IsAddHaarMeasure ∧ μ.IsHaarMeasure ∧
    IsLocallyConstant f ∧ HasCompactSupport f ∧ IsLocallyConstant g ∧ HasCompactSupport g ∧
    (∀ y, Integral dx (fun x => f x * (ψ (x * y) : ℂ)) (g y)) ∧
    (∀ y, Integral dx (fun x => g x * (ψ (x * y) : ℂ)) (f (-y))) ∧
    ∃ z : ℂ, ∀ᶠ s in 𝓝[≠] z, ∃ a ≠ 0,
      Integral μ (fun x => f x * (χ x : ℂ) * (modulus K x : ℂ) ^ s) a ∧
      Integral μ (fun x => g x * (χ⁻¹ x : ℂ) * (modulus K x : ℂ) ^ (1 - s)) (G s * a)

/-- Gamma as a function of trace. -/
structure Factors where
  gamma {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    AddCharacter K → (LocalWeil K → ℂ) → ℂ → ℂ

/-- Meromorphicity and additivity. -/
structure Regular (G : (LocalWeil K → ℂ) → ℂ → ℂ) : Prop where
  nonzero (X : FRep ℂ (LocalWeil K)) (h : X.IsContinuous) :
    Meromorphic (G X.char) ∧ ∀ z, ∀ᶠ s in 𝓝[≠] z, G X.char s ≠ 0
  add (X Y : FRep ℂ (LocalWeil K)) (h : X.IsContinuous) (h' : Y.IsContinuous) (z) :
    ∀ᶠ s in 𝓝[≠] z, G (X.char + Y.char) s = G X.char s * G Y.char s

/-- This records inductivity of gamma for differences of lines. -/
def Inductive (u : Factors) (f : ClosureHom K L) (ψ : AddCharacter K) : Prop :=
  ∃ (r : LocalWeil L →ₜ* LocalWeil K) (φ : AddCharacter L), Restriction f r ∧
    φ ≠ 1 ∧ (∀ x, φ x = ψ (f.base.algebraTrace x)) ∧
    ∀ χ : LocalChar L, ∃ X Y, FromLine r χ X ∧ FromLine r 1 Y ∧
      ∀ z, ∀ᶠ s in 𝓝[≠] z,
        u.gamma ψ X.char s / u.gamma ψ Y.char s =
        u.gamma φ (line χ) s / u.gamma φ (line 1) s

structure Calibrated (u : Factors) : Prop where
  localTest {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (ψ : AddCharacter K) (h : ψ ≠ 1) :
    Regular (u.gamma ψ) ∧ ∀ χ, TateTest ψ χ (u.gamma ψ (line χ))
  descent {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]
    (f : ClosureHom K L) (h : Continuous f.base)
    (ψ : AddCharacter K) (h' : ψ ≠ 1) : Inductive u f ψ

/-! ## Adjacent ranks -/

variable {m : ℕ}

def Generic (π : SmRep (MGL m K)) : Prop :=
  π.Irred ∧ ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ BZ.wh ψ π ≠ ⊥

/-- t is realized by a Weil representation with correct determinant. -/
def Represents (π : SmRep (MGL m K)) (t : LocalWeil K → ℂ) : Prop :=
  ∃ X : FRep ℂ (LocalWeil K),
    X.IsContinuous ∧ X.dim = m ∧ t = X.char ∧
    ∃ χ, BZ.HasCentral π χ ∧ ∀ w, X.det w = line χ w

def zeta (W : MGL (m + 1) K → ℂ) (V : MGL m K → ℂ) (s : ℂ) (g : MGL m K) : ℂ :=
  W (MGL.embedUL (Nat.le_succ m) g) * V g * (modulus K g.val.det : ℂ) ^ (s - 1 / 2)

def tilde (W : MGL m K → ℂ) (g : MGL m K) : ℂ :=
  W (MGL.long m K * MGL.contragredient g)

/-- Use this for π, τ generic, ψ nontrivial, G meromorphic, to identify G as pair gamma.
One sees the primal integral continue to one, the turned integral to signed gamma. -/
def AdjacentTest (ψ : AddCharacter K) (π : SmRep (MGL (m + 1) K))
    (τ : SmRep (MGL m K)) (G : ℂ → ℂ) : Prop :=
  ∃ χ, BZ.HasCentral τ χ ∧ ∀ [MeasurableSpace K] [BorelSpace K],
  ∃ (dn : Measure (MGL.unip m K)) (dg ν : Measure (MGL m K)),
    dn.IsHaarMeasure ∧ dg.IsHaarMeasure ∧ IsQHaar (MGL.unip m K).subtype dn dg ν ∧
    ∃ W ∈ BZ.Whittaker ψ π, ∃ V ∈ BZ.Whittaker ψ⁻¹ τ,
      (∀ᶠ s in comap Complex.re atTop, Integral ν (zeta W V s) 1) ∧
      (∀ᶠ s in comap Complex.re atBot, Integral ν (zeta (tilde W) (tilde V) (1 - s))
        ((χ (-1) : ℂ) ^ m * G s))

variable (K) in
structure Book where
  u : Factors
  ink {n : ℕ} : SmRep (MGL n K) → LocalWeil K → ℂ

variable (b : Book K)

structure Book.Sealed : Prop where
  foundation : Foundation
  gamma : Calibrated b.u
  represents {n : ℕ} (hn : 0 < n) (π : SmRep (MGL n K)) (hπ : Generic π) :
    Represents π (b.ink π)
  adjacent {m : ℕ} (hm : 0 < m) (π : SmRep (MGL (m + 1) K)) (τ : SmRep (MGL m K))
    (hπ : Generic π) (hτ : Generic τ) :
    ∀ ψ : AddCharacter K, ψ ≠ 1 → AdjacentTest ψ π τ (b.u.gamma ψ (b.ink π * b.ink τ))
  saturated (X : FRep ℂ (LocalWeil K)) (h : 0 < X.dim) (hc : X.IsContinuous)
    (hb : ∀ (x : X) (f : X →ₗ[ℂ] ℂ), ∃ C, ∀ w, ‖f (X.ρ w x)‖ ≤ C) :
    ∃ π : SmRep (MGL X.dim K), Generic π ∧ b.ink π = X.char
  twist {n : ℕ} (hn : 0 < n) (π τ : SmRep (MGL n K)) (hπ : Generic π) (hτ : Generic τ)
    (χ : LocalChar K) (e : π ≃ₗ[ℂ] τ)
    (he : ∀ g v, τ.ρ g (e v) = (χ (MGL.det g) : ℂ) • e (π.ρ g v)) :
    b.ink τ = b.ink π * line χ
  dual {n : ℕ} (hn : 0 < n) (π : SmRep (MGL n K)) (hπ : Generic π) :
    ∃ (τ : SmRep (MGL n K)) (e : τ →ₗ[ℂ] π →ₗ[ℂ] ℂ), Function.Injective e ∧
      (∀ g x v, e (τ.ρ g x) v = e x (π.ρ g⁻¹ v)) ∧
      (∀ f, f ∈ Set.range e ↔ ∀ᶠ g in 𝓝 1, ∀ v, f (π.ρ g⁻¹ v) = f v) ∧
      ∀ w, b.ink τ w = b.ink π w⁻¹

/-- For use in positive rank. -/
def Book.Issued (π : HilbRep (MGL m K)) (t : LocalWeil K → ℂ) : Prop :=
  b.Sealed ∧ Generic π.sm ∧ t = b.ink π.sm

end OAI.NumberTheory.Langlands.Carta.Stamp
