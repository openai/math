module

public import OAI.NumberTheory.BSD.C02.Rot.Prices

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Inside

open HeckeWeil.T Transcendence.Tensor RankCircuits
open scoped Classical

/-- Index set of all embeddings used in PF (with multiplicities). -/
abbrev Spot (F : NF) := F.Pl ⊕ Arch F

namespace Spot

variable {F : NF}

def K : Spot F → Type
  | .inl w => Cp w.1
  | .inr _ => ℂ

instance : (v : Spot F) → Field (K v)
  | .inl _ => inferInstanceAs (Field (Cp _))
  | .inr _ => inferInstanceAs (Field ℂ)

def emb : (v : Spot F) → F →+* K v
  | .inl w => w.2
  | .inr σ => σ

def finiteRate (p : Nat.Primes) (t : ℕ+) : Tariff (Cp p) where
  abv := NormedField.toAbsoluteValue _
  arch := False
  ultra _ := fun x y => IsUltrametricDist.norm_add_le_max x y
  lam := (t : ℝ)⁻¹
  pos := by positivity

def rate : (v : Spot F) → ℕ+ → Tariff (K v)
  | .inl w => finiteRate w.1
  | .inr _ => tariff

end Spot

variable {F : NF} {X : Type}

/-- Finite test set contains all archimedean indices. -/
def Enough (s : Finset (Spot F)) : Prop :=
  ∀ σ, Sum.inr σ ∈ s

def Integral {I : Type} (T : I → F) : Prop :=
  ∀ i, IsIntegral ℤ (T i)

structure Thermal (d : X → X → ℝ) (h : Book X F) (t : ℕ+) (v : Spot F)
    (p : Book X v.K) : Prop where
  perfect : Perfect d (v.rate t) p
  dom {I : Type} [Finite I] (L : Layout X I) (T : I → F) :
    p.val L (v.emb ∘ T) ≤ h.val L T + (v.rate t).mass (v.emb ∘ T)

def gap (h : Book X F) (v : Spot F) (p : Book X v.K)
    {I : Type} [Finite I] (L : Layout X I) (T : I → F) : ℝ :=
  p.real L (v.emb ∘ T) - h.real L T

abbrev Spec (F : NF) (X : Type) :=
  ℕ+ → (v : Spot F) → Book X v.K → Prop

/-- Single-test PF criterion with auxiliary specification for thermal prices. -/
def Criterion (d : X → X → ℝ) (h : Book X F) (Q : Spec F X) : Prop :=
  ∀ (t : ℕ+) (s : Finset (Spot F)), Enough s →
    ∀ {I : Type} [Finite I] (L : Layout X I) (T : I → F), T ≠ 0 → Integral T →
      ∀ ε : ℝ, 0 < ε →
        ∃ p : (v : Spot F) → Book X v.K,
          (∀ v, Thermal d h t v (p v) ∧ Q t v (p v)) ∧
          -ε ≤ ∑ v ∈ s, gap h v (p v) L T

/-- Exact global price. -/
structure Global [SMul ℝ X] (d : X → X → ℝ) (h : Book X F) : Prop where
  perfect : Perfect d (Tariff.cold F) h
  pair [DecidableEq X] (x y : X) : h.rate {x, y} = d x y
  hom {I : Type} [Finite I] (L : Layout X I) (T) {r : ℝ} (hr : 0 < r) :
    h.val (L.map (r • ·)) T = ExtendedRiemannHypothesis.scaleBot r (h.val L T)

def Pairs (d : X → X → ℝ) (R : X → X → Prop) : Spec F X :=
  fun t v p => ∀ [DecidableEq X] (x y : X), R x y → p.rate {x, y} = d x y + (v.rate t).c

/-- Goal before extraction (R specifies pairs with exact thermal rates). -/
def Possible (F : NF) [SMul ℝ X] (d : X → X → ℝ) (R : X → X → Prop) : Prop :=
  ∃ h : Book X F, Global d h ∧ Criterion d h (Pairs d R)

abbrev Rays (ι : Type) := PiLp 2 (fun _ : ι => EllipticRank.Star.Tripod)

abbrev Board (E ι : Type) := WithLp 2 (E × Rays ι)

def parallel {E ι : Type} (x y : Board E ι) : Prop :=
  x.snd = y.snd

def BoardOK (E ι : Type) [SMul ℝ E] [PseudoMetricSpace E] [Fintype ι] : Prop :=
  ∀ F, Possible F (X := Board E ι) dist parallel

/-- Milestone before the two extractions. -/
class BoardPF : Prop where
  boards (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] : BoardOK E ι

def Invariant {K : Type} (p : Book Site K) : Prop :=
  ∀ {I : Type} [Finite I] (R : Base ≃ₗᵢ[ℝ] Base) (L : Layout Site I) (T),
    p.val (L.map (rot R)) T = p.val L T

def MorePairs (d : X → X → ℝ) (R : X → X → Prop) : Spec F X :=
  fun t v p => Pairs d (fun x y => R x y ∨ ¬ (v.rate t).arch) t v p

def Final : Spec F Site :=
  fun t v p => Invariant p ∧ MorePairs rho (fun x y => x.rays = y.rays) t v p

/-- Output of both extractions. -/
class Extracted : Prop where
  prices (F : NF) :
    ∃ h : Book Site F, Global rho h ∧ Invariant h ∧ Criterion rho h Final

end OAI.NumberTheory.BSD.C02.Rot.Inside
