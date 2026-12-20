module

public import Mathlib.Algebra.CharP.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Test
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The detection interface

Specifies the linear algebra problem at the core of detection (cf.
A-B sections "A restriction complex on the thickened cross" through
"A matrix on the two branches of the cross"). All graph spaces, symbols,
etc. in this interface concern the *full thickness* only.

The different levels of uniformity:
* `Stage` is fixed before the code length, test row length, and final
  rank comparison against the "charged" case.
* The slots (`Slot` in `Test`) and symbol lifts (`Vacuum`) can change.
  For a fixed stage one single rank test works at *every* comparison,
  independent of the ranks of the slots.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

/-- Background parameter, scalar ring `C` with a thickness filtration.
`F` is the Frobenius endomorphism (k-linear). `J` vanishes at initial thickness,
so has q-th power zero.

`mu` are scalar multiplication factors to enable more positive twists
at graphs. `Z` indexes scalar surface obstructions; `zeta` supplies the
local cocycles in positive weights (only these are needed), each as a corner function.
-/
structure Stage (k C : Type) [Field k] [CommRing C] [Algebra k C] (q : ℕ) where
  q_ge : 2 ≤ q
  q_power : ∃ p n : ℕ, p.Prime ∧ CharP k p ∧ q = p^n
  J : Ideal C
  J_pow : J^q = ⊥
  F : C →ₐ[k] C
  kill : ∀ x ∈ J, F x = 0
  Twist : Type
  [twistFin : Fintype Twist]
  mu : Twist → C
  Z : Type
  [zFin : Fintype Z]
  wt : Z → ℕ
  wt_pos : ∀ z, 0 < wt z
  wt_lt : ∀ z, wt z < q
  zeta : Z → C
  zeta_mem : ∀ z, zeta z ∈ J^(wt z)

attribute [instance] Stage.twistFin Stage.zFin

variable (s : Stage k C q)

/-- Corner thickness filtration. -/
def Stage.fil (n : ℕ) : Submodule k (ι → C) :=
  Submodule.pi Set.univ (fun _ => (s.J^n).restrictScalars k)

/-- Array inputs in the comparison. -/
abbrev Slots (k C : Type) [Field k] [CommRing C] [Algebra k C] (q : ℕ) (ι : Type) :=
  Pos q → Slot k C ι

/-- Multiplication into more positive twists. -/
structure TwistsOK (S : Slot k C ι) : Prop where
  hor : ∀ t, ∀ x ∈ S.H, s.mu t • x ∈ S.Hplus
  ver : ∀ t, ∀ x ∈ S.V, s.mu t • x ∈ S.V

/-! ## Pair diagonal -/

/-- Corner restriction on a pair consisting of positive and negative slots. -/
def pair (x y : ι → C) : ι × ι → C := fun (i,j) => x i * y j

/-- Span of products for the pair diagonal. -/
def pairSpan (H H' : Submodule k (ι → C)) : Submodule k (ι × ι → C) :=
  Submodule.span k { z | ∃ x ∈ H, ∃ y ∈ H', pair x y = z }

/-- Relations on the pair diagonal. -/
def pairRel (S S' : Slot k C ι) : Submodule k (ι × ι → C) :=
  pairSpan S.Hplus S'.Hplus ⊔ pairSpan S.V S'.V

/-! ## Frobenius graph -/

/-- Frobenius on slot 0. -/
def Stage.act (i : Pos q) : C →ₐ[k] C :=
  if i = 0 then s.F else AlgHom.id k C

/-- Corner restriction on the Frobenius graph. -/
def Stage.graph (x : Pos q → ι → C) : (Pos q → ι) → C :=
  fun a => ∏ i, s.act i (x i (a i))

def Stage.graphSpan (H : Pos q → Submodule k (ι → C)) :
    Submodule k ((Pos q → ι) → C) :=
  Submodule.span k { z | ∃ x, (∀ i, x i ∈ H i) ∧ s.graph x = z }

/-- Relations on the Frobenius graph. -/
def Stage.graphRel (S : Slots k C q ι) : Submodule k ((Pos q → ι) → C) :=
  s.graphSpan (fun i => (S i).Hplus) ⊔ s.graphSpan (fun i => (S i).V)

/-- Sign of the slot. -/
def sign (k : Type) [Field k] (i : Pos q) : k :=
  if i = 0 then 1 else -1

/-! ## Symbol properties -/

variable {σ : Type}


abbrev Off {q : ℕ} (i : Pos q) := { j : Pos q // j ≠ i }
def omitAt (i : Pos q) (b : Pos q → σ) : Off i → σ := fun j => b j

/--
Corner recovery property in vacuum at full thickness. Given vectors
`x i b` in slot i (spectator word b indexes a basis of sections
`v` in all the other slots), one tests their signed sum against
the Frobenius graph and against each pair diagonal with opposite
signs. If the results are zero modulo relations, all the vectors come
from a common tensor in the symbol space (when taken modulo single-slot
relations).
-/
def Recovery [Fintype σ] (S : Slot k C ι) (v : σ → ι → C) : Prop :=
  ∀ x : ∀ i : Pos q, (Off i → σ) → ι → C,
    (∀ i, i ≠ 0 → ∀ (b : Pos q → σ) (t u : s.Twist),
      (s.mu t * s.mu u) •
        ((∑ a, pair (x 0 (omitAt 0 (Function.update b i a))) (v a)) -
          ∑ a, pair (v a) (x i (omitAt i (Function.update b 0 a)))) ∈ pairRel S S) →
    (∀ t : Pos q → s.Twist,
      (∏ i, s.act i (s.mu (t i))) •
        (∑ i, sign k i •
          ∑ b, s.graph (fun j => if h : j = i then x i b else v (b ⟨j,h⟩)))
        ∈ s.graphRel (fun _ => S)) →
    ∃ c : s.Z → (Pos q → σ) → k, ∀ i b,
      x i (omitAt i b) - ∑ z, ∑ a, c z (Function.update b i a) • (s.zeta z • v a)
        ∈ S.H ⊔ S.V

/-- Vacuum structure. `v` is the section basis.
The obstruction space at thickness n is the quotient of the corner
by horizontal, vertical, and higher-thickness terms (fil n). -/
structure Vacuum (S : Slot k C ι) where
  twists : TwistsOK s S
  σ : Type
  [fin : Fintype σ]
  v : σ → ι → C
  /-- Sections. -/
  v_mem : ∀ a, v a ∈ S.H ⊓ S.V
  /-- Independent at initial thickness. -/
  v_ind : ∀ c : σ → k, ∑ a, c a • v a ∈ s.fil 1 → ∀ a, c a = 0
  /-- Span at all thicknesses. -/
  v_span : ∀ n, 1 ≤ n → n ≤ q →
    (S.H ⊔ s.fil n) ⊓ (S.V ⊔ s.fil n) ≤ Submodule.span k (Set.range v) ⊔ s.fil n
  /-- Evaluation injectivity, including all thicknesses. -/
  E_ind : ∀ n, 1 ≤ n → n ≤ q → ∀ c : s.Z → σ → k,
    (∑ z, ∑ a, c z a • (s.zeta z • v a) ∈ S.H ⊔ S.V ⊔ s.fil n) →
    ∀ z, s.wt z < n → ∀ a, c z a = 0
  recover : Recovery s S v

attribute [instance] Vacuum.fin

def Vacuum.density [Fintype ι] {s : Stage k C q} {S : Slot k C ι}
    (h : Vacuum s S) : ℝ :=
  (Fintype.card h.σ : ℝ) / Fintype.card ι

/-- Charged situation: in some slot there are no sections at any thickness. -/
structure Charged (S : Slots k C q ι) : Prop where
  twists : ∀ i, TwistsOK s (S i)
  bad : ∃ i, ∀ n, 1 ≤ n → n ≤ q →
    ((S i).H ⊔ s.fil n) ⊓ ((S i).V ⊔ s.fil n) ≤ s.fil n

/-! ## Numerical data -/

/-- Branch dimension, at a given thickness. -/
def Stage.branchDim [Fintype ι] (H : Submodule k (ι → C)) (n : ℕ) : ℝ :=
  (finrank k (H.map (s.fil n).mkQ) : ℝ) / Fintype.card ι

def pairDefect [Fintype ι] (S S' : Slot k C ι) : ℝ :=
  (finrank k ((ι × ι → C) ⧸ pairRel S S') : ℝ) / (Fintype.card ι : ℝ)^2

def Stage.graphDefect [Fintype ι] (S : Slots k C q ι) : ℝ :=
  (finrank k (((Pos q → ι) → C) ⧸ s.graphRel S) : ℝ) / (Fintype.card ι : ℝ)^(q+1)

structure Better {ι₀ : Type} [Fintype ι₀] [Fintype ι]
    (S₀ : Slot k C ι₀) (S : Slots k C q ι) : Prop where
  hor : ∀ i n, 1 ≤ n → n ≤ q →
    s.branchDim (S i).H n ≤ s.branchDim S₀.H n
  ver : ∀ i n, 1 ≤ n → n ≤ q →
    s.branchDim (S i).V n ≤ s.branchDim S₀.V n
  pair : ∀ i, i ≠ 0 → pairDefect S₀ S₀ ≤ pairDefect (S 0) (S i)
  graph : s.graphDefect (fun _ => S₀) ≤ s.graphDefect S

/-- A single test detects a normalized rank gap. -/
def UniformGap : Prop :=
  ∃ T : Test C q,
    ∀ {ι₀ ι : Type} [Fintype ι₀] [Fintype ι] [Nonempty ι₀] [Nonempty ι]
      (S₀ : Slot k C ι₀) (S : Slots k C q ι) (h : Vacuum s S₀),
      Charged s S → Better s S₀ S → 0 < h.density →
      T.score S + h.density^(q+1) ≤ T.score (fun _ => S₀)

class DetectionLaw : Prop where
  gap : ∀ {k C : Type} [Field k] [CommRing C] [Algebra k C] [FiniteDimensional k C]
    {q : ℕ} (s : Stage k C q), UniformGap s

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
