module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Spaces
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Reads
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Payload

/-!
# Generic displacement, sampling and witnesses

Interface for the Script sampling argument in Paper 9, following ACT2.
All finite; no rank limits here.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]

variable {C : Ac.{0}} [Abel C] [Measured C]

variable {I T : Type} [Fintype I] {Y : C}

/-- Input system. For each displacement parameter c, a solution tuple
ranges in a subobject of the tuple object on Y. We want to promote solutions
to operators that achieve the specified goals on given test inputs. -/
structure Demand (d : Type) (Y : C) (I : Type) [Fintype I] (T : Type) where
  support : I → Sb Y
  sol : Param d → Sb (Vec I Y)
  carried (c : Param d) (i : I) : sol c ≤ (proj Y i).pull (support i)
  input : T → Sb Y
  dst : T → I → Sb Y
  goal : T → Param d → Sb (Vec I Y)

variable [Tensor C]

/-- A sampling decomposition of Y plus first reads with target D. -/
structure Grid {C : Ac.{0}} (Y D : C) where
  J : Type
  [fin : Fintype J]
  B : J → C
  out : ∀ j, Mor Y (B j)
  back : ∀ j, Mor (B j) Y
  diagonal (j) : back j ≫ₐ out j = aid _
  off {j k} : j ≠ k → back j ≫ₐ out k = 0
  total : ∑ j, out j ≫ₐ back j = aid Y
  first : J → Mor Y D

attribute [instance] Grid.fin

def Grid.diag {C : Ac.{0}} [Tensor C] {Y D : C} (g : Grid Y D) {R S : C}
    (f : ∀ j, Mor (R ⊗ₒ g.B j) (S ⊗ₒ g.B j)) :
    Mor (R ⊗ₒ Y) (S ⊗ₒ Y) :=
  ∑ j, R ◁ₐ g.out j ≫ₐ f j ≫ₐ S ◁ₐ g.back j

def Grid.mu {C : Ac.{0}} [Tensor C] {Y D : C} (g : Grid Y D) :
    Mor (Y ⊗ₒ Y) (D ⊗ₒ Y) :=
  g.diag (fun j => g.first j ▷ₐ g.B j)

namespace Demand

variable (A : Demand d Y I T)

/-- Designated variables: positive rank at the generic parameter. -/
def Live (l : Ultrafilter (Param d)) (i : I) : Prop :=
  ∃ a > 0, ∀ᶠ c in (l : Filter _), a ≤ (len C).sb ((proj Y i).push (A.sol c))

/-- Approximate realization of all tests by commuting operators,
injective up to ε for designated variables. -/
def Achieves (l : Ultrafilter (Param d)) (c : Param d) (ε : ℝ) : Prop :=
  ∃ (Z : C) (M : I → Mor (Z ⊗ₒ Y) (Z ⊗ₒ Y)), len C Z = 1 ∧
    (∀ i k, Commute (M i) (M k)) ∧
    (∀ i, A.Live l i → (len C).sb (M i).ker ≤ ε) ∧
    (∀ t, leak (wrap M) ((tLeft Z).sub (A.input t)) ((tLeft Z).sub (A.goal t c)) ≤ ε)

variable [Scalar C] [Phases]

/-- Sampling hypotheses, at particular costs and finite requests P,F.
Decompose Y into second reads, with a paired first read at each block,
and with μ merging. The rows link solutions and goals. -/
def Sampled (P : I → Sb Y) (W : Width d) (F : Finset (Param d → K0)) (ζ : ℝ) : Prop :=
  ∃ (D : C) (g : Grid Y D) (s : ∀ j, Reads d D (g.B j)) (u : ∀ j, (s j).z.Rˣ)
      (tests : g.J → Finset (Row d I)),
    0 < len C D ∧ len C D ≤ 1 ∧
    (∀ i j, (len C).sb (P i) * len C D ≤ (len C).sb ((g.first j).push (P i)) * len C Y) ∧
    (∀ c v, v ∈ A.sol c → ∀ j, ∀ r ∈ tests j,
      (s j).x.Pass c r (fun i => g.first j (proj Y i v))) ∧
    (∀ t c v, (∀ i, proj Y i v ∈ A.dst t i) →
      (∀ j, ∀ r ∈ tests j, (s j).y.Pass c r (fun i => g.out j (proj Y i v))) →
      v ∈ A.goal t c) ∧
    (∀ t i, leak g.mu ((A.support i).tensor (A.input t))
      ((tLeft D).sub (A.dst t i)) ≤ ζ * len C D) ∧
    (∀ t i, ∀ f ∈ F, leak (g.diag fun j => (s j).disp W (u j) f)
      ((tLeft D).sub (A.dst t i)) ((tLeft D).sub (A.dst t i)) ≤ ζ * len C D)

end Demand

/-- Scalar square width. Sampling is needed at twice such a width. -/
def ss (d : Type) (m : ℕ) : Width d :=
  Width.diag (fun _ => (m : ℚ) ^ 2)

variable [Scalar C] [Phases]

/-- Enough samples for all finite requests. -/
def Demand.Samples (A : Demand d Y I T) : Prop :=
  ∀ (P : I → Sb Y) (m : ℕ), 0 < m → ∀ (F : Finset (Param d → K0)),
    (∀ f ∈ F, f ∈ gamma (ss d m + ss d m)) →
    ∀ (ζ : ℝ), 0 < ζ → A.Sampled P (ss d m + ss d m) F ζ

def Read.eqn {C : Ac} [Scalar C] {D X : C} (x : Read d D)
    {I : Type} [Fintype I] (r : Row d I) (p : I → Mor X D) (c : Param d) : Mor X D :=
  ∑ i, p i ≫ₐ x.op (x.seat.read r.W (offset r.W c (r.coeff i)))

/-- Main generic displacement results. -/
structure Results [Division] [TorsionData] [Phases] : Prop where
  params (d : Type) [Fintype d] :
    ∃ l : Ultrafilter (Param d), Uni l
  cut
    {d : Type} [Fintype d]
    {C : Ac.{0}} [Scalar C] [Abel C] {D X : C} (x : Read d D)
    {I : Type} [Fintype I] (r : Row d I) (p : I → Mor X D) :
    Cut (fun c => (x.eqn r p c).ker)
  length
    {d : Type} [Fintype d]
    {C : Ac.{0}} [Scalar C] [Abel C] [Measured C] {X : C} {S : Param d → Sb X} :
    Cut S → ∃ a : ℝ, ∀ l : Ultrafilter (Param d), Uni l →
      Tendsto (fun c => (len C).sb (S c)) l (nhds a)

  witness
    {d : Type} [Fintype d]
    {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [Scalar C]
    [TensorMeasured C] [TensorScalar C] [AllLengths C]
    {Y : C} (pos : 0 < len C Y)
    {I T : Type} [Fintype I] [Finite T]
    (A : Demand d Y I T) (l : Ultrafilter (Param d)) :
    Uni l → Cut A.sol → A.Samples →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c in (l : Filter _), A.Achieves l c ε

end OAI.ArithmeticGeometry.Langlands.Script.Generic
