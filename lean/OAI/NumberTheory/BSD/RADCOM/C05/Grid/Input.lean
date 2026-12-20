module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Split
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Input
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Filter Topology

variable {k : Kinds} {T : Tower} {C : Sheet} [C.Length] [C.Tensor]

/-- Properties of a kernel-length functional. -/
structure Grid.KernelLaw (D : GridDom) (L : Grid T C → ℝ) : Prop where
  nonneg {W} : W.Typed D → 0 ≤ L W
  iso {W Z f} : W.Typed D → Z.Typed D → W.Iso D Z f → L W = L Z
  sum {ι : Type} [Fintype ι] {Z : ι → Grid T C} {W : Grid T C} {f : ι → Face → HMat ℕ → C.Arr} :
    (∀ i, (Z i).Typed D) → W.Typed D → (∀ i, (Z i).Hom D W (f i)) →
    (∀ ⦃F A⦄, D.Node F → D.Valid A →
      ((Sheet.stack (fun i => (Z i).X F A)).desc (W.X F A) (fun i => f i F A)).Iso) →
    L W = ∑ i, L (Z i)
  lex {W Z V : Grid T C} {f g} :
    W.Typed D → Z.Typed D → V.Typed D →
    W.Hom D Z f → Z.Hom D V g →
    (∀ ⦃F A⦄, D.Node F → D.Valid A →
      (f F A).Mono ∧ Sheet.Exact (f F A) (g F A)) →
    L Z ≤ L W + L V
  tensorLeft {W} : W.Typed D → ∀ X, L (W.tensorLeft X) = X.rk * L W

/-- A sequence of finite distributions on padded diagrams, with shifts. -/
structure GridRun (T : Tower) (C : Sheet) where
  D : ℕ → Deck
  W : ∀ i, (D i).α → PadGrid T C
  g : ∀ i, (D i).α → HMat ℕ

namespace GridRun

variable [C.Linear KB] (R : GridRun T C) (s : Shape k)

structure Lane (a : Finset ℕ) : Prop where
  regular (i x) : ((R.W i x).grid a).Regular (s.all true)
  cuts (i x) : ((R.W i x).grid a).Cuts (s.all true)
  rk (i x) {F A} : s.IsFace F → s.Valid true A →
    (((R.W i x).grid a).X F A).rk = s.cap F (A + R.g i x)

structure Step (a : Finset ℕ) (l : Filter ℕ) : Prop where
  regular (i x) : ((R.W i x).grid a).Regular (s.dom true)
  cuts (i x) : ((R.W i x).grid a).Cuts (s.dom true)
  tendsto {F A} : s.Node F → s.Valid true A →
    Tendsto (fun i => (R.D i).avg fun x =>
      |(((R.W i x).grid a).X F A).rk - s.cap F (A + R.g i x)|)
        l (𝓝 0)

def compare (a : Finset ℕ) (S : GridRun T C) : Prop :=
  ∀ (i : ℕ) (L : Grid T C → ℝ), Grid.KernelLaw (s.dom true) L →
    (R.D i).avg (fun x => L ((R.W i x).grid a)) ≤
      (S.D i).avg (fun x => L ((S.W i x).grid a))

end GridRun

variable [C.Linear KB]

/-- Run conditions at a fixed number `n` of pairs. -/
structure GridRuns (k : Kinds) (p : Pairs) (Y : PadGrid T C)
    (n : ℕ) (β : ℝ) (M : ℕ → ℝ) (l : Ultrafilter ℕ) (R S : GridRun T C) :
    Prop where
  free : (l : Filter ℕ) ≤ atTop
  lane {a} : a ⊆ p.pad → R.Lane (k.coord (p.axes n ∪ a)) a
  step {a} : a ⊆ p.pad → S.Step (k.coord (p.axes n ∪ a)) a l
  split (i x) : (S.W i x).Split (k.coord (p.axes n)) true p.pad Y
  compare {a} : a ⊆ p.pad → R.compare (k.coord (p.axes n ∪ a)) a S
  moment : GridLaw.Input k p n β M l R.D S.D R.g S.g

/-- Input to grid extraction. -/
def GridInput (k : Kinds) (p : Pairs) (Y : PadGrid T C) : Prop :=
  ∃ β > 0, ∃ M, ∀ n ≥ 2, ∃ l R S, GridRuns k p Y n β M l R S

end OAI.NumberTheory.BSD.RADCOM.C05
