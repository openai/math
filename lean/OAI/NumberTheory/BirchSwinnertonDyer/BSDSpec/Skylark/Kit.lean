module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACStock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Syntax


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark

open CategoryTheory Limits MonoidalCategory SAC

attribute [local instance 2000] Preorder.smallCategory

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

section
variable (C : Type 1) [SmallCategory C] [Abelian C] [MonoidalCategory C]
variable (e : (I ⊕ J) ≃ K)

abbrev lhs {X : Type*} (f : K → X) : I → X :=
  fun i => f (e (.inl i))
abbrev rhs {X : Type*} (f : K → X) : J → X :=
  fun j => f (e (.inr j))

/-- Concatenating two tensors. We quantify over all natural
isomorphisms; in particular, one can always use the canonical
isomorphism in a symmetric monoidal category. -/
structure Pairing where
  iso (X : K → C) : tensorPi (lhs e X) ⊗ tensorPi (rhs e X) ≅ tensorPi X
  natural {X Y} (u : ∀ k, X k ⟶ Y k) :
    (iso X).hom ≫ tensorMap u =
    (tensorMap (fun i => u (e (.inl i))) ⊗ₘ tensorMap (fun j => u (e (.inr j)))) ≫ (iso Y).hom

variable {C e}

/-- External product via a pairing. -/
def Pairing.pair (f : Pairing C e) (X : K → C)
    (x : Subobject (tensorPi (lhs e X))) (y : Subobject (tensorPi (rhs e X))) :=
  imageSubobject ((x.arrow ⊗ₘ y.arrow) ≫ (f.iso X).hom)

end

/-- Colors and weights of blocks. -/
structure Palette where
  Color : Type
  n : Color → ℕ
  weight : Color → ℝ
  pos (c) : 0 < weight c
  star : Color

namespace Palette

variable (P : Palette)

/-- ℝ copies of each color. -/
abbrev Block := P.Color × ℝ

/-- n+1 axes per block. -/
abbrev Axis := (b : P.Block) × Fin (P.n b.1 + 1)

/-- A placement on a finite union of blocks. -/
structure Plan (I : Type) where
  blocks : Finset P.Block
  axis : I ↪ P.Axis
  onto : Set.range axis = {x | x.1 ∈ blocks}

abbrev starAxis (r : ℝ) : P.Axis := ⟨(P.star, r), 0⟩

variable {P}

def Plan.mass (m : P.Plan I) := ∏ z ∈ m.blocks, P.weight z.1

end Palette

variable {w : Weights}

/-- Global sensors with placements; see `Kit.Mechanics`. -/
structure Kit (A : Stock w) where
  P : Palette
  S : Type
  [order : SemilatticeInf S]
  [bot : OrderBot S]
  [directed : IsDirectedOrder S]
  O : S
  v : S → ℝ
  put {I : Type} [Finite I] (m : P.Plan I) (d : I → Pole) : Subobject (rectangle A.W d) → S

attribute [instance] Kit.order Kit.bot Kit.directed

namespace Kit

variable {A : Stock w} (L : Kit A)

/-- A local sensor x on n+1 axes describes color c if placing it
on each such block gives the reference sensor O. -/
def TypeFor {n} (d : Fin (n+1) → Pole) (x : Subobject (rectangle A.W d)) (c : L.P.Color) : Prop :=
  ∃ h : n = L.P.n c, ∀ r : ℝ,
    ∃ m, L.put m d x = L.O ∧ ∀ i, m.axis i = ⟨(c, r), i.cast (congrArg (· + 1) h)⟩

abbrev Reader := WithBot L.S

/-- On all sensors placed according to m, φ moves them according to m→n.
This doesn't uniquely specify φ! -/
def Moves (m n : L.P.Plan I) (φ : L.Reader ≃o L.Reader) : Prop :=
  ∀ d x, Sensor A.jets d x → φ (L.put m d x) = L.put n d x

def Fits (m : L.P.Plan I) (s : L.S) : Prop :=
  ∃ d x, Sensor A.jets d x ∧ L.put m d x = s

/-- For A in our theorem (`SensorClosure`), this specifies
exactly the assembled sensor poset up to unique identification
(ignoring off-sensor `put`).
Axes in a block are ordered; star is the color for distinguished axes.

Pieces: placements preserve order, meets and (normalized) volume.
Appending blocks: the external product of sensors is a sensor;
adjoining a presentation of O this way preserves the global sensor.
Thus the pieces glue in a directed union.
-/
structure Mechanics (b : ℝ) : Prop where
  all_colors {n} (d : Fin (n+1) → Pole) {x} :
    Sensor A.jets d x → 0 < size x → ∃! c, L.TypeFor d x c
  no_more (c : L.P.Color) : ∃ d x,
    Sensor A.jets d x ∧ L.TypeFor (n := L.P.n c) d x c
  star : L.TypeFor (n := 0) (fun _ => b • H) ⊤ L.P.star

  all (s : L.S) : ∃ (I : Type) (_ : Finite I), ∃ (m : L.P.Plan I), ∃ d x,
    Sensor A.jets d x ∧ L.put m d x = s
  order {I : Type} [Finite I] (m : L.P.Plan I) (d : I → Pole) {x y} :
    Sensor A.jets d x → Sensor A.jets d y → (L.put m d x ≤ L.put m d y ↔ x ≤ y)
  inf {I : Type} [Finite I] (m : L.P.Plan I) (d : I → Pole) {x y} :
    Sensor A.jets d x → Sensor A.jets d y →
    L.put m d (x ⊓ y) = L.put m d x ⊓ L.put m d y
  bot {I : Type} [Finite I] (m : L.P.Plan I) (d : I → Pole) : L.put m d ⊥ = ⊥
  reference (m : L.P.Plan Empty) : L.put m Empty.elim ⊤ = L.O
  unit : L.v L.O = 1
  volume {I : Type} [Finite I] (m : L.P.Plan I) (d : I → Pole) {x} :
    Sensor A.jets d x →
    L.v (L.put m d x) = size x / m.mass

  push {I : Type} [Finite I] (m : L.P.Plan I) {d d'} (h : d ≤ d') {x} :
    Sensor A.jets d x →
    L.put m d' (imageSubobject (x.arrow ≫ transition A.W h)) = L.put m d x
  pairing {I J K : Type} [Finite I] [Finite J] [Finite K] (e : (I ⊕ J) ≃ K) :
    Nonempty (Pairing A.C e)
  append {I J K : Type} [Finite I] [Finite J] [Finite K]
      (m : L.P.Plan I) (n : L.P.Plan J) (p : L.P.Plan K) (e : (I ⊕ J) ≃ K)
      (hm : ∀ i, p.axis (e (.inl i)) = m.axis i)
      (hn : ∀ j, p.axis (e (.inr j)) = n.axis j)
      (d : K → Pole) (f : Pairing A.C e) {x y} :
    Sensor A.jets (lhs e d) x → Sensor A.jets (rhs e d) y →
    let z := f.pair (fun k => A.W.obj (d k)) x y
    Sensor A.jets d z ∧
      (L.put n (rhs e d) y = L.O → L.put p d z = L.put m (lhs e d) x)

  shift {I : Type} [Finite I] (m n : L.P.Plan I) : ∃ φ, L.Moves m n φ

/-! ## Symmetry on pattern laws

Finite test: Present some sensors on one finite placement.
Transfer them to any other placement. Require scaling (on all the patterns
supported on these sensors) by the appropriate ratio of masses.
-/

open Patterns

def rate : L.Reader → ℝ := WithBot.recBotCoe 0 L.v

abbrev Prices := Pattern L.Reader → ℝ

structure SymLaw (h : L.Prices) : Prop extends Law L.rate h where
  scale {I : Type} [Finite I] (φ : L.Reader ≃o L.Reader) (m n : L.P.Plan I)
      (U : Pattern L.Reader) :
    L.Moves m n φ →
    (∀ s : L.S, (s : L.Reader) ∈ U.support → L.Fits m s) →
    h (U.rename φ) = (m.mass / n.mass) * h U

/-- Pareto-extreme among symmetric laws. -/
structure Best (h : L.Prices) : Prop extends L.SymLaw h where
  best {f g : L.Prices} {a b : ℝ} : L.SymLaw f → L.SymLaw g →
    0 < a → 0 < b → a + b = 1 →
    (∀ U, h U ≤ a * f U + b * g U) →
    f = h ∧ g = h

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark
