module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Mixed Hodge structures

We work with complex vector spaces of arbitrary dimension equipped with
three filtrations, as opposed to requiring any real or rational structure.
`Hodge V` is raw data; the mixed Hodge structure condition is `Hodge.Good`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]


/-- Data of three filtrations. -/
@[ext]
structure Hodge (V : Type) [AddCommGroup V] [Module ℂ V] where
  W : ℤ → Submodule ℂ V
  F : ℤ → Submodule ℂ V
  G : ℤ → Submodule ℂ V

namespace Hodge

variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

/-- `F` and `G` opposed on gr-`W`: sum condition. -/
def Opp (H : Hodge V) : Prop :=
  ∀ n p : ℤ, H.W n ≤ (H.W n ⊓ H.F p) ⊔ (H.W n ⊓ H.G (n+1-p)) ⊔ H.W (n-1)

/-- `F` and `G` opposed on gr-`W`: disjointness condition. -/
def Sep (H : Hodge V) : Prop :=
  ∀ n p : ℤ, (H.W (n-1) ⊔ H.F p) ⊓ (H.W (n-1) ⊔ H.G (n+1-p)) ⊓ H.W n ≤ H.W (n-1)

structure Regular (H : Hodge V) : Prop where
  w_mono : Monotone H.W
  f_anti : Antitone H.F
  g_anti : Antitone H.G

structure Bounded (H : Hodge V) : Prop extends H.Regular where
  w_bot : ∃ n, H.W n = ⊥
  w_top : ∃ n, H.W n = ⊤
  f_bot : ∃ p, H.F p = ⊥
  f_top : ∃ p, H.F p = ⊤
  g_bot : ∃ q, H.G q = ⊥
  g_top : ∃ q, H.G q = ⊤

/-- Intermediate condition in splitting argument. -/
structure Half (H : Hodge V) : Prop extends H.Bounded where
  opp : H.Opp

/-- Complex mixed Hodge structure. -/
structure Good (H : Hodge V) : Prop extends H.Half where
  sep : H.Sep

/-! ## Maps -/

/-- A function sends each filtration into the corresponding filtration. -/
structure Into (H : Hodge V) (K : Hodge X) (u : V → X) : Prop where
  w (i : ℤ) : ∀ ⦃x⦄, x ∈ H.W i → u x ∈ K.W i
  f (i : ℤ) : ∀ ⦃x⦄, x ∈ H.F i → u x ∈ K.F i
  g (i : ℤ) : ∀ ⦃x⦄, x ∈ H.G i → u x ∈ K.G i

/-- A linear map sends each filtration into the corresponding filtration. -/
abbrev Filtered (H : Hodge V) (K : Hodge X) (u : V →ₗ[ℂ] X) := H.Into K u

/-- A pairing respects the filtrations. -/
structure Cup (H : Hodge V) (K : Hodge X) (L : Hodge Y) (u : V → X → Y) : Prop where
  w : ∀ i j, ∀ x ∈ H.W i, ∀ y ∈ K.W j, u x y ∈ L.W (i+j)
  f : ∀ i j, ∀ x ∈ H.F i, ∀ y ∈ K.F j, u x y ∈ L.F (i+j)
  g : ∀ i j, ∀ x ∈ H.G i, ∀ y ∈ K.G j, u x y ∈ L.G (i+j)

/-- A bilinear map respects the filtrations. -/
abbrev Product (H : Hodge V) (K : Hodge X) (L : Hodge Y) (u : V →ₗ[ℂ] X →ₗ[ℂ] Y) :=
  H.Cup K L (fun x y ↦ u x y)

/-- Every `u x` in `t` also has a preimage in `s`. -/
def Lifts (u : V → X) (s : Submodule ℂ V) (t : Submodule ℂ X) : Prop :=
  ∀ x, u x ∈ t → ∃ y ∈ s, u y = u x

/-- Strict for all three filtrations. -/
structure Strict (H : Hodge V) (K : Hodge X) (u : V → X) : Prop extends H.Into K u where
  lifts_w (i : ℤ) : Lifts u (H.W i) (K.W i)
  lifts_f (i : ℤ) : Lifts u (H.F i) (K.F i)
  lifts_g (i : ℤ) : Lifts u (H.G i) (K.G i)

/-- Strict also for intersections WF, WG. -/
structure Strong (H : Hodge V) (K : Hodge X) (u : V → X) : Prop extends H.Strict K u where
  lifts_wf (i j : ℤ) : Lifts u (H.W i ⊓ H.F j) (K.W i ⊓ K.F j)
  lifts_wg (i j : ℤ) : Lifts u (H.W i ⊓ H.G j) (K.W i ⊓ K.G j)

/-- Function identifies filtrations by preimage. -/
structure Reflects (H : Hodge V) (K : Hodge X) (u : V → X) : Prop where
  w (i : ℤ) (x : V) : u x ∈ K.W i ↔ x ∈ H.W i
  f (i : ℤ) (x : V) : u x ∈ K.F i ↔ x ∈ H.F i
  g (i : ℤ) (x : V) : u x ∈ K.G i ↔ x ∈ H.G i

/-! ## Operations -/

variable {σ : ℂ →+* ℂ}

/-- Image filtrations along a (semi)linear map. -/
def map (H : Hodge V) [RingHomSurjective σ] (u : V →ₛₗ[σ] X) : Hodge X where
  W i := (H.W i).map u
  F i := (H.F i).map u
  G i := (H.G i).map u

/-- Preimage filtrations along a (semi)linear map. -/
def comap (H : Hodge V) (u : X →ₛₗ[σ] V) : Hodge X where
  W i := (H.W i).comap u
  F i := (H.F i).comap u
  G i := (H.G i).comap u

/-- Subspace with the induced filtrations. -/
def sub (H : Hodge V) (S : Submodule ℂ V) : Hodge S :=
  H.comap S.subtype

/-- Quotient with the induced filtrations. -/
def quot (H : Hodge V) (S : Submodule ℂ V) : Hodge (V ⧸ S) :=
  H.map S.mkQ

/-- Interchange F and G. -/
def swap (H : Hodge V) : Hodge V :=
  ⟨H.W, H.G, H.F⟩

/-- Raise Hodge bidegrees by `(p,q)`. -/
def shift (H : Hodge V) (p q : ℤ) : Hodge V where
  W i := H.W (i - (p + q))
  F i := H.F (i - p)
  G i := H.G (i - q)

/-- Tate twist: lower Hodge bidegrees by `(t,t)`. -/
def twist (H : Hodge V) (t : ℤ) : Hodge V where
  W i := H.W (i + 2*t)
  F i := H.F (i + t)
  G i := H.G (i + t)

section
variable (V)

/-- Concentrated in bidegree `(p,q)`. -/
def spot (p q : ℤ) : Hodge V where
  W i := if p+q ≤ i then ⊤ else ⊥
  F i := if i ≤ p then ⊤ else ⊥
  G i := if i ≤ q then ⊤ else ⊥

/-- Concentrated in bidegree `(-t,-t)`. -/
def tate (t : ℤ) : Hodge V := spot V (-t) (-t)

end

/-- Concentrated in weight `n`. -/
def IsPure (H : Hodge V) (n : ℤ) : Prop :=
  ∀ i, H.W i = if n ≤ i then ⊤ else ⊥

def prod (H : Hodge V) (K : Hodge X) : Hodge (V × X) where
  W i := (H.W i).prod (K.W i)
  F i := (H.F i).prod (K.F i)
  G i := (H.G i).prod (K.G i)

def pi {ι : Type} {A : ι → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module ℂ (A j)]
    (H : ∀ j, Hodge (A j)) : Hodge (∀ j, A j) where
  W i := Submodule.pi Set.univ (fun j ↦ (H j).W i)
  F i := Submodule.pi Set.univ (fun j ↦ (H j).F i)
  G i := Submodule.pi Set.univ (fun j ↦ (H j).G i)

/-- Algebraic dual. -/
def dual (H : Hodge V) : Hodge (Module.Dual ℂ V) where
  W i := (H.W (-1-i)).dualAnnihilator
  F i := (H.F (1-i)).dualAnnihilator
  G i := (H.G (1-i)).dualAnnihilator

/-- Tensor convolution of filtrations. -/
def convolution (s : ℤ → Submodule ℂ V) (t : ℤ → Submodule ℂ X)
    (n : ℤ) : Submodule ℂ (V ⊗[ℂ] X) :=
  Submodule.span ℂ {z | ∃ i j, i + j = n ∧ ∃ x ∈ s i, ∃ y ∈ t j, x ⊗ₜ[ℂ] y = z}

/-- Tensor product. -/
def tensor (H : Hodge V) (K : Hodge X) : Hodge (V ⊗[ℂ] X) where
  W := convolution H.W K.W
  F := convolution H.F K.F
  G := convolution H.G K.G

/-! ## Deligne splitting -/

/-- Indices in the G-side of the Deligne piece. -/
def Allowed (n p k q : ℤ) :=
  k ≤ n ∧ k-p ≤ q ∧ (k < n → k-p < q)

def side (H : Hodge V) (n p : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ k q, Allowed n p k q ∧ x ∈ H.W k ∧ x ∈ H.G q}

/-- Deligne piece of weight n and filtration index p. -/
def I (H : Hodge V) (n p : ℤ) : Submodule ℂ V :=
  H.W n ⊓ (H.F p ⊓ H.side n p)

/-- Linear operator with specified multipliers on Deligne pieces,
for good structures. -/
def op (H : Hodge V) (a : ℤ → ℤ → ℂ) : Module.End ℂ V :=
  Classical.epsilon fun D ↦ ∀ n p, ∀ x ∈ H.I n p, D x = a n p • x

/-- Linear projector onto a sum of Deligne pieces. -/
def proj (H : Hodge V) (P : ℤ → ℤ → Prop) : Module.End ℂ V := by
  classical
  exact H.op (fun n p ↦ if P n p then 1 else 0)

/-- An injective choice of multiplier, `2^p * 3^q` in bidegree `(p,q)`. -/
def signal (n p : ℤ) : ℂ := 2^p * 3^(n-p)

/-- Invariant subspace for Deligne operators (F and G versions).
Characterizes mixed Hodge subobjects. -/
structure Stable (H : Hodge V) (S : Submodule ℂ V) : Prop where
  op (a) : ∀ ⦃x⦄, x ∈ S → H.op a x ∈ S
  swap_op (a) : ∀ ⦃x⦄, x ∈ S → H.swap.op a x ∈ S

end Hodge

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
