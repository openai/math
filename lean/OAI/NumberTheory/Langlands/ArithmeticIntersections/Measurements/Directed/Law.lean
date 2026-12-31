module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Allowed
public import OAI.NumberTheory.Langlands.Tensor.Soft

/-!
# Rules for directed prices

Paper 1, section "Directed tensor prices". This interface expresses the rules
locally at any one (generic or local) sample, before calibrating the geometry.
Pair price and arithmetic comparisons, and placement convexity, in other files.

`seq` and `erase` are designed as *workhorses*; in particular, together
they allow compositions controlled by small tags, reconfiguring the same old
direct-sum indices in many different ways (ports or tags, grouped or not, etc.).

`direct` here uses tag copies on the small legs (we always take a tag at any
port's site, rather than tagging the port itself).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Tensor (Format soft)

/-- All port sites included. -/
def Ports.On {H X : Type} [Zero H] (A : Ports X) (w : Finset (H × ℝ)) : Prop :=
  ∀ i, (0, A.time i) ∈ w

/-- Conditions for local deterministic small-leg operations. It suffices to
verify these on the *live* (nonzero) support. Every live label not making it
through must be able to tell at some one site it can be dropped, and among
survivors every site has to know its new reading based only on its old reading.
-/
structure Erasure {S L K : Type} (F : Format S L) (G : Format S K)
    (live : L → Prop) (r : L → Option K) : Prop where
  drop : ∀ i, live i → r i = none → ∃ x, ∀ j, live j → F.eqAt x i j → r j = none
  localize : ∀ i j, live i → live j → ∀ k l, r i = some k → r j = some l →
    ∀ x, F.eqAt x i j → G.eqAt x k l

open Classical in
def eraseSum {L K M : Type} [AddCommMonoid M] (r : L → Option K) (f : L → M) (k : K) : M :=
  ∑ᶠ l, if r l = some k then f l else 0

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H]

/-- Locally, at a single sample. -/
structure Price.Law (p : Price C H) (good : C → Prop) : Prop where
  good_unit : good (tUnit C)
  good_tensor : ∀ {X Y}, good X → good Y → good (X ⊗ₒ Y)

  unit : p.scalar (aid (tUnit C)) = 0
  zero : ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {s}, A.Good good →
    B.Good good → F.LocalSum s → p.val A B F s 0 = ⊥
  neg : ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {s f}, Allowed good A B F s f →
    p.val A B F s (-f) = p.val A B F s f

  tensor : ∀ {A B A' B'} {L K} [Finite L] [Finite K]
    {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s t f g},
    Allowed good A B F s f → Allowed good A' B' G t g →
    p.val (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G) (fun i => s i.1 + t i.2) (fun i => f i.1 ⊗ₐ g i.2) =
      p.val A B F s f + p.val A' B' G t g
  seq : ∀ {A B D} {L K} [Finite L] [Finite K]
    {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s t f g},
    Allowed good A B F s f → Allowed good B D G t g →
    p.val A D (F.prod G) (fun i => s i.1 + t i.2) (fun i => f i.1 ≫ₐ g i.2)
      ≤ p.val A B F s f + p.val B D G t g

  rewire : ∀ {A A' B B'} {L} [Finite L] {F : Format (H × ℝ) L} {s f a b},
    Allowed good A B F s f → Rewire A' A a → Rewire B B' b →
    p.val A' B' F s (fun i => a.hom ≫ₐ f i ≫ₐ b.hom) = p.val A B F s f
  fuse_input : ∀ {A X B} {L} [Finite L] {F : Format (H × ℝ) L} {s f t c},
    Allowed good (A ⊗ₚ X) B F s f → X.At t c →
    p.val (A ⊗ₚ .leaf X.obj t c) B F s f = p.val (A ⊗ₚ X) B F s f
  fuse_output : ∀ {A B X} {L} [Finite L] {F : Format (H × ℝ) L} {s f t c},
    Allowed good A (B ⊗ₚ X) F s f → X.At t c →
    p.val A (B ⊗ₚ .leaf X.obj t c) F s f = p.val A (B ⊗ₚ X) F s f
  feedback : ∀ {A B Z} {L} [Finite L] {F : Format (H × ℝ) L} {s f g},
    Allowed good (A ⊗ₚ Z) (B ⊗ₚ Z) F s f →
    (∀ i, Runs A B (g i)) → (∀ i, Feedback Z.obj (f i) (g i)) →
    p.val A B F s g ≤ p.val (A ⊗ₚ Z) (B ⊗ₚ Z) F s f

  erase : ∀ {A B} {L K} [Finite L] [Finite K] {F : Format (H × ℝ) L} {s f},
    Allowed good A B F s f → ∀ {G : Format (H × ℝ) K} {t} (r : L → Option K),
    Erasure F G (fun i => f i ≠ 0) r → G.LocalSum t →
    ∀ (c : ℝ), (∀ i, f i ≠ 0 → ∀ k, r i = some k → t k ≤ s i + c) →
    p.val A B G t (eraseSum r f) ≤ p.val A B F s f + ↑c
  shift : ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {s f},
    Allowed good A B F s f → ∀ c : ℝ,
    p.val A B F (fun i => s i + c) f = p.val A B F s f + ↑c

  single : ∀ {L} [Finite L] (x) (s : L → ℝ) (f),
    p.val .one .one (.single x) s f = ⨆ i, p.scalar (f i) + ↑(s i)
  instant : ∀ {A B : Ports C} {t c d} {L} [Finite L] (s : L → ℝ) (f),
    A.Good good → B.Good good → A.At t c → B.At t d →
    p.val A B (.single (0,t)) s f = ⨆ i, p.size c d (f i) + ↑(s i)
  size_id : ∀ {X}, good X → ∀ c, p.size c c (aid X) ≤ 0

  width_nonneg : ∀ w, 0 ≤ p.width w
  width_empty : p.width ∅ = 0
  width_singleton : ∀ x, p.width {x} = 0
  diag : ∀ {L} [Finite L] [Nonempty L] (w : Finset (H × ℝ)) (h : w.Nonempty),
    p.val .one .one (.diag w h) 0 (fun _ : L => aid (tUnit C)) =
      ↑(p.width w * Real.log (Nat.card L))
  direct : ∀ {A B : Ports C} {ι : Type} {L : ι → Type} [Finite ι] [∀ i, Finite (L i)]
    (w : Finset (H × ℝ)) (h : w.Nonempty)
    {F : ∀ i, Format (H × ℝ) (L i)} {s : ∀ i, L i → ℝ}
    {f : ∀ i, L i → Mor A.obj B.obj} (hw : ∀ i, (F i).On w),
    A.Good good → B.Good good → A.On w → B.On w →
    (∀ i, Allowed good A B (F i) (s i) (f i)) →
    p.val A B (.direct w h F hw) (fun z => s z.1 z.2) (fun z => f z.1 z.2) =
      soft (p.width w) (fun i => p.val A B (F i) (s i) (f i))
  sum_le : ∀ {A B : Ports C} {ι L : Type} [Finite ι] [Finite L]
    {F : Format (H × ℝ) L} {s}
    (f : ι → L → Mor A.obj B.obj) (w : Finset (H × ℝ)),
    A.Good good → B.Good good → F.LocalSum s → (∀ i j, Runs A B (f i j)) →
    A.On w → B.On w → F.On w →
    p.val A B F s (fun j => ∑ᶠ i, f i j) ≤
      soft (p.width w) (fun i => p.val A B F s (f i))

  translate : ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {s f},
    Allowed good A B F s f → ∀ t : ℝ,
    p.val (A.mapTime (· + t)) (B.mapTime (· + t)) (F.map fun x => (x.1, x.2+t)) s f =
      p.val A B F s f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
