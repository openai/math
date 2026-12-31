module

public import OAI.NumberTheory.Langlands.Tensor.Format.Local
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.Analysis.Langlands.WithBotToEReal
public import Mathlib.Algebra.Algebra.Basic
import OAI.NumberTheory.Langlands.Tensor.Full
public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Interface: pricing operator-valued arrays

Possibly infinitely many letters (always finitely many sites).
Generalized local wiring with a menu of choices at one site,
including endpoint multiplication at marked sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Analysis.Langlands

open Tensor

/-- Full format with valid scores. -/
structure Table (X I : Type) where
  fmt : Format X I
  s : I → ℝ
  full : fmt.IsFull
  valid : fmt.LocalSum s

variable {X I J A R : Type}

namespace Table

theorem full_single (x : X) : (Format.single x : Format X I).IsFull :=
  Format.isFull_single x

theorem full_prod (F : Table X I) (G : Table X J) : (F.fmt.prod G.fmt).IsFull :=
  F.full.prod G.full

abbrev single (x : X) (s : I → ℝ) : Table X I :=
  ⟨.single x, s, full_single x, .single x s⟩

abbrev prod (F : Table X I) (G : Table X J) : Table X (I × J) :=
  ⟨F.fmt.prod G.fmt, fun z => F.s z.1 + G.s z.2, full_prod F G, F.valid.prod G.valid⟩

abbrev pi {ι : Type} [Fintype ι] {L : ι → Type} (F : ∀ i, Table X (L i)) :
    Table X (∀ i, L i) where
  fmt := .pi fun i => (F i).fmt
  s z := ∑ i, (F i).s (z i)
  full := by
    intro x z w
    choose c h k using fun i => (F i).full x (z i) (w i)
    exact ⟨c, h, fun y hy i => k i y hy⟩
  valid := (Format.LocalSum.pi (fun i => (F i).valid)).congr fun _ =>
    finsum_eq_sum_of_fintype _

abbrev quote (p : Price X ℚ) [Finite I] (F : Table X I) (t : I → ℚ) :=
  p.score F.fmt t F.s

/-- Inclusion of a sub-table. -/
structure Sub (F : Table X I) (G : Table X J) (e : I → J) : Prop where
  letter : ∀ z i j, G.fmt.eqAt z (e i) (e j) ↔ F.fmt.eqAt z i j
  score : ∀ i, G.s (e i) = F.s i

end Table

variable [Ring A] [Algebra ℚ A]

/-- Produce an array `g` from `f`, paying additive cost at most `δ`.
For each output index `j`, choose `r` from a local menu. The input index
`pick j r` must be local given `j` and access to `r` at one site.
The output there is a coefficient-weighted sum of these inputs.
Allow also left multiplication at `x` and right multiplication at `y`. -/
structure Wire (x y : X) (F : Table X I) (f : I → A) (G : Table X J) (g : J → A)
    (δ : ℝ) (R : Type) where
  site : X
  menu : J → Finset R
  pick : J → R → I
  coeff : R → ℚ
  left : R → A
  right : R → A
  local_menu : ∀ j k, G.fmt.eqAt site j k → menu j = menu k
  local_pick : ∀ j k r s, r ∈ menu j → s ∈ menu k →
    ∀ z, G.fmt.eqAt z j k → (z = site → r = s) → F.fmt.eqAt z (pick j r) (pick k s)
  left_one : site ≠ x → ∀ r, left r = 1
  right_one : site ≠ y → ∀ r, right r = 1
  fee : ∀ j r, r ∈ menu j → G.s j ≤ F.s (pick j r) + δ
  signal : ∀ j, g j = ∑ r ∈ menu j, coeff r • (left r * f (pick j r) * right r)

abbrev scalar (A : Type) [Ring A] [Algebra ℚ A] (t : I → ℚ) : I → A := fun i => t i • 1

abbrev times (f : I → A) (t : J → ℚ) : I × J → A := fun z => t z.2 • f z.1

/-- Cost of scored arrays. -/
structure Rates (x y : X) (p : Price X ℚ) (A : Type) [Ring A] [Algebra ℚ A] where
  cost : ∀ {I}, Table X I → (I → A) → EReal
  wire : ∀ {I J F f G g δ R},
    Wire x y (I := I) (J := J) F f G g δ R → cost G g ≤ cost F f + δ
  face : ∀ {I} (F : Table X I) (f : I → A) {m}, F.fmt.LocalSum m →
    (∀ i, f i ≠ 0 → 0 ≤ m i) →
    cost F ({i | m i = 0}.indicator f) ≤ cost F f
  scalar_eq : ∀ {I} [Finite I] (F : Table X I) (t : I → ℚ),
    cost F (scalar A t) = wExtend (F.quote p t)
  product : ∀ {I J} (F : Table X I) (G : Table X J) (f : I → A) (t : J → ℚ),
    cost (F.prod G) (times f t) = cost F f + cost G (scalar A t)
  finite : ∀ {I} (F : Table X I) (f : I → A) (b : EReal),
    (∀ {J} [Finite J] (G : Table X J) (e), G.Sub F e → cost G (f ∘ e) ≤ b) → cost F f ≤ b

variable {x y : X} {p : Price X ℚ} {F : Table X I} {G : Table X J} {f : I → A} {g : J → A}

def Wire.deterministic (x y : X) (e : J → I)
    (h : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (hs : ∀ j, G.s j ≤ F.s (e j)) (hg : ∀ j, g j = f (e j)) :
    Wire x y F f G g 0 Unit where
  site := x
  menu _ := {()}
  pick j _ := e j
  coeff _ := 1
  left _ := 1
  right _ := 1
  local_menu _ _ _ := rfl
  local_pick j k _ _ _ _ z eq _ := h z j k eq
  left_one _ _ := rfl
  right_one _ _ := rfl
  fee j _ _ := by simpa using hs j
  signal j := by simpa using hg j

namespace Rates

variable (r : Rates x y p A)

theorem free (w : Wire x y F f G g 0 R) : r.cost G g ≤ r.cost F f := by
  simpa using r.wire w

theorem copy (e : J → I)
    (h : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (hs : ∀ j, G.s j ≤ F.s (e j)) (hg : ∀ j, g j = f (e j)) :
    r.cost G g ≤ r.cost F f :=
  r.free (.deterministic _ _ e h hs hg)

theorem sample (f : I → A) {e} (h : G.Sub F e) : r.cost G (f ∘ e) ≤ r.cost F f :=
  r.copy e (fun z j k => (h.letter z j k).mpr) (fun j => (h.score j).ge) (fun _ => rfl)

end Rates

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
