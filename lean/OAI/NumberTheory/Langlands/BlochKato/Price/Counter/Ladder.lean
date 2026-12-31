module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring

/-!
# Series extension interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

/-- There is a linear drawing on coupons implementing this reading,
intertwining labels. -/
def Draws (C D : Pre O K s) {α : Type} (read : D.Doc Unit → C.Doc α) :=
  ∃ f : α → D.V →ₗ[K] C.V,
    (∀ x, read (D.bill x) = C.note (fun i => f i x)) ∧
    ∀ i m x, f i (D.label m x) = C.label m (f i x)

/-- A homogeneous coupon has coordinates grouped into levels n, each
with finitely many coordinates in A n. Operations are pointwise.
At level n we have a reading operation that extracts the homogeneous
component of degree n, simultaneously in all those coordinates. -/
structure Ladder (C : Pre O K s) [Finite s] (A : ℕ → Type) where
  D : Pre O K s
  inc : C.Hom D
  embed (d : ℕ) : ((n : ℕ) → A n → C.V) →ₗ[K] D.V
  const (x) : embed 0 (fun _ _ => x) = inc.map x
  marks (m) : inc.map (C.mark m) = D.mark m
  tensor (d e x y) : D.t (embed d x) (embed e y) =
    embed (d+e) (fun n a => C.t (x n a) (y n a))
  read (n) : D.Doc Unit →+ C.Doc (A n)
  draws (n) : Draws C D (read n)
  mono (n) : Monotone (read n)
  coeff (d n x) : read n (D.bill (embed d x)) =
    if d = n then C.note (x n) else 0

def LadderAPI : Prop :=
  ∀ {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
    {s : Set I} [Finite s] (C : Pre O K s)
    (A : ℕ → Type) [∀ n, Finite (A n)], Nonempty (Ladder C A)

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
