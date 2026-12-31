module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile
public import OAI.NumberTheory.Langlands.BlochKato.Price.Laws

/-!
# Thermal profiles

l.1869ff and in particular the display l.1894. The positions i j
are respectively the **input** and the **output**.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
open scoped Classical
variable {k I : Type} [NormedField k] [IsUltrametricDist k]

/-- A direct sum of copies of X, indexed by s (entries outside s ignored). -/
structure Deck {C : Ac} (X : C) (s : Finset ℕ) where
  obj : C
  ι : ℕ → Mor X obj
  π : ℕ → Mor obj X
  leg (a b) : a ∈ s → b ∈ s → ι a ≫ₐ π b = if a = b then aid X else 0
  total : ∑ a ∈ s, π a ≫ₐ ι a = aid obj

namespace Test

/-- Labels used at position i. -/
def marks (t : Test k I) (i : I) : Finset ℕ :=
  (t.P.support ∪ t.Q.support).image (fun m => m i)

def clears (d : k) (P : Pencil k I) : Prop :=
  ∀ m a, d * P m a ∈ o k

def IntegralScale (t : Test k I) (d : k) : Prop :=
  d ≠ 0 ∧ clears d t.P ∧ clears d t.Q

end Test

structure Trial (C : Venue (o k)) (i j : I) (t : Test k I) where
  X : C
  Y : C
  f : ℕ → Mor X Y
  col : Deck X (t.marks i)
  row : Deck Y (t.marks j)
  d : k
  scale : t.IntegralScale d

variable {C : Venue (o k)}

namespace Trial
variable {i j : I} {t : Test k I}

/-- Block matrix evaluation on f with integral coefficients d * P. -/
def block (b : Trial C i j t) (P : Pencil k I) (h : Test.clears b.d P) :
    Mor b.col.obj b.row.obj :=
  ∑ m ∈ P.support, b.col.π (m i) ≫ₐ
    (∑ a ∈ (P m).support, C.scale ⟨b.d * P m a, h m a⟩ (b.f a)) ≫ₐ b.row.ι (m j)

def ratio (b : Trial C i j t) (r : Rank C) (w : ℝ) : ℝ :=
  (r.val (b.block t.P b.scale.2.1) : ℝ) ^ w /
  (r.val (b.block t.Q b.scale.2.2) : ℝ) ^ w

end Trial

namespace Rank

/-- Scalar prescription for width w (w>0 considered separately). -/
def Pays (r : Rank C) (w : ℝ) : Prop :=
  ∀ a : o k, (r.val (C.scalar a) : ℝ) = ‖(a : k)‖ ^ w⁻¹

/-- Thermal profile. -/
def profile (r : Rank C) (i j : I) (w : ℝ) : Profile k I := fun t =>
  if t.On {i, j} then ⨆ b : Trial C i j t, b.ratio r w else 0

def Occurs (r : Rank C) (i j : I) (w : ℝ) (p : Profile k I) : Prop :=
  r.Pays w ∧ r.profile i j w ≤ p

end Rank

end OAI.NumberTheory.Langlands.BlochKato.Price
