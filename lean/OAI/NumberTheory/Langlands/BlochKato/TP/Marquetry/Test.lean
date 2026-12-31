module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Leaf

/-! Finite arithmetic criterion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

open Filter Layer

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R] {M : Ob R}

def apply (U : Matrix I I ℤ) [Fintype I] (v : I → M) : I → M :=
  fun i => ∑ j, U i j • v j

/-- A test vector on a seam: the vector `u` modulo seam congruence, required
to arise in the patch `P` in all four enlarged rectangles. -/
def Leg (j : Joint K M) (w : Place ℚ) (s : ℝ)
    (x y : ℕ) (E : Seam K) (P : Lath K I M) (d : Panel K) (u : I → M) : Prop :=
  u ∈ P (d + boost K x arch s + boost K y arch s) ∧
  ∀ a, (a = arch ∨ a = w) → ∀ b, (b = arch ∨ b = w) →
    ∃ z ∈ P (d + boost K x a s + boost K y b s), ∀ i, z i - u i ∈ j x y E

variable (j : Joint K M) (V : Veneer K I M) (r : FIN.Route)
  (w : Place ℚ) (t t' : ℝ≥0)

def seamLeg (s : ℝ) (e : Edge r.J) (x : ℕ) (l : Layer) (d : Holes) : (I → M) → Prop :=
  Leg j w s e.x e.y (r.b.ribbon K e) (V.patch x l) (port K x d)


/-- Leg criterion. Leaf minus root lies in the span of three terms, checked
piecewise by matrix colors. Use the same three terms on all colors. -/
def Test [Fintype I] (s : ℝ) (e : Edge r.J) (x y : I → M) : Prop :=
  ∃ a b c : I → M,
    seamLeg j V r w s e e.x brick (r.hot t') a ∧
    seamLeg j V r w s e e.y brick (r.hot t) b ∧
    seamLeg j V r w s e e.x crown (r.stake w t') c ∧
    ∀ σ i, (apply (V.table σ) y - x - (a + apply (V.table σ) b + c)) i ∈
      j e.x e.y ((r.b.ribbon K e).piece V.field σ)

def etch (x : ℕ) (l : Layer) (d : Holes) :=
  V.patch x l (port K x d)

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

