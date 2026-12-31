module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Complete profiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
variable {k I : Type}

abbrev Coeff (k : Type) [Zero k] := ℕ →₀ k

abbrev Pencil (k I : Type) [Zero k] := Mark I →₀ Coeff k

def Pencil.On [Zero k] (P : Pencil k I) (s : Set I) : Prop :=
  ∀ m ∈ P.support, m.On s

def Pencil.space [Field k] (P : Pencil k I) : Submodule k (Coeff k) :=
  Submodule.span k (Set.range ⇑P)

structure Test (k I : Type) [Field k] where
  P : Pencil k I
  Q : Pencil k I
  spans : P.space ≤ Q.space

variable {s : Set I}

def Test.On [Field k] (t : Test k I) (s : Set I) : Prop :=
  t.P.On s ∧ t.Q.On s

section
variable {O : Type} [CommRing O] [CommRing k] [Algebra O k] (C : Pre O k s)

def Pre.eval (P : Pencil k I) (z : ℕ → C.V) : C.V :=
  P.sum fun m p => C.label m (p.sum fun j a => a • z j)

def Pre.column (P : Pencil k I) (x : C.V) (j : ℕ) : C.V :=
  P.sum fun m p => p j • C.label m x

/-- Supply of P⊗x→Q⊗y using maps in active sites. -/
def Pre.Deal (P : Pencil k I) (x : C.V) (Q : Pencil k I) (y : C.V) : Prop :=
  C.Gives s (C.column P x) (C.column Q y)

end

abbrev Profile (k I : Type) [Field k] := Test k I → ℝ

def Profile.cut [Field k] (p : Profile k I) (s : Set I) : Profile k I :=
  fun t => if t.On s then p t else 0

variable [NormedField k] [IsUltrametricDist k] (C : Room k s)

namespace Room

def ratio (t : Test k I) (z : ℕ → C.V) : ℝ :=
  C.h (C.toPre.eval t.P z) / C.h (C.toPre.eval t.Q z)

def profile : Profile k I :=
  fun t => if t.On s then ⨆ z, C.ratio t z else 0

/-- D supplies a weak extension of C, dominating profile and honoring all
formal supplies (the latter with equal side prices). -/
structure Pass {s' : Set I} (D : Room k s') : Prop where
  incl : s ⊆ s'
  dominates : C.profile ≤ D.profile
  deals (P Q : Pencil k I) (hP : P.On s) (hQ : Q.On s) (x y)
      (h : C.toPre.Deal P x Q y) :
    ∃ u v, D.h u = C.h x ∧ D.h v = C.h y ∧ D.toPre.Deal P u Q v

end Room

namespace Profile

def Realized (p : Profile k I) (s : Set I) : Prop :=
  ∃ C : Room k s, C.profile = p

def Phase (p : Profile k I) (s : Set I) : Prop :=
  Maximal (Realized · s) p

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
