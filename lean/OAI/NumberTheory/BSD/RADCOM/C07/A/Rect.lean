module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Net

/-!
# Rectangles

A rectangle on any axes, as opposed to a paired generator
(`Grant` + subset of pairs).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

@[ext] structure Rect (Λ : Type*) where
  b : Box
  axes : Finset (ℕ ⊕ ℕ)
  g : ℕ ⊕ ℕ → Λ
  d : ℕ ⊕ ℕ → ℝ

variable {Λ L : Type*}

structure Rect.Valid (r : Rect Λ) (B : Box) (A : Finset (ℕ ⊕ ℕ)) : Prop where
  sub : r.b ≤ B
  axes : r.axes ⊆ A
  nonneg : ∀ i ∈ r.axes, 0 ≤ r.d i

def Net.anyRect [Lattice L] (n : Net Λ L) (r : Rect Λ) : L :=
  packetRect (n.box r.b) n.packet r.axes r.g r.d

def Pairing.axes (p : Pairing Λ) (s : Finset ℕ) : Finset (ℕ ⊕ ℕ) :=
  s.disjSum (s.image p.j)

/-- Inverse at used axes. -/
def Pairing.inv (p : Pairing Λ) : ℕ → ℕ :=
  Function.invFunOn p.j p.s

def Grant.toRect (r : Grant Λ) (p : Pairing Λ) (s : Finset ℕ) : Rect Λ where
  b := r.b
  axes := p.axes s
  g := Sum.elim r.g fun j => p.tag (p.inv j) (r.g (p.inv j))
  d := Sum.elim r.y fun j => r.z (p.inv j)

end OAI.NumberTheory.BSD.RADCOM.Cones
