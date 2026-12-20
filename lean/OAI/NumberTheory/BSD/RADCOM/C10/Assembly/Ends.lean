module
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Pairs of endpoints and narrow collection

Ungraded syntax. The "collect" of intervals [lᵢ,hᵢ] has new upper
endpoint H=∩hᵢ and lower endpoint ∑(H∩lᵢ). This is good when grouping in
independent axes; not associative for dependent factors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

@[ext] structure Ends (L : Type*) where
  lo : L
  hi : L

namespace Ends
open scoped Classical

variable {L M N : Type*}

def map (e : Ends L) (f : L → M) : Ends M := ⟨f e.lo, f e.hi⟩

@[simp] theorem map_lo (e : Ends L) (f : L → M) : (e.map f).lo = f e.lo := rfl
@[simp] theorem map_hi (e : Ends L) (f : L → M) : (e.map f).hi = f e.hi := rfl

@[simp] theorem map_id (e : Ends L) : e.map id = e := rfl
theorem map_map (e : Ends L) (f : L → M) (g : M → N) :
    (e.map f).map g = e.map (g ∘ f) := rfl

structure Valid [LE L] (e : Ends L) (a : L) : Prop where
  le : e.lo ≤ e.hi
  hi : e.hi ≤ a

/-- Narrow pair, given product. -/
def box [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) : Ends N :=
  ⟨g e.lo f.hi ⊔ g e.hi f.lo, g e.hi f.hi⟩

instance [Max L] [Mul L] : Mul (Ends L) := ⟨fun e f => e.box f (· * ·)⟩

@[simp] theorem box_lo [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) :
    (e.box f g).lo = g e.lo f.hi ⊔ g e.hi f.lo := rfl
@[simp] theorem box_hi [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) :
    (e.box f g).hi = g e.hi f.hi := rfl
@[simp] theorem mul_lo [Max L] [Mul L] (e f : Ends L) :
    (e * f).lo = e.lo * f.hi ⊔ e.hi * f.lo := rfl
@[simp] theorem mul_hi [Max L] [Mul L] (e f : Ends L) :
    (e * f).hi = e.hi * f.hi := rfl

variable [Lattice L] [OrderBot L]

def collect (a : L) (s : Finset (Ends L)) : Ends L :=
  let H := (insert a (s.image hi)).inf' (Finset.insert_nonempty ..) id
  ⟨s.sup fun i => H ⊓ i.lo, H⟩

theorem collect_lo (a : L) (s : Finset (Ends L)) :
    (collect a s).lo = s.sup fun i => (collect a s).hi ⊓ i.lo := rfl

theorem le_collect_hi {a b : L} {s : Finset (Ends L)} :
    b ≤ (collect a s).hi ↔ b ≤ a ∧ ∀ e ∈ s, b ≤ e.hi := by
  simp [collect, Finset.le_inf'_iff]

theorem collect_valid (a : L) (s : Finset (Ends L)) : (collect a s).Valid a where
  le := Finset.sup_le fun _ _ => inf_le_left
  hi := (le_collect_hi.mp le_rfl).1

end Ends
end OAI.NumberTheory.BSD.RADCOM.C10
