module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Dock

/-!
# Freight: excess interface
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


abbrev bypass (P : PrimePlaces R) (f : Mor V.obj T.obj)
    (p : Nat.Primes) (d : ℝ) : ℝ :=
  gap (((P.reduce p (-d) 0).map f).ker) (down P p d (V.map T f).ker)

def toll (P : PrimePlaces R) (w : Window) (x y : V.Cut) : ℝ :=
  ∑ p ∈ w.s, shut P p (w.d p) x y

class Freight (P : PrimePlaces R) : Prop where
  toll {V : R.Bundle} (w : Window) {x y : V.Cut} :
    Paid x → Paid y → x ⊔ y = ⊤ →
    toll P w x y + fee (x ⊓ y) + fee (⊤ : V.Cut) ≤ fee x + fee y
  bridge {V T : R.Bundle} (f : Mor V.obj T.obj) (d : Nat.Primes → ℝ) :
    (∀ p, 0 < d p) → Summable (fun p => bypass (V := V) (T := T) P f p (d p))

/-- A family of windows sharing per-prime durations and pairwise disjoint. -/
structure Independent {ι : Type*} (w : ι → Window) : Prop where
  pair : Pairwise (fun i j => Disjoint (w i).s (w j).s)
  same : ∃ d, (∀ p, 0 < d p) ∧ ∀ i, (w i).d = d

lemma Independent.toll_le {ι : Type*} [Fintype ι] (P : PrimePlaces R) [Freight P]
    {w : ι → Window} (h : Independent w)
    (hv : V.Neutral) {x y : V.Cut} (hx : Paid x) (hy : Paid y) (hxy : x ⊔ y = ⊤) :
    ∑ i, toll P (w i) x y + fee (x ⊓ y) ≤ fee x + fee y := by
  obtain ⟨d, pos, hd⟩ := h.same
  let u : Window := ⟨Finset.univ.biUnion (fun i => (w i).s), d, pos⟩
  have t : (∑ i, toll P (w i) x y) = toll P u x y := by
    simp only [toll, u, hd]
    rw [Finset.sum_biUnion (fun i _ j _ hne => h.pair hne)]
  rw [t]
  simpa [fee_clear (clear_top hv)] using Freight.toll (P := P) u hx hy hxy

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
