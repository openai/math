module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Plan

/-!
# Arithmetic bundle accounting for directed junctions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Arith

def arithCaps (R : Arith) [Coherent R] : Caps R.B where
  rank := Bundle.rank
  tight W u := Bundle.SlopesIn W (-u) u
  good {U V} q := ∃ (J : R.B) (p : Mor U J) (i : Mor J V),
    Strict (R := R) U J V p i ∧ q = p ≫ₐ i ∧ Bundle.rank U / 2 ≤ Bundle.rank J

variable {R : Arith} {C : Tensor.OnStamp (Tensor.stamp R.B)} {k : Kit C.cat}

namespace Anchor

/-- Reinterpret an object as living at the kit. -/
def see (C : Tensor.OnStamp (Tensor.stamp R.B)) (U : R.B) : C.cat := U

variable (a : Anchor R C k) {X Y Z W : R.B}

include a in
lemma rank_caps [Coherent R] (U : R.B) :
    k.rank (see C U) = (arithCaps R).rank U := a.rank U

include a in
lemma fits_caps [Coherent R] (U : R.B) (s : ℝ) (hs : 0 ≤ s) :
    k.fits (see C U) s ↔ (arithCaps R).tight U s := a.fits U s hs

/-- Rank read at zero after mapping a good bath. -/
lemma Reads.half [Coherent R] {a : Anchor R C k} {s : Scroll C.cat}
    (hr : a.Reads s) {q : Mor X Y} (hq : (arithCaps R).good q) (c) :
    k.rank (see C X) / 2 ≤ (s.law (.leaf (see C X) c) (.leaf (see C Y) c) (a.map q)).real {0} := by
  obtain ⟨J,p,i,hpi,rfl,h⟩ := hq
  rw [a.rank_caps]
  exact h.trans (hr X J Y p i hpi c)

end Anchor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
