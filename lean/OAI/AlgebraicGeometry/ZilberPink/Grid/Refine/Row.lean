module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Middle

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

namespace Base.Mid

open RealAPI

variable [M : World] [Arith M] [BandRules M] {e : ★ Engine} {b : Base e} (h : b.Mid)
include h

theorem row_ht (i : ℤ) : tally (b.row i) = 1 :=
  (along _ h.ht i 1).trans h.one_ht

theorem row_turn (i : ℤ) : conj (b.row (1-i)) = b.row i := by
  have le : b.row i ≤ conj (b.row (1-i)) := by
    rw [← gap_zero,along (fun i => gap (b.row i) (conj (b.row (1-i)))) _ i 0]
    · exact gap_zero.mpr h.one_turn.le
    · intro j
      simpa only [show 1-(j+1)+1=1-j by omega] using h.turn j (1-(j+1))
  exact (eq_of_ht_le le (by rw [ht_conj,h.row_ht,h.row_ht])).symm

theorem neighbor (i : ℤ) (d : ★ ℝ) (l : |d| ≤ engineK e) :
    gap (scale (sExp (-d)) (b.row (i+1))) (b.row i) =
      gap (scale (sExp (-d)) (b.N 1 0)) (b.N 0 1) :=
  along (fun j => gap (scale (sExp (-d)) (b.row (j+1))) (b.row j))
    (fun j => h.flick _ j _ l) i 0

theorem central_gap {p q : ℤ} (t : p+q = 0) :
    gap (b.N (p+1) q) (b.N p (q+1)) = 1 := by
  have n := h.neighbor p 0 (by rw [abs_zero]; exact b.huge_k.nonneg)
  have cast : ((sExp (-0)) : ★ ℂ) = 1 := by rw [neg_zero,exp_zero]; exact map_one (algebraMap (★ ℝ) (★ ℂ))
  rw [cast,scale_one,scale_one,row,row, show 1-(p+1)=q by omega, show 1-p=q+1 by omega] at n
  have z : b.N 1 0 ⊓ b.N 0 1 = b.N 0 0 := h.low 0 0 le_rfl
  rw [n,gap_via_inf,z,h.one_ht,h.zero_ht,sub_zero]

theorem wt_one {p q : ℤ} (t : p+q = 1) : tally (b.N p q) = 1 := by
  rw [show q = 1-p by omega]; exact h.row_ht p

theorem wt_zero {p q : ℤ} (t : p+q = 0) : tally (b.N p q) = 0 := by
  rw [← h.low p q t.le,ht_inf,h.central_gap t,h.wt_one (by omega),sub_self]

theorem wt_two {p q : ℤ} (t : p+q = 2) : tally (b.N p q) = 2 := by
  have a : p-1+(q-1) = 0 := by omega
  rw [← sub_add_cancel p 1,← sub_add_cancel q 1,← h.high _ _ a.ge,ht_sup,h.central_gap a,
    h.wt_one (by omega)]
  norm_num

end Base.Mid

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
