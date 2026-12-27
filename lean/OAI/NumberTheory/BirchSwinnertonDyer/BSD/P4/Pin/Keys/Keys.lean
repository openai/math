module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveInv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Effective primary key

Matrix of effective-column operations, with inverse at the stated
price. Sensor identities as in `Seed.Alto` for a singleton axis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin

open P2 SharedCat

namespace Keys

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable (A : Primary) (i : I) (c : ℝ)

abbrev word : Wrd I := .ins (.plus A) i c
abbrev colOp (j) := (WAtom.effective A i c j).op
abbrev rowOp (j) := (WAtom.effectiveInv A i c j (Sense.effectFee p (S.n * A.height) c)).op

abbrev fee := STw.ofTT p (LegTwist.unary i (Sense.effectFee p (S.n * A.height) c))

def col (j : A.obj.ι) : Sat (S.X 1) (S.X (word A i c)) 0 :=
  ((colOp A i c j).evalX S).relax (by simp [colOp])

def row (j : A.obj.ι) : Sat (S.X (word A i c)) (S.X 1) (fee S A i c) :=
  ((rowOp S A i c j).evalX S).relax (by simp [rowOp,fee])

omit [Finite I] [LinearOrder I] in
lemma single_col (j) : (colOp A i c j).Single .glob := by simp [colOp]

lemma ready_col (j) : (colOp A i c j).Ready S := (WOp.effective_avail ..).ready _

lemma display_col (j) :
    S.Display (ps := []) (x := 1) (y := word A i c) (col S A i c j) (Coord.col _ j) := by
  have h := (single_col A i c j).display_glob (ps := []) (ready_col S A i c j) 1
  have eq : (colOp A i c j).testMat p S.n 1 = Coord.col _ j :=
    Coord.map_col (PadicInt.toZModPow _) _
  rw [eq] at h
  exact h.relax _

lemma display_row (j) :
    S.Display (ps := []) (x := word A i c) (y := 1) (row S A i c j) (Coord.row _ j) := by
  have g : (rowOp S A i c j).Single .glob := by simp [rowOp]
  have h := g.display_glob (ps := []) (WOp.effectiveInv_height_ready ..) 1
  have eq : (rowOp S A i c j).testMat p S.n 1 = Coord.row _ j :=
    Coord.map_row (PadicInt.toZModPow _) _
  rw [eq] at h
  exact h.relax _

omit [R.World] [Finite I] [LinearOrder I] in
lemma fee_nonneg : 0 ≤ fee S A i c :=
  _root_.map_nonneg (STw.ofTT p) (_root_.map_nonneg (LegTwist.unary i) (Sense.effectFee_nonneg p (S.n * A.height) c))

lemma sum_row_col :
    (∑ j, (row S A i c j).comp (col S A i c j)) =
      (Sat.id _).relax (add_nonneg (fee_nonneg S A i c) le_rfl) := by
  have h := Sense.Display.sum Finset.univ
    (fun j _ => (display_row S A i c j).comp (display_col S A i c j))
    (.of_nonneg (add_nonneg (fee_nonneg S A i c) le_rfl))
  rw [Coord.sum_col_row] at h
  exact h.unique (Sense.Display.id.relax _) S.bright_nil

lemma col_row (j k) :
    (col S A i c j).comp (row S A i c k) =
      if k = j then (Sat.id _).relax (add_nonneg le_rfl (fee_nonneg S A i c)) else 0 := by
  have h := (display_col S A i c j).comp (display_row S A i c k)
  rw [Coord.row_col] at h
  split_ifs at h ⊢
  · exact h.unique (Sense.Display.id.relax _) S.bright_nil
  · exact h.eq_zero S.bright_nil

end Keys
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
