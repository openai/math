module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.CategoryTheory.Langlands.MC
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.SqSum
public import OAI.NumberTheory.Langlands.LForm.CellConv

/-!
# From Voice to Room
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands Geometry.Langlands

open MeasureTheory
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}


def weave (R : KitRep K (FB C)) {A B}
    (x : R.space A) (y : R.space B) : R.space (A.prod B) :=
  MC.act (R.tensIso A B) (MC.tensor x y)

variable [Subsingleton (Eval C)] [BFSingAPI C]

omit [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [BFSingAPI C] in
private lemma cast_disp {P : FG C} {L M : LForm P} (h : L = M) (x y : L.Cell) :
    displacement (MC.cast h x) (MC.cast h y) = displacement x y := by cases h; rfl

lemma weave_disp {A B} (x x' : R.space A) (y y' : R.space B) :
    displacement (weave R x y) (weave R x' y') = displacement x x' ∗ displacement y y' := by
  rw [← LForm.Cell.displacement_tensor, ← cast_disp (LForm.tensor_base ..)]
  apply displacement_eq _ _ (integrable_displacement ..)
  intro t
  rw [callPayoff_displacement, weave, weave, ← MC.act_shift, MC.gap_act]
  rfl

variable {V : Vocal R G}

omit [Subsingleton (Eval C)] [BFSingAPI C] in
lemma vocal_mass (good : V.Good) (A) : BT.mass (R.space A) = 1 :=
  LForm.mass_cell.trans (good.length A)

abbrev venue (good : V.Good) : Room G where
  space A := { Pt := R.space A }
  whole A := inferInstanceAs (CompleteSpace (R.space A))
  mass := vocal_mass good
  gate e := MC.act (R.gate e)
  gate_call _ _ _ _ := by rw [← MC.act_shift, MC.gap_act]
  tensor := weave R
  fst x x' y t := by
    rw [← callPayoff_displacement, weave_disp, displacement_self, vocal_mass good]
    simp [callPayoff_displacement]
  snd x y y' t := by
    rw [← callPayoff_displacement, weave_disp, displacement_self, vocal_mass good]
    simp [callPayoff_displacement]
  sq x x' y y' := by
    rw [BTMetric.dist_eq_d₂, ← integral_sq_displacement, weave_disp,
      integral_sq_conv (memLp_displacement ..) (memLp_displacement ..)]
    simp only [displacement_univ, vocal_mass good, integral_sq_displacement,
      integral_displacement, BTMetric.dist_eq_d₂]
    ring
  draw := V.draw
  coat A := ⟨good.cold A, good.disp⟩
  wire e x := EBT.Cell.ext (good.gate e x).symm
  union x y := by
    apply EBT.Cell.ext
    rw [good.tens, R.fiber_tensIso]
    rfl

lemma venue_independent (good : V.Good) : (venue good).Independent :=
  fun x y a b => weave_disp x y a b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
