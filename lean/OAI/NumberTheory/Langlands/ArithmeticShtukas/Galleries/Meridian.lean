module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Acetate
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# A local coating: integral and simultaneous projection, including Actual Y passive attainment
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac _root_.Topology
open FundamentalCurve WireSys _root_.Filter

open scoped WindowOp
open ArithmeticIntersections Arith LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
    (W : Palace S) [W.Excellent]

-- Type annotations force N to avoid bg.N.
theorem meridian (p e) :
    Acetate (N := W.B.R.N) (W.o p e).sys ∧
    Sharp (N := W.B.R.N) (W.venue p e).cast ∧
    Sharp (N := W.B.R.N.op) (Low.flip (W.venue p e).cast) := by
  have size := Palace.Excellent.mass (W := W) p e
  refine ⟨⟨⟨(W.stored p e).attained,inferInstance⟩,size⟩,
    glassy (N := W.B.R.N) _ (funext fun X => Eq.trans ?_ (congrFun size X))⟩
  exact (len_gen _).symm.trans ((len _).sb_top _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
