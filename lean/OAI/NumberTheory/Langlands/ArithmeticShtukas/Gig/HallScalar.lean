module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Resonant
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

/-! Including scalars at a donor. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {d : Donor T.K} {X : B.R.N} [B.Valid] [T.Valid] [TowerAPI]

def hum (d : Donor T.K) {x : B.R.wires.pred X} (h : B.D.sub.mem x) :
    (Choir d).pred X :=
  ⟨⟨x,T.quotient_scalar.sub_le h⟩,T.mem_atLevel.mpr fun g _ => by
    apply T.D.sub.incl.injective
    erw [← T.D.eval_incl]
    exact (T.quotient_scalar.eval (1,g) h).trans (B.D.eval_one h)⟩

lemma hall_hum {x : B.R.wires.pred X} (h : B.D.sub.mem x) :
    hall d (hum d h) = x := by rfl

lemma move_scalar {x : B.R.wires.pred X} (h : B.D.sub.mem x) (i : I d) :
    T.D.eval (move i) x =
      B.D.eval (Multiplicative.ofAdd (i.1 * logPrime d.p),1) x := by
  rw [T.quotient_scalar.eval _ h]
  congr 2
  exact Prod.ext (by
    change (move i).1 = _
    apply Multiplicative.toAdd.injective
    simp [move,d.time,logPrime]) rfl

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}] [SlopeTensor B.R]
  [(B.prime d.p).Central] [(B.prime d.p).canSpec.Good]
  {s : _root_.OAI.NumberTheory.Langlands.LatticeModifications.SkySample (B.prime d.p) C} {w : Gig d s.projection}

omit [B.Valid] [T.Valid] [TowerAPI] in
lemma print_sample (hs : s.Portrays w.still) (x : (Choir d).pred X) (i : I d) :
    (w.check.still i).genCut x =
      (B.prime d.p).canSpec.spGen s.h.toLocalExact (B.R.ofN X) (T.D.eval (move i) (hall d x)) := by
  rw [show hall d x = T.D.sub.incl ((T.atLevel d.joined).incl x) from rfl,T.D.eval_incl]
  exact hs (T.D.action.act _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
