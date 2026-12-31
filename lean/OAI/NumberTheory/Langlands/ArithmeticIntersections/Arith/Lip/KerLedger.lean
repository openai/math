module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.StageBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Overlap quotient interpreted as record
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip

open FundamentalCurve Tower Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
variable {X : B.R.N}

public lemma overlap (C A : L.Funnel X) (h : A.Epic) :
    OverlapRecord (B.R.ofN X) A.index C.index
      ((L.horiz false).realize.c (L.H.obj.map (enter C.arrow ≫ₐ A.arrow)).range.quot) := by
  rw [← teeth_wet, ← teeth_wet]
  refine ⟨Bundle.rational_ker ..,Bundle.rational_ker ..,?_⟩
  let t := L.H.obj.map (enter C.arrow ≫ₐ A.arrow)
  let f := A.oa ≫ₐ t.range.proj
  have r : t.range = A.oa.push C.oa.ker := by
    change (C.oa.ker.incl ≫ₐ A.oa).range = _
    rw [Mor.range_seq,Sb.range_incl]
  have k : f.ker = A.oa.ker ⊔ C.oa.ker := by
    unfold f; rw [Mor.ker_seq,Sb.ker_proj,r,Mor.pull_push,sup_comm]
  have s (D : L.Funnel X) : (B.R.ofN X).sat D.wet.teeth = D.wet.oa.ker :=
    Bundle.sat_ker ..
  let m := (L.horiz false).realize
  rw [s A,s C]

  let i := m.ciso X
  have e : (i.inv ≫ₐ m.c.map f).Epic :=
    i.inv_epic.seq (m.exactC.map_epic (show f.Epic from h.seq t.range.proj_epic))
  refine ⟨e.iso (Sb.proj_epic _) ?_⟩
  rw [Mor.ker_seq, ← m.exactC.sub_ker, k, m.exactC.sub_sup, i.inv_epic.pull_sup,
    m.exactC.sub_ker, m.exactC.sub_ker,Sb.ker_proj, ← Mor.ker_seq, ← Mor.ker_seq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
