module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.OpMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrCartanDefs

/-!
# Field calculations: Cartan operations

Enable the common field tactics on Cartan scalar, Lie-algebra, form and
representation operations, e.g. `twist`. Use elementwise matrix norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.OpCartan

set_option autoImplicit false

public section
open SmoothBranching
open scoped Parse Extensions.Matrix SmoothBranching.PolyFamily

open SmoothBranching.CEFE
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! Linearity proofs readily available via the polynomial-family tactic. -/

@[jet_rule] lemma op_dot : Bilinear dot :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_cross : Bilinear cross :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_mdot : Bilinear mdot :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_LorAlg_act : Bilinear LorAlg.act :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_LorAlg_br : Bilinear LorAlg.br :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_skew : Bilinear skew :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_Tcr_dot : Bilinear Tcr.dot :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_act : Bilinear TAlg.act :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_br : Bilinear TAlg.br :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_insertJ : Bilinear insertJ :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_infrot : Bilinear infrot :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_twist : Bilinear twist :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_op : Bilinear TAlg.op :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_tAct : Bilinear tAct :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_hWedge : Bilinear hWedge :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_opWedge : Bilinear opWedge :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_gSource : Bilinear gSource :=
  Parse.bilinear _ (by poly_fam)

@[jet_rule] lemma op_LorAlg_dual : Linear LorAlg.dual :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Tcr_Ω : Linear Tcr.Ω :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Tcr_n : Linear Tcr.n :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Tcr_s : Linear Tcr.s :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_lam : Linear TAlg.lam :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_e : Linear TAlg.e :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_p : Linear TAlg.p :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_TAlg_γ : Linear TAlg.γ :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Raw_I : Linear Raw.I :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Raw_A : Linear Raw.A :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Raw_r : Linear Raw.r :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Raw_cof : Linear Raw.cof :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_legs : Linear legs :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_legsMat : Linear legsMat :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Res_E : Linear Res.E :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Res_F : Linear Res.F :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Res_G : Linear Res.G :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Res_H : Linear Res.H :=
  Parse.linear _ (by poly_fam)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[jet_rule] lemma op_sum3 : Linear (sum3 : (Fin 3 → E) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_sum4 : Linear (sum4 : Frm E → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_tail : Linear (tail : Frm E → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_two : Linear (two : Frm (Frm E) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_tri : Linear (tri : Frm (Frm (Frm E)) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_cyc : Linear (cyc : Frm (Frm (Frm E)) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_Two_get : Linear (Two.get : Two E → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_d₁ : Linear (d₁ : Frm (Frm E) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_d₂ : Linear (d₂ : Frm (Two E) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_d₃ : Linear (d₃ : Frm (Tri E) → _) :=
  Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_join : Joint (join : E → _) := by
  change Linear (fun x : E × (Fin 3 → E) => join x.1 x.2)
  exact Parse.linear _ (by poly_fam)

@[jet_rule] lemma op_pull : Bilinear (pull₁ : Mat 4 4 → Frm E → _) :=
  Parse.bilinear _ (by poly_fam)

attribute [jet_def] row3 row4 on₂ kw

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.OpCartan
