module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.Spray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Thermometer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Dyadic

/-! # The Foam spray of a Gaussian lift -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Selection

namespace Regs
variable {Γ : SG} {R : Arith} [R.NeutralTensor]
  (r s t : Regs Γ R) (e : SGBin r.toSGFun s.toSGFun t.toSGFun)

def binOnNeutral : SGBin r.onNeutral s.onNeutral t.onNeutral where
  app A := isoN (e.iso A).toIsoA
  natural g := core_ext_aux (hom_congr (e.natural g))
  mul A B := core_ext_aux (hom_congr (e.mul A B))
  unit := core_ext_aux (hom_congr (e.unit))

end Regs

namespace GLift

open ArithmeticGeometry.Langlands

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R]
    [R.NeutralTensor] {N : Sky K R} (G : GLift N) [G.Sound]

@[instance_reducible] def spray (t : Time) : FoamSpray K.groupoid R.N where
  rep n := (G.regs (t.dyadic n)).onNeutral
  square n := Regs.binOnNeutral _ _ _ (G.square (t.dyadic n))
  therm := G.thermometer t
  dim n A := Regs.onNeutral_rank (G.regs (t.dyadic n)) A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
