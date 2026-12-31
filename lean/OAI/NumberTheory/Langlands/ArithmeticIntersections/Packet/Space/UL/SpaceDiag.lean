module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.RankUL.ULHom
import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL

variable {I : Type} {U : UFrame I} {S T : Space} (Q : Space.UL U (fun _ => S) T)

/-- Diagonal equivariant embedding. -/
def diagEmb : S.NomEmb T where
  toHom := Q.diag
  len_app p := Q.len_diag p
  app_smul g _ p := Q.cls_smul g (fun _ => p)

theorem diagEmb_app {a} (p : S.pred a) : Q.diagEmb p = Q.diag p := rfl

theorem gauge_diag (h : S.Gauge) {a} (p : S.pred a) :
    Q.gauge (fun _ => h) (Q.diag p) = h p :=
  (Q.gauge_ul (fun _ => h)).diag h.lsc p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL
