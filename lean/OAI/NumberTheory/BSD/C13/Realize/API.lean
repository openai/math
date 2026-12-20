module

public import OAI.NumberTheory.BSD.C13.Realize.Defs
public import OAI.NumberTheory.BSD.C13.Joint.API
public import OAI.NumberTheory.BSD.C13.Renew.Energy

public section

namespace OAI.NumberTheory.BSD.C13
open C07

class RealizeAPI : Prop where
  realize [RFClosed] [BagAPI] {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
      {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
      (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
      (F : BSD.Mixed.Bank X T) (dir : Fin X.a) {d : ℕ} (hd : 0 < d)
      (D : Kit S X.E G (Fin d)) {K K' : ℝ}
      (h : D.Good K R) (h' : (D.reborn h v.renew).Good K' R')
      (hv : v.Energy F dir)
      (J : Joint X (D.reborn h v.renew)) (hJ : J.Connected v D h) :
    J.Realized F dir

end OAI.NumberTheory.BSD.C13
