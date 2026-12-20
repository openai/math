module
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Gateway
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.RunOK
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Beta
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Request
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C11

public class Assembly : Prop where
  request (s : Kit)
      [s.N.Linear KB] [s.N.Complete] [s.N.FullScale]
      [s.Law] [s.FirstVar] [s.Recovery] [s.EndpointLaw] [s.Var]
      (hs : s.HasSites)
      {G : Sheet}
      [G.Ab] [G.Tensor] [G.Rectangle] [G.Biexact] [G.Length] [G.Complete]
      [G.ProductLength] [G.Linear KB]
      (Φ : s.N.Map G)
      [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving] [Φ.Linear KB]
      (gd : Guard G)
      (h : ∀ r : Root s, ∃ (S : Slots Φ) (E : SlotEval r Φ),
        S.Law ∧ E.Natural S ∧ E.RunOK S ∧ S.Gateway s.beta gd)
      {ε : ℝ} (hε : 0 < ε) :
    StageA.Request G s.N s.beta ε gd

end OAI.NumberTheory.BSD.RADCOM.C10
