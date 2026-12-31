module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Passport
public import OAI.NumberTheory.Langlands.BlochKato.AssemblyAPI

/-!
# Descent outcomes independent of fires

`World.Booth.passportAll` in VisaClosure also supplies these.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open ArithmeticIntersections Packet Mark Section

def Visa : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
    {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
    {T : Surface (C.G k)} [Fam.BasicAPI]
    {b : W.Booth T} {h : Heat W.Ext} (_ : b.Lit h)
    [LMS.CompletionTheory.{0}],
    (b.kit h).engine.Insertion (C.stencil k) ∧
      ∀ d, ((b.kit h).engine.repl d).Assembled (C.stencil k)

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
