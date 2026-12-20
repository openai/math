module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope

open Sheet

/-- Realization of a chart in a coherent category over the given generic.

Structural preservation on valid frames is literal due to chosen
strictness of the coherent category.

In particular integral arrows of the chart give actual bundle arrows
and tight monos correspond to saturated monos. -/
structure Realization (W : Coh) {S : Shell W.G} (c : Chart S ℝ)
    (P : S.Box S S) (I : S.F) where
  send : S.F → W.C.Ob
  bundle {A} : S.Ok A → W.Bundle (send A)
  eta {A} : S.Ok A → W.η.ob (send A) = S.η A
  plus {A B} : S.Ok A → S.Ok B → send (S.plus A B) = send A ⊞ send B
  box {A B} : S.Ok A → S.Ok B → send (P.box A B) = send A * send B
  unit : send I = 1
  reg {A X} : S.Ok A → (W.Reg (send A) X ↔ c.Reg A X)
  deg {A X} : c.Reg A X → W.deg (send A) X = c.deg A X

namespace Realization

variable {W : Coh} {S : Shell W.G} {c : Chart S ℝ}
  {P : S.Box S S} {I : S.F} (r : Realization W c P I)

/-- Every bundle is the realization of a valid frame. -/
def Onto : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, S.Ok A ∧ r.send A = B

/-- Every bundle is an interval of some realized frame. -/
def Spans : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, S.Ok A ∧ ∃ (K : W.C.Ob) (i p : W.C.Arr),
    W.Bundle K ∧
    (i :ₒ K ⟶ r.send A) ∧ i.Mono ∧ W.Saturated (r.send A) i.im ∧
    (p :ₒ K ⟶ B) ∧ p.Epi

end Realization

class Available : Prop where
  /-- When the chart already has all interval and relabel operations,
  exact realization onto bundles. -/
  realize_onto {G : Sheet}
      [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
      [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes} :
    c.Law → c.Monoidal P I → c.Full q →
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Onto
  /-- General case (via free interval completion on charts). -/
  realize {G : Sheet}
      [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
      [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} :
    c.Law → c.Monoidal P I →
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Spans

end OAI.NumberTheory.BSD.RADCOM.Envelope
