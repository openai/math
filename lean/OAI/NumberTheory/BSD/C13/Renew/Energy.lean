module

public import OAI.NumberTheory.BSD.C08.Ext.Vertical
public import OAI.NumberTheory.BSD.C07.Persistence.Plus
public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.C13.Layout.Lamp

/-!
# Energy API for vertical extensions

`VerticalExt.Energy` expresses the incidence increase
on adding arbitrary widths in a layout's unrestricted coordinates,
through the Gram form including the vertical coordinate.
This is on the families indexed by (box or profile) slots;
application to profile flags in the joint modules happens downstream.
-/

@[expose] public section
open MeasureTheory

namespace OAI.NumberTheory.BSD.VerticalExt
open BSD.C13

variable {X : Case} {G : PhaseGroup} {S T : ArithSys} {e : S.Ext T}
    {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}

def Energy (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
    (F : BSD.Mixed.Bank X T) (dir : Fin X.a) : Prop :=
  ∀ {d} (L : Layout X d), L.dir = dir →
    ∀ (x : MObj R) {B K}, x.masks.BagGood B K →
      ∀ (w : ℝ), 0 < (x.bag B K w).rank →
        ∀ {W}, GoodWidthIn L.free W →
          (x.bag B K w).rank * ((v.family x B K w).box L.free (F.aux L.refs)).score W =
            x.x.rho * ∫ z, L.lamp.g z.mark W ∂((LayerLaw.haar G).project (K.profile B))

end OAI.NumberTheory.BSD.VerticalExt
