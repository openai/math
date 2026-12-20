module

public import OAI.NumberTheory.BSD.C13.Change.Side
public import OAI.NumberTheory.BSD.C13.Conserve.LightXP
public import OAI.NumberTheory.BSD.C12.Test.Degree

/-!
# Total system: panel

Add mixed horizontal markers and references to a vertical joint module.
Here we do not use the packets or box geometry, just linearity,
that the vertical part is good on positive widths, and the calibration probes.

Panel gives the total system with
* a splitting into vertical × mixed side;
* linearity and goodness;
* a scaling rule transferring ambient anchor calibration;
* transport of energy law and masks from the vertical × reference stage.

Gap `OAI.NumberTheory.BSD.C13.Casting.PanelAPI`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open BSD.Mixed

variable {X : Case} {S : ArithSys} {d : ℕ}
  (F : Bank X S)
  (L : Layout X d)
  (V : BLex (widthChart X.E (vScope X d)) S.A)

structure Panel where
  /-- Total. -/
  T : BLex (widthChart X.E L.total) S.A
  box : BLex.IsBox₂ V (F.side L) T
  linear : T.IsLinear S.k
  good {W} : L.totalSplit.pos W → T.Good W
  scale (P : Probes X.E S.A.N) (hp : P.Good S.k.N) (a c : Fin d → ℚ) :
    ∃ r : ℝ, ∀ i ∈ L.refs, ∀ j ∈ L.refs,
      (P.dH T (L.pairs.center a c 0)).entry i j =
        r • (P.dH (F.aux L.refs) 0).entry i j
  H : BLex (widthChart X.E L.stage) S.A
  other : BLex.IsBox₂ V (F.aux L.refs) H
  /-- Any corresponding inlay on the stage raises to Total. -/
  spread (f : Light L.stageSplit H) {t : Tiles} (I : Inlay t f) :
    ∃ (g : Light L.totalSplit T) (J : Inlay t g),
      g.lamp = f.lamp ∧ g.colors = f.colors ∧
        ∀ n i m, other.gen.IsMap other.gen m (LexMod.id _) (I.mask n i) →
          box.gen.IsMap box.gen m (LexMod.id _) (J.mask n i)

class PanelAPI : Prop where
  build {X : Case} {S : ArithSys} {d : ℕ}
    (F : Bank X S) (L : Layout X d)
    (V : BLex (widthChart X.E (vScope X d)) S.A)
    (lin : V.IsLinear S.k)
    (good : ∀ W, (vSplit X d).pos W → V.Good W) :
    Nonempty (Panel F L V)

end OAI.NumberTheory.BSD.C13.Casting
