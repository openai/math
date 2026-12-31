module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFieldDefs

/-!
# Strong column estimates

In the qpack asymptotics we have to approximate the resonant operator on
packets in **norm**. Here are the estimates we use. They concern the cubic map
`G3` of three packets (two kets followed by an input bra), giving the
output in the final slot.

* Two kets in the same cell: `strong_same`.
* Two kets in separated cells: `strong_sep`.

Both include estimates involving a bra in another cell. In the same-cell case
we also give the leading term when applied to a general bra.

Compare ADS, One-chart column and Two-chart strong column. We only give the
consequences needed, not assertions on general two-particle states.
Normalization: `Pack.B` (dividing by twice the optical coefficient).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Wave
open scoped ComplexConjugate

section

variable [Zoom] [OptNorm] [SecNorm]

/-- Evaluation and bounds when both kets are in one cell `q,u`. -/
structure SameLaw (p U : ℝ) (q u : K) (x y : Rad) : Prop where
  /-- Bound in norm (arbitrary bra). -/
  norm {a : ℝ} {z : WallOsc} (hz : Pos z) (pz : Price a (knorm2 z)) :
    Price (a - 10^8*p)
      (knorm2 (u^2 • G3 (inst q u x) (inst q u y) z))

  /-- Leading term (arbitrary bra, hence no annularity in this slot). -/
  openLeg {a : ℝ} {z : WallOsc} (hz : Pos z) (pz : Price a (knorm2 z)) :
    Price (a + 1.24*U)
      (knorm2 (u^2 • G3 (inst q u x) (inst q u y) z -
        inst q u (af (-K.log u) x y (instAdj q u z))))

  /-- Leading term with an input bra in the same cell. -/
  closedLeg {z : Rad} (hz : RadSmall p z) :
    Price (1.24*U)
      (knorm2 (u^2 • G3 (inst q u x) (inst q u y) (inst q u z) -
        inst q u (af (-K.log u) x y z)))

  /-- Suppression with an input bra from another cell. -/
  foreign {V : ℝ} {r v : K} (hv : Narrow (10^20*p) V v) (h : Across p q r)
      {z : Rad} (hz : RadSmall p z) :
    Price (U + 0.1 * min U V)
      (knorm2 (u^2 • G3 (inst q u x) (inst q u y) (inst r v z)))

/-- For kets in two cells `q,u`, `r,v`. Note the factor of two. -/
structure SepLaw [Through] (p U V : ℝ) (q u r v : K) (x y : Rad) : Prop where
  /-- Bound in norm (arbitrary bra). -/
  norm {a : ℝ} {z : WallOsc} (hz : Pos z) (pz : Price a (knorm2 z)) :
    Price (a - 10^8*p)
      (knorm2 ((2*u*v) • G3 (inst q u x) (inst r v y) z))

  /-- Leading term with an input bra from the second cell.
  We use the case with even energy density. -/
  closedLeg {z : Rad} (hz : RadSmall p z) (he : ∀ n, mρ y z (-n) = mρ y z n) :
    Price (0.02 * min U V)
      (knorm2 ((2*u*v) • G3 (inst q u x) (inst r v y) (inst r v z) -
        inst q u (mADens (crossVal (q-r) y z) x)))

  /-- Suppression with an input bra from a third cell. -/
  foreign {S : ℝ} {t s : K} (hs : Narrow (10^20*p) S s)
      (hq : Across p q t) (hr : Across p r t)
      {z : Rad} (hz : RadSmall p z) :
    Price (0.02 * min U V)
      (knorm2 ((2*u*v) • G3 (inst q u x) (inst r v y) (inst t s z)))

end

class StrongTheory [OptNorm] [SecNorm] [Through] : Prop where
  strong_same [Zoom] {p U : ℝ} {u : K}
      (hp : 0 < p) (hu : Narrow (10^20*p) U u) (q : K)
      {x y : Rad} (hx : RadSmall p x) (hy : RadSmall p y) :
    SameLaw p U q u x y

  strong_sep [Zoom] {p U V : ℝ} {q u r v : K}
      (hp : 0 < p) (hu : Narrow (10^20*p) U u) (hv : Narrow (10^20*p) V v) (h : Across p q r)
      {x y : Rad} (hx : RadSmall p x) (hy : RadSmall p y) :
    SepLaw p U V q u r v x y

export StrongTheory (strong_same strong_sep)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
