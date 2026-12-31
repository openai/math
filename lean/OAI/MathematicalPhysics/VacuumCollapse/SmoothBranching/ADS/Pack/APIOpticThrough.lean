module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APICrossOpt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFieldDefs

/-!
# Through expansion of the optics

ADS `qpack`, in particular the near-broad Taylor expansion.
Probe plane q with width u, density plane q' with width v, transverse
to one another. We keep the full optical expectation for the leading
field so the `u`-expansion is useful even when v is much larger.
The coefficients are expressed using through fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

class OpticThroughTheory [Through] : Prop where
  optic_through [Zoom] {p U V : ℝ} {u v q q' : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hv : Narrow (10^17*p) V v) (hq : Across p q q')
      {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (ey : ∀ n, mρ y y' (-n) = mρ y y' n)
      {Z : Zond} (pZ : Price (-p) Z) (hz : Low p Z.1) :
    Price (U + min U V - 10^7*p)
      (v • optic (inst q' v y) (inst q' v y') (twLoc q u Z) -
        erg Z.1 • (crossOpt q q' v y y' (dir Z.1) +
          u • (twTime Z • crossTime (q-q') y y' (dir Z.1) +
            ∑ i, twImpact Z i • crossImpact (q-q') y y' (dir Z.1) i)))

  crossOpt_through [Zoom] {p V : ℝ} {v q q' : K} (hp : 0 < p)
      (hv : Narrow (10^17*p) V v) (hq : Across p q q')
      {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (ey : ∀ n, mρ y y' (-n) = mρ y y' n)
      (n : KS2) :
    Price (V - 10^7*p) (crossOpt q q' v y y' n - crossVal (q-q') y y' n)

  crossOpt_test [Zoom] {p V : ℝ} {v q q' : K} (hp : 0 < p)
      (hv : Narrow (10^17*p) V v) (hq : Across p q q')
      {x x' : Rad} (hx : RadSmall p x) (hx' : RadSmall p x') (ex : ∀ n, mρ x x' (-n) = mρ x x' n)
      {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (ey : ∀ n, mρ y y' (-n) = mρ y y' n) :
    Price (2*V - 10^7*p) (∫ᶻ n, mρ x x' n *
      (crossOpt q q' v y y' n - crossVal (q-q') y y' n - v • crossAdj (q-q') y y' n)
      ∂kProb2)

export OpticThroughTheory (optic_through crossOpt_through crossOpt_test)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
