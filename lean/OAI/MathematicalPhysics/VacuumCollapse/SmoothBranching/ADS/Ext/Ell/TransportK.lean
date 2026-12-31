module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Hull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Slide

/-!
# Stress transport over the zoom field

Operators for nominal geometries.

For vertical transport, here it's convenient to use the operator
for one fixed geometry (Schwarzschild). The bound is a price-only
one, even with the physical Hessian-scale weight. One can iterate the
change-of-connection term for small deformations.

The path operator depends on the actual route geometry. It also
preserves local motions away from the terminal, subject to an amplitude
condition, even when the disc in question is much smaller than the
clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra EE.Spot

namespace Transport
variable [Zoom]

abbrev KOp := KFieldV →ₗ[K] KFieldM

structure KWorks (h : K) (loss w : ℝ) (W : Hy (Set (V 4)))
    (g : KFieldM) (L : KOp) : Prop where
  solves {f} :
    KSourceV w f → Function.support f ⊆ hull W →
    KSourceM w (L f) ∧ Function.support (L f) ⊆ hull W ∧ divDen g (L f) = f
  bound {q f} :
    KSourceV w f → Function.support f ⊆ hull W →
    KY h q f → KY h (q - loss) (L f)

/-- Good at one terminal, price-width and physical scale. -/
structure KTerminal (h : K) (w : ℝ) (D : Hy (Set (V 4))) (gd : KFieldM)
    (J : KOp) : Prop extends KWorks h 0 w D gd J where
  lifts {P R : Type} [Reps P R] {U : Set P} {f : P → KFieldV} :
    (∀ t ∈ U, KSourceV w (f t) ∧ Function.support (f t) ⊆ hull D) →
    LiftsOn (Function.uncurry f) (U ×ˢ Set.univ) →
    LiftsOn (fun z => J (f z.1) z.2) (U ×ˢ Set.univ)
  arc {f : K → KFieldV} :
    (∀ t ∈ delta, KSourceV w (f t) ∧ Function.support (f t) ⊆ hull D) →
    (∀ x, Arc fun t => f t x) →
    ∀ x, Arc fun t => J (f t) x

abbrev KVertical (h : K) (w : ℝ) (D : Hy (Set (V 4))) (J : KOp) : Prop :=
  KTerminal h w D (KerrK.bl 0) J

structure KPath (h : K) (e w : ℝ) (W D : Hy (Set (V 4)))
    (gd : KFieldM) (I : KOp) : Prop
    extends KWorks h ((tieLoss : ℝ) * e / 2) w W gd I where
  move {f} :
    KSourceV w f → Function.support f ⊆ hull W →
    ∀ {p x V}, (tieLoss : ℝ) * e ≤ p → x ∈ kBelt →
    Disjoint (disc p x) (hull D) →
    Slide p x V →
    (∀ t ∈ delta, ∀ y ∈ disc p x, Price (p + (tieLoss : ℝ) * e) (V t y)) →
    Moves p x V f → Moves p x V (I f)

end Transport

class KTransportTheory [Respond] : Prop where
  vertical [Zoom] :
    ∃ J : Transport.KOp, ∀ {h : K} {w : ℝ} {D : Hy (Set (V 4))},
      0 < h → High 0 h → 0 ≤ w → Ev (Terminal D) →
      Transport.KVertical h w D J
  path [Zoom] {h a : K} {e : ℝ} {W D : Hy (Set (V 4))} {gd : KFieldM} :
    PathZone h a e W D gd →
    ∃ I : Transport.KOp, ∀ {w : ℝ}, (tieLoss : ℝ) * e ≤ w →
      Transport.KPath h e w W D gd I
  endcap [Zoom] {h a : K} {e : ℝ} {W D : Hy (Set (V 4))} {gd : KFieldM} :
    PathZone h a e W D gd →
    ∃ J : Transport.KOp, ∀ {w : ℝ}, (tieLoss : ℝ) * e ≤ w →
      Transport.KWorks h 0 w D gd J

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
