module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Mission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Open tests in a marked development

One wants a witness that a marked strip on a recut stays black under
perturbation, as in the manuscript's enclosure argument. The issue is compatibility
of two comparisons. The local finite evolution used to undo the recut
has no coordinates in common with the global construction around the cut.

We isolate a `Test`: an *open* marking criterion, independent of the
coordinates of either comparison. Its desirable properties in the
construction are (a) at the pilot the ends of the strip lie in it; (b) near
the pilot it is black. Then we will use its openness when undoing the recut
in the finite evolution. It is not necessary to show that black status
itself is open.

The openness condition is sequential, in charts respecting the marking.
We may work around arbitrarily large compact pieces of a **global** product
chart in the pilot (available by temporal splitting), with smooth convergence
locally. There's no uniformity at infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

open SmoothBranching

/-- Placement of an open region with metric `h` in `X`. -/
structure Patch (X : Region) (e : V 4 → X.M) (h : V 4 → Mat 4 4) (U : Set (V 4)) : Prop where
  reg : (Lor.ofSlice h).Regular ∞ U
  iso : (Lor.ofSlice h).LocalIso X.g ∞ U X.U e

/-- Global chart onto the model region. -/
structure Base (X : Region) (e : V 4 → X.M) (h : V 4 → Mat 4 4) : Prop
    extends Patch X e h univ where
  sliced (x) : Sliced (h x)
  inj : Function.Injective e
  surj : X.U ⊆ range e

structure Placements (X : Region) (e : V 4 → X.M) (h : V 4 → Mat 4 4)
    (Y : ℕ → Region) (f : (i : ℕ) → V 4 → (Y i).M)
    (k : ℕ → V 4 → Mat 4 4) : Prop where
  base : Base X e h
  tends (x) : TendsCAt ∞ atTop k h x
  patch (K : Set (V 4)) : IsCompact K →
    ∀ᶠ i in atTop, ∃ U, K ⊆ U ∧ Patch (Y i) (f i) (k i) U

/-- Charts respecting the marking locally. -/
structure Frames (X : Mission) (e : V 4 → X.M) (h : V 4 → Mat 4 4)
    (Y : ℕ → Mission) (f : (i : ℕ) → V 4 → (Y i).M)
    (k : ℕ → V 4 → Mat 4 4) (a : V 3 → V 4) : Prop
    extends Placements X.toRegion e h (fun i => (Y i).toRegion) f k where
  cd : ContDiff ℝ ∞ a
  mark : e ∘ a = X.σ
  marking (K : Set (V 3)) : IsCompact K → ∀ᶠ i in atTop, EqOn (f i ∘ a) (Y i).σ K
  valid : X.Valid
  eventually : ∀ᶠ i in atTop, (Y i).Valid

structure Test where
  hot (X : Mission) : Set X.M
  isOpen {X : Mission} (hX : X.Valid) : IsOpen (hot X)
  subset {X : Mission} (hX : X.Valid) : hot X ⊆ X.U
  stable {X e h Y f k a} : Frames X e h Y f k a → ∀ x, e x ∈ hot X →
    ∀ᶠ p in atTop ×ˢ 𝓝 x, f p.1 p.2 ∈ hot (Y p.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut
