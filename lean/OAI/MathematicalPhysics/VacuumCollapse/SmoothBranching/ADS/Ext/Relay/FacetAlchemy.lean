module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTip

/-!
# The matching test for each layer

For checking the symmetry `Silver` when comparing zones, we
test each sleeve and half separately. These tests are on the
common zone of the hypothesis `Silvering`.

* If a sleeve on the second day of an ensemble isn't very low
  there, we want to recognize its valuation in the other ensemble,
  up to clamping. Only one inequality is needed.
* We require the pointwise matching test `Take.Tip` on this
  common zone, for **both** days.

These are local in the sense of asking for matching at a single
point of the common zone. For verification, one can follow the
pencil back towards launch, using that the common zone is kept by
suitable walks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wallet Stage Silo

namespace Zinc

variable [Request] [Design] [Forecast] [PiecerAll] [Loom]

/-- Matching test for the layer `r`, to hold under `Silvering`. -/
structure Test [Zoom] (c f : Coupon) (v w : K) (P : Panel) (a : ℝ) (r : Role) : Prop where
  slot {X : Token} {x} : c.pair → X.role = r → X.Valid →
    x ∈ mask c.y v P a → -12 ≤ value c X true false (v,x) →
    prune (value c X true false (v,x)) ≤ prune (value f X true false (w,x))
  tip (d) {A B : Take} : A.role = r → A.Same B → A.b = c.day d → B.b = f.day d →
    A.plays → ∀ x ∈ mask c.y v P a, A.Tip B v w x

variable [Block] [Aperture] [Vista] [Bell] [Rider]

abbrev Refines (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e f : Ensemble}
    {v w P a}, p.OK → e.OK p → f.OK p →
    Silvering e.coupon f.coupon v w P a → Test e.coupon f.coupon v w P a r

class RimSilver : Prop where
  refines : Refines .rim

class FlySilver : Prop where
  refines : Refines .fly

class ArcSilver : Prop where
  refines : Refines .arc

class BridgeSilver : Prop where
  refines : Refines .bridge

class MateSilver : Prop where
  refines : Refines .mate

class WallSilver : Prop where
  refines : Refines .wall

class PoleSilver : Prop where
  refines : Refines .pole

end Zinc

/-! ## The common zone -/

variable [Request] [Design] [Forecast] [Zoom] [Loom] [Block] [Grain] [Peaks]

theorem Wallet.FrameSafe.mask [Facia] {b : Brochure} (h : FrameSafe b)
    {v : K} {P : Panel} {a x y} (ha : a ∈ Zinc.fees)
    (hy : Price (b.slip.x * c 92) (y - x)) :
    x ∈ mask b v P a → y ∈ mask b v P a :=
  ((h.width.panel (x := (v,x)) (y := (v,y)) (.inr ⟨rfl,hy⟩) P).cap ha).mp

namespace Zinc
variable [PiecerAll] [Iron]

/-- Properties for local recovery at points in a matching zone. -/
structure Glaze (m : Coupon) (v : K) (P : Panel) (a : ℝ) : Prop where
  mem (x) : x ∈ mask m.y v P a ↔ far m.y.hall x ∧ side m.y.hall P x ∧
    Room.Zones.capped (cost m 9 false false (v,x)) a
  clear {x} : x ∈ mask m.y v P a → sideClear m.y.hall P x
  wide {x y} : Price (m.y.slip.x * c 92) (y - x) →
    x ∈ mask m.y v P a → y ∈ mask m.y v P a
  back {X w} : Step m X w → w.v = v → w.run w.length ∈ mask m.y v P a →
    ∀ t ∈ w.span, w.run t ∈ mask m.y v P a

variable {m f : Coupon} {v w : K} {P : Panel} {a : ℝ}

theorem Glaze.nom (h : Glaze m v P a) (hs : Silvering m f v w P a) (d)
    {x} (hx : x ∈ mask m.y v P a) :
    (m.day d).nom v =ᶠ[nhdsZ x] (f.day d).nom w :=
  mem_nhdsZ.mpr ⟨_, fun _ hy => hs.nom d (h.wide (mem_disc.mp hy).price hx)⟩

variable [Facia]

theorem Gold.glaze (g : Gold m) (h : FrameSafe m.y) (hp : P ≠ .wide) (ha : a ∈ fees) :
    Glaze m v P a where
  mem x := by
    have e := g.zone false P (v,x) ha
    rw [show (P == .wide) = false from beq_eq_false_iff_ne.mpr hp] at e
    exact e
  clear {x} := g.clear (P := P) (x := (v,x)) (d := false) ha
  wide := h.mask ha
  back := by
    rintro X w hw rfl he t ht
    exact g.movement_zone (P := P) hw ha (fun h => (hp h).elim)
      t ht w.length ⟨ht.2,le_rfl⟩ he

theorem Gold.silverGlaze (g : Gold m) (h : FrameSafe m.y) (hs : Silvering m f v w P a) :
    Glaze m v P a :=
  g.glaze h hs.panel ⟨le_trans (by norm_num) hs.level.1, hs.level.2.trans (by norm_num)⟩

end Zinc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
