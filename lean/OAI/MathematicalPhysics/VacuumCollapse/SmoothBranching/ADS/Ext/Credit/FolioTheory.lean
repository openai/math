module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.FolioReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Stage

/-!
# The correction planner: restoration guarantees

One rank pass, restoring that layer of waves (breact). We give the
guarantees on the solver responses that will be needed:

* `ward`: local vacuum recovery, also during correction
* `entry`: compare with static account at start
* `peel`: exit at a static account after removing that layer
  and the tone; transfer of both accuracies
* `film`: optical Hamiltonian regularity and selection of energy
  graph throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Plate

section

variable [Request] [Design] [Forecast] [Zoom]

/-- Close outputs: both effective density and optical energy graph. -/
structure Close (q : ℝ) (u u' : Prize K KC) : Prop where
  density : Price q (u.E - u'.E)
  graph : Paid q (u.graph - u'.graph)

namespace Venue

variable (e : Venue)

abbrev afterWidth : ℝ := e.y.guardRate e.j 9

abbrev plateWidth : ℝ := e.y.guardRate e.j 10

abbrev burden : ℝ := 0.97 * e.y.cheap e.j

/-- Spatial quiet for peeling. -/
structure Subdued (l : Lease) (v : K) (x : K4) : Prop where
  air : ∀ y ∈ disc e.world.w x, y ∉ l.air v
  pad : ∀ c ∈ e.active e.j, ∀ b, ((e.stave c v).wing b).chart.pad x < 0.24
  mast : ∀ c ∈ e.active e.j, (e.mast c v).mark x < 0.24

/-- Aperture criterion on the active layer. -/
structure GlassReady (v : K) (z : Pt K) : Prop where
  pad : ∀ c ∈ e.active e.j, ∀ b, 0.24 ≤ ((e.stave c v).wing b).chart.pad z.1 →
    ∀ᶠ y in nhdsZ (shell (Prize.N (e.nom v)) z), (e.glass c v).χH y = 1
  mast : ∀ c ∈ e.active e.j, (e.stave c v).tiled = true → 0.24 ≤ (e.mast c v).mark z.1 →
    ∀ᶠ y in nhdsZ (shell (Prize.N (e.nom v)) z), (e.glass c v).χT y = 1

abbrev stake (l : Lease) : Peel.Reserve where
  clear := e.GlassReady
  still v z := e.Subdued l v z.1
  period := e.group.Jump

/-- Eligibility for vacuum recovery on a region through threshold `q`. -/
structure Ward [Pen.Press] (s : OrderSheet e.y) (v : K) (U : Set K4) (q : ℝ) : Prop where
  wide : Avg.Wide (e.y.aim e.j 10) U
  cold : U ∩ e.area v ⊆ e.cold v
  ceiling : q ≤ 11.5 * e.z.P 31
  pale : ∀ c ∈ e.through e.j, ∀ x ∈ U, ∀ θ,
    (e.snap c v).Pale (q + e.y.f * Design.c 180) (s.ink c v θ) (e.drum c) x
  ahead : ∀ c ∈ e.ahead,
    (∀ x ∈ U, (e.snapAhead c v).Clean x) ∨ q ≤ 0.99 * e.z.cheap c.rank

variable [Pen.Press] [Pen.Chief]

/-- The actual output. -/
abbrev payout (r : Visitor e.toParcel) (s : OrderSheet e.y) (v : K) : Prize K KC :=
  Prize.issue (s.bed v) ((e.earn r s).1 v) ((e.earn r s).2 v)

/-- Guarantee for a peeled bed and static output after removing
one layer of the order and dropping the tone. -/
structure Exit (r : Visitor e.toParcel) (l : Lease) (coat : Stock)
    (s : OrderSheet e.y) (g : Film) (u : K → Prize K KC) : Prop where
  slip (v) : Slip e.world (e.ledger r coat (e.below e.j) v) (g v) (u v)
  compare (v f) : Slip e.world (e.ledger r coat (e.below e.j) v) (g v) f →
    Close e.world.e f (u v)
  sound : e.Sound e.afterWidth g
  uniform : UniformZ e.afterWidth (fun p : K × K4 => (u p.1).E p.2)
  joint : Joint (10 * e.afterWidth) (fun v => (u v).graph)
  like : ∀ v v' t θ, e.group.Jump v v' t θ → Like t θ (u v).graph (u v').graph
  change (v) : Price e.burden (g v - s.bed v)
  close (v) : Close e.burden (u v) (e.payout r s v)
  quiet (v x) : e.Subdued l v x → g v x = s.bed v x ∧
    (u v).E x = (e.payout r s v).E x
  quiet_graph (v z) : z ∈ band → e.Subdued l v z.1 →
    Price e.world.e ((u v).graph z - (e.payout r s v).graph z)
  ward (v U p q) : e.Ward s v U q → p + e.world.w ≤ q →
    Raw.PriceOn U p (e.payout r s v).E → Raw.PriceOn U p (u v).E
  bridge : Peel.Bridge (e.stake l) e.plateWidth e.burden e.world.w e.world.e
    (fun v => (e.payout r s v).graph) (fun v => (u v).graph)

end Venue

end

class FolioTheory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] : Prop where
  ward [Zoom] {e : Venue} {r l s v U q} :
    e.Campaign r l s → r.FolioReady → e.Ward s v U q →
    ∀ p, Raw.PriceOn U p ((e.earn r s).1 v) →
    Raw.PriceOn U (min q (p + e.world.gain))
      (Raw.div (s.bed.cx v) ((e.earn r s).1 v))
  entry [Zoom] {e : Venue} {r l g coat} :
    e.Campaign r l (baseSheet e.y g coat) → r.FolioReady → (∀ v, l.air v = ∅) →
    ∀ v f, Slip e.world (e.ledger r coat (e.through e.j) v) (g v) f →
    Close e.world.e (e.payout r (baseSheet e.y g coat) v) f
  peel [Zoom] {e : Venue} {r l coat s} :
    e.Campaign r l s → r.FolioReady → e.Stays coat s → ∃ g u, e.Exit r l coat s g u
  film [Zoom] {e : Venue} {r l s} :
    e.Campaign r l s → r.FolioReady →
    Prize.Film e.afterWidth e.world.r s.bed (fun v z => ((e.earn r s).2 v z).re)

namespace Venue.Campaign
export FolioTheory (ward entry peel film)
end Venue.Campaign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
