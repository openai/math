module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString

/-!
# Billing for optics

For F D7,D9,D10: the offending axial fee, mixing coefficients in
the optical jet, and what to bill a marked reserve.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Raw Place Aurora Microwave

variable [Request] [Design] [Forecast] [Zoom]

section
variable (b : Book)

/-- Pocket points at which we can charge optics. -/
def Walk (p : KV 4) : Prop :=
  b.dial.Ap b.ann 550 (p 3) ∧ Price (2*b.d) (p 2)

/-- Cone jet to be controlled to prevent leakage. -/
def arrow (J : Air → OH) : AXJet b.page :=
  fun v p => Ark.note b.yr b.ann p fun q => J (Sky.rest v) (b.ann.pocketChart p, q)

def bolt (J : Air → OH) : AXJet b.page :=
  fun v p => Ark.straight b.yr b.ann p fun q => J (Sky.rest v) (b.ann.pocketChart p, q)

/-- Bill the non-axial part. -/
def feeZ (F : AXJet b.page) : AXJet b.page :=
  fun v p i => F v p i - zmean b (fun v p => F v p i) v p

/-- Width, periodicity, reality and fee tests restricted to the Walk.
Unlike reserve requests, bills needn't have compact global support;
their arc test is also restricted to where we can launch waves. -/
structure Flight (w : Widths) (F : AXJet b.page) : Prop where
  lift : LiftsOn (Function.uncurry F) {z | Walk b z.2}
  period {y p} : T.Glide.Turn y → Walk b p → ∀ v, F v (p + Pi.single 3 (b.ann.a * y)) = F v p
  deck {v t z p} : b.DeckT v t → b.DeckZ z → Walk b p → ∀ v',
    F (v'+v) (T.Glide.slide t z p) = F v' p
  hol {p} : b.Shutter p → ∀ v,
    Hol (Function.uncurry F) (disc w.pass v ×ˢ box (w.pocket b) p)

def RealWalk (F : AXJet b.page) : Prop :=
  ∀ ⦃p⦄, Walk b p → ∀ v i, (F v p i).im = 0

def PaidZ (F : AXJet b.page) : Prop :=
  ∀ ⦃p⦄, Walk b p → ∀ v, feeZ b F v p = F v p

end

variable [E.Size] [Place.Socket] {b : Book} (o : Office b)

/-- Optical receipt from the retained variables. -/
def ticket (u : Packet b.page) := arrow b (bake o.rig u).J

/-- Optical mixing coefficients in a bare solve around a retained setup. -/
def ticketRet (t : Ret) (u : Packet b.page) {σ : Type}
    (v : σ → Packet b.page) (s : Finset σ) : AXJet b.page :=
  fun w p i =>
    Butterfly.variation
      (fun k => arrow b (o.rig.solve t .bare k).J w p i)
      (u.spill o.oracle.venue) (fun i => (v i).split) s

def ticketJet (u : Packet b.page) {σ : Type}
    (v : σ → Packet b.page) (s : Finset σ) : AXJet b.page :=
  ticketRet o (.mac none) u v s

namespace Batch
variable (F : Batch o.a)

/-- Charge to a reserve cohort using the full responses of the players. -/
def bid (u : Packet b.page) (j : ℕ) : AXJet b.page :=
  ticketJet o u (F.HP o u j) Finset.univ

/-- Optical receipt for a wall experiment. -/
def arrowFac : AXJet b.page :=
  ticketRet o .wall 0 (fun i => o.seed (F i)) Finset.univ

variable (d : Date b.page) (j : ℕ)

def glint (c : o.a.Cell) (k : Pixel b.page) (x : Chit b.page K) : AXJet b.page :=
  bolt b (((F.focus c (moon d k) x).moonPack o j).grit o.rig Finset.univ).J

open scoped Classical in
/-- Bill individual chips of positive head (at pilot). -/
def tally : AXJet b.page :=
  fun v p i => ∑ k : Pixel b.page, ∫ᶻ c : o.a.Cell, (∫ᶻ x : Chit b.page K,
    if (Node.root (.star d k)).Dated x ∧ x (d, .head) = 1 then
      F.glint o d j c k x v p i else 0 ∂gridZ) ∂tabZ _

end Batch

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
