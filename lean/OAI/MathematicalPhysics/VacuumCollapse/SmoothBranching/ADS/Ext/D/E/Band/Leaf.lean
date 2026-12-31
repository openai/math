module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Assay

/-!
# Records for axial acquisition

ADS `dann` and F.D, axial reduction. Basic vocabulary of the band.

* `Page`: a record of a configuration—soft metric and wave. This
  should not be confused with a *fuel* (same representation, but
  seed instead of wave).
* `out` and `axis`: the outputs (including effective density and
  Hamiltonian), and jet at a pocket coordinate.
* `coat`: recover the seed, given the retention and the load.
* `Legal`: basic admissibility.
* `Command`: soft gauge and seed increments for use in an edit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Place

section
variable [Zoom] {i : Type}

/-- Add the wave to the metric. -/
def total (Y : Fuel i) : Air → MP i :=
  fun a => inert (Y.1 a) + Y.2 a

/-- Supported within (all skies and clocks). -/
def Within (U : Set K4) (Y : Fuel i) : Prop :=
  (∀ a x, x ∉ U → Y.1 a x = 0) ∧
  (∀ a z, z.2 ∉ U → Y.2 a z = 0)

end

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

abbrev Knobs (b : Book) := Fin (G.dim b.page)

/-- Our record format. -/
abbrev Page (b : Book) := Fuel (Knobs b)

def OnBeat (b : Book) (Y : Page b) : Prop :=
  b.Flowing Y.1 ∧ b.Moving Y.2

def Whole (b : Book) (Y : Page b) : Prop :=
  (∀ a x m n, star (Y.1 a x m n) = Y.1 a x m n) ∧
  (∀ a z m n, star (Y.2 a z m n) = Y.2 a z m n)

variable {b : Book} (o : Office b)

def out (l : Load) (Y : Page b) : Output (Knobs b) :=
  o.rig.finish l Y.1 Y.2

def axis (l : Load) (Y : Page b) (a : Air) (p : KV 4) :=
  Ark.note b.yr b.ann p fun q => (out o l Y).J a (b.ann.pocketChart p, q)

/-- Transfer fuel to configuration. -/
def start (t : Ret) (l : Load) (k : Page b) : Page b :=
  (k.1, (o.rig.solve t l k).y)

def plate (k : Page b) : Page b :=
  start o .full .full k

/-- Seed according to the feedback relation. -/
def coat (t : Ret) (l : Load) (Y : Page b) : Air → MP (Knobs b) :=
  fun a => Assay.seed o.rig.dock t (Y.2 a) ((out o l Y).F a)

/-- Transfer configuration to fuel. -/
def clad (t : Ret) (l : Load) (Y : Page b) : Page b :=
  (Y.1, coat o t l Y)

abbrev budget (b : Book) : ℝ := b.f * b.page.v 224.8
abbrev opening (b : Book) : ℝ := b.f * b.page.v 233.39
abbrev deposit (b : Book) : ℝ := b.f * b.page.v 233.40

def Running (b : Book) (e : Age) : Prop :=
  e.Valid b ∧ e.stage ≠ .idle

variable (e : Age)

structure Legal (Y : Page b) : Prop where
  met : (o.hearth e).Met Y.1
  symm (a x) : (Y.1 a x).IsSymm
  price : Price (budget b) (Y.1 - o.oracle.venue)
  wave : (o.hearth e).Wave Y.2
  cash : Price (opening b) Y.2

structure Command (X : Page b) : Prop where
  met : (o.hearth e).Met X.1
  symm (a x) : (X.1 a x).IsSymm
  wave : (o.hearth e).Wave X.2
  price : Price (deposit b) X

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
