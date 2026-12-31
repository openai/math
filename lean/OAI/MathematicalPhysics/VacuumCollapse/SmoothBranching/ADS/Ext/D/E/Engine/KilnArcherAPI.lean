module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherScales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherQuiver

/-!
# Certification for precision and linear response in the kiln

Axial era (ADS dann). We combine

* `QuiverLaw` and `Thermal`: responses of the engine under arbitrary
  priced and symmetry-compatible variations, including the
  graph jet under passive-angle and spacetime displacement.
* A boundedness lemma, so e.g. on packets of the cabin at a valid
  age one can pass from the metric-packet test (`Packet.Met`) to the
  bounded metric-packet test (`MetB`) needed in the variation API.
* `Scales`: linear stress law at zero, comparing the raw operator
  to the one after re-solving for the oscillations, and including
  the pure-wave linear step.

The fields in `Licence` here are stated over an abstract office:
no credential parameters (e.g. origin in an open-set issue) needed.
`Archery` provides these fields on any honest office.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Kiln
open ZoomCalc
open Place Aurora

variable [Request] [Design] [Forecast] [Size] [Socket]

structure Licence [Zoom] {b : Book} (o : Office b) : Prop where
  quiver : QuiverLaw o
  thermal {s : Show o.toJar} {τ : Season} {t} :
    s.Valid → τ.Valid → t ≠ .full → Thermal o s τ t

  bd {e : Age} : e.Valid b → ∀ {f}, Cabin o e f → ∃ p, Price p f
  bdTab {e : Age} : e.Valid b → ∀ {X R : Type} [Reps X R] [Tabular X] {f : X → Packet b.page},
    (∀ x, Cabin o e (f x)) → LiftsPacket f → ∃ p, Price p f

  scales {j} : 0 < j → j ≤ Rung.steps b.page → Scales o j
  libra_packs {p : Pod o.toJar} : p.Right →
    ∀ {f}, Packs o p 0 f → Packs o p 0 (libra o.rig f)

class Archery [Charter] : Prop where
  licence [Zoom] {i : G.Issue} {z : Slip} {o} : Office.Honest i z o → Licence o

end Kiln
end

namespace Office.Honest
open ZoomCalc Kiln Place Aurora

export Kiln.Archery (licence)

variable [Request] [Design] [Forecast] [Size] [Socket] [Charter] [Archery] [Zoom]
variable {i : G.Issue} {z : Slip}
variable {o : Office (.openSet i.y i.h)} (h : Office.Honest i z o)
include h

theorem quiver : QuiverLaw o := h.licence.quiver

theorem thermal {s : Show o.toJar} {τ : Season} {t}
    (hs : s.Valid) (hτ : τ.Valid) (ht : t ≠ .full) :
    Thermal o s τ t :=
  h.licence.thermal hs hτ ht

theorem bd {e : Age} (he : e.Valid (.openSet i.y i.h)) {f} (hf : Cabin o e f) :
    ∃ p, Price p f :=
  h.licence.bd he hf

theorem bdTab {e : Age} (he : e.Valid (.openSet i.y i.h))
    {X R : Type} [Reps X R] [Tabular X] {f : X → _}
    (hf : ∀ x, Cabin o e (f x)) (hl : LiftsPacket f) : ∃ p, Price p f :=
  h.licence.bdTab he hf hl

theorem scales {j} (hj : 0 < j) (hs : j ≤ Rung.steps (Book.openSet i.y i.h).page) :
    Scales o j :=
  h.licence.scales hj hs

theorem libra_packs {p : Pod o.toJar} (hp : p.Right) {f} (hf : Packs o p 0 f) :
    Packs o p 0 (libra o.rig f) :=
  h.licence.libra_packs hp hf

end Office.Honest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
