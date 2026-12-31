module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Wiring

/-!
# Tanner hardware theorem

`CodeTheory` asserts availability of the Tanner wiring. It plays
two roles:

* Provision of experimental arrays at the request of the catalog
  makers.
* Delivery of the projection and lock-expansion guarantees. These
  continue to hold inside a larger catalog.

The projection data serve the roles in ADS of choosing phases,
neutralizing, and inverting the swap block. For detection, what
matters about the expansion of a probe in locks is:

1. There is a significant part indexed uniformly across experiments.
2. The coefficients there are always the same.
3. The remaining part is tiny.

Together with site and replication guarantees this allows matching
even the significant parts of the expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Code

open Det ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Wiring
open scoped DPrice

variable (w : Wiring t)

/-- Book of the final hardware. -/
def record (f : w.Wave → Freq) (v : w.Wave → Voice) : Book :=
  { w.shop.toBook with freq := f, voice := v }

/-- Common index set for the significant part of each expansion. -/
abbrev Slice := w.bin × Fin h.deck.v

variable {f : w.Wave → Freq} {v : w.Wave → Voice} {b : Book}
  (e : InBook (w.record f v) b)

def lane (x : t.Ex) (j : w.Slice) : b.Lock :=
  e.lock (w.row x j.1, j.2)

theorem lane_injective (x) : Function.Injective (w.lane e x) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ he
  cases e.lock.injective he
  rfl

theorem lane_lifts (he : e.Respects) (x) : Lifts (w.lane e x) := by
  refine he.lifts_lock.comp (f := fun j : w.Slice => (w.row x j.1, j.2)) ?_
    (Set.mapsTo_univ ..)
  exact .pair (.inl (.pair (.const x) (.fst .id))) (.snd .id)

theorem Valid.cheap {w : Wiring t} (hw : w.Valid) : Price 0 (tabCard w.Slice) := by
  rw [tabCard_prod, tabCard_fin]
  dprice s.weight_pos [hw.scene.cheap]

structure Echo (k : b.Net) : Prop where
  dummy (x) : k.dummy (e.probe x) = (w.dummy x).push e.wave
  uniform :
    ∃ a : w.bin → K, ∀ x j, k.link (e.probe x) (w.lane e x j) = a j.1
  near (x j) : Price 0 (k.link (e.probe x) (w.lane e x j))
  remote (x l) : l ∉ Set.range (w.lane e x) → Price (s.fy 0.02) (k.link (e.probe x) l)
  lifts (p) : Lifts (k.link p)
  supported (p l) : b.lockTeam l ≠ .tanner → k.link p l = 0
  mass (p) : Price 0 (∫ᶻ l, |k.link p l| ∂tabZ b.Lock)
  close (p i) :
    Price (s.fy 0.01) ((b.probe p).vec i -
      ∫ᶻ l, k.link p l * (b.lock l).vec i ∂tabZ b.Lock)

def Service : Prop :=
  ∀ (F : w.Wave → Freq) (V : w.Wave → Voice) (B : Book)
    (e : InBook (w.record F V) B),
    w.shop.Meets F → B.Structural s → e.Respects → e.Full .tanner →
    B.Quarters ∧ ∃ k : B.Net, k.Valid s ∧ w.Echo e k

end Wiring

def Header.Serves (h : Header s) : Prop :=
  ∀ t : Ticket h, t.Valid → ∃ w : Wiring t, w.Valid ∧ w.Service

end Code
end

open Code ZoomCalc

variable [Request] [Design] [Forecast]

class CodeTheory : Prop where
  provision [Zoom] (s : Stage) :
    s.Valid → ∃ h : Header s, h.Valid ∧ h.Serves

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
