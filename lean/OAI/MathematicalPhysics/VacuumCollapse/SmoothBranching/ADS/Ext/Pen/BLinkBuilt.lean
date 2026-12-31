module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotTheory

/-!
# A snapshot with geometry

Companion vocabulary to `Kit`. When carrying out local calculations,
it can help to name a gear, fixing various price parameters as
well as the band sets for the apertures. The predicate here
then gives easy access to geometry APIs.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom] {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

/-- `Ready` at a particular gear. -/
def Snap.Built (k : Key) (r : Stave.Gear) (p : Snap s K) : Prop :=
  ∃ (ρ : Type) (_ : Finite ρ) (m : Mill s K)
    (P : (ρ → K) → Snap s K) (mast : (ρ → K) → Mast) (v : ρ → K),
    Prepared k r m P mast ∧ p = P v

theorem Prepared.built {ρ : Type} [Finite ρ] {m}
    {P : (ρ → K) → Snap s K} {mast}
    (h : Prepared k r m P mast) (v) : (P v).Built k r :=
  ⟨ρ, inferInstance, _, _, _, v, h, rfl⟩

theorem Prepared.spotFamily [SpotTheory] {ρ : Type} [Finite ρ] {m}
    {P : (ρ → K) → Snap s K} {mast}
    (h : Prepared k r m P mast) :
    Snap.SpotFamily k r P :=
  SpotTheory.family h.aligned.badged h.mill h.good.stave

theorem Snap.Ready.built (h : p.Ready k) : ∃ r, p.Built k r := by
  obtain ⟨_, _, _, _, _, _, v, h, rfl⟩ := h
  exact ⟨_, h.built v⟩

namespace Snap.Built

theorem free (h : p.Built k r) : p.free.Built k r := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact h.free.built v

theorem ready (h : p.Built k r) : p.Ready k := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact h.ready v

theorem aligned (h : p.Built k r) : Aligned k r p.mill := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact h.at v

theorem valid (h : p.Built k r) : r.Valid := h.aligned.valid

theorem fine (h : p.Built k r) : p.mill.Fine k := h.aligned.fine

theorem badged (h : p.Built k r) : p.mill.Badged k r := h.aligned.badged

theorem legal (h : p.Built k r) : p.stave.Legal r p.nom := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact h.good.stave.legal v

theorem mast (h : p.Built k r) : ∃ m : Mast, m.Legal r p.stave := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact ⟨_, h.good.mast.legal v⟩

theorem rich [Stave.Theory] (h : p.Built k r) : p.stave.Rich r p.nom := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact h.good.stave.rich v

theorem pen [Stave.Theory] (h : p.Built k r) (e) : (p.wing e).Rich r p.nom :=
  h.rich.pen e

theorem spotAPI [SpotTheory] (h : p.Built k r) : p.SpotAPI k r := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  exact h.spotFamily.at_snap v

end Snap.Built

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
