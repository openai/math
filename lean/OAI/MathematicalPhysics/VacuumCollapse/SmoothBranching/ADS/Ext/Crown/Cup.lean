module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.CrownAgency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Clock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterFree

/-!
# Broad terminal grammar

Here we justify `CupTheory`. For the given palette system we can
use the broad grammar of `K.DSL`: test widths in space and the
active affine frame. Use replacement charts so although we cover
the same moves, consecutive width losses can be charged at the
very fine conditioning fee.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Counter ZoomCalc

private theorem cooler [Zoom] {β ρ : Type}
    {p : Palette β ρ} {t : Toll} (h : t.Token p.rule) (h₀ : 0 ≤ p.band) :
    ∃ q, p.Replace q ∧ q.Quality t.charge t.η t.charge := by
  obtain ⟨g,r,w⟩ := h
  exact ⟨⟨p.band,g⟩, ⟨rfl, r.rule⟩, { w with band := h₀ }⟩

theorem cupTheory [ChartTheory] : CupTheory where
  cup := by
    intro _ _ _ _ p σ β ρ _ _ a h ha r w lo hi
    have toll := h.meter.ok.toll
    have aura := ha.relax a.relax
    have band := (a.terrain.relax a.relax).band toll
    choose q replace good using fun i => cooler (aura.token i) (band i).1
    have ready : Broad.Ready (r + a.t.η) a.t.charge a.t.η q := {
      nonneg := toll.η_pos.le
      le := toll.η_le
      budget := lo.trans (le_add_of_nonneg_right toll.η_pos.le)
      quality := good
      band i := (replace i).band.symm.le.trans ((band i).2.trans toll.wide_le)
    }
    -- The recreated ground theory sanctions the same moves.
    refine ⟨fun t _ => Broad (r+a.t.η) a.t.η q t, ?_⟩
    exact {
      ground := (Broad.theory ready h.down a.cap).of_replace replace
      width := by
        intro _ f _ hf b
        apply (hf.space b).mono'
        apply le_trans _ hi
        apply le_trans _ (add_le_add (le_refl r)
          (conditioning _ (h.meter.mass (N := a.cap) ⊤)))
        rw [Ticket.rate, toll.η]
        apply le_of_eq
        ring
      mem := by
        intro t n f hf
        apply ready.mem
        rwa [add_sub_cancel_right]
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Crown.cupTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
