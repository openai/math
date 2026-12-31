module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.CrownAgency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.TapeTheory

/-!
# Wearing a sleeve in the crown

When the crown already has a broad porch (terminal grammar, bounded in
width), we can get new terminal grammars by imposing a qualitative
test (a tape) on top. This doesn't require the tape itself to guarantee
width or even closure under differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Agency

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]
variable {σ β ρ B : Type} {p : Plan}

abbrev sleeve (a : Agency p σ β ρ) (G : a.Root) (P : D.Tape σ β ρ) : a.Root :=
  fun t d f => G t d f ∧ P d f

def Wears (a : Agency p σ β ρ) (run : D.Track B) (π : β × (ρ → K) → B) : Prop :=
  ∀ c (m : DSL.Move), m.Legal (a.palette c).band →
    ∃ E ∈ run.move, (a.palette c).act m = D.Track.echo π E

variable [Finite ρ] {a : Agency p σ β ρ} {G : a.Root} {P : D.Tape σ β ρ}
variable {run : D.Track B} {π : β × (ρ → K) → B}

variable [D.TapeTheory]

theorem Porch.sleeve {w : ℝ} (h : a.Porch G w)
    (hs : run.Sound π a.D P) (hw : a.Wears run π) :
    a.Porch (a.sleeve G P) w where
  width hd hf := h.width hd hf.1
  ground := {
    alg t := {
      down := hs.down
      stable hd := ((h.ground.alg t).stable hd).and (hs.stable hd)
      one := ⟨(h.ground.alg t).one, hs.one⟩
      mul hd hf hg := ⟨(h.ground.alg t).mul hd hf.1 hg.1, hs.mul hd hf.2 hg.2⟩ }
    dx hd hf i := ⟨h.ground.dx hd hf.1 i, by
      have width := h.width hd (h.ground.mono le_top hd hf.1)
      exact hs.dx hd hf.2 width i⟩
    mono le hd hf := ⟨h.ground.mono le hd hf.1, hf.2⟩
    edge hi leg hd hf := ⟨h.ground.edge hi leg hd hf.1, by
      obtain ⟨_,he,eq⟩ := hw _ _ leg
      rw [eq]
      exact hs.echo he hd hf.2⟩ }

theorem Terminal.sleeve (h : a.Terminal G)
    (hs : run.Sound π a.D P) (hw : a.Wears run π) :
    a.Terminal (a.sleeve G P) where
  ground := (h.porch.sleeve hs hw).ground
  width hd hf := h.width hd hf.1
  pen i _ hd _ hf := by
    rcases hf with ⟨_,hx,rfl⟩
    exact h.pen i hd ⟨_,hx.1,rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Agency
