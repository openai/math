module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.PerturbAPI

/-!
# Passing to lower regularity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {l k : ℕ∞ω}

lemma Cut.Regular.mono {c : Cut} (h : c.Regular k) (hl : l ≤ k) : c.Regular l where
  bounds := h.bounds
  seam_cd hn := (h.seam_cd hn).of_le hl
  edge_cd hn := (h.edge_cd hn).of_le hl

lemma Label.mono {K f} (h : Label k K f) (hl : l ≤ k) : Label l K f := by
  intro p hp
  obtain ⟨ht, hn, hc⟩ := h hp
  exact ⟨ht, hn, fun he => (hc he).of_le hl⟩

lemma Part.Ok.mono {b : Part} {v s} (h : b.Ok k v s) (hl : l ≤ k) : b.Ok l v s :=
  { h with
    label := h.label.mono hl
    chart := fun hp => ⟨(h.chart hp).1.of_le hl, (h.chart hp).2⟩ }

variable {b : Slab}

lemma Slab.Early.mono {r} (h : b.Early k r) (hl : l ≤ k) : b.Early l r :=
  { h with toOk := h.toOk.mono hl }

lemma Slab.Later.mono (h : b.Later k) (hl : l ≤ k) : b.Later l :=
  { h with toOk := h.toOk.mono hl, label_h := h.label_h.mono hl }

lemma Slab.Shape.mono {r sec} (h : b.Shape k r sec) (hl : l ≤ k) : b.Shape l r sec :=
  { h with cut := h.cut.mono hl, past := h.past.mono hl, late := h.late.mono hl }

lemma FutureVac.mono {G} (h : FutureVac k b G) (hl : l ≤ k) : FutureVac l b G where
  vacuum hp := (h.vacuum hp).mono fun _ hq => ⟨hq.1.of_le hl, hq.2⟩
  optical := h.optical

lemma Match.mono {ε g} (h : Match k ε b g) (hl : l ≤ k) : Match l ε b g :=
  { h with
    future := h.future.mono hl
    early := fun hp => (h.early hp).mono fun _ hq => ⟨hq.1.of_le hl, hq.2⟩ }

lemma OnCut.mono {c a} (h : OnCut k c a) (hl : l ≤ k) : OnCut l c a :=
  fun p hp => (h p hp).mono fun _ hq => hq.mono hl

lemma Sol.Good.mono {k l : ℕ} {row ε r f} {s : Sol} (h : s.Good k row ε r f) (hl : l ≤ k) :
    s.Good l row ε r f :=
  let h' : (l : ℕ∞ω) ≤ k := by exact_mod_cast hl
  { h with shape := h.shape.mono h', fits := h.fits.mono h', center := h.center.mono h' }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
