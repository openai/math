module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Backing
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sponsor
import OAI.NumberTheory.Langlands.BlochKato.SR.WordRack
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript

/-!
# Backed plans: full and pre-cooling
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen.Leased
variable (hl : T.Leased)
include hl

theorem pay (o i) : (T.view o i).PayLaw := by
  obtain ⟨_,_,h⟩ := hl
  exact (h.permit o i).toPayLaw

theorem pos (o i) : (T.view o i).remote.Positive (T.Y i) (T.refs o i) := by
  obtain ⟨_,_,h⟩ := hl
  exact (h.grant o i).positive

theorem axis (o i) : (T.view o i).AxisFresh := by
  obtain ⟨_,_,h⟩ := hl
  exact h.fresh o i

end Screen.Leased

namespace Render

variable {r : Render a} (h : r.A.Good) (hl : T.Leased) (hq : r.q.Safe)
include h hl hq

theorem sponsor (i) : Sponsor (r.E i) (r.full i) (r.plan i) where
  pay := hl.pay ..
  valid := valid h hq.valid i
  rig := rig_pos_tens (rig_pos_tens (hl.pos _ _) (rig_pos_zero _ _)) (rig_pos_zero _ _)
  rel := pad_rel_chime hq i
  axis b k p z := by
    change Tone.Chime _ (((r.pad i).axis b k).axis b p z)
    by_cases eq : p = r.A.p
    · subst p
      rw [pad_axis _ h.good]; exact plays_chime hq i h ..
    · rw [pad_away _ _ _ _ eq]; exact .zero

theorem transfer (i) : r.Transfer i where
  naked := (sponsor h hl hq i).naked
  shady s _ o hs := (sponsor h hl hq i).shady (r.rotated i) s _ o hs (r.rotated_rig i)
  zero := rig_pos_zero _
  tile := T.free_tile i
  stack ι _ := T.free_stack i ι
  reg := T.free_reg i a
  room := WordFree.prod (T.free_reg i a) (T.free_stack i _)

end Render

namespace Frost
variable {r : Render a} {i : T.I} (F : Frost T a i)

theorem plan_rel (r : Render a) (z) : (F.plan r).rel.rel z = 0 :=
  Script.see_zero ((T.surface i).readRel z)

theorem sponsor (h : r.A.Good) (hl : T.Leased) :
    Sponsor (r.E i) (F.slab r) (F.plan r) where
  pay := hl.pay ..
  valid := F.plan_valid r h
  rig := rig_pos_tens (rig_pos_tens (hl.pos _ _) (rig_pos_zero _ _)) (rig_pos_zero _ _)
  rel z := by rw [plan_rel]; exact .zero
  axis b k p z := by
    by_cases eq : p = r.A.p
    · subst p
      rw [starter_axis _ _ h.good]; exact F.bell r h ..
    · rw [starter_away _ _ _ _ eq]; exact .zero

end Frost
end OAI.NumberTheory.Langlands.BlochKato.SR
