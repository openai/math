module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Desk

/-!
# Turns at a pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C}

/-- Unary at a fixed pole. -/
abbrev monoCut (i : W.I) (q : Cut Pole) : Cut W.T :=
  LegTwist.pinCut i ⟨Ctrl.const _ q.val, fun _ => q.2⟩

namespace Msg

variable (m : Msg) (i : W.I)

abbrev depthCut (s : Cut ℝ) := WKey.duration (.finite m.p) s

lemma q_mono : Monotone (m.q W i) := by
  intro a b h
  change (m.q W i a).val ≤ _
  simp only [q,LegTwist.coe_pinCut,LegTwist.unary_le_unary]
  exact fun _ => smul_le_smul_of_nonneg_right h (Pole.atBase_nonneg _)

lemma q_add (a b) : m.q W i (a+b) = m.q W i a + m.q W i b := by
  apply Subtype.ext; simp [q]
  rw [← map_add, ← map_add, ← add_smul]; rfl

lemma shorten [Subsingleton W.α] {a b} (l : a ≤ b) :
    (m.line i b).Edge (m.line i a) :=
  W.station.restr_of_le (by
    intro p hp; cases List.mem_singleton.mp hp; exact ⟨_,List.mem_singleton_self _,m.q_mono i l⟩)

end Msg

lemma Sheet.Turn.fresh {p : Sheet W} {t u} (h : p.Turn t p u)
    (i : W.I) {a b : Cut Pole} (k : apart a.val b.val) (m : monoCut i a ∈ p.ps)
    (e : t + (monoCut i b).val = u) (x : Wrd W.I) :
    IsIso (h.ink x) := by
  obtain rfl : t = u - _ := eq_sub_iff_add_eq.mpr e
  have ha : SlotAcyclic (RΓ (W.station.X fun _ => x)) [monoCut i a,monoCut i b] :=
    (W.frameG (.clear _) (p.solid x).valid).sliced.cr i (fun _ => k)
  have z := (p.solid x).reg.iso_of_mem
    (W.station.scan (p.solid x).valid).pm.toIsSheaf m ha u
  have : IsIso (h.step x).hom := by
    rw [QSlot.Step.hom_eq_map]
    exact z
  exact inferInstanceAs (IsIso ((sections _ _).map (h.step x).hom))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
