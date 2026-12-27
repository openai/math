module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Canopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Grove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Packet pin invertibility

Invert arbitrary pin increases on active vertices. Rationally,
a leg makes a pin invertible at that axis. In the star case,
transfer this fact back from the root to any leaf: modulo
the edge, the leaf pin divides some root pin (edge-pin guard);
the fraction still acts on the packet slot, with unit numerator.
We only need the point-plot statement, so pin prices are free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace WX.Anchor

open Rect _root_.CategoryTheory CategoryTheory LegTwist

variable {τ υ ξ : ℕ}
variable {C : Context} {W : WX C} {i : W.α}
variable {D E : Backdrop C} {p q : Packet}
variable {ps qs : List (Cut W.T)} {x y : W.I}
variable {a b : Rect.Caps} {d e : W.T}

open QSlot

private theorem pin_to_pin (s : Seam) (r : Pole) (hs : s.Capped)
    (s0 : 0 ≤ s) (r0 : 0 ≤ r) (hr : r.IsPin) :
    ∃ u, 0 ≤ u ∧ u.IsPin ∧ costPin s r u := by
  obtain ⟨_,sl⟩ := (Rx.ofSeam s).level
  obtain ⟨_,rl⟩ := (Rx.ofX r).level
  obtain ⟨_,b⟩ := hs
  have g := (finiteCosts_pin s0 (fun x h => b _ h.ne')).guards
    (sl.mono le_sup_left) (rl.mono le_sup_right)
  exact ⟨_,g.nonneg,g.pin,(Seam.costPin_pole ..).mpr ⟨r0,hr,g⟩⟩

variable (h : W.Anchor i D τ p ps x)
include h

private theorem leaf_rule {y : W.I} (ny : y ≠ x)
    {s : Cut W.S} (hs : W.edgeRule s)
    (r : Cut W.P) (hr : (r.val i).IsPin) :
    ∃ u : Cut W.P, (u.val i).IsPin ∧
      FrameRule (seamCut y x s) (unaryCut y r) (unaryCut x u) := by
  obtain ⟨v,v0,t,c⟩ := pin_to_pin _ _ (Ctrl.Capped.eval hs i)
    (s.prop i) (r.prop i) hr
  refine ⟨⟨Ctrl.const _ v,fun _ => v0⟩, t, .costPin ny ?_⟩
  exact fun j => h.one.elim i j ▸ c

variable (w : W.α → Wrd W.I)

private theorem leg_unit {l : Cut W.L} (m : legCut y l ∈ ps)
    (r : Cut W.P) (hr : (r.val i).IsPin) :
    UnitCut (W.stage (.rat _) ps w) (pinCut y r) := by
  have u := W.unpinned_rat l r (fun j => h.one.elim i j ▸ hr)
    (Leg.priced_bounded h.bounded _ _)
  have unit := u.pin W.loose_rat (W.valid_singleton h.one w) y
  exact UnitCut.res unit (killed_of_subset _ (by simpa))

theorem canopy_unit (hy : y ∈ h.nodes) (r : Cut W.P) (hr : (r.val i).IsPin) :
    UnitCut (W.stage (.rat _) ps w) (pinCut y r) := by
  rcases h.canopy.path y hy with ⟨_,m⟩ | ⟨n,_,s,m⟩
  · exact h.leg_unit w m r hr
  obtain ⟨u,v,t⟩ := h.leaf_rule n s r hr
  apply (h.leg_unit w h.leg_mem u v).of_slides
  have c := (W.grove_edgeRules (.rat _) (W.valid_singleton h.one w)).credit t
  refine (c.slides (p := pinCut y r) ?_).descend ?_
  · exact (pinCut x u).property.trans_eq (sub_add_cancel _ (pinCut y r).val).symm
  exact killed_of_subset _ (fun _ hm => (List.mem_singleton.mp hm).symm ▸ m)


theorem canopy_iso (r : W.I → W.P) (r0 : 0 ≤ r)
    (hr : ∀ y, (r y i).IsPin) (off : ∀ y ∉ h.nodes, r y = 0)
    (eq : d + rectangle r = e) (le : d ≤ e) :
    IsIso ((Γ (W.stage (.rat _) ps w)).map (homOfLE le)) := by
  let f (y) : Cut W.T := pinCut y ⟨r y,r0 y⟩
  have u : UnitCut (W.stage (.rat _) ps w) (∑ y, f y) := by
    apply Finset.sum_induction f (UnitCut _) (fun _ _ => UnitCut.add) (.zero _)
    intro y _
    by_cases m : y ∈ h.nodes
    · exact h.canopy_unit w m _ (hr _)
    have z : f y = 0 := Subtype.ext (by
      change unary y (r y) = 0
      rw [off y m,_root_.map_zero])
    rw [z]
    exact .zero _
  refine (u.map (sections W.I _)).map_iso (homOfLE le) ?_
  change d + (∑ y, f y).val = e
  rw [show (∑ y, f y).val = ∑ y, (unary y (r y) : W.T)
    from map_sum Nonneg.coeAddMonoidHom f _]
  simp only [unary_eq_plain,← map_sum,Twist.sum_unary_eq]
  exact eq


variable {w}

theorem canopy_iso_deck (same : D.SameOff E p.face)
    (hd : W.Deck i D p a d) (he : W.Deck i E p b e)
    (w : W.α → Wrd W.I) (g : d ≤ e) :
    IsIso ((Γ (W.stage (.rat _) ps w)).map (homOfLE g)) := by
  have d₁ := h.deck_rectangle hd
  have e₁ := h.deck_rectangle he
  refine h.canopy_iso w (deckBase W i E p b - deckBase W i D p a) ?_ ?_ ?_ ?_ g
  · rw [d₁,e₁,rectangle_le_rectangle] at g
    exact sub_nonneg.mpr g
  · intro y z
    rw [Pi.sub_apply,Ctrl.sub_apply,deckBase_apply,deckBase_apply]
    by_cases hy : W.k i y = p.root
    · rw [hy,unitVec_same,unitVec_same]
      simpa using same.pin p.root z
    rw [unitVec_ne hy,unitVec_ne hy,add_zero,add_zero]
    exact same.pin _ z
  · intro y ny
    rw [Pi.sub_apply,sub_eq_zero]
    exact Ctrl.ext (funext fun j => by
      rw [h.deckBase_out E b ny,h.deckBase_out D a ny]
      exact (same.off _ (h.mem_nodes.not.mp ny)).symm)
  · rw [d₁,e₁,map_sub,add_sub_cancel]

end WX.Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
