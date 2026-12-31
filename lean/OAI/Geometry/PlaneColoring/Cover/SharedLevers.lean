module

public import OAI.Geometry.PlaneColoring.Cover.KnotChains

/-!
# Shared levers

At either N or W ties the distinguished diagonal of the other end
is an interface edge at our end. Such an edge uniquely determines
the other end, if known.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {p q k : Palette}

theorem Ledge.unique [H.Good] (he : H.Ledge x k)
    (hy : H.Split y k p) (hz : H.Split z k q)
    (dy : dist y x = 1) (dz : dist z x = 1) : y = z := by
  obtain ⟨_,_,he,rfl⟩ := he
  exact (hy.blocker.opposite hy.eqK.le).unique dy he (hz.blocker.opposite hz.eqK.le) dz

variable [H.SignatureRules]

theorem Ledge.mix (he : H.Ledge x k) (hx : H.Crown x) :
    ∃ a ∈ H.narrow x, ∃ b ∈ H.wide x, k = {a,b} := by
  obtain ⟨a,b,he,rfl⟩ := he
  rcases hx.edge_iff_mixed.mp he with h|h
  · exact ⟨_,h.1,_,h.2,rfl⟩
  · exact ⟨_,h.1,_,h.2,Finset.pair_comm ..⟩

private theorem ledge_of_corners (hx : H.Crown x) (hc : k.card = 2)
    (hn : (k ∩ H.narrow x).card = 1) (hw : (k ∩ H.wide x).card = 1) :
    H.Ledge x k := by
  obtain ⟨_,ha⟩ := Finset.card_pos.mp (hn.ge.trans' (by decide))
  obtain ⟨_,hb⟩ := Finset.card_pos.mp (hw.ge.trans' (by decide))
  rw [Finset.mem_inter] at ha hb
  have e := hx.edge_iff_mixed.mpr (.inl ⟨ha.2,hb.2⟩)
  exact ⟨_,_,e,Palette.eq_pair hc ha.1 hb.1 e.ne⟩

theorem NTie.ledge [H.TieRules] (n : H.NTie x y) : H.Ledge x (H.narrow y) :=
  ledge_of_corners n.leftC n.rightC.narrow_card n.symm.n_meet n.symm.corner

theorem WTie.ledge [H.TieRules] (w : H.WTie x y) : H.Ledge x (H.wide y) :=
  ledge_of_corners w.leftC w.rightC.wide_card w.symm.corner w.symm.w_meet

variable [H.ArcRules]

omit [H.SignatureRules] in
theorem single_trace (a : H.Knot) (he : a.x = x)
    (hs : ¬ H.Double x) (n : H.NTie x y) : y ∈ a.trace := by
  subst x
  obtain ⟨l,b,e,rfl⟩ := n.exists_tip
  rw [show a = l from by_contradiction (fun ne => hs ⟨a,l,rfl,e,ne⟩)]
  exact l.arc.tip_mem _ _

end OAI.Geometry.PlaneColoring.Cover
