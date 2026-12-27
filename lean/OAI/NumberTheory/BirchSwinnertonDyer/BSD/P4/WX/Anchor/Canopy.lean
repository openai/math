module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Locker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Grove

/-!
# The canopy of packet cuts

Orient the packet cuts as a forest: distinguish a leg mark at the
root. Every remaining vertex either has a leg mark of its own or
is child by an edge directed towards that same root. No edge/mark
is outside the packet vertex set. We record:

* regularity and integral concentration by quiet-spectator bounds;
* leg or child classification for transferring pin invertibility;
* away from participating vertices, the backdrop width suffices.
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

structure Canopy (ps : List (Cut W.T)) (x : W.I) (S : Finset W.I) : Prop where
  tree : ∃ vs, W.Rooted true ps vs ∧ ∀ y, y ∈ vs ↔ y ∈ S
  away (y : W.I) (hy : y ∉ S) : Away ps y
  path (y : W.I) (hy : y ∈ S) : (∃ l, legCut y l ∈ ps) ∨
    (y ≠ x ∧ ∃ s, W.edgeRule s ∧ edgeCut y x s ∈ ps)

lemma Canopy.perm {S} (c : Canopy ps x S) (e : ps.Perm qs) :
    Canopy qs x S := by
  obtain ⟨⟨vs,⟨_,t⟩,m⟩,a,k⟩ := c
  obtain ⟨ws,p,u⟩ := t.perm e
  refine ⟨⟨ws,u.rooted, fun y => p.symm.mem_iff.trans (m y)⟩, ?_, ?_⟩
  · exact fun _ hy _ h => a _ hy _ (e.mem_iff.mpr h)
  intro y hy
  simpa only [e.mem_iff] using k y hy

private lemma canopy_teeth (A : Plate) (h : W.Anchor i D τ (.cell A) ps x) :
    Canopy (h.nodes.toList.map h.tooth) x h.nodes := by
  refine ⟨⟨h.nodes.toList, ⟨fun _ => 0,h.nodes.nodup_toList, ?_⟩, by simp⟩, ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun _ _ => .mark (.leg _ rfl)
  · intro y hy c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    have n : y ≠ z := (ne_of_mem_of_not_mem (Finset.mem_toList.mp hz) hy).symm
    exact fun l => n (live_oneLeg _ _ l)
  · intro y hy
    have : h.tooth y ∈ h.nodes.toList.map h.tooth :=
      List.mem_map.mpr ⟨_,Finset.mem_toList.mpr hy,rfl⟩
    exact .inl ⟨_,this⟩

theorem canopy (h : W.Anchor i D τ p ps x) : Canopy ps x h.nodes := by
  cases p with
  | cell A =>
    apply (canopy_teeth A h).perm
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe]
    simpa using h.teeth
  | step s I =>
    have := h.one
    obtain ⟨r,L⟩ := (Covers.legLays (s := s) h.covers 1)
    obtain rfl := h.root_eq (L.legging i τ I)
    apply Canopy.perm _ (L.pants_perm I h)
    have e (y) : y ∈ h.nodes ↔ y = r.root ∨ y ∈ r.leaves :=
      h.mem_nodes.trans (L.mem_face i y)
    refine ⟨⟨_,L.root_mark_rooted (.leg _ rfl),
      fun y => List.mem_cons.trans (e y).symm⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨n,m⟩ := not_or.mp ((e y).not.mp hy)
      refine Away.legCut ?_ n _
      intro c hc
      obtain ⟨a,ha,rfl⟩ := L.mem_ps.mp hc
      exact fun t => (live_pair _ _ _ t).elim
        ((ne_of_mem_of_not_mem ha m).symm) n
    · intro y hy
      rcases (e y).mp hy with rfl|m
      · exact .inl ⟨_,(L.legging i τ I).leg_mem⟩
      · have v : L.cut y ∈ L.pants τ I := List.mem_cons_of_mem _ (L.cut_mem m)
        exact .inr ⟨r.ne_root m,_,Ctrl.Capped.of_edge (L.short y),v⟩

variable (h : W.Anchor i D τ p ps x)
include h

theorem forest_canopy : W.Forest true ps :=
  h.canopy.tree.choose_spec.1.forest

omit h in
def deckBase (W : WX C) (i : W.α) (D : Backdrop C) (p : Packet)
    (a : Rect.Caps) (y : W.I) : W.P :=
  Ctrl.const _ ((D.base + unitVec p.root (Pole.uniform a)) (W.k i y))

omit h in
theorem deckBase_apply (W : WX C) (i : W.α) (D : Backdrop C) (p : Packet)
    (a : Rect.Caps) (y : W.I) (j) :
    deckBase W i D p a y j = D.base (W.k i y) +
      unitVec p.root (Pole.uniform a) (W.k i y) := rfl

theorem deck_rectangle (hd : W.Deck i E p a d) :
    d = rectangle (deckBase W i E p a) := by
  have t := ((stamp_eq_iff ..).mp hd).1
  have r : E.rect + p.pole a =
      rectangle (E.base + unitVec p.root (Pole.uniform a)) := by rw [map_add]; rfl
  rw [r,restrict_rectangle] at t
  apply LegTwist.ext_eval
  intro j; rw [h.one.elim j i,t,eval_rectangle]; rfl

theorem deckBase_out (E : Backdrop C) (a : Rect.Caps) (hy : y ∉ h.nodes) (j) :
    deckBase W i E p a y j = E.base (W.k i y) := by
  rw [deckBase_apply,unitVec_ne _,add_zero]
  intro e; apply hy
  rw [h.mem_nodes,e]
  exact p.root_mem


variable {w : W.α → Wrd W.I}

theorem quiet (hd : W.Deck i D p a d)
    (hw : ∀ j, (w j).axes ⊆ h.nodes) (hy : y ∉ h.nodes) :
    ((W.shelf ps w).box d).Quiet y := by
  rw [h.deck_rectangle hd]
  apply Box.quiet_rectangle _ _ (h.canopy.away y hy)
  intro j
  change (w j).margin _ y ≤ (deckBase W i D p a y j).width
  rw [WW.margin_of_notMem _ _ _ (fun h => hy (hw _ h)), h.deckBase_out D a hy]
  exact D.nonneg _

theorem canopy_sound (hd : W.Deck i D p a d)
    (hw : ∀ j, (w j).axes ⊆ h.nodes) (z : W.L) :
    ((W.shelf ps w).box (d + oneLeg x z)).Sound := by
  obtain ⟨_,f,m⟩ := h.canopy.tree
  apply (W.loose_bounded _ h.bounded).soundG_quiet (W.valid_singleton h.one _) f
  intro y hy
  have n := (m y).not.mp hy
  apply (h.quiet hd hw n).shift
  intro l; apply n
  rw [show y = x from live_oneLeg _ _ l]
  exact h.root_nodes

theorem canopy_one (hd : W.Deck i D p a d) :
    ((W.shelf ps 1).box d).Sound := by
  simpa only [map_zero,add_zero] using h.canopy_sound (w := 1) hd (by simp) 0

theorem canopy_extra (hd : W.Deck i D p a d) (z : W.L) (Y : Primary) (c : ℝ) :
    ((W.shelf ps (W.voice Y x c)).box (d + oneLeg x z)).Sound :=
  h.canopy_sound hd (by simp [voice,h.root_nodes]) z

end WX.Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
