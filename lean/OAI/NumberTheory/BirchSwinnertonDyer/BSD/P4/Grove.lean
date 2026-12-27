module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bank

/-!
# Forests on a pose

Layout spokes with an optional mark anywhere. Forest witnesses,
regularity, and pair rule.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace NodePose

variable {I A : Type} {M : I → A → Prop} {E : I → I → A → Prop} {f : I → A}
variable (p : NodePose I)

lemma rooted (h : ∀ a ∈ p.leaves, E a p.root (f a)) :
    Rooted M E (p.nodes.map f) p.nodes := by
  classical
  refine ⟨fun i => if i = p.root then 0 else 1,p.nodup_nodes,?_⟩
  have a (i) (hi : i ∈ p.nodes) :
      ArrowOK M E (fun i => if i = p.root then 0 else 1) i (f i) :=
    .edge p.root (by simp [p.ne_root hi]) (h i hi)
  simpa using a

lemma root_mark_rooted (h : ∀ a ∈ p.leaves, E a p.root (f a)) {c} (m : M p.root c) :
    Rooted M E (c :: p.nodes.map f) (p.root :: p.nodes) := by
  obtain ⟨_,o⟩ := p.rooted (M := M) h
  exact ⟨_,.cons (.mark m) p.root_notMem_nodes o⟩

lemma mark_rooted [DecidableEq I]
    (h : ∀ a ∈ p.leaves, E a p.root (f a) ∧ E p.root a (f a)) {c i} (m : M i c) :
    Rooted M E (c :: p.nodes.map f) (i :: p.nodes.map (Equiv.swap i p.root)) := by
  let s := Equiv.swap i p.root
  refine ⟨fun a => if a = i then 0 else if a = p.root then 1 else 2,
    .cons (.mark m) ?_ (.of_map _ _ _ (p.nodup_nodes.map s.injective) ?_)⟩
  · rintro hm
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hm
    exact p.ne_root ha (s.injective (e.trans (Equiv.swap_apply_right ..).symm))
  · intro a ha
    specialize h a ha
    have ne := p.ne_root ha
    by_cases e : a = i
    · subst a
      rw [Equiv.swap_apply_left]
      exact .edge i (by simp [Ne.symm ne]) h.2
    · rw [Equiv.swap_apply_of_ne_of_ne e ne]
      exact .edge p.root (by simp [e,ne]; split <;> decide) h.1

end NodePose

namespace WX

open _root_.CategoryTheory CategoryTheory LegTwist
variable {C : Context} {W : WX C} {p : W.Pose} {X : W.α → Ribbon}
variable {w : W.α → Wrd W.I}

namespace Pose.Lays
variable (hx : p.Lays X)

lemma short (a : W.I) : Seam.Short W.b.u (hx.seam a) :=
  (hx.geo.edge _).short

lemma cut_edges (a : W.I) :
    Edge W.edgeRule a p.root (hx.cut a) ∧ Edge W.edgeRule p.root a (hx.cut a) := by
  constructor
  · exact .seam _ (Ctrl.Capped.of_edge (hx.short a))
  rw [cut,← edgeCut_rev]
  exact .seam _ (Ctrl.Capped.of_edge (hx.short a).rev)

lemma rooted (b) :
    W.Rooted b hx.box.ps p.nodes :=
  p.rooted fun _ _ => (hx.cut_edges _).1

lemma root_mark_rooted {b c} (m : Mark b p.root c) :
    W.Rooted b (c :: hx.box.ps) (p.root :: p.nodes) :=
  p.root_mark_rooted (fun _ _ => (hx.cut_edges _).1) m

lemma mark_rooted {b c i} (m : Mark b i c) :
    W.Rooted b (c :: hx.box.ps) (i :: p.nodes.map (Equiv.swap i p.root)) :=
  p.mark_rooted (fun _ _ => hx.cut_edges _) m

lemma grove_spokes (hw : W.Valid w) : W.station.Slot hx.box.ps w :=
  (W.loose_ord _).slot hw (hx.rooted _).forest

lemma grove_pinCut (hw : W.Valid w) (i : W.I) (c : Cut W.P) :
    W.station.Slot (pinCut i c :: hx.box.ps) w :=
  (W.loose_ord _).slot hw (hx.mark_rooted (.pin c)).forest

end Pose.Lays

theorem grove_edgeRules (W : WX C) (g) {w} (hw : W.Valid w) :
    W.EdgeRules (W.XG g w) := by
  have sf := (W.frameG g hw).sliced
  have sh := (W.isPMatG g hw).toIsSheaf
  intro p q k t
  have hr := sh.regular (sf.clean_guard t)
  exact ⟨hr, sh.killed_qslot hr (sf.guarded t).2⟩

variable {u : W.α → Spoke}

lemma gate_forest_mark (hu : Spoke.Ctrl W.b.u u) (i j) {b c k}
    (m : Mark b k c) :
    W.Forest b (c :: (hu.gate i j).cuts W.dial) := by
  by_cases e : i = j
  · subst j
    rw [hu.gate_same]
    exact ⟨[k],fun _ => 0,.cons (.mark m) (by simp) .nil⟩
  rw [hu.gate_move e]
  let p : W.Pose := ⟨j,[i],by simp [Ne.symm e]⟩
  apply (p.mark_rooted (E := Edge W.edgeRule)
    (f := fun _ => edgeCut i j hu.seamCut) ?_ m).forest
  rintro a ha
  have e' := List.mem_singleton.mp (show a ∈ [i] from ha)
  subst a
  refine ⟨.seam _ (Ctrl.Capped.of_edge hu.short),?_⟩
  rw [← edgeCut_rev]
  exact .seam _ (Ctrl.Capped.of_edge hu.short.rev)

lemma grove_gate_pinCut (hu : Spoke.Ctrl W.b.u u) (hw : W.Valid w) (i j k) (c : Cut W.P) :
    W.station.Slot (pinCut k c :: (hu.gate i j).cuts W.dial) w :=
  (W.loose_ord _).slot hw (gate_forest_mark hu i j (.pin c))

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
