module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.RunsBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Path transport, and the section cut

On a face orthogonal for the pairing, with a critical completion, one has
**transport** from that critical point to other completing points, by
inverting critical evaluation.

From the anchor to any point there is a two-step **path**, in either of two
orders: transport in one kind and then in the other.

We characterize the section cut in the anchor as those elements for which
the two orders agree, for every target point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G H P Q : Face} {A B : HMat ℕ} {c d : Bool}

/-! ## Path geometry -/

namespace Couple.Slot

/-- A critical point at an orthogonal face, as source for transport. -/
structure Port (L : Slot k) (F P : Face) (A : HMat ℕ) : Prop where
  valid : L.shape.Valid false A
  ortho : F.Ortho L.pair
  crit : L.shape.Critical F P A

theorem Port.point (p : L.Port F P A) : L.shape.Point P := p.crit.point

theorem Port.refines (p : L.Port F P A) : P.Refines F := p.crit.refines

theorem Port.face (p : L.Port F P A) : L.shape.IsFace F := p.crit.face

/-- A transport leg with point as target. -/
structure Ride (L : Slot k) (F P Q : Face) (A : HMat ℕ) : Prop extends L.Port F P A where
  target : L.shape.Point Q
  refines' : Q.Refines F

theorem Port.loop (p : L.Port F P A) : L.Ride F P P A :=
  ⟨p,p.point,p.refines⟩

theorem Port.refl [HMat.RegionTheory] (hp : L.shape.Point P) (ha : L.shape.Valid false A) :
    L.Port P P A :=
  ⟨ha,hp.node.ortho L.pairing,hp.critical ha⟩

theorem Port.add (p : L.Port F P A) (q : R.Port G Q B) (ha : L.shape.Apart R.shape) :
    (L+R).Port (F ∪ G) (P ∪ Q) (A+B) :=
  ⟨p.valid.add_add q.valid, (ha.face p.face q.face).ortho_union p.ortho q.ortho,
    ha.critical p.crit q.crit⟩

theorem Ride.add {P' Q'} (p : L.Ride F P P' A) (q : R.Ride G Q Q' B)
    (ha : L.shape.Apart R.shape) :
    (L+R).Ride (F ∪ G) (P ∪ Q) (P' ∪ Q') (A+B) :=
  ⟨p.toPort.add q.toPort ha, ha.point p.target q.target, p.refines'.union q.refines'⟩

def axis (L : Slot k) (c : Bool) : Face := k.facePart c L.anchor

def via (L : Slot k) (c : Bool) (F : Face) : Face := k.facePart c F ∪ L.axis (!c)

theorem axis_add (L R : Slot k) (c : Bool) :
    (L+R).axis c = L.axis c ∪ R.axis c :=
  k.facePart_union ..

theorem via_add (L R : Slot k) (c : Bool) (F G : Face) :
    (L+R).via c (F ∪ G) = L.via c F ∪ R.via c G := by
  unfold via
  rw [axis_add, k.facePart_union, Finset.union_union_union_comm]

theorem via_anchor (L : Slot k) (c : Bool) : L.via c L.anchor = L.anchor :=
  k.facePart_union_facePart ..

theorem via_refines (L : Slot k) (c : Bool) (h : G.Refines F) :
    (L.via c G).Refines (L.via c F) :=
  (k.facePart_refines c h).union (.refl _)

namespace Independent
variable (h : L.Independent)
include h

theorem axis_point (c : Bool) : (L.shape.part c).Point (L.axis c) :=
  h.point.part c

theorem axis_critical (c : Bool) :
    (L.shape.part c).Critical ∅ (L.axis c) (L.shape.part c).I := by
  simpa only [axis, k.facePart_empty, Shape.I_part, width] using h.critical.part c

theorem axis_port (c : Bool) : L.Port (L.axis c) L.anchor L.width :=
  ⟨L.valid_width, L.pairing.ortho_part (h.axis_point c),
    h.critical.mono (Finset.empty_subset _) (k.facePart_subset ..)⟩

theorem leg₁ (hf : (L.shape.part c).Point (k.facePart c F)) :
    L.Ride (L.axis (!c)) L.anchor (L.via c F) L.width :=
  ⟨h.axis_port _, hf.parts (h.axis_point _), .of_subset Finset.subset_union_right⟩

variable [HMat.RegionTheory]

/-- Fix the first-kind bar at a point; the first-kind width can vary. -/
theorem bar_port (hf : (L.shape.part c).Point F) (ha : (L.shape.part c).Valid false A) :
    L.Port F (F ∪ L.axis (!c)) (A + (L.shape.part (!c)).I) :=
  ⟨ha.add_parts ((L.shape.part _).valid_self _), L.pairing.ortho_part hf, by
    simpa only [Finset.union_empty] using (hf.critical ha).parts (h.axis_critical _)⟩

theorem via_port (hf : (L.shape.part c).Point (k.facePart c F)) :
    L.Port (k.facePart c F) (L.via c F) L.width := by
  have := h.bar_port hf ((L.shape.part _).valid_self _)
  rwa [← Shape.I_add, Shape.part_add_part_not] at this

theorem leg₂ (c : Bool) (hf : L.shape.Point F) :
    L.Ride (k.facePart c F) (L.via c F) F L.width :=
  ⟨h.via_port (hf.part _), hf, .of_subset (k.facePart_subset ..)⟩

end Independent

end Couple.Slot

namespace Grid

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ}

/-- Transport on an orthogonal face. -/
def trip (W : Grid T C) (L : Slot k) (F P Q : Face) (A : HMat ℕ) : C.Arr :=
  (W.sections L.shape).res F Q A ⊚ ((W.sections L.shape).res F P A).inv

/-- Two-leg path from anchor to a point, changing kind c first. We can more
generally end at a node, if its c part is a point. -/
def path (W : Grid T C) (L : Slot k) (c : Bool) (Q : Face) : C.Arr :=
  W.trip L (k.facePart c Q) (L.via c Q) Q L.width ⊚
    W.trip L (L.axis (!c)) L.anchor (L.via c Q) L.width

/-- Runs without cofinality or positivity. -/
structure Barred [C.Length] [C.Linear KB] (W : Grid T C) (L : Slot k) : Prop extends
    W.IsGrid L.shape false (W.massAt L) where
  ind : L.Independent
  full {F : Face} : L.shape.IsFace F → F.Ortho L.pair → W.Full L.shape false (W.massAt L) F

theorem Sound.bar [C.Length] [C.Linear KB] (g : W.Sound L) : W.Barred L :=
  ⟨g.toIsGrid,g.ind,g.full⟩

local notation "V" => W.sections L.shape

variable [Ambient C] [T.Laws] [SectionsTheory]

/-! ## Evaluation -/

theorem IsGrid.res_node {s : Shape k} {rw} (g : W.IsGrid s rw m)
    (hf : s.IsFace F) (hp : s.Node P) (r : P.Refines F) (ha : s.Valid rw A) :
    (W.sections s).res F P A :ₒ (W.sections s).X F A ⟶ W.X P A := by
  rw [← W.sections_X hp]
  exact g.sections_regular.res_on hf hp.face r ha

namespace IsGrid

variable {rw : Bool} (g : W.IsGrid L.shape rw m) (i : L.Independent)
include g i

theorem eval_on :
    W.evalAt L :ₒ (V).X ∅ L.width ⟶ W.anchorOb L :=
  g.res_node L.shape.face_empty i.node (Face.refines_empty _) (L.valid_width.ofRat rw)

theorem eval_mono : (W.evalAt L).Mono :=
  g.res_mono i.critical.large (L.valid_width.ofRat rw)

theorem cut_le : W.sectionCut L ≤ (W.anchorOb L).full := by
  rw [← (g.eval_on i).tgt]
  exact Arr.im_le_full _

theorem cut_len : len (W.sectionCut L) = W.vol L.shape ∅ L.width := by
  change len (W.evalAt L) = _
  rw [vol, (g.eval_mono i).len_eq, (g.eval_on i).src]

theorem vol_le_mass : W.vol L.shape ∅ L.width ≤ W.massAt L := by
  rw [← g.cut_len i]
  exact len_mono (g.cut_le i)

theorem dens_le : W.dens L ≤ 1 :=
  div_le_one_of_le₀ (g.vol_le_mass i) (W.massAt_nonneg L)

theorem dens_mul : W.dens L * W.massAt L = W.vol L.shape ∅ L.width := by
  rcases (W.massAt_nonneg L).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact le_antisymm (W.vol_nonneg ..) ((g.vol_le_mass i).trans h.ge)
  · exact div_mul_cancel₀ _ h.ne'

end IsGrid

namespace Barred

variable (g : W.Barred L)
include g

/-! ## Transport -/

theorem port_on (p : L.Port F P A) :
    (V).res F P A :ₒ (V).X F A ⟶ W.X P A :=
  g.res_node p.face p.point.node p.refines p.valid

theorem trip_src (p : L.Port F P A) (Q) :
    (W.trip L F P Q A).src = W.X P A := by
  rw [trip, Arr.src_comp, Arr.src_inv, (g.port_on p).tgt]

theorem trip_on_node (p : L.Port F P A) (hq : L.shape.Node Q) (rq : Q.Refines F) :
    W.trip L F P Q A :ₒ W.X P A ⟶ W.X Q A :=
  ⟨g.trip_src p _, (g.res_node p.face hq rq p.valid).tgt⟩

theorem trip_on (p : L.Ride F P Q A) :
    W.trip L F P Q A :ₒ W.X P A ⟶ W.X Q A :=
  g.trip_on_node p.toPort p.target.node p.refines'

variable [HMat.RegionTheory]

theorem port_iso (p : L.Port F P A) : ((V).res F P A).Iso :=
  g.res_iso (g.full p.face p.ortho) p.crit p.valid

theorem trip_loop (p : L.Port F P A) : W.trip L F P P A = (W.X P A).id := by
  rw [trip, (g.port_iso p).comp_inv, (g.port_on p).tgt]

theorem trip_port (p : L.Port F P A) (hq : L.shape.IsFace Q) (rq : Q.Refines F) :
    W.trip L F P Q A ⊚ (V).res F P A = (V).res F Q A := by
  rw [trip, Arr.comp_assoc, (g.port_iso p).inv_comp, (g.port_on p).src,
    Arr.comp_id (g.sections_regular.res_on p.face hq rq p.valid).src]

theorem trip_res (p : L.Port F P A) (hq : L.shape.IsFace Q) (rq : Q.Refines F)
    (hh : L.shape.IsFace H) (r : F.Refines H) :
    W.trip L F P Q A ⊚ (V).res H P A = (V).res H Q A := by
  rw [← g.sections_regular.res_trans hh p.face p.point.face r p.refines p.valid,
    ← Arr.comp_assoc, g.trip_port p hq rq, g.sections_regular.res_trans hh p.face hq r rq p.valid]

theorem port_test (p : L.Port F P A) {u v : C.Arr}
    (hu : u.src = W.X P A) (hv : v.src = W.X P A)
    (eq : u ⊚ (V).res F P A = v ⊚ (V).res F P A) :
    u = v :=
  (g.port_iso p).epi.cancel ((g.port_on p).tgt.trans hu.symm)
    ((g.port_on p).tgt.trans hv.symm) eq

/-- Transport respects refinement. -/
theorem res_trip {P' Q'} (p : L.Port F P A) (hq : L.shape.Node Q) (rq : Q.Refines F)
    (p' : L.Port G P' A) (hq' : L.shape.Node Q') (rq' : Q'.Refines G)
    (r : G.Refines F) (r₁ : P'.Refines P) (r₂ : Q'.Refines Q) :
    W.res Q Q' A ⊚ W.trip L F P Q A = W.trip L G P' Q' A ⊚ W.res P P' A := by
  refine g.port_test p (g.trip_src p Q)
    (g.res_on p.point.node p'.point.node r₁ p.valid).src ?_
  have lim := g.isLimit p.face p.valid
  rw [Arr.comp_assoc, g.trip_port p hq.face rq, lim.res ⟨hq,rq⟩ ⟨hq',rq'.trans r⟩ r₂,
    Arr.comp_assoc, lim.res ⟨p.point.node,p.refines⟩ ⟨p'.point.node,p'.refines.trans r⟩ r₁,
    g.trip_res p' hq'.face rq' p.face r]

/-! ## Paths -/

theorem path_on_node (hf : L.shape.Node F)
    (hc : (L.shape.part c).Point (k.facePart c F)) :
    W.path L c F :ₒ W.anchorOb L ⟶ W.X F L.width :=
  (g.trip_on_node (g.ind.via_port hc) hf (.of_subset (k.facePart_subset ..))).comp
    (g.trip_on (g.ind.leg₁ hc))

theorem path_on (c) (hf : L.shape.Point F) :
    W.path L c F :ₒ W.anchorOb L ⟶ W.X F L.width :=
  g.path_on_node hf.node (hf.part c)

theorem path_eval (c) (hf : L.shape.Point F) :
    W.path L c F ⊚ W.evalAt L = (V).res ∅ F L.width := by
  have p := g.ind.leg₁ (hf.part c)
  have q := g.ind.leg₂ c hf
  rw [path, evalAt, Arr.comp_assoc,
    g.trip_res p.toPort p.target.face p.refines' L.shape.face_empty (Face.refines_empty _),
    g.trip_res q.toPort q.target.face q.refines' L.shape.face_empty (Face.refines_empty _)]

theorem path_anchor (c) : W.path L c L.anchor = (W.anchorOb L).id := by
  rw [path, L.via_anchor, g.trip_loop (g.ind.axis_port _)]
  change W.trip L (L.axis c) L.anchor L.anchor L.width ⊚ _ = _
  rw [g.trip_loop (g.ind.axis_port _)]
  exact Arr.comp_id rfl

theorem res_path (hf : L.shape.Node F) (hg : L.shape.Node G) (r : G.Refines F)
    (hc : (L.shape.part c).Point (k.facePart c F)) :
    W.res F G L.width ⊚ W.path L c F = W.path L c G := by
  have r' := k.facePart_refines c r
  have hc' := hc.of_refines (hg.face.part c) r'
  have p := g.ind.leg₁ hc
  have p' := g.ind.leg₁ hc'
  have v := L.via_refines c r
  rw [path, path, ← Arr.comp_assoc,
    g.res_trip (g.ind.via_port hc) hf (.of_subset (k.facePart_subset ..))
      (g.ind.via_port hc') hg (.of_subset (k.facePart_subset ..)) r' v r,
    Arr.comp_assoc,
    g.res_trip p.toPort p.target.node p.refines' p'.toPort p'.target.node p'.refines'
      (.refl _) (.refl _) v,
    g.res_self g.ind.node L.valid_width,
    Arr.comp_id (g.trip_on p').src]

theorem path_agree (hx : x ∈ W.sectionCut L) (hf : L.shape.Point F) (c d) :
    W.path L c F x = W.path L d F x := by
  obtain ⟨y, -, rfl⟩ := hx
  rw [← Arr.comp_apply, ← Arr.comp_apply, g.path_eval _ hf, g.path_eval _ hf]

theorem mem_cut (hx : x ∈ (W.anchorOb L).full)
    (agree : ∀ ⦃F⦄, L.shape.Point F → W.path L false F x = W.path L true F x) :
    x ∈ W.sectionCut L := by
  let e (F : Face) : Bool := Classical.epsilon (fun c =>
    (L.shape.part c).Point (k.facePart c F))
  have he {F} (hf : L.shape.Node F) :
      (L.shape.part (e F)).Point (k.facePart (e F) F) :=
    Classical.epsilon_spec hf.exists_point_part
  have un {F c d}
      (hc : (L.shape.part c).Point (k.facePart c F))
      (hd : (L.shape.part d).Point (k.facePart d F)) :
      W.path L c F x = W.path L d F x := by
    obtain rfl|ne := eq_or_ne c d
    · rfl
    obtain rfl : d = !c := by cases c <;> cases d <;> first | rfl | exact (ne rfl).elim
    have hp := hc.parts hd
    rw [k.facePart_union_facePart] at hp
    cases c
    · exact agree hp
    · exact (agree hp).symm
  have co : W.Compatible (Star L.shape.Node ∅) L.width
      (fun F => W.path L (e F) F x) := by
    refine ⟨fun h => (g.path_on_node h.1 (he h.1)).apply_mem _, ?_⟩
    intro F G h i r
    rw [← Arr.comp_apply, g.res_path h.1 i.1 r (he h.1)]
    exact un ((he h.1).of_refines (i.1.face.part _) (k.facePart_refines _ r)) (he i.1)
  obtain ⟨y, -, hy⟩ := (g.isLimit L.shape.face_empty L.valid_width).lift co
  have hy' := hy ⟨g.ind.node, Face.refines_empty _⟩
  rw [g.path_anchor, Ob.id_apply hx] at hy'
  exact hy' ▸ (W.evalAt L).apply_mem_im y

theorem mem_cut_iff :
    x ∈ W.sectionCut L ↔ x ∈ (W.anchorOb L).full ∧
      ∀ ⦃F⦄, L.shape.Point F → W.path L false F x = W.path L true F x :=
  ⟨fun hx => ⟨g.cut_le g.ind hx, fun _ hf => g.path_agree hx hf _ _⟩,
    fun h => g.mem_cut h.1 h.2⟩

end Barred
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
