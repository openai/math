module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Paths
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Operations

/-!
# Transport under direct splitting of slots

Under orthogonal fullness:

* Freezing one side at a point preserves orthogonal fullness, by
  restricting sections from the full system to the frozen one.
* Trip transport in L is a morphism of grids in R.
* Trips computed with one side frozen agree with full-grid trips.
* Full paths at split points are composites of the two component paths,
  in either order.
* In particular, if an anchor input is in both component section cuts,
  both full paths agree at every split point.

Still to come: given cofinality, these split points suffice for
detecting membership in the full section cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G H P Q : Face} {A B : HMat ℕ} {c d : Bool}

namespace Grid

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ}

section
variable {D : GridDom} {W' Z Z' : Grid T C} {f : Face → HMat ℕ → C.Arr}

private theorem AgreeNodes.arrow (h : W.AgreeNodes D.Node W') {e : Edge T} (a : D.Active e) :
    W.arrow e = W'.arrow e := by
  cases a with
  | wall n => rw [arrow_wall, arrow_wall, h.d_eq n]
  | mark n => rw [arrow_mark, arrow_mark, h.mark n]
  | res n => rw [arrow_res, arrow_res, h.res n]

theorem Hom.agreeNodes (h : W.Hom D Z f) (w : W.AgreeNodes D.Node W') (z : Z.AgreeNodes D.Node Z') :
    W'.Hom D Z' f where
  on n a := by rw [← w.X n, ← z.X n]; exact h.on n a
  comm a := by rw [← w.arrow a, ← z.arrow a]; exact h.comm a

end

namespace Barred

variable [Ambient C] (g : W.Barred (L+R))
include g

theorem flip : W.Barred (R+L) := add_comm L R ▸ g

theorem apart : L.shape.Apart R.shape := g.ind.apart

local notation "V" => W.sections (Slot.shape (L+R))

/-! ## Trip morphisms and the bi-grid -/

theorem freeze_dom (hp : L.shape.Point P) (ha : L.shape.Valid false A) :
    (R.shape.dom false).Freeze P A ((L+R).shape.dom false) :=
  g.apart.dom_freeze hp (ha.mono (Shape.fits_add_left ..))

theorem freeze_agree (hp : L.shape.Point P) (A) :
    ((V).freeze P A).AgreeNodes (R.shape.dom false).Node (W.freeze P A) :=
  (W.agree_sections _).freeze _ _ (fun _ n => g.apart.node_right hp n)

theorem bi_dom (hf : L.shape.IsFace F) (ha : L.shape.Valid false A) :
    (R.shape.dom false).Freeze F A ((L+R).shape.all false) :=
  (g.apart.all_freeze hf (ha.mono (Shape.fits_add_left ..))).pre (R.shape.dom_le_all false)

variable [T.Laws] [SectionsTheory]

theorem bi_regular (hf : L.shape.IsFace F) (ha : L.shape.Valid false A) :
    ((V).freeze F A).Regular (R.shape.dom false) :=
  g.sections_regular.freeze (g.bi_dom hf ha)

theorem bi_hom (hf : L.shape.IsFace F) (hg : L.shape.IsFace G) (r : G.Refines F)
    (ha : L.shape.Valid false A) :
    ((V).freeze F A).Hom (R.shape.dom false) ((V).freeze G A)
      (fun H B => (V).res (F ∪ H) (G ∪ H) (A+B)) :=
  g.sections_regular.cross_res (g.bi_dom hf ha) (g.bi_dom hg ha) r

omit [T.Laws] [SectionsTheory] in
theorem full_add (hf : L.shape.IsFace F) (ho : F.Ortho L.pair)
    (hh : R.shape.Node H) :
    W.Full (L+R).shape false (W.massAt (L+R)) (F ∪ H) :=
  g.full (g.apart.face hf hh.face)
    ((g.apart.face hf hh.face).ortho_union ho (hh.ortho R.pairing))

variable [HMat.RegionTheory]

omit [T.Laws] [SectionsTheory] in
theorem bi_rk (hf : L.shape.IsFace F) (ho : F.Ortho L.pair)
    (ha : L.shape.Valid false A)
    (hh : R.shape.Node H) (hb : R.shape.Valid false B) :
    ((V).X (F ∪ H) (A+B)).rk =
      W.massAt (L+R) * L.shape.cap F A * R.shape.cap H B := by
  rw [mul_assoc, ← g.apart.cap_union hf hh.face ha hb]
  exact g.full_add hf ho hh (ha.add_add hb)

theorem bi_iso (p : L.Port F P A) :
    ((V).freeze F A).Iso (R.shape.dom false) ((V).freeze P A)
      (fun H B => (V).res (F ∪ H) (P ∪ H) (A+B)) where
  toHom := g.bi_hom p.face p.point.face p.refines p.valid
  iso {H B} hh hb := by
    obtain ⟨_, h⟩ := hh.face.exists_large hb
    have r := p.refines.union (.refl H)
    have t := g.apart.face p.point.face hh.face
    apply (g.res_mono_sub (g.apart.large p.crit.large h) (p.valid.add_add hb) t r
      ((Face.Refines.refl _).union h.refines)).iso_of_le
    have on := g.sections_regular.res_on (g.apart.face p.face hh.face) t r (p.valid.add_add hb)
    rw [on.tgt, on.src, g.bi_rk p.face p.ortho p.valid hh hb,
      g.bi_rk p.point.face (p.point.node.ortho L.pairing) p.valid hh hb, p.crit.cap_eq A]

theorem bi_iso_symm (p : L.Port F P A) :
    ((V).freeze P A).Iso (R.shape.dom false) ((V).freeze F A)
      (fun H B => ((V).res (F ∪ H) (P ∪ H) (A+B)).inv) :=
  (g.bi_iso p).symm (R.shape.dom_closed false) (g.bi_regular p.face p.valid).typed
    (g.bi_regular p.point.face p.valid).typed

/-- Frozen sections on an orthogonal face in L form a grid on R. -/
theorem bi_grid (hf : L.shape.IsFace F) (ho : F.Ortho L.pair)
    (ha : L.shape.Valid false A) :
    ((V).freeze F A).IsGrid R.shape false
      (W.massAt (L+R) * L.shape.cap F A) := by
  rcases (hf.cap_nonneg A).eq_or_lt with e | pos
  · rw [← e, mul_zero]
    exact (g.bi_regular hf ha).isGrid_zero fun _ _ hh hb => by
      rw [freeze_X, g.bi_rk hf ho ha hh hb, ← e, mul_zero, zero_mul]
  · obtain ⟨P,hp⟩ := hf.exists_critical ha pos
    rw [hp.cap_eq A]
    exact (g.bi_iso_symm ⟨ha,ho,hp⟩).isGrid
      (g.sections.freeze g.apart hp.point ha) (g.bi_regular hf ha).typed

theorem bi_trip (p : L.Ride F P Q A) :
    (W.freeze P A).Hom (R.shape.dom false) (W.freeze Q A)
      (fun H B => W.trip (L+R) (F ∪ H) (P ∪ H) (Q ∪ H) (A+B)) :=
  ((g.bi_hom p.face p.target.face p.refines' p.valid).comp (g.bi_iso_symm p.toPort).toHom).agreeNodes
    (g.freeze_agree p.point _) (g.freeze_agree p.target _)

/-! ## Freezing -/

section
variable (hp : L.shape.Point P) (ha : L.shape.Valid false A)
include hp ha

omit [T.Laws] [SectionsTheory] in
theorem grid_freeze :
    (W.freeze P A).IsGrid R.shape false (W.massAt (L+R) * L.shape.cap P A) :=
  g.toIsGrid.freeze g.apart hp ha

omit [T.Laws] [SectionsTheory] in
theorem mass_freeze :
    (W.freeze P A).massAt R = W.massAt (L+R) * L.shape.cap P A :=
  (g.grid_freeze hp ha).massAt g.ind.right

local notation "Z" => Grid.sections (W.freeze P A) R.shape

theorem to_freeze (hf : (L+R).shape.IsFace F) (hh : R.shape.IsFace H)
    (r : (P ∪ H : Face).Refines F) (hb : R.shape.Valid false B) :
    ∃ f, (f :ₒ (V).X F (A+B) ⟶ (Z).X H B) ∧ ∀ ⦃N⦄, R.shape.Node N → N.Refines H →
      (Z).res H N B ⊚ f = (V).res F (P ∪ N) (A+B) := by
  have lim := g.isLimit hf (ha.add_add hb)
  have star {N} (h : Star R.shape.Node H N) :
      Star (L+R).shape.Node F (P ∪ N) :=
    ⟨g.apart.node_right hp h.1, ((Face.Refines.refl _).union h.2).trans r⟩
  obtain ⟨f,on,eq⟩ := ((g.grid_freeze hp ha).isLimit hh hb).lift_arr
    (f := fun N => (V).res F (P ∪ N) (A+B))
    (fun _ hn => lim.on (star hn))
    (fun _ _ hn hm s => lim.res (star hn) (star hm) ((Face.Refines.refl _).union s))
  exact ⟨f,on,fun _ hn s => eq ⟨hn,s⟩⟩

theorem vol_le_freeze (hh : R.shape.IsFace H) (hb : R.shape.Valid false B) :
    W.vol (L+R).shape (P ∪ H) (A+B) ≤ (W.freeze P A).vol R.shape H B := by
  obtain ⟨f,on,eq⟩ := g.to_freeze hp ha (g.apart.face hp.face hh) hh (.refl _) hb
  obtain ⟨_, large⟩ := hh.exists_large hb
  have mono := g.res_mono (g.apart.large (hp.critical ha).large large) (ha.add_add hb)
  rw [← eq large.point.node large.refines] at mono
  rw [vol, vol, ← on.src, ← on.tgt]
  exact mono.of_comp.rk_le

theorem freeze : (W.freeze P A).Barred R where
  toIsGrid := by rw [g.mass_freeze hp ha]; exact g.grid_freeze hp ha
  ind := g.ind.right
  full {H} hh ho := by
    rw [g.mass_freeze hp ha]
    intro B hb
    apply le_antisymm ((g.grid_freeze hp ha).vol_le hh hb)
    refine le_trans ?_ (g.vol_le_freeze hp ha hh hb)
    have f := g.apart.face hp.face hh
    rw [g.full f (f.ortho_union (hp.node.ortho L.pairing) ho) (ha.add_add hb),
      Slot.shape_add, g.apart.cap_union hp.face hh ha hb, mul_assoc]

/-- Transport within the remaining slot R agrees via restriction. -/
theorem trip_freeze {Q'} (q : R.Ride H Q Q' B) :
    (W.freeze P A).trip R H Q Q' B =
      W.trip (L+R) (P ∪ H) (P ∪ Q) (P ∪ Q') (A+B) := by
  have p := (Slot.Port.refl hp ha).loop.add q g.apart
  have z := g.freeze hp ha
  obtain ⟨f, -, eq⟩ := g.to_freeze hp ha p.face q.face (.refl _) q.valid
  refine g.port_test p.toPort (z.trip_on q).src (g.trip_on p).src ?_
  rw [g.trip_port p.toPort p.target.face p.refines', ← eq q.point.node q.refines,
    ← Arr.comp_assoc, z.trip_port q.toPort q.target.face q.refines',
    eq q.target.node q.refines']

end

theorem after : (W.after L).Barred R :=
  g.freeze g.ind.left.point L.valid_width

theorem cut_after : W.sectionCut (L+R) ≤ (W.after L).sectionCut R := by
  obtain ⟨f, -, eq⟩ := g.to_freeze g.ind.left.point L.valid_width
    (L+R).shape.face_empty R.shape.face_empty (Face.refines_empty _) R.valid_width
  have e : (W.after L).evalAt R ⊚ f = W.evalAt (L+R) :=
    eq g.ind.right.node (Face.refines_empty _)
  rw [sectionCut, ← e]
  exact Arr.im_comp_le_im ..

theorem cut_after_left : W.sectionCut (L+R) ≤ (W.after R).sectionCut L := by
  rw [add_comm]
  exact g.flip.cut_after

theorem dens_after : W.dens (L+R) ≤ (W.after L).dens R := by
  rw [dens, dens, massAt_after, ← g.cut_len g.ind, ← g.after.cut_len g.after.ind]
  exact div_le_div_of_nonneg_right (len_mono g.cut_after) (W.massAt_nonneg _)

theorem dens_le_response : W.dens (L+R) ≤ W.response L R := by
  rw [add_comm]
  exact g.flip.dens_after

/-! ## Trips and paths in rectangles -/

variable {P' Q' : Face}

theorem trip_left (p : L.Ride F P P' A) (hq : R.shape.Point Q)
    (hb : R.shape.Valid false B) :
    (W.freeze Q B).trip L F P P' A =
      W.trip (L+R) (F ∪ Q) (P ∪ Q) (P' ∪ Q) (A+B) := by
  rw [g.flip.trip_freeze hq hb p, add_comm R L, add_comm B A, Finset.union_comm Q F,
    Finset.union_comm Q P, Finset.union_comm Q P']

theorem trip_add (p : L.Ride F P P' A) (q : R.Ride G Q Q' B) :
    W.trip (L+R) (F ∪ G) (P ∪ Q) (P' ∪ Q') (A+B) =
      (W.freeze P' A).trip R G Q Q' B ⊚ (W.freeze Q B).trip L F P P' A := by
  rw [g.trip_freeze p.target p.valid q, g.trip_left p q.point q.valid]
  have r := p.add q g.apart
  have s := p.add (Slot.Port.refl q.point q.valid).loop g.apart
  have t := (Slot.Port.refl p.target p.valid).loop.add q g.apart
  refine g.port_test r.toPort (g.trip_on r).src (g.trip_on s).src ?_
  rw [Arr.comp_assoc, g.trip_port r.toPort r.target.face r.refines',
    g.trip_res s.toPort s.target.face s.refines' r.face ((Face.Refines.refl _).union q.refines),
    g.trip_res t.toPort t.target.face t.refines' r.face (p.refines'.union (.refl _))]

theorem trip_comm (p : L.Ride F P P' A) (q : R.Ride G Q Q' B) :
    (W.freeze Q' B).trip L F P P' A ⊚ (W.freeze P A).trip R G Q Q' B =
    (W.freeze P' A).trip R G Q Q' B ⊚ (W.freeze Q B).trip L F P P' A := by
  rw [← g.flip.trip_add q p, ← g.trip_add p q, add_comm R L, add_comm B A,
    Finset.union_comm G F, Finset.union_comm Q P, Finset.union_comm Q' P']

theorem path_add (hp : L.shape.Point P) (hq : R.shape.Point Q) (c) :
    W.path (L+R) c (P ∪ Q) =
      (W.freeze P L.width).path R c Q ⊚ (W.after R).path L c P := by
  have s := g.ind.left.leg₂ c hp
  have t := g.ind.right.leg₁ (hq.part c)
  rw [path, Slot.axis_add, Slot.anchor_add, Slot.via_add, Slot.width_add, k.facePart_union,
    g.trip_add s (g.ind.right.leg₂ c hq), g.trip_add (g.ind.left.leg₁ (hp.part c)) t,
    Arr.comp_assoc, ← Arr.comp_assoc ((W.freeze _ _).trip L _ _ _ _), g.trip_comm s t]
  rfl

theorem path_trip (hp : L.shape.Point P) (c) (q : R.Ride G Q Q' B) :
    (W.freeze Q' B).path L c P ⊚ (W.after L).trip R G Q Q' B =
    (W.freeze P L.width).trip R G Q Q' B ⊚ (W.freeze Q B).path L c P := by
  rw [path, Grid.after, Arr.comp_assoc, g.trip_comm (g.ind.left.leg₁ (hp.part c)) q,
    ← Arr.comp_assoc, g.trip_comm (g.ind.left.leg₂ c hp) q]
  rfl

theorem path_comm (hp : L.shape.Point P) (hq : R.shape.Point Q) (c d) :
    (W.freeze Q R.width).path L c P ⊚ (W.after L).path R d Q =
    (W.freeze P L.width).path R d Q ⊚ (W.after R).path L c P := by
  conv_lhs => rhs; rw [path]
  rw [← Arr.comp_assoc, g.path_trip hp c (g.ind.right.leg₂ d hq),
    Arr.comp_assoc, g.path_trip hp c (g.ind.right.leg₁ (hq.part d))]
  rfl

theorem path_split_agree
    (hxL : x ∈ (W.after R).sectionCut L) (hxR : x ∈ (W.after L).sectionCut R)
    (hp : L.shape.Point P) (hq : R.shape.Point Q) (c d) :
    W.path (L+R) c (P ∪ Q) x = W.path (L+R) d (P ∪ Q) x := by
  rw [g.path_add hp hq, Arr.comp_apply, g.flip.after.path_agree hxL hp c d,
    ← Arr.comp_apply, ← g.path_comm hp hq, Arr.comp_apply,
    g.after.path_agree hxR hq c d, ← Arr.comp_apply, g.path_comm hp hq, ← g.path_add hp hq]

/-- Trip in L as a morphism of grids on R, evaluated at points. -/
theorem trip_hom (p : L.Ride F P P' A) :
    ∃ f, (W.freeze P A).Hom (R.shape.dom false) (W.freeze P' A) f ∧
      ∀ ⦃Q B⦄, R.shape.Point Q → R.shape.Valid false B →
        f Q B = (W.freeze Q B).trip L F P P' A :=
  ⟨_, g.bi_trip p, fun _ _ hq hb => (g.trip_left p hq hb).symm⟩

/-- Path in L as a morphism of grids on R, evaluated at points. -/
theorem path_hom (hp : L.shape.Point P) (c) :
    ∃ f, (W.after L).Hom (R.shape.dom false) (W.freeze P L.width) f ∧
      ∀ ⦃Q B⦄, R.shape.Point Q → R.shape.Valid false B →
        f Q B = (W.freeze Q B).path L c P := by
  obtain ⟨f,hf,ef⟩ := g.trip_hom (g.ind.left.leg₁ (hp.part c))
  obtain ⟨t,ht,et⟩ := g.trip_hom (g.ind.left.leg₂ c hp)
  refine ⟨_, ht.comp hf, fun _ _ hq hb => ?_⟩
  rw [ef hq hb, et hq hb]
  rfl

end Barred
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
