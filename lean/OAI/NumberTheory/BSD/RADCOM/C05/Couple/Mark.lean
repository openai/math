module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Freeze
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Rich
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Rigidity
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-!
# Marker pieces and the conditioning subgrid

In a sound grid on L+R, with two markers in L. The **piece** is a cut
in the full sections (empty face). It has source and target slots as
in Ledger. We describe its length as the overlap
of a marked anchor cut with a section cut in the other slot.

At varying points in the second slot, the marked cuts are realized by
an R-subgrid after freezing L at anchor. For this assume that at
the prior width for marking in L we have positive empty capacity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G P Q : Face} {A B H : HMat ℕ} {c d : Bool}

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ} {D : Duo T} {s : Shape k}

namespace Couple.Duo

def trivial (T : Tower) : Duo T := ⟨0,1,1⟩

theorem Valid.mono (h : D.Valid s) {s' : Shape k} (f : s.Fits s') :
    D.Valid s' :=
  ⟨h.allows.mono f,h.left,h.right⟩

theorem trivial_valid [T.BasicLaws] : (trivial T).Valid s :=
  ⟨.zero,T.one_mem,T.one_mem⟩

theorem trivial_fits [T.BasicLaws] [HMat.RegionTheory] : (trivial T).Fits L :=
  ⟨trivial_valid, by
    change 0 < L.shape.cap ∅ (L.width - 0)
    rw [sub_zero]
    exact L.shape.face_empty.cap_self_pos⟩

end Couple.Duo

namespace Grid

variable (W)

/-- Image of empty sections in a node. -/
def atNode (s : Shape k) (P : Face) (A : HMat ℕ) : C.Cut :=
  ((W.sections s).res ∅ P A).im

theorem atNode_ref (L : Slot k) : W.atNode L.shape L.anchor L.width = W.sectionCut L := rfl

theorem markedCut_sub (L : Slot k) (D) : W.markedCut L D ≤ W.sectionCut L :=
  Arr.map_le_im ..

/-- Readout of a cut family, at points, in terms of the marker cuts
after freezing at that point. -/
structure Reads (L : Slot k) (s : Shape k) (D : Duo T) (U : Face → HMat ℕ → C.Cut) : Prop where
  point {Q : Face} {B : HMat ℕ} :
    s.Point Q → s.Valid false B → U Q B = (W.freeze Q B).markedCut L D

variable {W} {U : Face → HMat ℕ → C.Cut}

/-- Compatibility with freezing a spectator. -/
theorem Reads.freeze {s' : Shape k} (h : W.Reads L (s+s') D U)
    (ha : s.Apart s') (hp : s.Point P) (hv : s.Valid false A) :
    (W.freeze P A).Reads L s' D (fun Q B => U (P ∪ Q) (A+B)) where
  point q b := by
    rw [freeze_freeze]
    exact h.point (ha.point hp q) (hv.add_add b)

variable [Ambient C] [T.Laws] [SectionsTheory]

namespace IsGrid

local notation "V" => W.sections s

theorem atNode_le (g : W.IsGrid s false m)
    (hp : s.Node P) (ha : s.Valid false A) : W.atNode s P A ≤ (W.X P A).full := by
  rw [← (g.res_node s.face_empty hp (Face.refines_empty _) ha).tgt]
  exact Arr.im_le_full _

theorem mark_on (g : W.IsGrid s false m)
    (ha : s.Valid false A) (hh : s.Allows H) {z} (hz : z ∈ T.H H) :
    (V).mark ∅ H (A-H) z :ₒ (V).X ∅ (A-H) ⟶ (V).X ∅ A := by
  have := (g.sections_regular.mark s.face_empty).on (ha.sub_mark hh) hh hz
  rwa [sub_add_cancel] at this

theorem marked_le (g : W.IsGrid s false m)
    (ha : s.Valid false A) (d : D.Valid s) :
    W.marked s A D ≤ ((V).X ∅ A).full := by
  apply sup_le
  · rw [← (g.mark_on ha d.allows d.left).tgt]
    exact Arr.im_le_full _
  · rw [← (g.mark_on ha d.allows d.right).tgt]
    exact Arr.im_le_full _

theorem len_markedCut (g : W.IsGrid L.shape false m)
    (i : L.Independent) (d : D.Valid L.shape) :
    len (W.markedCut L D) = len (W.marked L.shape L.width D) :=
  (g.eval_mono i).len_map (by rw [(g.eval_on i).src]; exact g.marked_le L.valid_width d)

theorem eval_mark (g : W.IsGrid s false m)
    (hp : s.Node P) (ha : s.Valid false A) (hh : s.Allows H) {z} (hz : z ∈ T.H H) :
    (V).res ∅ P A ⊚ (V).mark ∅ H (A-H) z = W.mark P H (A-H) z ⊚ (V).res ∅ P (A-H) := by
  simpa only [sub_add_cancel, W.sections_mark hp] using
    g.sections_regular.res_mark s.face_empty hp.face (Face.refines_empty _) (ha.sub_mark hh) hh hz

theorem image_marked (g : W.IsGrid s false m)
    (hp : s.Node P) (ha : s.Valid false A) (d : D.Valid s) :
    ((V).res ∅ P A).map (W.marked s A D) =
      (W.mark P D.grade (A-D.grade) D.x).map (W.atNode s P (A-D.grade)) ⊔
      (W.mark P D.grade (A-D.grade) D.y).map (W.atNode s P (A-D.grade)) := by
  rw [marked, Arr.map_sup, ← Arr.im_comp, ← Arr.im_comp,
    g.eval_mark hp ha d.allows d.left, g.eval_mark hp ha d.allows d.right,
    Arr.im_comp, Arr.im_comp, atNode]

theorem marked_trivial (g : W.IsGrid s false m) (ha : s.Valid false A) :
    W.marked s A (Duo.trivial T) = ((V).X ∅ A).full := by
  simp only [marked, Duo.trivial, sup_idem, sub_zero, (g.sections_regular.mark s.face_empty).one ha,
    Ob.im_id]

theorem markedCut_trivial (g : W.IsGrid L.shape false m) (i : L.Independent) :
    W.markedCut L (Duo.trivial T) = W.sectionCut L := by
  rw [markedCut, g.marked_trivial L.valid_width, ← (g.eval_on i).src]
  rfl

end IsGrid

variable [HMat.RegionTheory]
namespace Sound

local notation "V" => W.sections (Slot.shape (L+R))
variable (g : W.Sound (L+R))
include g

/-! ## Pieces -/

section
variable (q : R.shape.Point Q) (b : R.shape.Valid false B)
include q b

theorem atNode_left (hp : L.shape.Point P) (a : L.shape.Valid false A) :
    W.atNode (L+R).shape (P ∪ Q) (A+B) ≤ (W.freeze Q B).atNode L.shape P A := by
  obtain ⟨f, -, e⟩ := g.flip.bar.to_freeze q b (R+L).shape.face_empty L.shape.face_empty
    (Face.refines_empty _) a
  rw [atNode, add_comm L R, add_comm A B, Finset.union_comm,
    ← e hp.node (Face.refines_empty _)]
  exact Arr.im_comp_le_im ..

omit [HMat.RegionTheory] in
theorem mem_piece :
    x ∈ W.piece L R.shape B Q D ↔ x ∈ ((V).X ∅ (L.width+B)).full ∧
      (V).res ∅ (L.anchor ∪ Q) (L.width+B) x ∈ (W.freeze Q B).markedCut L D := by
  have on := g.res_node (L+R).shape.face_empty (g.ind.apart.point g.ind.left.point q).node
    (Face.refines_empty _) (L.valid_width.add_add b)
  rw [piece, ← Slot.shape_add, Arr.mem_comap, on.src]

omit [HMat.RegionTheory] in
theorem piece_le (D) : W.piece L R.shape B Q D ≤ ((V).X ∅ (L.width+B)).full :=
  fun _ h => ((g.mem_piece q b).mp h).1

theorem marked_le_piece (d : D.Valid L.shape) :
    W.marked (L+R).shape (L.width+B) D ≤ W.piece L R.shape B Q D := by
  have add := L.valid_width.add_add b
  have n := (g.ind.apart.point g.ind.left.point q).node
  have d' := d.mono (Shape.fits_add_left _ R.shape)
  have z := g.flip.freeze q b
  have on := g.res_node (L+R).shape.face_empty n (Face.refines_empty _) add
  rw [piece, ← Slot.shape_add, ← Arr.map_le_iff_le_comap]
  · rw [g.image_marked n add d', markedCut, evalAt, z.image_marked g.ind.left.node L.valid_width d,
      freeze_mark, freeze_mark, add_sub_right_comm, Finset.union_comm Q, add_comm B]
    have le := g.atNode_left q b g.ind.left.point (L.valid_width.sub_mark d.allows)
    exact sup_le_sup (Arr.map_mono _ le) (Arr.map_mono _ le)
  · rw [on.src]
    exact g.marked_le add d'

theorem piece_trivial :
    W.piece L R.shape B Q (Duo.trivial T) = ((V).X ∅ (L.width+B)).full :=
  (g.piece_le q b _).antisymm (by
    rw [← g.marked_trivial (L.valid_width.add_add b)]
    exact g.marked_le_piece q b Duo.trivial_valid)

end

theorem len_piece (D) :
    len (W.piece L R.shape R.width R.anchor D) =
    len ((W.after L).sectionCut R ⊓ (W.after R).markedCut L D) := by
  change len ((W.evalAt (L+R)).comap ((W.after R).markedCut L D)) = _
  rw [(g.eval_mono g.ind).len_comap, ← sectionCut, g.cut_rectangle, inf_comm ((W.after R).sectionCut L),
    inf_assoc, inf_eq_right.mpr ((W.after R).markedCut_sub L D)]

/-- Unit test identities. -/
theorem unit :
    ∃ D : Duo T, D.Fits L ∧
      W.portion L R D = W.dens (L+R) ∧
      (W.after R).fraction L D = W.response L R := by
  refine ⟨_, Duo.trivial_fits, ?_, ?_⟩
  · rw [portion, g.piece_trivial g.ind.right.point R.valid_width]
    rfl
  · have z := g.flip.after
    rw [fraction, z.markedCut_trivial z.ind, z.cut_len z.ind]
    rfl

/-! ## Conditional subgrid -/

/-- K-subgrid analogue evaluated at a possibly noncritical point. -/
theorem exists_at (hp : L.shape.Point P) :
    ∃ m U, (W.freeze P L.width).StableGrid R.shape false m U ∧
      ∀ ⦃Q B⦄, R.shape.Point Q → R.shape.Valid false B →
        U Q B = (W.freeze Q B).atNode L.shape P L.width := by
  obtain ⟨_,_,u,eu⟩ := g.bar.exists_kernel
  obtain ⟨_,h,eh⟩ := g.bar.path_hom hp false
  obtain ⟨_,v⟩ := h.stableGrid_map g.after.toIsGrid (g.freeze hp L.valid_width).toIsGrid u
  refine ⟨_,_,v,fun Q B q b => ?_⟩
  rw [eh q b, eu q b, sectionCut, ← Arr.im_comp, (g.flip.freeze q b).bar.path_eval _ hp, atNode]

theorem exists_reads (d : D.Fits L) :
    ∃ m U, (W.after L).StableGrid R.shape false m U ∧ W.Reads L R.shape D U := by
  have a := L.valid_width.sub_mark d.allows
  obtain ⟨L',h,e⟩ := Slot.exists_change a d.pos
  have p := g.ind.left.point
  obtain ⟨n,U,u,eu⟩ := (g.change (h.add_right _)).exists_at (h.shape.point.mp p)
  rw [e] at u eu
  have image {z} (hz : z ∈ T.H D.grade) :
      ∃ m, (W.after L).StableGrid R.shape false m (fun Q B =>
        (W.mark (L.anchor ∪ Q) D.grade (L.width-D.grade+B) z).map (U Q B)) := by
    have hom := g.cross_mark (g.bar.freeze_dom p a)
      (d.allows.mono (Shape.fits_add_left ..)) hz
    rw [sub_add_cancel] at hom
    exact hom.stableGrid_map (g.freeze p a).toIsGrid g.after.toIsGrid u
  obtain ⟨_,u₁⟩ := image d.left
  obtain ⟨_,u₂⟩ := image d.right
  obtain ⟨_,v⟩ := u₁.sup u₂ g.after.toIsGrid
  refine ⟨_,_,v,⟨fun {Q B} q b => ?_⟩⟩
  rw [eu q b, markedCut, evalAt,
    (g.flip.freeze q b).image_marked g.ind.left.node L.valid_width d.toValid,
    freeze_mark, freeze_mark, Finset.union_comm Q, add_comm B,
    atNode, ← h.shape.sections]
  rfl

end Sound
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
