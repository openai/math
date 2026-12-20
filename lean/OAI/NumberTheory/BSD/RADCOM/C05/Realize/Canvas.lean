module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Lab
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Mirror

/-!
# Grids on laboratory axes

Restrict lanes and carriers. Window at any patch; verticality along
edges, smoothness and left exact sequences.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

namespace Lab

variable (L : Lab W G)

abbrev D : GridDom := L.shape.dom true

def lane (i : G.Tree W) (l : Lane C) : Grid T C :=
  (l.grid W (L.axes i)).shift (L.center i)

def carrier (i : G.Tree W) (c : Carrier C) : Grid T C :=
  (c.grid W (L.axes i)).shift (L.center i)

def see {α : Type*} (i : G.Tree W) (u : Ev α) (F : Face) (A : HMat ℕ) : α :=
  (L.loc i F A).read u

def canvas [C.Ab] (i : G.Tree W) (P : Patch W) : Grid T C :=
  window (L.carrier i P.c) (L.see i P.lo) (L.see i P.hi)

lemma stack (i : G.Tree W) (c : Carrier C) :
    L.carrier i c = Grid.stack c.shape (fun x => L.lane i (c.lane x)) :=
  Grid.stack_shift ..

variable {l : Lane C} {c d : Carrier C} {F H : Face} {e : Grid.Edge T}

lemma closed : L.D.Closed := L.shape.dom_closed true

lemma observe (i : G.Tree W) (f : L.D.Node F) (a : L.D.Valid A) :
    (L.loc i F A).Valid W i.axes :=
  L.valid i (Shape.Node.face f) (Shape.Valid.coord a)

lemma shift_all (i : G.Tree W) :
    (L.shape.all true).Shift (L.center i) (W.fresh i.axes (L.axes i)) where
  node {F} f := by
    classical
    change W.IsFace (L.axes i \ i.axes) _
    rw [Finset.empty_union,L.axes_sdiff]
    exact L.face f
  valid a := (L.center_valid i).add ((Shape.Valid.coord a).mono Finset.subset_union_right)
  step h := (Kinds.step_coord.mp h).kmono Finset.subset_union_right
  allows b := (Shape.Allows.coord b).mono Finset.subset_union_right

lemma shift_views (i : G.Tree W) :
    L.D.Shift (L.center i) (W.fresh i.axes (L.axes i)) where
  node f := (L.shift_all i).node (Shape.Node.face f)
  valid := (L.shift_all i).valid
  step := (L.shift_all i).step
  allows := (L.shift_all i).allows

lemma hom {u} (m : Mat W i.axes c d u) :
    (L.carrier i c).Hom L.D (L.carrier i d) (L.see i u) :=
  (m.gridHom (L.above_axes i)).shift (L.shift_views i)

variable [C.Linear KB] [hW : W.Good]
include hW

lemma stable {u} (h : Term W i.axes c u) :
    (L.carrier i c).Stable L.D (L.see i u) :=
  (h.stable (L.above_axes i)).shift (L.shift_views i)

variable [C.Biexact]

lemma lane_cuts (h : l.Valid W i.axes) : (L.lane i l).Cuts (L.shape.all true) :=
  (h.cuts (L.above_axes i)).shift (L.shift_all i)

variable [C.Compatible KB] [T.BasicLaws]

lemma lane_regular (h : l.Valid W i.axes) : (L.lane i l).Regular (L.shape.all true) :=
  (h.regular (L.above_axes i)).shift (L.shift_all i)

lemma regular (h : c.Valid W i.axes) : (L.carrier i c).Regular L.D :=
  (h.regular (L.above_axes i)).shift (L.shift_views i)

lemma cuts (h : c.Valid W i.axes) : (L.carrier i c).Cuts L.D :=
  (h.cuts (L.above_axes i)).shift (L.shift_views i)

lemma frame_ok (p : P.Valid i.axes) :
    Window L.D (L.carrier i P.c) (L.see i P.lo) (L.see i P.hi) :=
  ⟨L.closed, (L.regular p.car).typed, L.stable p.lower, L.stable p.upper,
    fun f a => p.le (L.observe i f a)⟩

variable [C.Ab]

lemma beam (p : P.Valid i.axes) (h : Sat.OnEdge L.D e F A H B) :
    Beam i.axes P (L.loc i F A) (fun x => (L.carrier i x).arrow e) (L.loc i H B)
      ((L.canvas i P).arrow e) := by
  refine ⟨?_, (L.frame_ok p).edge h⟩
  rcases h with ⟨d,rfl,rfl,rfl,rfl⟩
  exact ⟨L.observe i d.srcF d.srcA, L.observe i d.tgtF (d.tgtA L.closed),
    fun hc => (L.regular hc).typed d, fun m => (L.hom m).comm d⟩

lemma smooth (p : P.Valid i.axes) : Sat.Smooth L.D (L.canvas i P) where
  toLaws := (L.frame_ok p).laws (L.regular p.car).toLaws
  mem {F A q} f a s m := by
    let u := P.pane (L.loc i F A)
    let v := P.pane (L.loc i F (A + q.wt))
    have o : u.Over v ((L.carrier i P.c).d F q A) ((L.canvas i P).d F q A) :=
      (L.beam p { active := .wall f a s }).pane
    rw [(L.regular p.car).mem f a s m] at o
    exact o.unique (o.src.over_zero o.tgt)
  alt f a s m t b :=
    (L.beam p { active := .wall f a t }).iso p
      (fun _ hc => (L.regular hc).alt f a s m t b)

omit [C.Linear KB] hW [C.Biexact] [C.Compatible KB] [T.BasicLaws] in
lemma rk (p : P.Valid i.axes) (f : L.D.Node F) (a : L.D.Valid A) :
    ((L.canvas i P).X F A).rk = P.wt (.single (L.loc i F A)) :=
  p.rk (Shot.Valid.single (L.observe i f a))

end Lab
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
