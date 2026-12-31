module

public import OAI.NumberTheory.Langlands.AG.EO.Focus
public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.GD.Cone
import OAI.NumberTheory.Langlands.AG.GD.Map.Cart.TransportCart
import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Rectangles on profiles

When a profile has a global representative we say it has a rectangle
with that bottom. This property descends along GD maps, and can be
lifted along cartesian maps in Zariski spaces.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.EO.Profile

open _root_.CategoryTheory Space GD

variable {k : Type} [Field k] {X Y S T : Space k} {G : GD X} {H : GD Y}

/-- Profile P is represented by a. -/
def Rect (P : Profile G S) (a : S ⟶ X) := P.Over (identity G) a

namespace Rect

variable {P : Profile G S} {a : S ⟶ X}

lemma base (r : P.Rect a) (b : T ⟶ S) : (P.base b).Rect (b ≫ a) :=
  (P.over_base b).trans r

lemma post (r : P.Rect a) {f : X ⟶ Y} (F : G.Map H f) : (P.post F).Rect (a ≫ f) :=
  (Over.post r F).trans (identity_over _)

lemma cut (r : P.Rect a) {s s'} (hs : G.Stable s) (e : P.Cut s s') :
    ptMap a ⁻¹' s = s' :=
  Over.cut r hs e (identity_cut ..)

lemma cone {b : T ⟶ S} {x : T ⟶ X} (z : Cone P.map b x) : (P.base b).Rect x := by
  refine ⟨pb.fst .. ≫ x,rfl,⟨⟨pb.lift _ _ (pb.condition b P.cover).symm ≫ z.mor,
    fun _ => z.edge .., ?_⟩⟩⟩
  rintro A ⟨⟨⟨⟨x,a⟩,h⟩,⟨⟨y,b⟩,i⟩⟩,(rfl : x = y)⟩
  exact (G.comp_id ..).trans (z.comp a b _ (h.symm.trans i) i.symm).symm

lemma lift [Zariski X] [ZariskiSep Y] {f : X ⟶ Y} {F : G.Map H f} (h : F.Cart)
    {b : S ⟶ Y} (r : (P.post F).Rect b) :
    ∃ a : S ⟶ X, P.Rect a ∧ a ≫ f = b := by
  obtain ⟨v,e,⟨α⟩⟩ := r
  obtain ⟨w,W,β,wf,wa,_⟩ := h.transport (U := P.map) α
  have wf' : w ≫ f = v := wf
  have s : W.arr = (pair P.cover).src ≫ w ≫ G.id := by
    apply h.sq.hom_ext
    · have : G.id ≫ F.arr = f ≫ H.id := hom_ext fun _ => F.map_id
      rw [wa, Category.assoc, Category.assoc, this, ← Category.assoc w, wf']
      rfl
    · exact hom_ext fun _ i => (W.src i).trans (G.src_id _).symm
  obtain ⟨a,rfl⟩ := P.surj.exists_desc w (by
    intro A x y e
    have j := W.tgt (A:=A) ⟨(x,y),e⟩
    rw [s] at j
    exact (G.tgt_id _).symm.trans j)
  exact ⟨a, ⟨P.cover ≫ a,rfl,⟨β.vertical (.ofEq rfl s)⟩⟩,
    P.surj.hom_ext (by rw [← Category.assoc,wf']; exact e)⟩

lemma post_same {f g : X ⟶ Y} {F : G.Map H f} {J : G.Map H g}
    (e : f = g) (e' : F.arr = J.arr) {a}
    (r : (P.post F).Rect a) : (P.post J).Rect a := by
  subst g
  cases F; cases J; cases e'; exact r

lemma act [ChowBM k] [Biv (Space k)]
    (r : P.Rect a) {s s'} (hs : G.Stable s) (e : P.Cut s s') (x : EO G s) :
    P.act e x = SupOp.pull a (r.cut hs e) (op x) :=
  (Over.act r e (identity_cut ..) (r.cut hs e) x).symm

end OAI.NumberTheory.Langlands.AG.EO.Profile.Rect
