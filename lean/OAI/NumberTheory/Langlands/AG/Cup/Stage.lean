module

public import OAI.NumberTheory.Langlands.AG.GD.Fresh
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Stages for intersection

Spaces on which to perform intersection. Equipped with a map to a fixed
central space and an action of its groupoid. For flexibility we encode
the action as a lift to a cartesian groupoid map, and require only its
existence (for the given groupoid on the stage).

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Langlands

open Space GD

variable {k : Type} [Field k] {O X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Arrow map cartesian along source. -/
def Cart (F : Map G H f) := IsPullback F.arr G.src H.src f

/-- `H` should be equipped with `Fresh` action on a charted space. -/
structure Stage (H : GD Y) (G : GD X) (f : X ⟶ Y) : Prop where
  charted : Charted X
  proper : PQPProper f
  cart : ∃ F : Map G H f, Cart F

variable {F : Map G H f} {F' : Map H I g}

lemma Cart.pb (h : Cart F) : IsPullback F.arr G.src H.src f := h

lemma Cart.refl (G : GD X) : Cart (GD.refl G) := IsPullback.id_horiz _

lemma Cart.action (A : H.Action f) : Cart A.map := pb.isPullback ..

lemma Cart.trans (h : Cart F) (h' : Cart F') : Cart (F.trans F') :=
  h.pb.paste_horiz h'.pb

lemma Cart.of_trans (h : Cart (F.trans F')) (h' : Cart F') : Cart F :=
  IsPullback.of_right h (by ext; simp) h'

lemma Cart.airy (h : Cart F) (hh : H.Airy) : G.Airy where
  base t := hh.base (t.paste_horiz h.pb)

lemma Cart.fresh (h : Cart F) (hh : H.Fresh) : G.Fresh where
  toAiry := h.airy hh.toAiry
  fiber t := hh.fiber (t.paste_horiz h.pb)

lemma stable_of_imp {s : Set X.Pt}
    (h : ∀ a, ptMap G.src a ∈ s → ptMap G.tgt a ∈ s) : G.Stable s := by
  intro a
  refine ⟨h a, ?_⟩
  specialize h (ptMap G.inv a)
  cases a
  simpa using h

lemma Cart.stable (h : Cart F) : H.Stable (Set.range (ptMap f)) := by
  apply stable_of_imp
  intro a ha
  have : a ∈ Set.range (ptMap F.arr) := by rw [h.pb.range_ptMap]; exact ha
  obtain ⟨b,rfl⟩ := this
  rw [F.pt_tgt]
  exact ⟨_,rfl⟩

lemma Stage.stable (h : Stage H G f) : H.Stable (Set.range (ptMap f)) := by
  obtain ⟨_,hf⟩ := h.cart
  exact hf.stable

lemma Stage.fresh (h : Stage H G f) (hh : H.Fresh) : G.Fresh := by
  obtain ⟨_,hf⟩ := h.cart
  exact hf.fresh hh

/-- Restrict groupoid to a red subspace. -/
abbrev red (G : GD X) (s : Set X.Pt) : GD (X.red s).space :=
  G.restrict (X.red s).ι

abbrev redMap (G : GD X) (s : Set X.Pt) : Map (red G s) G (X.red s).ι :=
  G.restrictMap (X.red s).ι

variable [ChartedAPI k]

lemma Stage.refl (G : GD X) (hx : Charted X) : Stage G G (𝟙 X) :=
  ⟨hx, .of_isIso _, _, Cart.refl _⟩

lemma Stage.comp (h : Stage H G f) (h' : Stage I H g) :
    Stage I G (f ≫ g) := by
  obtain ⟨_,hf⟩ := h.cart
  obtain ⟨_,hg⟩ := h'.cart
  exact ⟨h.charted, h.proper.comp h'.proper, _, hf.trans hg⟩

lemma cart_red (hx : Charted X) (ha : G.Airy) {s} (hc : IsClosed s) (hs : G.Stable s) :
    Cart (redMap G s) := by
  have h := pb.isPullback G.src (X.red s).ι
  obtain ⟨t,ht⟩ := (ha.base h (hx.red hc.isLocallyClosed)).1.reduced.exists_red_lift
    (T := s) (pb.fst .. ≫ G.tgt) (by
      rintro _ ⟨z,rfl⟩
      rw [ptMap_comp, ← hs _, ← ptMap_comp, h.w, ptMap_comp]
      exact (range_red s).le ⟨_,rfl⟩)
  refine isPullback_of_app (by ext; simp) ?_ ?_
  · rintro A a b (e : a.val = b.val) e'
    refine Restrict.Arrow.ext e' (Subtype.ext ?_) e
    exact a.edge.tgt.symm.trans (e ▸ b.edge.tgt)
  · intro A a x e
    obtain ⟨z,rfl,rfl⟩ := h.exists_app a x e
    exact ⟨⟨_, t.app z, _, e, congrArg (fun u => Space.Hom.app u z) ht.symm⟩,rfl,rfl⟩

lemma stage_red (hx : Charted X) (ha : G.Airy) {s} (hc : IsClosed s) (hs : G.Stable s) :
    Stage G (red G s) (X.red s).ι :=
  ⟨hx.red hc.isLocallyClosed, hx.red_proper hc, _, cart_red hx ha hc hs⟩

end Cup
end OAI.NumberTheory.Langlands.AG
