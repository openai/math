module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.OpenDefs
public import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Cartesian maps of groupoids
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {f : X ⟶ Y} {F : Map G H f} {Z : Space k} {I : GD Z}

/-- The source square is a pullback. Think of the domain groupoid as an action. -/
def Map.Cart (F : Map G H f) : Prop :=
  IsPullback F.arr G.src H.src f

lemma Map.square_src (F : Map G H f) : F.arr ≫ H.src = G.src ≫ f := by
  ext; exact F.src _

lemma Action.cart (P : H.Action f) : P.map.Cart :=
  pb.isPullback ..

lemma cart_refl (G : GD X) : (refl G).Cart := by
  apply isPullback_of_app (refl G).square_src
  · exact fun _ _ _ e _ => e
  · exact fun _ a _ e => ⟨a, rfl, e⟩

lemma Map.cart_congr (F : Map G H f) {f' : X ⟶ Y} (F' : Map G H f')
    (e : f = f') (e' : F.arr = F'.arr) : F.Cart ↔ F'.Cart := by
  rw [Cart, Cart, e', e]

namespace Map.Cart

open Langlands

lemma sq (h : F.Cart) : IsPullback F.arr G.src H.src f := h

variable {g : Y ⟶ Z} {D : Map H I g}

lemma trans (h : F.Cart) (h' : D.Cart) : (F.trans D).Cart :=
  h.sq.paste_horiz h'.sq

lemma of_trans (h : (F.trans D).Cart) (h' : D.Cart) : F.Cart :=
  h.sq.of_right F.square_src h'.sq

lemma image (h : F.Cart) {S : Set X.Pt} (hs : G.Stable S) :
    H.Stable (ptMap f '' S) := by
  let T := ptMap f '' S
  have one (a : H.arr.Pt) : ptMap H.src a ∈ T → ptMap H.tgt a ∈ T := by
    rintro ⟨x, hx, e⟩
    obtain ⟨b, rfl, rfl⟩ := h.sq.exists_pt a x e.symm
    exact ⟨_, (hs b).mp hx, (F.pt_tgt b).symm⟩
  intro a
  refine ⟨one a, ?_⟩
  have hh := one (ptMap H.inv a)
  rwa [← ptMap_comp, ← ptMap_comp, show H.inv ≫ H.src = H.tgt by ext; simp,
    show H.inv ≫ H.tgt = H.src by ext; simp] at hh

lemma range (h : F.Cart) : H.Stable (Set.range (ptMap f)) := by
  simpa only [image_univ] using h.image G.stable_univ

/-- Lift a map through a cartesian map monic on objects, once lifted on objects. -/
lemma factor (h : F.Cart) [Mono f] {u : Z ⟶ Y} (U : Map I H u)
    (v : Z ⟶ X) (e : v ≫ f = u) :
    ∃ V : Map I G v, V.arr ≫ F.arr = U.arr := by
  subst u
  have ew : U.arr ≫ H.src = (I.src ≫ v) ≫ f := by rw [Category.assoc, U.square_src]
  let w := h.sq.lift _ _ ew
  have wf {A} (a : I.arr A) : F.arr.app (w.app a) = U.arr.app a :=
    congrArg (·.app a) (h.sq.lift_fst _ _ ew)
  have ws {A} (a : I.arr A) : G.src.app (w.app a) = v.app (I.src.app a) :=
    congrArg (·.app a) (h.sq.lift_snd _ _ ew)
  have wt {A} (a : I.arr A) : G.tgt.app (w.app a) = v.app (I.tgt.app a) := by
    apply (Space.mono_iff_injective f).mp ‹_› A
    rw [← F.tgt, wf, U.tgt]
    rfl
  refine ⟨⟨w, ws, wt, ?_⟩, h.sq.lift_fst _ _ ew⟩
  intro A a b e'
  apply h.sq.app_ext
  · rw [wf, U.comp, F.comp]
    exact H.comp_congr (wf _).symm (wf _).symm
  · rw [ws, src_comp, src_comp, ws]

end Map.Cart

lemma restrict_cart_of_point [Mono f]
    (h : ∀ {A} (a : H.arr A) (x : X A), H.src.app a = f.app x → ∃ y, H.tgt.app a = f.app y) :
    (H.restrictMap f).Cart := by
  refine isPullback_of_app (Map.square_src _) ?_ ?_
  · intro A a b ha hb
    change Restrict.Arrow H f A at a b
    refine Restrict.Arrow.ext hb ?_ ha
    apply (Space.mono_iff_injective f).mp ‹_› A
    rw [← a.edge.tgt, ← b.edge.tgt]
    exact congrArg _ ha
  · intro A a x e
    obtain ⟨y, ey⟩ := h a x e
    exact ⟨⟨x, y, a, e, ey⟩, rfl, rfl⟩

/-- Restrict objects by requiring all points in `S`. Especially used for opens. -/
abbrev onSet (G : GD X) (S : Set X.Pt) : GD (X.onSet S).space :=
  G.restrict (X.onSet S).ι

abbrev onSetMap (G : GD X) (S : Set X.Pt) : Map (G.onSet S) G (X.onSet S).ι :=
  G.restrictMap (X.onSet S).ι

lemma Stable.cart_onSet {S : Set X.Pt} (hs : G.Stable S) : (G.onSetMap S).Cart := by
  refine restrict_cart_of_point (fun {A} a x e => ⟨⟨G.tgt.app a, fun p =>
    (hs (point a p)).mp ?_⟩, rfl⟩)
  rw [ptMap_point, e]
  exact x.2 p

end OAI.NumberTheory.Langlands.AG.GD
