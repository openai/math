module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Light
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.PointOrth

/-!
# Encoding an arrow as a diagram

Only need naturality in vertices to get the factorization through a return.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

set_option backward.isDefEq.lazyProjDelta false

variable {R S C D : DGCat.{0}} {F G : Enh S C}

abbrev endpt (A : Enh S (arrow ⤇ C)) (i : arrow.Obj) : Enh S C :=
  (vert (K := arrow) C i).enh.comp A

structure Torch (A : Enh S (arrow ⤇ C)) (f : F ⟶ G) : Prop where
  left : endpt A false = F
  right : endpt A true = G
  vertex (x) : Aligned (atV f x) (A.ob x).arr

lemma torch_swap (X : Diag arrow (S ⇉ C)) :
    Torch ((swapDiag arrow S.bar C).obj X) X.arr where
  left := by rw [endpt, Strict.enh_comp, post_vert_swap_obj]
  right := by rw [endpt, Strict.enh_comp, post_vert_swap_obj]
  vertex x := by
    rw [ob_swap]
    exact (Aligned.of_eq ((vert C x).post_arm X arrow.arrow_gen)).symm

lemma emit (f : F ⟶ G) : ∃ A, Torch A f := by
  rw [← arrow.mk_arr f]
  exact ⟨_,torch_swap _⟩

lemma see (A : Enh S (arrow ⤇ C)) :
    ∃ X Y, ∃ v : X ⟶ Y, Torch A v := by
  obtain ⟨z,rfl⟩ := obj_swap_surjective A
  exact ⟨_,_,_,torch_swap z⟩

variable {A : Enh S (arrow ⤇ C)} {f : F ⟶ G}

lemma Torch.pre (h : Torch A f) (p : Enh R S) :
    Torch (A.comp p) (preMap p f) where
  left := by rw [← h.left]; exact (DGCat.Obj.comp_assoc _ A p).symm
  right := by rw [← h.right]; exact (DGCat.Obj.comp_assoc _ A p).symm
  vertex x := by rw [atV_preMap]; exact h.vertex (p.ob x)

lemma endpt_post (p : Enh C D) (i : arrow.Obj) :
    endpt ((p.post arrow).comp A) i = p.comp (endpt A i) := by
  unfold endpt
  rw [← DGCat.Obj.comp_assoc,Strict.enh_comp,DGCat.Obj.vert_post,DGCat.Obj.comp_assoc]

lemma Torch.post (h : Torch A f) (p : Enh C D) :
    Torch ((p.post arrow).comp A) (postMap p f) where
  left := by rw [endpt_post,h.left]
  right := by rw [endpt_post,h.right]
  vertex x := by
    rw [atV_postMap]
    exact ((h.vertex x).map p.h).trans
      (Aligned.of_eq (p.comp_arm (A.ob x) arrow.arrow_gen)).symm

lemma Torch.taken (h : Torch A f)
    {A' : Enh S (arrow ⤇ C)} {F' G' : Enh S C} {g : F' ⟶ G'}
    (k : Torch A' g) (e : A ≅ A')
    (ext : ∀ {u v : F ⟶ G}, (∀ x, atV u x = atV v x) → u = v) : Taken f g := by
  rcases h with ⟨rfl,rfl,ft⟩
  rcases k with ⟨rfl,rfl,gt⟩
  refine ⟨postMap (vert (K := arrow) C false).enh e.hom,
    postMap (vert (K := arrow) C true).enh e.inv, ext fun x => ?_⟩
  rw [atV_comp, atV_comp, atV_postMap, atV_postMap, Strict.enh_h_map, Strict.enh_h_map]
  rw [(ft x).eq, (gt x).eq]
  change (A.ob x).arr = atV (atV e.hom x) false ≫ (A'.ob x).arr ≫ atV (atV e.inv x) true
  rw [← Category.assoc, ← arrow.naturality (atV e.hom x), Category.assoc,
      ← atV_comp, ← atV_comp, Iso.hom_inv_id, atV_id, atV_id, Category.comp_id]

abbrev leg (C : DGCat.{0}) (i : arrow.Obj) : (arrow ⤇ C) ⟶ C :=
  (vert (K := arrow) C i).arr

/-- DMap-level criterion for extending an arrow between two functors restricted
along a direct-to-full upgrade. The criterion may be verified in a
larger category, e.g., by mapping into a bounded ultraproduct. -/
def Lamps (d : R ⟶ S) (x y : S ⟶ C) (p : C ⟶ D) : Prop :=
  ∀ a : R ⟶ (arrow ⤇ C),
    a ≫ leg C false = d ≫ x →
    a ≫ leg C true = d ≫ y →
    ∃ z : S ⟶ (arrow ⤇ D),
       d ≫ z = a ≫ p.diag arrow ∧
       z ≫ leg D false = x ≫ p ∧ z ≫ leg D true = y ≫ p

lemma leg_eq (A : Enh S (arrow ⤇ C)) (i) :
    DMap.mk A ≫ leg C i = DMap.mk (endpt A i) :=
  (DMap.mk_comp _ A).symm

lemma Lamps.burn {d : Enh R S} {p : Enh C D}
    (l : Lamps (DMap.mk d) (DMap.mk F) (DMap.mk G) (DMap.mk p))
    (ext : ∀ {u v : p.comp (F.comp d) ⟶ p.comp (G.comp d)},
      (∀ x, atV u x = atV v x) → u = v) (i : F.comp d ⟶ G.comp d) :
    ∃ X Y, ∃ v : X ⟶ Y, Nonempty (p.comp F ≅ X) ∧ Nonempty (p.comp G ≅ Y) ∧
      Taken (postMap p i) (preMap d v) := by
  obtain ⟨a,h⟩ := emit i
  obtain ⟨z,e,x,y⟩ := l (DMap.mk a)
    (by rw [leg_eq,h.left,DMap.mk_comp]) (by rw [leg_eq,h.right,DMap.mk_comp])
  obtain ⟨X,Y,v,k⟩ := see z.rep
  refine ⟨X,Y,v,DMap.mk_eq.mp ?_,DMap.mk_eq.mp ?_,?_⟩
  · rw [DMap.mk_comp, ← k.left, ← leg_eq,DMap.mk_rep,x]
  · rw [DMap.mk_comp, ← k.right, ← leg_eq,DMap.mk_rep,y]
  · have eq : DMap.mk ((p.post arrow).comp a) = DMap.mk (z.rep.comp d) := by
      rw [DMap.mk_comp,DMap.mk_comp,DMap.mk_rep,e,DMap.diag_mk]
    exact (h.post p).taken (k.pre d) (DMap.mk_eq.mp eq).some ext

open LatticeModifications

lemma Upgrade.returns_lamps [Stable C] [Stable D] [Seal.RelativeLaw]
    {B : SealBase} {o s : Seal B} {d : Enh o.S s.S} (u : Upgrade o s d)
    {w : Set (Price C.triCat)} {z : Set (Price D.triCat)} (a : Finish w) (b : Finish z)
    {X Y : Enh s.S C} (c : ClosePair s w X Y) {p : Enh C D} (r : Displays w z p)
    (l : Lamps (DMap.mk d) (DMap.mk X) (DMap.mk Y) (DMap.mk p)) :
    Returns o s d X Y := by
  refine ⟨u.before a c,u.injects a c,fun f => ?_⟩
  have e := light u.direct b ((c.pre u.covers).post r)
  obtain ⟨_,_,v,x,y,t⟩ := l.burn (fun h => e.ext (fun _ => h _)) f
  exact u.lure a b c r f v x y t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
