module

public import OAI.NumberTheory.Langlands.DG.Booth
public import OAI.NumberTheory.Langlands.DG.PlayRestrict

/-!
# Posting a concert

Produces a concert on diagrams; compatibility at each vertex.
No claim of coherence, so arbitrary choices of promotions suffice.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
open _root_.CategoryTheory
open scoped Ac

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A] {K : Shape}

/-- A diagram concert by postcomposition. -/
structure Concert.Posts (s : Concert D A) (t : Concert (K ⤇ D) A) : Prop where
  actor (a) : t.actor a = (s.actor a).post K
  map {a b} (f : Mor a b) (X : Diag K D) (i : K.Obj) :
    Aligned (atV (((t.data.map f).app X).untri) i)
      ((s.data.map f).app (X.ob i)).untri
  assoc (a b) (X : Diag K D) (i : K.Obj) :
    Aligned (atV (((t.data.assoc a b).app X).hom.untri) i)
      ((s.data.assoc a b).app (X.ob i)).hom.untri
  unit (X : Diag K D) (i : K.Obj) :
    Aligned (atV ((t.data.unit.app X).hom.untri) i)
      (s.data.unit.app (X.ob i)).hom.untri

def Play.concert (S : Play D A) : Concert D A :=
  ⟨S.orch,S.perform⟩

lemma Play.concert_actor (S : Play D A) (a) :
    S.concert.actor a = S.obj a :=
  OverAF.basic_enh _

attribute [local irreducible] Play.post
private lemma of_play (S : Play D A) (T : Play (K ⤇ D) A)
    (o : ∀ a, T.obj a = (S.obj a).post K)
    (m : ∀ {a b} (f : Mor a b) (X : Diag K D), Aligned (atV (T.map f) X) (preMap X (S.map f)))
    (m₂ : ∀ a b (X : Diag K D),
      Aligned (atV (T.assoc a b).hom X) (preMap X (S.assoc a b).hom))
    (m₃ : ∀ (X : Diag K D), Aligned (atV T.unit.hom X) (preMap X S.unit.hom)) :
    S.concert.Posts T.concert where
  actor a := by rw [Play.concert_actor, Play.concert_actor,o]
  map f X i := by
    have h := ((m f X).vertex i).trans (.of_eq (atV_preMap ..))
    exact h
  assoc a b X i := by
    have h := ((m₂ a b X).vertex i).trans (.of_eq (atV_preMap ..))
    exact h
  unit X i := by
    have h := ((m₃ X).vertex i).trans (.of_eq (atV_preMap ..))
    exact h

lemma Play.posts (S : Play D A) (K : Shape) :
    S.concert.Posts (S.post K).concert :=
  of_play _ _ (S.post_obj K) (S.post_map_atV K) (S.post_assoc_atV K) (S.post_unit_atV K)

namespace OverAF
variable {f g : AF D.triCat.ac D.triCat.ac}
  {k l : AF (K ⤇ D).triCat.ac (K ⤇ D).triCat.ac}
  {F : OverAF f} {G : OverAF g} {L : OverAF k} {M : OverAF l}
  (ek : L.enh = F.enh.post K) (el : M.enh = G.enh.post K)

include ek el

lemma promoted_post {t : AT f g} (h : F.promoted G t) :
    ∃ u, L.promoted M u ∧ ∀ (X : Diag K D) (i : K.Obj),
      Aligned (atV (u.app X).untri i) (t.app (X.ob i)).untri := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨_, L.promoted_under M (Aligned.adjust (post2 K a) ek.symm el.symm), ?_⟩
  intro X i
  have h := ((Aligned.adj (post2 K a) ek.symm el.symm).vertex X).trans (Play.aligned_atV_post2 ..)
  have z := (h.vertex i).trans (.of_eq (atV_preMap ..))
  exact z

lemma promoted_post_iso {t : AI f g} (h : F.promoted G t.hom) :
    ∃ u : AI k l, L.promoted M u.hom ∧ ∀ (X : Diag K D) (i : K.Obj),
      Aligned (atV (u.app X).hom.untri i) (t.app (X.ob i)).hom.untri := by
  obtain ⟨a,rfl⟩ := promoted_iso h
  refine ⟨_, L.promoted_underIso M
    (Aligned.changeIso (post2 K a.hom) ek.symm el.symm), ?_⟩
  intro X i
  have h := ((changeIso_aligned (post2 K a.hom) ek.symm el.symm).vertex X).trans
    (Play.aligned_atV_post2 ..)
  have z := (h.vertex i).trans (.of_eq (atV_preMap ..))
  exact z

end OverAF

namespace Concert

variable (s : Concert D A)

private lemma make
    (g : A → AF (K ⤇ D).triCat.ac (K ⤇ D).triCat.ac)
    (F : ∀ a, OverAF (g a))
    (e : ∀ a, (F a).enh = (s.perform.obj a).enh.post K) :
    ∃ t : Concert (K ⤇ D) A, s.Posts t := by
  have d (a b) : ((F a).seq (F b)).enh =
      ((s.perform.obj a).seq (s.perform.obj b)).enh.post K := by
    rw [OverAF.seq_enh,e,e,OverAF.seq_enh,DGCat.Obj.comp_post]
  have c : (OverAF.id (K ⤇ D)).enh = (OverAF.id D).enh.post K := by
    rw [OverAF.id_enh,OverAF.id_enh,DGCat.Obj.eta_post]
  choose m mp me using fun (a b) (f : Mor a b) =>
    OverAF.promoted_post (e a) (e b) (s.perform.arrow f)
  choose w wp we using fun a b =>
    OverAF.promoted_post_iso (d a b) (e _) (s.perform.assoc a b)
  obtain ⟨z,zp,ze⟩ := OverAF.promoted_post_iso (e _) c s.perform.unit
  exact ⟨⟨⟨g,m _ _,w,z⟩,⟨F,mp _ _,wp,zp⟩⟩,e,me _ _,we,ze⟩

lemma exists_posts (K : Shape) : ∃ t : Concert (K ⤇ D) A, s.Posts t :=
  s.make _ (fun a => .basic ((s.actor a).post K)) (fun _ => OverAF.basic_enh _)

lemma act_map (a) {X Y : D.triCat.ac} (g : Mor X Y) :
    (s.actor a).h.map g.untri = (s.data.obj a).map g :=
  (s.perform.obj a).act g

def vertAF (D : DGCat.{0}) [Stable D] (i : K.Obj) :=
  acFunctor (vert D i).h

lemma vert_map {i : K.Obj} {X Y : (K ⤇ D).triCat.ac} (f : Mor X Y) :
    (vertAF D i).map f = atV f.untri i := rfl

namespace Posts

variable {s} {t : Concert (K ⤇ D) A} (h : s.Posts t) (i : K.Obj)
include h

lemma obj (a : A) (X : (K ⤇ D).triCat.ac) :
    s.data.obj a (vertAF D i X) = vertAF D i (t.data.obj a X) := by
  change (s.actor a).ob _ = ((t.actor a).ob X).ob i
  erw [h.actor, DGCat.Obj.post_ob]
  rfl

lemma natural (a : A) {X Y : (K ⤇ D).triCat.ac} (f : Mor X Y) :
    Aligned ((s.data.obj a).map ((vertAF D i).map f)).untri
      ((vertAF D i).map ((t.data.obj a).map f)).untri := by
  have z := (Aligned.enh (h.actor a) f.untri).vertex i
  have z := z.trans (Aligned.of_eq (atV_post_enh ..))
  have z := z.symm.trans ((Aligned.of_eq (t.act_map _ f)).vertex i)
  have z := (Aligned.of_eq (s.act_map _ ((vertAF D i).map f))).symm.trans z
  have e := vert_map (i := i) ((t.data.obj a).map f)
  have z := z.trans (.of_eq e.symm)
  exact z

end Posts

def castA {x y : D.triCat.ac} (p : x = y) : IsoA x y :=
  acIso (eqToIso p)

lemma castA_sq {x y u v : D.triCat.ac} {f : Mor x y} {g : Mor u v}
    (h : Aligned f.untri g.untri) (p : x = u) (q : y = v) :
    f ≫ₐ (castA q).hom = (castA p).hom ≫ₐ g :=
  h.sq p q

lemma castA_seq (b : AF D.triCat.ac D.triCat.ac) {x y z}
    (p : x = y) (q : b y = z) :
    b.map (castA p).hom ≫ₐ (castA q).hom =
      (castA ((congrArg b p).trans q)).hom := by
  subst y z
  exact (Mor.seq_aid (b.map (aid x))).trans (b.map_aid x)

namespace Posts

variable {s} {t : Concert (K ⤇ D) A} (h : s.Posts t) (i : K.Obj)

def link (a : A) :
    (vertAF D i).Link (vertAF D i) (t.data.obj a) (s.data.obj a) :=
  ⟨⟨fun X => castA (h.obj i a X), fun f => castA_sq (h.natural i a f) _ _⟩⟩

def bridge : t.data.Bridge s.data (vertAF D i) where
  square := h.link i
  map f X := by
    exact castA_sq (h.map f X i).symm (h.obj i _ X) (h.obj i _ X)
  unit X := by
    exact castA_sq (h.unit X i).symm (h.obj i _ X) rfl
  assoc a b X := by
    change _ = ((s.data.obj b).map (castA (h.obj i a X)).hom ≫ₐ
      (castA (h.obj i b _)).hom) ≫ₐ _
    rw [castA_seq]
    exact castA_sq (h.assoc a b X i).symm _ (h.obj i _ X)

end Posts
end Concert
end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.DG.Concert.Posts
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
open _root_.CategoryTheory
open scoped Ac

variable {C D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  {s : Concert D A} {t : Concert (C.bar ⤇ D) A} (h : s.Posts t)

def line (X : Enh C D) {i j : C.Obj} (g : i ⟶ j) :
    Mor (vertAF D i X) (vertAF D j X) :=
  X.h.map g

lemma on_line (a : A) (X : Enh C D) {i j : C.Obj} (g : i ⟶ j) :
    (s.data.obj a).map (line X g) ≫ₐ ((h.link j a).cmp.app X).hom =
      ((h.link i a).cmp.app X).hom ≫ₐ line (t.data.obj a X) g := by
  have e : (show Enh C D from t.data.obj a X) = (s.actor a).comp X := by
    change (t.actor a).ob X = _
    rw [h.actor,DGCat.Obj.post_ob]
  have z := (Aligned.enh e g).trans (Aligned.comp_enh ..)
  have z := z.trans (.of_eq (s.act_map a (line X g)))
  exact castA_sq z.symm (h.obj i a X) (h.obj j a X)

end OAI.NumberTheory.Langlands.DG.Concert.Posts
