module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.EQC.Tensor

/-!
# Equivariant modules from local data

To specify an equivariant quasi-coherent module, it suffices to give it on
an "atlas" (any map locally surjective in the fpqc topology), with action
along arrows between points in the atlas.

This is a form of fpqc descent (it presents the action along arbitrary
arrows of the target groupoid, not only along e.g. pairs in a Čech nerve).
See `EQC.Atlas.exists_desc` for the object-level construction and
`EQC.exists_hom` for morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {H : GD Y} {f : X ⟶ Y}
variable {A B : CommAlgCat.{0} k}

namespace EQC

/-- Action given on a cover. -/
structure Atlas (H : GD Y) (f : X ⟶ Y) (M : QC X) where
  act {A : _} {x y : X A} {a} (h : H.Edge a (f.app x) (f.app y)) : M.obj x →ₗ[A] M.obj y
  id {A : _} (x : X A) (v : M.obj x) :
    act (H.edge_id (f.app x)) v = v
  trans {A : _} {x y z : X A} {a b c}
    (h : H.Edge a (f.app x) (f.app y)) (i : H.Edge b (f.app y) (f.app z))
    (j : H.Edge c (f.app x) (f.app z))
    (e : H.comp a b (h.link i) = c) (v : M.obj x) :
    act i (act h v) = act j v
  map {A B : _} {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
    (h : H.Edge a (f.app x) (f.app y)) (h' : H.Edge a' (f.app x') (f.app y'))
    (hx : X.map φ x = x') (hy : X.map φ y = y') (e : H.arr.map φ a = a')
    (v : M.obj x) : M.map φ hy (act h v) = act h' (M.map φ hx v)

namespace Atlas

variable {M : QC X} (S : Atlas H f M)
variable {a b c : H.arr A} {p q r : Y A} {x y x' y' : X A}

private def cocycle : QC.Cocycle (fun _ : Unit => f) (fun _ => M) where
  tr x y e := S.act (a := H.id.app (f.app x)) ⟨H.src_id _,(H.tgt_id _).trans e⟩
  refl x := S.id x
  trans _ _ _ _ _ := S.trans _ _ _ (H.comp_id ..)
  naturality φ _ := S.map φ _ _ _ _ (by rw [f.naturality,H.id.naturality])

variable {N : QC Y} (L : (QC.pull f).obj N ≅ M)

private def tag (e : f.app x = p) : N.obj p ≃ₗ[A] M.obj x :=
  (N.moveEquiv e.symm).trans (QC.appEquiv L x)

private lemma tag_map (e : f.app x = p)
    (φ : A ⟶ B) {p'} (hp : Y.map φ p = p') (e' : f.app (X.map φ x) = p') (v : N.obj p) :
    tag L e' (N.map φ hp v) = M.map φ rfl (tag L e v) := by
  subst p
  change L.hom.app _ (N.move _ (N.map ..)) = _
  rw [N.move_map]
  exact L.hom.naturality φ rfl v

private lemma tag_act
    (hc : S.cocycle.Compatible (fun _ => L))
    (e : f.app x = p) (e' : f.app x' = p)
    (h : H.Edge (H.id.app p) (f.app x) (f.app x')) (v : N.obj p) :
    S.act h (tag L e v) = tag L e' v := by
  subst p
  exact hc () () x x' e'.symm v

private lemma Ends (h : H.Edge a p q) (e : f.app x = p) (g : f.app y = q) :
    H.Edge a (f.app x) (f.app y) := ⟨h.src.trans e.symm,h.tgt.trans g.symm⟩

/-- Partial graph for the action. -/
private def Graph (h : H.Edge a p q) (v : N.obj p) (w : N.obj q) : Prop :=
  ∃ (x y : X A) (e : f.app x = p) (g : f.app y = q),
    tag L g w = S.act (Ends h e g) (tag L e v)

private lemma graph_all (hc : S.cocycle.Compatible (fun _ => L))
    (h : H.Edge a p q) {v : N.obj p} {w : N.obj q}
    (hg : S.Graph L h v w)
    (e' : f.app x' = p) (g' : f.app y' = q) :
    tag L g' w = S.act (Ends h e' g') (tag L e' v) := by
  obtain ⟨x,y,e,g,eq⟩ := hg
  rw [← tag_act S L hc g g' (Ends (H.edge_id q) g g'), eq,
    ← tag_act S L hc e e' (Ends (H.edge_id p) e e'),
    S.trans _ _ (Ends h e g') (H.comp_id ..),
    S.trans _ _ (Ends h e g') (H.id_comp ..)]

private lemma graph_map (h : H.Edge a p q) {v : N.obj p} {w : N.obj q}
    (hg : S.Graph L h v w)
    {p' q' : Y B} {a'} (φ : A ⟶ B) (h' : H.Edge a' p' q')
    (hp : Y.map φ p = p') (hq : Y.map φ q = q') (ea : H.arr.map φ a = a') :
    S.Graph L h' (N.map φ hp v) (N.map φ hq w) := by
  obtain ⟨x,y,e,g,eq⟩ := hg
  refine ⟨X.map φ x,X.map φ y,by rw [f.naturality,e,hp],by rw [f.naturality,g,hq],?_⟩
  rw [tag_map L g,tag_map L e,eq]
  exact S.map _ _ _ _ _ ea _

private abbrev ActionHom (H : GD Y) (N : QC Y) :=
  (QC.pull H.src).obj N ⟶ (QC.pull H.tgt).obj N

private def run (α : ActionHom H N) (h : H.Edge a p q) :
    N.obj p →ₗ[A] N.obj q := by
  obtain ⟨rfl,rfl⟩ := h
  exact α.appL a

private lemma map_run (α : ActionHom H N) (h : H.Edge a p q)
    {p' q' : Y B} {a'} (φ : A ⟶ B) (h' : H.Edge a' p' q')
    (hp : Y.map φ p = p') (hq : Y.map φ q = q') (ea : H.arr.map φ a = a')
    (v : N.obj p) :
    N.map φ hq (run α h v) = run α h' (N.map φ hp v) := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := h'
  exact (α.naturality φ ea v).symm

private def Works (α : ActionHom H N) :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ ⦃p q : Y A⦄ ⦃a⦄ (h : H.Edge a p q)
    ⦃x y : X A⦄ (e : f.app x = p) (g : f.app y = q) (v : N.obj p),
    tag L g (run α h v) = S.act (Ends h e g) (tag L e v)

private lemma exists_action (hc : S.cocycle.Compatible (fun _ => L))
    (hf : FpqcSurj f) :
    ∃ α, Works S L α := by
  refine Exists.imp ?_ (QC.exists_hom
    (fun a => S.Graph L (a := a) ⟨rfl,rfl⟩) ?_ ?_ ?_)
  · intro α hα A p q a h x y e g v
    obtain ⟨rfl,rfl⟩ := h
    apply (tag L g).eq_symm_apply.mp
    exact hα a ⟨x,y,e,g,(tag L g).apply_symm_apply _⟩
  · intro _ _ _ _ φ ea _ _ hg
    exact S.graph_map L _ hg φ _ _ _ ea
  · intro _ _ _ _ _ hv hw
    obtain ⟨x,y,e,g,eq⟩ := hv
    exact (tag L g).injective (eq.trans (graph_all S L hc _ hw e g).symm)
  · intro A a
    refine ((hf (H.src.app a)).and (hf (H.tgt.app a))).mono ?_
    rintro B φ ⟨⟨x,e⟩,⟨y,g⟩⟩
    rw [← H.src.naturality] at e
    rw [← H.tgt.naturality] at g
    have h : H.Edge (H.arr.map φ a) _ _ := ⟨e.symm,g.symm⟩
    exact ⟨(tag L g).symm.toLinearMap.comp ((S.act h).comp (tag L e).toLinearMap),
      fun v => ⟨x,y,e,g,(tag L g).apply_symm_apply _⟩⟩

variable {S L}

private lemma Works.id {α : ActionHom H N} (w : Works S L α) (hf : FpqcSurj f)
    (p : Y A) (v : N.obj p) :
    run α (H.edge_id p) v = v := by
  refine QC.eq_of_fLocal ((hf p).mono ?_)
  rintro B φ ⟨x,e⟩
  apply (tag L e).injective
  have h : H.Edge (H.id.app (f.app x)) (Y.map φ p) (Y.map φ p) := by
    rw [e]; exact H.edge_id _
  rw [map_run _ _ _ h rfl _ (by rw [e,H.id.naturality]),w h e e,S.id]

private lemma Works.trans {α : ActionHom H N} (w : Works S L α) (hf : FpqcSurj f)
    (h : H.Edge a p q) (i : H.Edge b q r) (j : H.Edge c p r)
    (e : H.comp a b (h.link i) = c) (v : N.obj p) :
    run α i (run α h v) = run α j v := by
  refine QC.eq_of_fLocal ((((hf p).and (hf q)).and (hf r)).mono ?_)
  rintro B φ ⟨⟨⟨x,g⟩,⟨y,l⟩⟩,⟨z,m⟩⟩
  apply (tag L m).injective
  rw [map_run _ _ _ (i.map φ) rfl _ rfl,map_run _ _ _ (h.map φ) rfl _ rfl,
    map_run _ _ _ (j.map φ) rfl _ rfl,w _ l m,w _ g l,w _ g m]
  exact S.trans _ _ _ (by rw [← e,H.map_comp]) _

variable (S)

/-- Descend equivariant module from an atlas. -/
lemma exists_desc (hf : FpqcSurj f) :
    ∃ (T : EQC H) (e : (QC.pull f).obj T.val ≅ M),
      ∀ ⦃A : CommAlgCat.{0} k⦄ ⦃x y : X A⦄ ⦃a⦄ (h : H.Edge a (f.app x) (f.app y)) (v),
        e.hom.app y (T.act h v) = S.act h (e.hom.app x v) := by
  obtain ⟨N,L,hL⟩ := S.cocycle.exists_glue hf.joint
  obtain ⟨α,w⟩ := S.exists_action (L ()) hL hf
  let T : EQC H := {
    val := N
    act h := run α h
    act_bij {A p q a} h := by
      refine Function.bijective_iff_has_inverse.mpr ⟨run α h.inv,fun v => ?_,fun v => ?_⟩
      · rw [w.trans hf _ _ (H.edge_id p) (by rw [H.comp_inv,h.src]),w.id hf]
      · rw [w.trans hf _ _ (H.edge_id q) (by rw [H.inv_comp,h.tgt]),w.id hf]
    act_act := w.trans hf
    map_act φ h := map_run α h φ
  }
  exact ⟨T,L (),fun _ _ _ _ h => w h rfl rfl⟩

end Atlas

private lemma id_act_move (T : EQC H) {p q : Y A} (e : p = q)
    (h : H.Edge (H.id.app p) p q) (v : T.val.obj p) :
    T.act h v = T.val.move e v := by
  subst q
  exact T.act_id v

/-- Descend equivariant homomorphism from an atlas. -/
lemma exists_hom {T R : EQC H} (hf : FpqcSurj f)
    (g : (QC.pull f).obj T.val ⟶ (QC.pull f).obj R.val)
    (hg : ∀ ⦃A : CommAlgCat.{0} k⦄ ⦃x y : X A⦄ ⦃a⦄
      (h : H.Edge a (f.app x) (f.app y)) (v),
      g.app y (T.act h v) = R.act h (g.app x v)) :
    ∃ u : T ⟶ R, (QC.pull f).map u.hom = g := by
  obtain ⟨u,e⟩ := hf.joint.exists_qc_hom (fun _ => g) (by
    intro _ _ A x y e v
    have h : H.Edge (H.id.app (f.app x)) (f.app x) (f.app y) :=
      ⟨H.src_id _,(H.tgt_id _).trans e⟩
    erw [← id_act_move _ e h,← id_act_move _ e h,hg])
  rw [← e ()] at hg
  have aux {A} {p q : Y A} {x y : X A} {a} (h : H.Edge a p q)
      (i : f.app x = p) (j : f.app y = q) (v) :
      u.app q (T.act h v) = R.act h (u.app p v) := by
    subst p q
    exact hg h v
  refine ⟨⟨u,?_⟩,e ()⟩
  intro A p q a h v
  refine QC.eq_of_fLocal (((hf p).and (hf q)).mono ?_)
  rintro B φ ⟨⟨x,i⟩,⟨y,j⟩⟩
  rw [← u.naturality,T.map_act _ _ (h.map φ) rfl _ rfl,
    R.map_act _ _ (h.map φ) rfl _ rfl, ← u.naturality, aux _ i j]

end EQC
end OAI.NumberTheory.Langlands.AG
