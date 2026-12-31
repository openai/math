module

public import OAI.NumberTheory.Langlands.AG.FrameNorm
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-!
# Extraction via moving frames
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open Set Function Filter _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {Z : Space k} {Γ : Type} [Group Γ] {f : Y ⟶ X} {A : CommAlgCat.{0} k}

private lemma comp_tail {a b c : G.arr A} (e : b = c)
    {h : G.tgt.app a = G.src.app b} {h' : G.tgt.app a = G.src.app c} :
    G.comp a b h = G.comp a c h' := by cases e; rfl

lemma Extracts.pull (h : G.Extracts) (F : Map H G f) (hc : F.Cart) :
    H.Extracts := by
  intro y
  obtain ⟨U, hy, hu, ⟨M⟩⟩ := h (f.app y)
  let V := ptMap f ⁻¹' U
  refine ⟨V, hy, by simpa only [map_zero] using hu.pull F, ?_⟩
  let a := ClearAux.onPre f U
  obtain ⟨b, e₁, e₂⟩ := hc.sq.exists_lift (a ≫ M.m) (Y.onSet V).ι (by
    ext A x
    exact M.src (a.app x))
  have src {A} (x : (Y.onSet V).space A) : H.src.app (b.app x) = x.val :=
    congrArg (·.app x) e₂
  have im {A} (x : (Y.onSet V).space A) :
      F.arr.app (b.app x) = M.m.app (a.app x) :=
    congrArg (·.app x) e₁
  refine ⟨⟨b, src, fun x y _ e => hc.sq.app_ext ?_ ?_⟩⟩
  · rw [im x, F.comp]
    exact (comp_tail (im y)).trans (M.covariant (a.app x) (a.app y) (e.push F))
  · rw [H.src_comp, e.src, src]

lemma FrameCover.pull_cover [ChartedAPI k] {p : Z ⟶ X} (P : G.FrameCover p Γ)
    (hx : Charted X) (F : Map H G f) (hc : F.Cart) (hy : Charted Y) :
    Nonempty (H.FrameCover (pb.snd p f) Γ) := by
  let D := (P.action.equivariant_pull F).map
  have hd : D.Cart := by
    refine .of_trans ?_ P.action.cart
    exact ((D.trans P.action.map).cart_congr ((P.action.pull F).map.trans F)
      (pb.isPullback p f).w rfl).mpr ((P.action.pull F).cart.trans hc)
  let r := pb.fst p f
  let q := pb.snd p f
  let R (g : Γ) : pb p f ⟶ pb p f :=
    pb.lift (r ≫ P.right g) q (by rw [Category.assoc, P.over]; exact (pb.isPullback ..).w)
  refine ⟨{
    charted := P.charted.pb hy hx _ _
    cover := P.cover.base (pb.isPullback ..)
    action := P.action.pull F
    extracts := P.extracts.pull D hd
    right := R
    one := ?_
    mul := ?_
    equivariant := ?_
    transitive := ?_
    family := ?_
  }⟩
  · refine Space.hom_ext ?_
    intro A x
    exact Subtype.ext (Prod.ext (congrArg (·.app (r.app x)) P.one) rfl)
  · intro g h
    refine Space.hom_ext ?_
    intro A x
    exact Subtype.ext (Prod.ext (congrArg (·.app (r.app x)) (P.mul g h)) rfl)
  · intro g
    refine ⟨fun _ => rfl, ?_⟩
    intro A a y e
    exact Subtype.ext (Prod.ext ((P.equivariant g).act (F.arr.app a) y.val.1 _) rfl)
  · intro x y e
    obtain ⟨g, hg⟩ := P.transitive x.val.1 y.val.1
      (x.prop.trans ((congrArg f.app e).trans y.prop.symm))
    exact ⟨g, Subtype.ext (Prod.ext hg e)⟩
  · obtain ⟨T, ht, a, e, ha⟩ := P.family
    let b : pb p f ×ₛ T ⟶ pb p f :=
      pb.lift (prod.lift (prod.fst ≫ r) prod.snd ≫ a) (prod.fst ≫ q)
        (by rw [Category.assoc, e]; ext A x; exact x.1.prop)
    refine ⟨T, ht, b, rfl, fun g => ?_⟩
    obtain ⟨t, ht⟩ := ha g
    exact ⟨t, fun A y => Subtype.ext (Prod.ext (ht A y.val.1) rfl)⟩

namespace Moving

variable {U : Set X.Pt} (M : G.Moving U)

abbrev target : (X.onSet U).space ⟶ X := M.m ≫ G.tgt

lemma edge (x : (X.onSet U).space A) :
    G.Edge (M.m.app x) x.val (M.target.app x) :=
  ⟨M.src x, rfl⟩

lemma stable_iff {S} (hs : G.Stable S) (x : (X.onSet U).space.Pt) :
    ptMap (X.onSet U).ι x ∈ S ↔ ptMap M.target x ∈ S := by
  have e : M.m ≫ G.src = (X.onSet U).ι := hom_ext fun _ _ => M.src _
  rw [← e, ptMap_comp, hs, ← ptMap_comp]

lemma move (L : ELine G) (s : L.sheaf.val.Sec) :
    EPic.Cut (L.pull (G.onSetMap U)).cls (ptMap M.target ⁻¹' s.nonvanishing) := by
  let t₀ {A} (x : (X.onSet U).space A) :=
    (L.sheaf.actEquiv (M.edge x)).symm (s.eval (M.target.app x))
  have te {A} (x : (X.onSet U).space A) :
      L.sheaf.act (M.edge x) (t₀ x) = s.eval (M.target.app x) :=
    (L.sheaf.actEquiv _).apply_symm_apply _
  let t : (L.pull (G.onSetMap U)).sheaf.val.Sec := {
    eval := t₀
    naturality := by
      intro _ _ x y φ h
      have hx : X.map φ x.val = y.val := congrArg Subtype.val h
      have hy : X.map φ (M.target.app x) = M.target.app y := by rw [← M.target.naturality, h]
      refine (L.sheaf.act_bij (M.edge y)).1 ?_
      refine (L.sheaf.map_act φ (M.edge x) (M.edge y) hx hy
        (by rw [← M.m.naturality, h]) _).symm.trans ?_
      rw [te, te, s.naturality]
  }
  refine EPic.cut_cls.mpr ⟨t, ?_, ?_⟩
  · intro _ x y _ h
    have h' := h.push (G.onSetMap U)
    have eq := M.covariant x y h'
    have e : M.target.app x = M.target.app y :=
      (congrArg G.tgt.app eq.symm).trans (G.tgt_comp ..)
    have hx : G.Edge (M.m.app x) x.val (M.target.app y) := ⟨M.src x, e⟩
    refine (L.sheaf.act_bij (M.edge y)).1 ?_
    refine (L.sheaf.act_act h' (M.edge y) hx eq (t₀ x)).trans ?_
    refine (L.sheaf.act_move rfl e (M.edge x) hx _).trans ?_
    rw [te, s.move_eval]
    exact (te y).symm
  · ext p
    induction p using Pt.inductionField with | point _ x =>
      rw [mem_preimage, ptMap_point, Sec.nonvanishing_field, Sec.nonvanishing_field, ← te x]
      exact (map_eq_zero_iff _ (L.sheaf.act_bij (M.edge x)).1).not.symm

end Moving

variable [ExtensionAPI]

lemma Moving.move_global [ChartedAPI k] (hb : G.TileBase)
    {U : Set X.Pt} (M : G.Moving U) (hc : (0 : EPic G).Cut U)
    (L : ELine G) (s : L.sheaf.val.Sec) :
    L.cls.Cut (ptMap (X.onSet U).ι '' (ptMap M.target ⁻¹' s.nonvanishing)) := by
  obtain ⟨P, e, t, ht, hU⟩ := hc
  obtain ⟨u, hu, hv⟩ := EPic.cut_cls.mp (M.move L s)
  obtain ⟨n, h⟩ := clear_integral hb P L ht hU hu
  rwa [e, smul_zero, add_zero, hv] at h

variable [AmpleAPI] [ChartDimAPI k] [IsAlgClosed k]

lemma FrameCover.extract (hb : G.TileBase) (P : G.FrameCover f Γ)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : VirtuallyP p Γ)
    (L : ELine G) (ha : Ample L.val) {U : Set X.Pt} (ho : IsOpen U)
    (hs : G.Stable U) (hne : U.Nonempty) :
    ∃ W, W.Nonempty ∧ (EPicR.cls L).Shade W ∧ W ⊆ U := by
  obtain ⟨y, hy⟩ := P.charted.ground_point_in (ho.preimage (continuous_ptMap f))
    (hne.preimage P.cover.pt)
  obtain ⟨V, hyv, hc, ⟨M⟩⟩ := P.extracts y
  obtain ⟨z, ez⟩ := (range_ptMap_onSet _).symm.subset hyv
  let F := P.action.map
  have st := hs.preimage F
  have hz : ptMap f (ptMap M.target z) ∈ U := (M.stable_iff st z).mp (by rwa [ez])
  obtain ⟨n, s₀, hn, hsz, hsub, -⟩ := ha.basis ho hz
  let N := L.pow n
  let s : N.sheaf.val.Sec := s₀
  have cut := M.move_global (hb.pull F P.action.cart P.charted) hc (N.pull F) (s.pull f)
  change (N.pull F).cls.Cut (ptMap _ '' (_ ⁻¹' (s.pull f).nonvanishing)) at cut
  rw [s.nonvanishing_pull N.isLine.isBundle] at cut
  obtain ⟨t, ht, e⟩ := EPic.cut_cls.mp cut
  obtain ⟨W, hw, hsh, hsub⟩ := P.norm N p hp hb (s := t) (U := U) ⟨ht, by
    change t.nonvanishing ⊆ _
    rw [e]
    rintro _ ⟨a, ha, rfl⟩
    exact (M.stable_iff st _).mpr (hsub ha)⟩ (by
      intro he
      change t = 0 at he
      rw [he, Sec.nonvanishing_zero] at e
      exact notMem_empty _ (e.symm.subset ⟨z, hsz, ez⟩))
  refine ⟨W, hw, ?_, hsub⟩
  change (EPicR.cls (L.pow n)).Shade W at hsh
  rw [EPicR.cls, ELine.cls_pow, map_zsmul, ← Int.toNat_of_nonneg hn.le, natCast_zsmul] at hsh
  exact (EPicR.Shade.nsmul_iff (show 0 < n.toNat by omega)).mp hsh

lemma FrameCover.rich_lemma (hb : G.TileBase) (P : G.FrameCover f Γ)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : VirtuallyP p Γ) :
    G.Rich := by
  intro Y H g F hc hy y hpr L ha U ho hs hU
  obtain ⟨Q⟩ := P.pull_cover hb.obj F hc hy
  obtain ⟨W, hn, hw, hsub⟩ := Q.extract (hb.pull F hc hy) p hp L ha ho hs ⟨_, hU⟩
  exact ⟨W, hpr.mem_of_isOpen hw.stable hw.isOpen hn, hw, hsub⟩

end OAI.NumberTheory.Langlands.AG.GD
