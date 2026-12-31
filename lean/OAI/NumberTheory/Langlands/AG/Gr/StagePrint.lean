module

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.StageResolve
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.StageFlame
public import OAI.NumberTheory.Langlands.AG.Gr.List

/-! # The spanning-frame resolution -/

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k]
    {X G P J : Space k} [Gr G] [Gr J]
    {ι : Type} {A : CommAlgCat.{0} k}

@[expose] public def Rep.pc [Finite ι] (r : Rep G ι) (a : Ac G X) : EQC a.gd where
  val := table X ι
  act {_ _ _ g} _ := r.act g.1
  act_bij {_ _ _ g} _ := ⟨(Function.LeftInverse.injective (r.inv_mul g.1)), fun x =>
    ⟨_,r.mul_inv g.1 x⟩⟩
  act_act _ _ _ e x := by subst_vars; exact (r.mul ..).symm
  map_act _ _ _ _ _ e x := by subst_vars; exact (r.map ..).symm

namespace Ac

private def adjust {a : Ac J X} (M : EQC a.gd) {col : J ⟶ knob k} (hc : IsHom col) :
    EQC a.gd where
  val := M.val
  act {A _ _ g} h := (show A from (col.app g.1)⁻¹.val) • (M.act h)
  act_bij {A _ _ g} h := by
    let u : Aˣ := (col.app g.1)⁻¹
    exact (MulAction.bijective u).comp (M.act_bij h)

  act_act {_ _ _ _ g i j} h h' h'' e x := by
    subst j
    simp only [LinearMap.smul_apply,map_smul, M.act_act h h' h'' rfl]
    rw [← mul_smul,show (a.gd.comp g i (h.link h')).1 = i.1*g.1 from rfl,hc.mul,mul_inv_rev]
    rfl
  map_act {_ _ _ _ _ _ g i} φ h h' e d l x := by
    subst i
    simp only [LinearMap.smul_apply,M.val.map_smul',M.map_act φ h h' e d rfl]
    rw [show (a.gd.arr.map φ g).1 = J.map φ g.1 from rfl,col.naturality,← base_inv]
    rfl

end Ac

/-- A spanning matrix torsor (after perfection). -/
public structure Press (p : ℕ) (r : Rep G ι) (n : ℕ)
    {π : J ⟶ G} (hπ : IsHom π) (c : Ac J P) where
  color : J ⟶ knob k
  hom : IsHom color
  scalar (A : CommAlgCat.{0} k) [PerfectRing A p] (u : Aˣ) :
    ∃ j : J A, π.app j = 1 ∧ color.app j = u
  spool : P ⟶ cards k ι n
  span {A : CommAlgCat.{0} k} (v : P A) :
    Submodule.span A (Set.range (spool.app v)) = ⊤
  exact (A : CommAlgCat.{0} k) [PerfectRing A p] (v : cards k ι n A) :
    Submodule.span A (Set.range v) = ⊤ → ∃! x, spool.app x = v
  steer {A : CommAlgCat.{0} k} (j : J A) (x : P A) (i) :
    spool.app (c.act j x) i =
      (color.app j).val • r.act (π.app j) (spool.app x i)


namespace Press
open Ac

variable {p n : ℕ} {r : Rep G ι} {a : Ac G X} {c : Ac J P}
  {π : J ⟶ G} {hπ : IsHom π} (D : Press p r n hπ c) (L : ELine a.gd)

public def wrap : ELine (c.prod (a.along hπ)).gd :=
  let N := L.pull (gdMap (c.prod (a.along hπ)) a (f := Space.prod.snd) hπ (fun _ _ _ => rfl))
  ⟨adjust N.sheaf D.hom,N.isLine⟩

variable [Finite ι]

public abbrev reels (r : Rep G ι) (L : ELine a.gd) := (r.pc a).tensor L.sheaf

private def melt {x : X A} (v : L.val.Frame x) :
    (ι → A) ≃ₗ[A] (reels r L).val.obj x :=
  (TensorProduct.rid A _).symm.trans
    (TensorProduct.congr (LinearEquiv.refl A _) v.coeffL.symm)

private lemma pour {x : X A} (v : L.val.Frame x) (m) :
    melt (r := r) L v m = m ⊗ₜ[A] v.vec := rfl

private lemma span_e {α M N : Type} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    (e : M ≃ₗ[A] N) (f : α → M) (h : Submodule.span A (Set.range f) = ⊤) :
    Submodule.span A (Set.range (e ∘ f)) = ⊤ := by
  change Submodule.span A (Set.range (e.toLinearMap ∘ f)) = _
  rw [Set.range_comp,← Submodule.map_span,h,Submodule.map_top,LinearMap.range_eq_top]
  exact e.surjective

private def render {x : X A} (u : P A) (v : L.val.Frame x) :
    (reels r L).val.frames n A where
  x := x
  v := (melt L v) ∘ D.spool.app u
  span := span_e _ _ (D.span _)


private lemma stamped [PerfectRing A p] {x : X A} (v : L.val.Frame x)
    (z : (reels r L).val.frames n A) (h : z.x = x) :
    ∃! u, D.render L u v = z := by
  obtain ⟨w,m,s⟩ := z
  change w = x at h
  subst w
  let e := melt (r := r) L v
  obtain ⟨u,hu,b⟩ := D.exact A _ (span_e e.symm m s)
  refine ⟨u,QC.Frame.ext rfl ?_,?_⟩
  · intro i
    change e (D.spool.app u i) = m i
    rw [hu]; exact e.apply_symm_apply _
  · intro a h
    have q : e ∘ D.spool.app a = m := eq_of_heq (QC.Frame.mk.inj h).2
    exact b a (funext fun i => e.injective ((congrFun q i).trans (e.apply_symm_apply _).symm))

private def printCard : lamp (D.wrap L).val ⟶ (reels r L).val.frames n where
  app z := D.render L z.1.1 (x := z.1.2) ⟨z.2.coeffL⟩
  naturality := by
    rintro A B φ ⟨⟨u,x⟩,v⟩
    refine QC.Frame.ext rfl (fun i => ?_)
    change D.spool.app (P.map φ u) i ⊗ₜ[B] ((v.map φ rfl).vec : L.sheaf.val.obj (X.map φ x)) =
      (reels r L).val.map φ rfl (D.spool.app u i ⊗ₜ[A] (v.vec : L.sheaf.val.obj x))
    erw [D.spool.naturality,QC.Line.Frame.vec_map]
    exact (QC.tensor_map_tmul (M := (r.pc a).val) (N := L.sheaf.val) (x := x)
      φ rfl (D.spool.app u i) v.vec).symm


variable {Y : Space k} {f : P ×ₛ X ⟶ Y}
  (H : IsTorsor.Lobby f (D.wrap L)) (t : (c.prod (a.along hπ)).IsTorsor f)

private lemma tune :
    (flame H t).Equivariant ((carry (reels r L) n).along hπ) (D.printCard L) := by
  rintro A j ⟨⟨u,x⟩,v⟩
  let g := π.app j
  let y := a.act g x
  have e : (c.prod (a.along hπ)).gd.Edge (j,(u,x)) (u,x) (c.act j u,y) := ⟨rfl,rfl⟩
  rw [flame_mk H t j e]
  refine QC.Frame.ext rfl (fun i => ?_)
  let m := D.spool.app u i
  have h : a.gd.Edge (g,x) x y := ⟨rfl,rfl⟩
  change D.spool.app (c.act j u) i ⊗ₜ[A] ((blaze e v).vec : L.sheaf.val.obj y) =
    ((r.pc a).tensor L.sheaf).act h (m ⊗ₜ[A] (v.vec : L.sheaf.val.obj x))
  erw [EQC.tensor_act_tmul, D.steer, vec_blaze]

  let s : Aˣ := D.color.app j
  let z := L.sheaf.act h v.vec
  change (s.val • r.act g m) ⊗ₜ[A] ((s⁻¹.val) • z) = r.act g m ⊗ₜ[A] z
  rw [TensorProduct.smul_tmul_smul,Units.mul_inv,one_smul]

private def tuck {x : X A} (u : P A) (v : L.val.Frame x) : lamp (D.wrap L).val A :=
  ⟨(u,x),⟨v.coeffL⟩⟩

omit [Finite ι] in
private lemma tuck_turn {x : X A} (u : P A) (v : L.val.Frame x)
    (j : J A) (h : π.app j = 1) :
    (flame H t).act j (D.tuck L u v) =
      D.tuck L (c.act j u) (v.scale ((D.color.app j)⁻¹)) := by
  have g : a.gd.Edge (π.app j,x) x x :=
    ⟨rfl, by change a.act _ x = _; rw [h]; exact a.one_act _⟩
  have e : (c.prod (a.along hπ)).gd.Edge (j,(u,x)) (u,x) (c.act j u,x) :=
    ⟨rfl,Prod.ext rfl g.tgt⟩
  unfold tuck
  rw [flame_mk H t j e]
  refine congrArg (Sigma.mk _) (QC.Line.Frame.ext _ _ ?_)
  erw [vec_blaze]
  change (D.color.app j)⁻¹.val • L.sheaf.act g v.vec = (v.scale _).vec
  rw [QC.Line.Frame.vec_scale]
  congr 1
  generalize π.app j = i at *
  subst i
  exact L.sheaf.act_id _


omit [Finite ι] in
private lemma cases_tuck (z : lamp (D.wrap L).val A) :
    ∃ (x : X A) (u : P A) (v : L.val.Frame x), z = D.tuck L u v :=
  ⟨_,_,⟨z.2.coeffL⟩,rfl⟩

public lemma prints : ∃ g, Covers p hπ g (flame H t) (carry (reels r L) n) := by
  refine ⟨_, D.tune L H t, ?_, ?_⟩
  · intro A _ x
    apply ((lamp.torsor L.val).surj x.x).mono
    rintro B φ ⟨⟨y,v⟩,e⟩ _
    obtain ⟨u,h⟩ := (D.stamped L v (((reels r L).val.frames n).map φ x) e.symm).exists
    exact ⟨D.tuck L u v,h⟩
  · intro A _ w z h
    obtain ⟨x,u,v,rfl⟩ := D.cases_tuck L w
    obtain ⟨x',u',v',rfl⟩ := D.cases_tuck L z
    obtain rfl : x = x' := congrArg QC.Frame.x h
    obtain ⟨j,e,i⟩ := D.scalar A (v.ratio v')⁻¹
    have k := D.tune L H t j (D.tuck L u v)
    have turn := D.tuck_turn L H t u v j e
    rw [i,inv_inv,v.scale_ratio] at turn
    rw [turn] at k
    change D.render L (c.act j u) v' = (carry _ _).act (π.app j) _ at k
    rw [e,one_act,h] at k

    obtain rfl : c.act j u = u' := (D.stamped L v' (D.render L u' v') rfl).unique k rfl
    exact ⟨_,e,turn⟩

end OAI.NumberTheory.Langlands.AG.Gr.Press
