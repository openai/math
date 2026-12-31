module

public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Factorization into closed substages
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Langlands

open Space GD

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
variable {f f' : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ Z}

/-- Agreement of groupoid maps. -/
structure Agree (F : Map G H f) (F' : Map G H f') : Prop where
  obj : f = f'
  arr : F.arr = F'.arr

namespace Agree

variable {F : Map G H f} {F' : Map G H f'}

lemma symm (h : Agree F F') : Agree F' F :=
  ⟨h.obj.symm,h.arr.symm⟩

lemma eq {F' : Map G H f} (h : Agree F F') : F = F' := by
  cases F; cases F'; congr; exact h.arr

lemma cart (h : Agree F F') (hf : Cart F') : Cart F := by
  cases h.obj; rw [h.eq]; exact hf

lemma line (h : Agree F F') : linePull F = linePull F' := by
  cases h.obj; rw [h.eq]

lemma pull (h : Agree F F') (D : Stroke H) : D.pull F = D.pull F' := by
  cases h.obj; rw [h.eq]

lemma line_trans {J : Map H I g} {U : Map G I u}
    (h : Agree (F.trans J) U) (x : I.lineR) :
    linePull F (linePull J x) = linePull U x := by
  rw [← linePull_trans, h.line]

lemma list {J : Map H I g} {U : Map G I u}
    (h : Agree (F.trans J) U) (ls : List I.lineR) :
    (ls.map (linePull J)).map (linePull F) = ls.map (linePull U) := by
  simp only [List.map_map, Function.comp_def, h.line_trans]

end Agree

/-- Factorization of a cartesian map through a cartesian monomorphic image. -/
lemma Cart.factor {U : Map G I u} {J : Map H I g} (hu : Cart U) (hj : Cart J)
    (hg : Mono g) (e : f ≫ g = u) :
    ∃ F : Map G H f, Cart F ∧ Agree (F.trans J) U := by
  subst e
  have en : U.arr ≫ I.src = (G.src ≫ f) ≫ g := by rw [hu.pb.w, Category.assoc]
  let a := hj.pb.lift _ _ en
  have ea {A} (x : G.arr A) : J.arr.app (a.app x) = U.arr.app x :=
    congrArg (fun t => Space.Hom.app t x) (hj.pb.lift_fst ..)
  let F : Map G H f := {
    arr := a
    src := fun x => congrArg (fun t => Space.Hom.app t x) (hj.pb.lift_snd ..)
    tgt := fun x => (mono_iff_injective g).mp hg _ (by rw [← J.tgt, ea]; exact U.tgt x)
    comp := by
      intro A x y h
      have hm : Mono J.arr := hj.pb.mono_fst_of_mono
      apply (mono_iff_injective J.arr).mp hm
      rw [ea,U.comp,J.comp]
      congr 1
      · exact (ea _).symm
      · exact (ea _).symm
  }
  have eq : Agree (F.trans J) U := ⟨rfl,hj.pb.lift_fst ..⟩
  exact ⟨F, (eq.cart hu).of_trans hj, eq⟩

variable [ChartedAPI k]

lemma cart_restrict (hx : Charted X) (ha : H.Airy)
    (hf : ClosedImm f) (hs : H.Stable (Set.range (ptMap f))) :
    Cart (H.restrictMap f) := by
  have h := pb.isPullback H.src f
  obtain ⟨t,ht⟩ := hf.exists_lift (ha.base h hx).1.reduced
    (pb.fst .. ≫ H.tgt) (by
      rintro _ ⟨z,rfl⟩
      rw [ptMap_comp, ← hs _, ← ptMap_comp, h.w, ptMap_comp]
      exact ⟨_,rfl⟩)
  refine isPullback_of_app (by ext; simp) ?_ ?_
  · rintro A a b (e : a.val = b.val) e'
    refine Restrict.Arrow.ext e' ((mono_iff_injective f).mp hf.mono _ ?_) e
    exact a.edge.tgt.symm.trans (e ▸ b.edge.tgt)
  · intro A a x e
    obtain ⟨z,rfl,rfl⟩ := h.exists_app a x e
    exact ⟨⟨_,t.app z,_,e,congrArg (fun j => Space.Hom.app j z) ht.symm⟩,rfl,rfl⟩

lemma stage_restrict (hx : Charted X) (hy : Charted Y) (ha : H.Airy)
    (hf : ClosedImm f) (hs : H.Stable (Set.range (ptMap f))) :
    Stage H (H.restrict f) f :=
  ⟨hx, .of_closedImm hx hy hf, _, cart_restrict hx ha hf hs⟩

lemma proper_of_factor (hu : PQPProper u) (hg : Mono g) (e : f ≫ g = u) :
    PQPProper f := by
  subst e
  apply hu.base (show IsPullback (𝟙 X) f (f ≫ g) g from ?_)
  refine IsPullback.mk' (by simp) (by simp) ?_
  intro _ a b h
  exact ⟨a, Category.comp_id _, (cancel_mono g).mp (by rw [Category.assoc,h])⟩

lemma Stage.of_factor (hu : Stage I G u) (hj : Stage I H g)
    (hg : Mono g) (e : f ≫ g = u) : Stage H G f := by
  obtain ⟨_,hu'⟩ := hu.cart
  obtain ⟨_,hj'⟩ := hj.cart
  obtain ⟨_,hf,_⟩ := hu'.factor hj' hg e
  exact ⟨hu.charted, proper_of_factor hu.proper hg e, _, hf⟩

lemma Cart.closed_factor {U : Map G I u} {J : Map H I g} (hu : Cart U) (hj : Cart J)
    (hx : Charted X) (hg : ClosedImm g)
    (h : Set.range (ptMap u) ⊆ Set.range (ptMap g)) :
    ∃ (f : X ⟶ Y) (F : Map G H f), Cart F ∧ Agree (F.trans J) U := by
  obtain ⟨f,e⟩ := hg.exists_lift hx.reduced _ h
  exact ⟨_,hu.factor hj hg.mono e⟩

end Cup
end OAI.NumberTheory.Langlands.AG
