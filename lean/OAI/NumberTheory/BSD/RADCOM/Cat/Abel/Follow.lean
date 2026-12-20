module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Universal

/-!
# Test transport for additive extension
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} {j : C.Map D} [j.PP] {F : C.Map E} [F.PP]

structure PairWin (j : C.Map D) [j.PP] (F : C.Map E) [F.PP] where
  tile : Tile C
  src : Window j tile
  tgt : Window F tile

structure Follows (P Q : PairWin j F) (f : D.Arr) (g : E.Arr) : Prop where
  src : f :ₒ P.src.obj ⟶ Q.src.obj
  tgt : g :ₒ P.tgt.obj ⟶ Q.tgt.obj
  tests {T a b} : Test P.src Q.src f T a b → Test P.tgt Q.tgt g T a b

variable [D.Reg] [j.Embeds] {P Q R : PairWin j F} {f f' : D.Arr} {g g' : E.Arr}

lemma has_follower [E.Reg] (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) (P Q : PairWin j F)
    (hf : f :ₒ P.src.obj ⟶ Q.src.obj) : ∃ g, Follows P Q f g := by
  obtain ⟨T, a, b, h, cov, factor⟩ := universal_test P.src Q.src hf
  obtain ⟨g, hg⟩ :=
    descend P.tgt Q.tgt (dom h.dom) h.left h.right cov h.compat
  refine ⟨g, hf, hg.on, ?_⟩
  intro S u v t
  obtain ⟨s, hs, rfl, rfl⟩ := factor S u v t
  exact hg.pre (dom t.dom) hs

namespace Follows

omit [D.Reg] [j.Embeds] in
lemma id (h : Follows P P P.src.obj.id g) : g = P.tgt.obj.id :=
  (h.tests (.id P.src)).unique (.id P.tgt) P.tile.cover_id

lemma add (h : Follows P Q f g) (k : Follows P Q f' g')
    {r} (l : Follows P Q (f + f') r) : r = g + g' := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_add P.src Q.src h.src k.src
  exact (l.tests (u.add v)).unique ((h.tests u).add (k.tests v)) cov

lemma comp (h : Follows P Q f g) (k : Follows Q R f' g')
    {r} (l : Follows P R (f' ⊚ f) r) : r = g' ⊚ g := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_comp P.src Q.src R.src h.src k.src
  exact (l.tests (v.comp u)).unique ((k.tests v).comp (h.tests u)) cov

lemma exactPair (h : Follows P Q f g) (k : Follows Q R f' g')
    (ex : Exact f f') : Exact g g' := by
  obtain ⟨_,_,_,u,cov⟩ := has_test P.src Q.src h.src
  obtain ⟨_,_,_,v,cov'⟩ := has_test Q.src R.src k.src
  exact (h.tests u).of_exact_core cov (k.tests v) cov' (u.exact_core cov v cov' ex)

end Follows

def PairWin.full {X} (d : j.Dom X) (d' : F.Dom X) : PairWin j F :=
  ⟨.all X, .full j X d, .full F X d'⟩

omit [D.Reg] [j.Embeds] in
lemma Follows.full {a : C.Arr} {dx dy dx' dy'}
    (h : Follows (j := j) (F := F)
      (.full (X := a.src) dx dx') (.full (X := a.tgt) dy dy') (j.arr a) g) :
    g = F.arr a :=
  (h.tests (.full dx dy a.on_self)).unique (.full dx' dy' a.on_self)
    (Tile.all a.src).cover_id

lemma Follows.full_im {X} {d : j.Dom X} {d' : F.Dom X}
    (h : Follows P (.full d d') f g) {U} (hu : U ≤ X.full) (im : f.im = j.cut U) :
    g.im = F.cut U := by
  have hf : f :ₒ P.src.obj ⟶ j.ob X := h.src
  obtain ⟨T,a,b,t,cov⟩ := has_test P.src (.full j X d) hf
  have t' : Test P.tgt (.full F X d') g T a b := h.tests t
  have e : U = imCore T (.all X) b := by
    apply reflect_eq d hu t.im_bound
    rw [← im, ← t.pull_im cov, Window.full_pull d (hf.tgt ▸ f.im_le_full)]
  have hg : g :ₒ P.tgt.obj ⟶ F.ob X := h.tgt
  rw [e, ← t'.pull_im cov, Window.full_pull d' (hg.tgt ▸ g.im_le_full)]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
