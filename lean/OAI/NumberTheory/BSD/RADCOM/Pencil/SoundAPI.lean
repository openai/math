module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Fine/Sound wrappers and push of products

For common usage patterns, in particular Gram calculations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet
variable {T : Tower} {C D : Sheet}
variable {F G H : Pen T C} {P : C.Ob → Prop} {R : D.Ob → Prop}

section Push
variable [C.Linear KB] [D.Linear KB] (L : C.Map D) [L.ExactOn] [L.Linear KB]

lemma Fine.push (h : F.Fine) (hd : F.All L.Dom) : (F.push L).Fine :=
  ⟨h.ex.push L hd, h.linear.push L hd, h.nonempty⟩

lemma Fine.pushT [L.Total] (h : F.Fine) : (F.push L).Fine :=
  h.push L (F.all_dom _)

lemma Sound.push (h : F.Sound P) (hd : ∀ X, P X → L.Dom X)
    (hr : ∀ X, P X → R (L.ob X)) : (F.push L).Sound R :=
  (h.fine.push L (fun _ hu => hd _ (h.all hu))).sound fun _ hu => hr _ (h.all hu)

lemma Sound.pushT [L.Total] (h : F.Sound P) (hr : ∀ X, P X → R (L.ob X)) :
    (F.push L).Sound R :=
  h.push L (fun _ _ => L.dom_all _) hr

end Push

section Product
variable [C.Tensor] [D.Tensor] (L : C.Map D) [L.Sym] [L.StrictMul]

lemma Joint.push (j : H.Joint F G) (hf : F.All L.Dom) (hg : G.All L.Dom) :
    (H.push L).Joint (F.push L) (G.push L) where
  supp := j.supp
  disjoint := j.disjoint
  mem := j.mem
  obj hu hv := by
    simp only [push_obj]
    rw [j.obj hu hv, L.ob_mul (hf hu) (hg hv)]
  map hu hu' hv hv' hs ht := by
    simp only [push_map]
    rw [j.map hu hu' hv hv' hs ht]
    refine L.arr_mul ?_ ?_ ?_ ?_
    · rw [src_map]; exact hf hu
    · rw [tgt_map]; exact hf hu'
    · rw [src_map]; exact hg hv
    · rw [tgt_map]; exact hg hv'

lemma Joint.pushT [L.Total] (j : H.Joint F G) : (H.push L).Joint (F.push L) (G.push L) :=
  j.push L (F.all_dom _) (G.all_dom _)

lemma Product.push (j : H.Product F G) (hf : F.All L.Dom) (hg : G.All L.Dom) :
    (H.push L).Product (F.push L) (G.push L) :=
  ⟨j.toJoint.push L hf hg, j.dom⟩

lemma Product.pushT [L.Total] (j : H.Product F G) :
    (H.push L).Product (F.push L) (G.push L) :=
  j.push L (F.all_dom _) (G.all_dom _)

lemma IsOne.push [C.Linear KB] [D.Linear KB] [L.ExactOn] [L.Linear KB] (h : F.IsOne) :
    (F.push L).IsOne := by
  have ha : F.All L.Dom := by
    intro u hu
    rw [h.dom, Set.mem_singleton_iff] at hu
    rw [hu,h.obj]
    exact L.dom_one
  exact ⟨h.toEx.push L ha, h.toLinear.push L ha, h.supp, h.dom,
    by rw [push_obj,h.obj,L.ob_one]⟩

end Product

variable [C.Linear KB]
variable {D' : Set (HMat ℕ)} {S : Finset ℕ} {b : HMat ℕ}
variable {Q : QMat ℕ ℕ} {f : ℕ → ℕ} {X : C.Ob}

namespace Fine
variable (h : F.Fine)
include h

lemma over (hs : D' ⊆ F.dom) (hd : Domain F.supp D') (hne : D'.Nonempty) :
    (F.over D').Fine :=
  ⟨h.ex.over hs hd, h.linear.over hs, hne⟩

lemma slice (hs : S ⊆ F.supp) (hne : (F.slice S b).dom.Nonempty) :
    (F.slice S b).Fine :=
  ⟨h.ex.slice hs _, h.linear.slice _ _, hne⟩

lemma shift (hb : b.Width F.supp) : (F.shift b).Fine := by
  apply h.slice (Finset.Subset.refl _)
  obtain ⟨u,hu⟩ := h.nonempty
  exact ⟨u-b,(h.width hu).sub hb, by simpa⟩

section Pull
variable [T.BasicLaws]

lemma pull (hq : FitsPull S F.supp Q) (hne : (F.pull S Q b).dom.Nonempty) :
    (F.pull S Q b).Fine :=
  ⟨h.ex.pull hq _, h.linear.pull _ _ _, hne⟩

lemma ren (hf : ∀ i ∈ S, color (f i) = color i) (hm : Set.MapsTo f S F.supp)
    (hne : (F.ren S f).dom.Nonempty) : (F.ren S f).Fine :=
  ⟨h.ex.ren hf hm, h.linear.ren _ _, hne⟩

lemma renAdd (hf : ∀ i ∈ S, color (f i) = color i) (hm : Set.MapsTo f S F.supp)
    (hne : (F.renAdd S f b).dom.Nonempty) : (F.renAdd S f b).Fine :=
  ⟨h.ex.renAdd hf hm _, h.linear.renAdd _ _ _, hne⟩

end Pull

variable [C.Tensor] [C.Compatible KB]

lemma tensR (hx : X.Flat) : (F.tensR X).Fine :=
  ⟨h.ex.tensR hx, h.linear.tensR _, h.nonempty⟩

lemma tensL (hx : X.Flat) : (F.tensL X).Fine :=
  ⟨h.ex.tensL hx, h.linear.tensL _, h.nonempty⟩

end Fine

namespace Sound
variable (h : F.Sound P)
include h

lemma over (hs : D' ⊆ F.dom) (hd : Domain F.supp D') (hne : D'.Nonempty) :
    (F.over D').Sound P :=
  (h.fine.over hs hd hne).sound fun _ hu => h.all (hs hu)

lemma slice (hs : S ⊆ F.supp) (hne : (F.slice S b).dom.Nonempty) :
    (F.slice S b).Sound P :=
  (h.fine.slice hs hne).sound fun _ hu => h.all hu.2

lemma shift (hb : b.Width F.supp) : (F.shift b).Sound P :=
  (h.fine.shift hb).sound fun _ hu => h.all hu.2

section Pull
variable [T.BasicLaws]

lemma pull (hq : FitsPull S F.supp Q) (hne : (F.pull S Q b).dom.Nonempty) :
    (F.pull S Q b).Sound P :=
  (h.fine.pull hq hne).sound fun _ hu => h.all hu.2

lemma ren (hf : ∀ i ∈ S, color (f i) = color i) (hm : Set.MapsTo f S F.supp)
    (hne : (F.ren S f).dom.Nonempty) : (F.ren S f).Sound P :=
  (h.fine.ren hf hm hne).sound fun _ hu => h.all hu.2

lemma renAdd (hf : ∀ i ∈ S, color (f i) = color i) (hm : Set.MapsTo f S F.supp)
    (hne : (F.renAdd S f b).dom.Nonempty) : (F.renAdd S f b).Sound P :=
  (h.fine.renAdd hf hm hne).sound fun _ hu => h.all hu.2

end Pull

variable [C.Tensor] [C.Compatible KB]

lemma tensR (hx : X.Flat) (hc : ∀ A, P A → P (A * X)) : (F.tensR X).Sound P :=
  (h.fine.tensR hx).sound fun _ hu => hc _ (h.all hu)

lemma tensL (hx : X.Flat) (hc : ∀ A, P A → P (X * A)) : (F.tensL X).Sound P :=
  (h.fine.tensL hx).sound fun _ hu => hc _ (h.all hu)

end Sound

end OAI.NumberTheory.BSD.RADCOM.Pen
