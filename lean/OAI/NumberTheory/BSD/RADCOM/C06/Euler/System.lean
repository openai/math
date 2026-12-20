module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Valid
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor

/-!
# Tensoriality and positivity of the Euler system

For tuned tests `Y` and a pen sound for the object property preserved
under tensoring with tests, the extended Euler system has

* `Tuned.tensorial`
* `Tuned.positive` at any domain point if invariant nonnegative
* binding compatibility `ext_bind`, `gram_bind`

Also

* iso invariance `ext_iso`, `gram_iso`
* additivity `ext_ses`, `gram_ses` for SES on common domain
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
variable {T : Tower} {C : Sheet} {F G H : Pen T C}

namespace Pen

variable [C.Tensor] (F : Pen T C) (Y : Tests T C) (ν : C.Ob → ℝ)

lemma gram_on (W) : (F.gram Y ν W).On F.supp := Eul.gram_on ..

lemma continuous_gram : Continuous (F.gram Y ν) := Eul.continuous_gram ..

end Pen

namespace Tests.Tuned
variable [T.Laws] [Pen.Laws] [C.Tensor] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {Y : Tests T C} {P : C.Ob → Prop} {ν : C.Ob → ℝ} {J : PSys}
variable (h : Y.Tuned J P ν) {S A : Finset Edge} {W U : HMat ℕ}
include h

lemma prod_fine (hf : F.Fine) (hs : Fresh F.supp S) : (F.prod (Y S)).Fine := by
  have r := h.ready hf hs
  have g := h.fine hs.batch
  exact ⟨r.ex hf.ex g.ex, r.linear, r.product.nonempty hf.nonempty g.nonempty⟩

lemma prod_joint (hf : F.Fine) (hs : Fresh F.supp S) : (F.prod (Y S)).Joint F (Y S) :=
  (h.ready hf hs).product.toJoint

omit [T.Laws] [Pen.Laws] [C.Reg] [C.Compatible KB] in
lemma prod_supp (hs : Fresh F.supp S) : (F.prod (Y S)).supp = F.supp ∪ footprint S := by
  rw [Pen.prod_supp, h.supp hs.batch]

section
variable (hf : F.Sound P)
include hf

lemma prod_sound (hs : Fresh F.supp S) : (F.prod (Y S)).Sound P :=
  (h.prod_fine hf.fine hs).sound
    ((h.ready hf.fine hs).all h.kClosed (fun _ hu _ hv => h.closed (hf.all hu) hs.batch hv))

lemma ext_shell (hs : Fresh F.supp S) :
    (F.extSys Y ν S).Shell (F.supp ∪ footprint S) :=
  h.prod_supp hs ▸ (h.prod_sound hf hs).shell_ep h.additiveOn

lemma ext_eval (hs : Fresh F.supp S) (hw : W ∈ (F.prod (Y S)).dom) :
    F.extSys Y ν S W = ν ((F.prod (Y S)).obj W) :=
  (h.prod_sound hf hs).ep_eq h.additiveOn hw

lemma ext_split (hs : Fresh F.supp S) (hw : W.On F.supp) (hu : U.On (footprint S)) :
    F.extSys Y ν S (W + U) = F.ep ν W * J S U := by
  refine hf.cone.split (h.fine hs.batch).cone
    (h.ext_shell hf hs).pins.ink (hf.ink_ep h.additiveOn)
    (h.test.shell hs.batch.fresh).pins.ink ?_ W U hw (h.supp hs.batch ▸ hu)
  intro W U hw hu
  have j := h.prod_joint hf.fine hs
  rw [h.ext_eval hf hs (j.mem hw hu), j.obj hw hu, h.scale (hf.all hw) hs.batch hu,
    hf.ep_eq h.additiveOn hw]

lemma ext_empty : F.extSys Y ν ∅ = F.ep ν := by
  have hp := (h.ext_shell hf (.empty _)).pins
  simp only [footprint_empty, Finset.union_empty] at hp
  refine hf.cone.ext hp (hf.pins_ep h.additiveOn) ?_
  intro W hw
  simpa [h.test.emp] using h.ext_split hf (.empty _) (hf.width hw).on (HMat.on_zero _)

lemma positive (hn : ∀ X, P X → 0 ≤ ν X) (hw : W ∈ F.dom) :
    PositiveAt F.supp (F.extSys Y ν) W where
  «on» := (hf.width hw).on
  sunny {S} hs :=
    .of_eps (HMat.diagId (footprint S)) fun _ hε =>
      (h.prod_sound hf hs).sunny_ep h.additiveOn hn
        ((h.prod_joint hf.fine hs).mem hw (h.diag_mem hs.batch hε))

lemma ext_bind (hs : Fresh F.supp S) (ha : Fresh (F.supp ∪ footprint S) A) :
    (F.prod (Y S)).extSys Y ν A = F.extSys Y ν (S ∪ A) := by
  have ha' : Fresh (F.prod (Y S)).supp A := h.prod_supp hs ▸ ha
  have hd := ha.disjoint.mono_left Finset.subset_union_right
  have g := h.prod_sound hf hs
  have l := h.prod_sound g ha'
  have r := h.prod_sound hf (hs.append ha)
  have jl := h.prod_joint g.fine ha'
  have jl' := h.prod_joint hf.fine hs
  have jr := h.prod_joint hf.fine (hs.append ha)
  have jr' := (h.product hs.batch ha.batch hd).toJoint
  obtain ⟨_, hi, -⟩ := jl.assoc jl' jr jr' l.lex r.lex
    hf.board (h.fine hs.batch).board (h.fine ha.batch).board
  exact l.iso_ep h.additiveOn r (jl.assoc_supp jl' jr jr') hi

lemma gram_bind (hs : Fresh F.supp S) (W) :
    (F.prod (Y S)).gram Y ν W =
      gram (F.supp ∪ footprint S) ((F.extSys Y ν).bind S) W := by
  rw [Pen.gram, h.prod_supp hs]
  exact gram_congr (fun _ ha => h.ext_bind hf hs ha) _

lemma tensorial : Tensorial J F.supp (F.extSys Y ν) where
  shell := h.ext_shell hf
  split hs ha hw hu := by
    rw [← h.ext_bind hf hs ha]
    exact h.ext_split (h.prod_sound hf hs) (h.prod_supp hs ▸ ha) (h.prod_supp hs ▸ hw) hu


variable (hg : G.Sound P) (he : F.supp = G.supp)
  {a : HMat ℕ → C.Arr} (hi : F.Iso G a)
include hg he hi

lemma ext_iso (hs : Fresh F.supp S) :
    F.extSys Y ν S = G.extSys Y ν S :=
  (h.prod_sound hf hs).iso_ep h.additiveOn (h.prod_sound hg (he ▸ hs))
    (by rw [Pen.prod_supp, Pen.prod_supp, he])
    (hi.prodMap (.refl _) (h.ready hf.fine hs) (h.ready hg.fine (he ▸ hs)) he rfl).1

lemma gram_iso (W) : F.gram Y ν W = G.gram Y ν W := by
  rw [Pen.gram, Pen.gram, ← he]
  exact gram_congr (fun _ => h.ext_iso hf hg he hi) _

end

end Tests.Tuned

namespace Pen.Sound
variable [T.Laws] [Laws] [C.Linear KB] {P : C.Ob → Prop} {ν : C.Ob → ℝ}

lemma grid_ses_ep (hf : F.Sound P) (hg : G.Sound P) (hh : H.Sound P)
    {s} (ef : F.supp = s) (eg : G.supp = s) (eh : H.supp = s)
    (hn : AdditiveOn P ν)
    {a b : HMat ℕ → C.Arr} (ha : F.Hom G a) (hb : G.Hom H b)
    {D} (hd : Grid s D) (ne : D.Nonempty) (sub : D ⊆ F.dom ∩ G.dom ∩ H.dom)
    (se : ∀ w ∈ D, ShortExact (a w) (b w)) :
    G.ep ν = F.ep ν + H.ep ν := by
  have d : Domain s (F.dom ∩ G.dom ∩ H.dom) :=
    .inter (.inter (ef ▸ hf.domain) (eg ▸ hg.domain)) (eh ▸ hh.domain)
  have si := d.hull_subset sub
  have ses := (ha.mono (fun _ h => (si h).1)).shortExact_of_grid
    (hb.mono (fun _ h => ⟨(si h).1.2, (si h).2⟩))
    hf.lex hg.lex hh.ex si hd rfl se
  refine (hd.hull.cone (ne.mono hd.subset_hull)).ext (eg ▸ hg.pins_ep hn)
    (.add (ef ▸ hf.pins_ep hn) (eh ▸ hh.pins_ep hn)) ?_
  intro w hw
  obtain ⟨⟨f,g⟩,k⟩ := si hw
  rw [Poly.add_apply, hg.ep_eq hn g, hf.ep_eq hn f, hh.ep_eq hn k]
  exact hn.add (ha.on ⟨f,g⟩) (hb.on ⟨g,k⟩) (ses w hw) (hf.all f) (hg.all g) (hh.all k)

end Pen.Sound

namespace Tests.Tuned
variable [T.Laws] [Pen.Laws] [C.Tensor] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {Y : Tests T C} {P : C.Ob → Prop} {ν : C.Ob → ℝ} {J : PSys} {S : Finset Edge}
variable (h : Y.Tuned J P ν)
  (hf : F.Sound P) (hg : G.Sound P) (hh : H.Sound P)
  (ef : F.supp = G.supp) (eh : H.supp = G.supp)
  {a b : HMat ℕ → C.Arr} (ha : F.Hom G a) (hb : G.Hom H b)
  (se : ∀ ⦃w⦄, w ∈ F.dom → w ∈ G.dom → w ∈ H.dom → ShortExact (a w) (b w))
include h hf hg hh ef eh ha hb se

lemma ext_ses (hs : Fresh G.supp S) :
    G.extSys Y ν S = F.extSys Y ν S + H.extSys Y ν S := by
  have sf : Fresh F.supp S := ef ▸ hs
  have sk : Fresh H.supp S := eh ▸ hs
  have y := h.fine hs.batch
  have i := (Pen.Iso.refl (Y S)).toHom
  have r := h.ready hg.fine hs
  obtain ⟨ha', ea⟩ := ha.prodMap i (h.ready hf.fine sf) r ef rfl
  obtain ⟨hb', eb⟩ := hb.prodMap i r (h.ready hh.fine sk) eh.symm rfl
  have d : Pen.Domain G.supp (F.dom ∩ G.dom ∩ H.dom) :=
    .inter (.inter (ef ▸ hf.domain) hg.domain) (eh ▸ hh.domain)
  have c : IsCone G.supp (F.dom ∩ G.dom ∩ H.dom) :=
    .inter (.inter (ef ▸ hf.cone) hg.cone) (eh ▸ hh.cone)
  refine (h.prod_sound hf sf).grid_ses_ep (h.prod_sound hg hs) (h.prod_sound hh sk)
    (by rw [Pen.prod_supp, ef]) (Pen.prod_supp ..) (by rw [Pen.prod_supp, eh])
    h.additiveOn ha' hb'
    (d.grid.boxDom y.domain.grid r.disjoint)
    (Pen.boxDom_nonempty c.nonempty y.nonempty) ?_ ?_
  · rintro _ ⟨_,⟨⟨f,g⟩,k⟩,_,hv,rfl⟩
    exact ⟨⟨(h.prod_joint hf.fine sf).mem f hv, (h.prod_joint hg.fine hs).mem g hv⟩,
      (h.prod_joint hh.fine sk).mem k hv⟩
  · rintro _ ⟨_,⟨⟨f,g⟩,k⟩,_,hv,rfl⟩
    rw [ea ⟨f,g⟩ ⟨hv,hv⟩, eb ⟨g,k⟩ ⟨hv,hv⟩]
    exact (h.flat hs.batch hv).shortExact_mul_id (se f g k)

lemma gram_ses (W) :
    G.gram Y ν W = F.gram Y ν W + H.gram Y ν W := by
  rw [Pen.gram, Pen.gram, Pen.gram, ef, eh]
  exact gram_add (fun _ => h.ext_ses hf hg hh ef eh ha hb se) _

end Tests.Tuned
end OAI.NumberTheory.BSD.RADCOM
