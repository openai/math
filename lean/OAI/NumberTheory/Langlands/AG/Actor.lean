module

public import OAI.NumberTheory.Langlands.AG.BlowupBasic
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.GD.Invariance

/-! # Action on a blowup -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X}


namespace GD

/-- Invariance after principalization. -/
def Surcharge (G : GD X) (I : QIdeal X) : Prop :=
  ∀ ⦃Z : Space k⦄, Charted Z → ∀ a : Z ⟶ G.arr, (I.pull (a ≫ G.src)).Principal →
    I.pull (a ≫ G.src) = I.pull (a ≫ G.tgt)

variable {I : QIdeal X}

lemma KeepsIdeal.surcharge (s : G.KeepsIdeal I) : G.Surcharge I :=
  fun _ _ a _ => s.pull a

lemma Surcharge.via (s : G.Surcharge I) (h : Charted Z)
    {a : Z ⟶ G.arr} {b : Z ⟶ X} (e : a ≫ G.src = b) (p : (I.pull b).Principal) :
    I.pull (a ≫ G.tgt) = I.pull b := by
  subst b; exact (s h a p).symm

lemma Surcharge.keeps (s : G.Surcharge I) (g : G.Airy)
    {f : Y ⟶ X} (B : G.Action f) (hy : Charted Y) (hp : (I.pull f).Principal) :
    B.gd.KeepsIdeal (I.pull f) := by
  have e := s.via (g.pb f hy).1 (pb.isPullback ..).w (hp.pull _)
  have eq : B.action ≫ f = pb.fst _ _ ≫ G.tgt := Space.hom_ext fun _ _ => B.app_act ..
  rw [← eq] at e
  exact e.symm

end GD

namespace IsBlowup
open GD
variable {I : QIdeal X} {f : Y ⟶ X} (h : IsBlowup I f) (g : G.Airy)

section
variable (s : G.Surcharge I)

include h
private lemma density (b : Z ⟶ Y) (hb : IsOpenMap (ptMap b)) :
    Dense (I.pull (b ≫ f)).good := by
  rw [QIdeal.pull_comp,QIdeal.good_pull]
  exact h.dense.preimage hb

include h g s

private lemma liftAct :
    ∃ t : pb G.src f ⟶ Y, t ≫ f = pb.fst _ _ ≫ G.tgt := by
  obtain ⟨hc,ho⟩ := g.pb f h.domain
  apply ExistsUnique.exists
  apply h.universal _ hc.blowTest
  · rw [s.via hc (pb.isPullback ..).w (h.principal.pull _)]
    exact h.principal.pull _
  · rw [s.via hc (pb.isPullback ..).w (h.principal.pull _)]
    exact h.density _ ho

lemma existsAct' : Nonempty (G.Action f) := by
  obtain ⟨t,ht⟩ := h.liftAct g s
  refine ⟨⟨fun a y ha => t.app ⟨(a,y), ha⟩,
    fun a y ha => congrArg (fun r => r.app ⟨(a,y),ha⟩) ht,
    fun φ a y ha => t.naturality φ ⟨(a,y),ha⟩, ?_, ?_⟩⟩
  · intro A x y e
    rw [G.src_id] at e
    subst x
    let i := pb.lift (f ≫ G.id) (𝟙 Y) (f := G.src) (g := f)
      (Space.hom_ext fun _ _ => G.src_id _)
    have : i ≫ t = 𝟙 Y :=
      h.endo_eq (by rw [Category.assoc,ht]; exact Space.hom_ext fun _ _ => G.tgt_id _)
    exact congrArg (fun r => r.app y) this
  · -- test over composable pairs
    let a := pb.fst G.src f
    let c := pb.snd G.src f
    let P := pb G.src (a ≫ G.tgt)
    let b : P ⟶ G.arr := pb.fst ..
    let d : P ⟶ _ := pb.snd ..
    have hab : (d ≫ a) ≫ G.tgt = b ≫ G.src := (pb.isPullback G.src (a ≫ G.tgt)).w.symm
    let q := G.stackArr (d ≫ a) b hab
    obtain ⟨qs,qt⟩ := GD.stackEdge hab

    have qc : q ≫ G.src = (d ≫ c) ≫ f := qs.trans (congrArg (d ≫ ·) (pb.isPullback G.src f).w)
    have bd : b ≫ G.src = (d ≫ t) ≫ f := by rw [← hab, Category.assoc d t, ht]; rfl
    obtain ⟨hc,ho⟩ := g.pb f h.domain
    obtain ⟨hc',ho'⟩ := g.pb (a ≫ G.tgt) hc
    have he : pb.lift _ _ qc ≫ t = pb.lift _ _ bd ≫ t := by
      refine h.hom_ext ?_ hc'.blowTest ?_
      · rw [Category.assoc,Category.assoc,ht]
        exact qt
      · rw [Category.assoc,ht,← Category.assoc,pb.lift_fst,s.via hc' qc (h.principal.pull _)]
        apply h.density
        rw [ptMap_comp']
        exact ho.comp ho'
    intro A x y z e e'
    let p : P A := ⟨(y,⟨(x,z),e'⟩),e.symm⟩
    exact congrArg (fun r => r.app p) he

/-- Induced action on an invariant blowup. -/
def action' : G.Action f := Classical.choice (h.existsAct' g s)

omit g in
lemma equivariant' {W : Space k} {l : W ⟶ Z} {H : GD Z} {k' : Z ⟶ X}
    (A : H.Action l) (B : G.Action f) (m : Map H G k')
    (a : W ⟶ Y) (e : a ≫ f = l ≫ k') (w : Charted W)
    (g' : H.Airy) (d : Dense (I.pull (l ≫ k')).good) :
    A.Equivariant B m a := by
  let b := pb.snd H.src l
  let c := pb.fst H.src l ≫ m.arr
  have be : c ≫ G.src = (b ≫ a) ≫ f := Space.hom_ext fun _ u =>
    (m.src u.val.1).trans ((congrArg _ u.2).trans (congrArg (fun r => r.app u.val.2) e.symm))
  have ce : c ≫ G.tgt = (A.action ≫ a) ≫ f := by
    rw [Category.assoc _ a,e]
    exact Space.hom_ext fun _ u => (m.tgt _).trans (congrArg _ (A.app_act _ _ u.2).symm)
  obtain ⟨hc,ho⟩ := g'.pb l w
  have he : A.action ≫ a = pb.lift _ _ be ≫ B.action := by
    refine h.hom_ext ?_ hc.blowTest ?_
    · rw [← ce]
      exact Space.hom_ext fun _ _ => (B.app_act ..).symm
    · rw [← ce,s.via hc be (h.principal.pull _),Category.assoc,e,QIdeal.pull_comp,QIdeal.good_pull]
      exact d.preimage ho
  exact ⟨fun u => congrArg (fun r => r.app u) e,
    fun x y p => congrArg (fun r => r.app ⟨(x,y),p⟩) he⟩

end

variable (s : G.KeepsIdeal I)
include h g s

lemma existsAct : Nonempty (G.Action f) :=
  h.existsAct' g s.surcharge

def action : G.Action f := Classical.choice (h.existsAct g s)

omit g in
lemma equivariant {W : Space k} {l : W ⟶ Z} {H : GD Z} {k' : Z ⟶ X}
    (A : H.Action l) (B : G.Action f) (m : Map H G k')
    (a : W ⟶ Y) (e : a ≫ f = l ≫ k') (w : Charted W)
    (g' : H.Airy) (d : Dense (I.pull (l ≫ k')).good) :
    A.Equivariant B m a :=
  h.equivariant' s.surcharge A B m a e w g' d

end IsBlowup
end OAI.NumberTheory.Langlands.AG
