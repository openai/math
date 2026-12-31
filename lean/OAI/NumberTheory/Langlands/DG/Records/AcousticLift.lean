module

public import OAI.NumberTheory.Langlands.DG.PlayExtend

/-! # Extension of actors with selection predicate -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Records
open _root_.CategoryTheory OverAF
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C A : Ac.{0}} {D : DGCat.{0}} [Stable D] [Tensor A]
    {i : AF C D.triCat.ac} {P : Enh D D → Prop}

lemma play (r : Records i P)
    (one : P D.eta) (seq : ∀ {G H}, P G → P H → P (H.comp G))
    {s : ActionA C A} (hs : s.Coherent)
    (h : ∀ a, ∃ G, P G ∧ Nonempty (i.Link i (s.right a) (acFunctor G.h))) :
    ∃ p : Play D A, p.Coherent ∧ Nonempty (s.ModData p.action i) ∧ ∀ a, P (p.obj a) := by
  choose F atom e using h
  let l : ∀ a, i.Link i (s.orch.obj a) (acFunctor (F a).h) := fun a => (e a).some
  have hf a : P (basic (F a)).enh := atom a
  have hg a b : P ((basic (F a)).seq (basic (F b))).enh := seq (hf a) (hf b)
  have hi : P (OverAF.id D).enh := one
  choose g m using fun a b (f : Mor a b) => r.lift (hf a) (hf b) (ask (l a) (l b) (s.orch.map f))
  choose j t using fun a b => r.ai (hg a b) (hf (a ⊗ₒ b))
    (((l a).seq (l b)).cmp.trans (((s.orch.assoc a b).post i).trans (l _).cmp.symm))
  obtain ⟨u,v⟩ := r.ai (hf (tUnit _)) hi
    ((l _).cmp.trans ((s.orch.unit.post i).trans (AF.Link.id i).cmp.symm))
  let x : Play.Parts F := ⟨fun f => g _ _ f,j,u⟩
  let b : s.orch.Bridge x.orch i := {
    square := l
    map f := satisfies _ _ (m _ _ f)
    assoc a b := satisfies _ _ (t a b)
    unit := satisfies _ _ v }
  have h₁ y : x.orch.Laws (i y) := b.carry (ActionA.sound hs y)
  let p := x.extend i h₁ P atom (fun a c => seq (atom a) (atom c)) r.inj
  have hc := p.coherent_of i h₁ P one (fun _ h a => seq h (atom a)) r.inj
  exact ⟨p,hc,⟨b.exportMod hs hc.sound⟩,atom⟩

end OAI.NumberTheory.Langlands.DG.Records
