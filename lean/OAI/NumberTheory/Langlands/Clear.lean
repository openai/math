module

public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension

/-! # Embeddings exact for empty support -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

namespace Storage

variable {S : Store} {α : Type*} (A : Storage S α)

lemma empty_iff {m n} (h : Disjoint (S.act m ⊤) (S.act n ⊤)) (x : α) :
    A.Supports ⊥ x ↔ A.move m x = A.move n x := by
  have e (m n) : S.Agree ⊥ m n := by
    intro _ hr
    rw [le_bot_iff.mp hr, S.act_bot, S.act_bot]
  refine ⟨fun hx => hx (e _ _), fun hx => ?_⟩
  have hn := A.supports_move n x
  rw [← hx] at hn
  have hg := (A.supports_move m x).inf hn
  rw [disjoint_iff.mp h] at hg
  exact (A.move_injective m (hg.fix (e m 1))) ▸ hg

end Storage

namespace Cloud.Emb

variable [Wires.ExtensionKit.{0,0}]
  {A B D : Cloud} [A.Central] [B.Central] [D.Central]

structure Clear (e : A.Emb B) : Prop where
  central : e.Central
  mat_empty {X Y} (f : A.W.Mat X Y) :
    B.R.stored.Supports ⊥ (e.mat f) ↔ A.R.stored.Supports ⊥ f
  sub_empty {d X} (p : Sb (A.W.eval d X)) :
    B.R.SupportsSb ⊥ (e.sub p) ↔ A.R.SupportsSb ⊥ p

lemma clear_of_twins {e : A.Emb B} (c : e.Central)
    {m n u v} (h : Disjoint (A.S.act m ⊤) (A.S.act n ⊤))
    (k : Disjoint (B.S.act u ⊤) (B.S.act v ⊤))
    (hm : e.Move m u) (hn : e.Move n v) :
    e.Clear where
  central := c
  mat_empty f := by
    refine ((B.R.stored.storage _ _).empty_iff k _).trans
      (Iff.trans ?_ ((A.R.stored.storage _ _).empty_iff h _).symm)
    change B.R.stored.move u _ = B.R.stored.move v _ ↔ _
    rw [← hm, ← hn]
    refine ⟨fun g => A.W.coeff_ext fun d => e.arr_injective ?_, congrArg e.mat⟩
    rw [e.arr_coeff, e.arr_coeff]
    exact congrArg (B.W.coeff · d) g
  sub_empty p := by
    refine ((B.R.storageSb _ _).empty_iff k _).trans
      (Iff.trans ?_ ((A.R.storageSb _ _).empty_iff h _).symm)
    change B.R.moveSb u _ = B.R.moveSb v _ ↔ _
    rw [← hm.sub, ← hn.sub, e.sub_injective.eq_iff]
    rfl

lemma Clear.seq {e : A.Emb B} {g : B.Emb D} (he : e.Clear) (hg : g.Clear) : (e.seq g).Clear where
  central := he.central.seq hg.central
  mat_empty f := (hg.mat_empty _).trans (he.mat_empty f)
  sub_empty p := by rw [seq_sub,hg.sub_empty,he.sub_empty]

lemma id_clear : (id A).Clear where
  central := id_central
  mat_empty _ := Iff.rfl
  sub_empty p := by rw [id_sub]

end Cloud.Emb
end OAI.NumberTheory.Langlands
