module

public import OAI.NumberTheory.Langlands.External
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
## Pushforward recognized as an operation

A test that is stable under products: recognizability even after
adding arbitrary information. Used with `Vapor`.
-/

@[expose] public section
noncomputable section

open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {U : Space k} {x : CH U}

variable {B B' P P' : Space k} {f : P ⟶ B} {d : U ⟶ P}

/-- When pushing through a pullback of f, the operation recovers the
cycle upstairs from the cycle downstairs. -/
def Feeds (x : CH U) (d : U ⟶ P) (α : Op f) : Prop :=
  ∀ ⦃B' P' : Space k⦄ [Good B'] ⦃g : U ⟶ P'⦄
    ⦃a : P' ⟶ P⦄ ⦃p : P' ⟶ B'⦄ ⦃b : B' ⟶ B⦄
    (sq : IsPullback a p f b),
    g ≫ a = d → BProper (g ≫ p) →
    push g x = α.act sq (push (g ≫ p) x)

lemma Feeds.base {g : U ⟶ P'}
    {a : P' ⟶ P} {p : P' ⟶ B'} {b : B' ⟶ B}
    {α : Op f} (h : α.Feeds x d)
    (sq : IsPullback a p f b) (e : g ≫ a = d) :
    (α.base sq).Feeds x g := by
  intro B'' P'' _ g' a' p' b' sq' e' hg
  rw [base_act]
  exact h (sq'.paste_horiz sq) (by rw [← Category.assoc,e',e]) hg

variable [ProperCancel (Space k)]

lemma Feeds.thenAs {M : Space k} {m : M ⟶ B} {l : P ⟶ M}
    {α : Op m} {β : Op l} (pm : BRep m) (pl : BRep l)
    (hm : α.Feeds x (d ≫ l)) (hl : β.Feeds x d)
    (e : l ≫ m = f) :
    (α.thenAs β e).Feeds x d := by
  subst f
  intro B' P' _ g a p b sq e pg
  let t := pb.isPullback m b
  obtain ⟨l',s,rfl⟩ := split_pb sq t
  have := (pm.base t).source
  rw [← Category.assoc] at pg ⊢
  rw [thenAs_act _ _ pm pl t s rfl sq, ← hm t ?_ pg]
  · exact hl s e (.of_comp pg (pm.base t))
  · rw [Category.assoc, ← s.w, ← Category.assoc, e]

lemma Feeds.outer {g : P' ⟶ B'} {w : U ⟶ P ×ₛ P'}
    (pf : BRep f) (pg : BRep g) {α : Op f} {β : Op g}
    (h : α.Feeds x (w ≫ prod.fst)) (h' : β.Feeds x (w ≫ prod.snd)) :
    (α.outer β).Feeds x w := by
  unfold Op.outer
  exact Feeds.thenAs (pf.prod_map (.id _)) (BRep.prod_map (.id _) pg)
    (h.base _ rfl) (h'.base _ rfl) _

lemma feeds_equiv [Good U] (hf : BEquiv f) : hf.op.Feeds x d := by
  intro B' P' _ g a p b sq _ pg
  have pp := (hf.base sq).proper
  have := pp.rep.source
  rw [push_comp (.of_comp pg pp.rep) pp, hf.op_push]

lemma feeds_family [Good U]
    {ι : Type} [hi : Finite ι]
    {B P : ι → Space k} {f : ∀ i, P i ⟶ B i}
    (pf : ∀ i, BRep (f i)) {α : ∀ i, Op (f i)}
    {w : U ⟶ pi P}
    (h : ∀ i, (α i).Feeds x (w ≫ pi.π _ i)) :
    (Op.family α).Feeds x w := by
  induction ι, hi using wide.induction with
  | empty => rw [family_empty]; exact feeds_equiv _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [family_step _ i rfl]
    refine Feeds.base (Feeds.outer (pf i) (BRep.pi_map fun j => pf j.1)
      ?_ ?_) _ rfl
    · exact h i
    · exact ih i (fun j => pf j.1) (fun j => h j.1)

end OAI.NumberTheory.Langlands.AG.Op
