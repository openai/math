module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.RaftMap

/-!
# Transporting a reading through interleaving
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft

open scoped DC

variable {R : Type} [Ring R] {Z : DC R} {C : Curve R}

variable {A B : Holes → DC R}
variable {r : Raft Z A} {q : Raft Z B}
variable {σ : C.A →ₗ[R] Z} {F G : C.Fil}

/-- The same curve and stamp, changed reading. -/
structure Retest (F G : C.Fil) (σ : C.A →ₗ[R] Z) : Prop where
  go : Sync F G σ σ Z.id (.id C)
  back : Sync G F σ σ Z.id (.id C)

def tuned (q : Raft Z B) (F : C.Fil) (σ : C.A →ₗ[R] Z) : C.Fil :=
  F.regrade (q.sectionBox σ)

lemma On.tune (f : r.On F σ) (qo : q.OK) (a : r.Bound q Z.id) (b : q.Bound r Z.id) :
    q.On (q.tuned F σ) σ ∧ Retest F (q.tuned F σ) σ := by
  have p v t : ∃ u, (r.sectionBox σ).line v u ≤ (q.sectionBox σ).line v t :=
    (a v t).imp fun _ m _ h => m h
  have l v t : ∃ u, (q.sectionBox σ).line v u ≤ (r.sectionBox σ).line v t :=
    (b v t).imp fun _ m _ h => m h
  refine ⟨⟨qo,f.toStamp,f.toFit.regrade_fit p l⟩,
    ⟨⟨?_,fun _ => rfl⟩, ⟨?_,fun _ => rfl⟩⟩⟩
  · exact fun v t => (p v t).imp fun _ e _ h => f.toFit.regrade_left e h
  · exact fun v t => (l v t).imp fun _ e _ h => f.toFit.regrade_right e h

lemma Sync.retest {Z' : DC R} {C' : Curve R} {F' G' : C'.Fil} {σ' : C'.A →ₗ[R] Z'}
    {α : Z ⟶d Z'} {e : C.Hom C'} (s : Sync F F' σ σ' α e)
    (t : Retest F G σ) (t' : Retest F' G' σ') : Sync G G' σ σ' α e where
  awake := by
    intro v d
    obtain ⟨_,h⟩ := t'.go.awake v d
    rename_i d'
    obtain ⟨u,l⟩ := s.awake v d'
    obtain ⟨_,m⟩ := t.back.awake v u
    exact ⟨_, fun _ p => h (l (m p))⟩
  stamp := s.stamp

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft
