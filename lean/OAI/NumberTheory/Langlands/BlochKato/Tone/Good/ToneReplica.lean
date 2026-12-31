module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneRel
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies
public import OAI.NumberTheory.Langlands.BlochKato.ReplicationReplica

/-!
# Thermal repetition
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open EN Lab

variable [ReplicaAPI] {A : Lab finiteKit} {t : Tone A}

lemma Good.repEmbed (ht : t.Good) (d : PosReal) (X : Geo finiteKit) (n : ℕ) :
    _root_.OAI.NumberTheory.Langlands.BlochKato.repEmbed d ((t.copies n).state X) = t.state (replica d X) := by
  have h := ReplicaAPI.isReplica d X
  induction n with
  | zero =>
    refine state_rel (fun B (x : State X B) y => _root_.OAI.NumberTheory.Langlands.BlochKato.repEmbed d (n := 0) (A := B) x = y)
      ?_ ?_ ?_ t
    · intro B s
      simpa only [h.embed_zero] using! h.embed_warm (n := 0) (A := B) 0 s
    · rintro B C e x _ rfl
      exact h.embed_push (n := 0) e x
    · rintro B C x _ y _ rfl rfl
      erw [← h.embed_tens]
      have e : repTens (n := 0) (A := B) (B := C) x y = (x ⊗ₑ y) := push_refl (x ⊗ₑ y)
      rw [e]
  | succ n ih =>
    change _root_.OAI.NumberTheory.Langlands.BlochKato.repEmbed d (n := n+1) (A := A) ((Tone.product (t.copies n) (t.copies n)).state X) = _
    rw [state_product _ (ht.copies _) (ht.copies _)]
    exact (h.embed_next ((t.copies n).state X)).trans ih

lemma Good.repTo (ht : t.Good) (d : PosReal) (X : Geo finiteKit) :
    RepTo (fun n => (t.copies n).state X) (t.state (replica d X)) :=
  tendsto_const_nhds.congr fun n => (ht.repEmbed d X n).symm

end OAI.NumberTheory.Langlands.BlochKato.Tone
