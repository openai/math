module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W U : WX C}

namespace Step
variable (s : W.Step U) (r : W.Rear)

@[instance_reducible]
def rear : U.Rear :=
  match r with
  | ⟨none,_⟩ => .solo
  | ⟨some w,h⟩ => .withBg (s.word w) (s.valid h)

lemma rear_word : s.word r.word = (s.rear r).word := by
  obtain ⟨_ | _,_⟩ := r <;> rfl

lemma rear_voice {x} {c} {V} :
    s.word (r.voice V x c) = (s.rear r).voice V (s.e x) c := by
  obtain ⟨_ | _,_⟩ := r <;> rfl

end Step

abbrev Rear.pair (r : W.Rear) (V : Primary) (x : W.I) (c : ℝ) (i : W.α) :
    V.obj.ι × (r.word i).ι ≃ (r.voice V x c i).ι :=
  (W.voice V x c i).pairRight (r.bg i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
