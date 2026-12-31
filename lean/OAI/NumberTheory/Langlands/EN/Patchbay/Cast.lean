module

public import OAI.NumberTheory.Langlands.EN.Patchbay.Deliver
public import OAI.NumberTheory.Langlands.LabelScale

/-!
# Compatibility on additive maps at finite cells
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open WeightMonodromy

open ALab

variable {I : Type} {d : LabScale I} {s : ULScale I}
  (B : Patchbay d.family s)
  [Env] [SortTheorem] [UltraResults] [B.Mail] [PatchTheorem]
  (M : I → Type) (X Y : Replica d.family)

theorem deliver_cast (f : B.Letters M (B.cable X) (B.cable Y))
    (g : ∀ i, M i → Y.seq i →+ X.seq i)
    (h : ∀ i m x, f i m x = g i m x) :
    B.deliver M (B.cable X) (B.cable Y) f =
      B.load M (B.cable X) (B.cable Y) (fun i m => (B.Ss i).castMap (g i m)) := by
  let z (i : I) (m : M i) : Hom (Y.seq i) (X.seq i) := ⟨g i m, trivial⟩
  have e : f = B.typed M (B.cable X) (B.cable Y) z := Post.ext h
  rw [e, deliver_typed]
  rfl

end OAI.NumberTheory.Langlands.EN.Patchbay
