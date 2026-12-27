module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Use
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Offers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Accessor

/-!
# Delivering a certificate from the seed supply
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 Log SharedCat Germ

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α}

namespace Germ.Supplies

variable {U : AxBlock ℝ Unit → Prop} {w : ℝ → Wrd Unit}
variable {δ : (c : ℝ) → Matrix (w c).ι (w c).ι ℤ}
variable {lo hi : ℝ}

lemma iff_issue :
    Supplies R U w δ lo hi ↔
    ∀ {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit},
      b.Light → (∀ i, U (B i)) →
      ∀ {c}, Bound.Lin b.u c →
        ∀ {h s m l}, Range (u := b.u) lo hi c h s m l →
          Issue R b B (fun i => w (c i)) (fun i => δ (c i)) h s m l := by
  rw [← delivered_eq]
  exact ⟨fun h => h.deliver, fun h => ⟨h⟩⟩

lemma iff_zero :
    Supplies R U w (fun _ => 0) lo hi ↔
    ∀ {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit},
      b.Light → (∀ i, U (B i)) →
      ∀ {c}, Bound.Lin b.u c →
        ∀ {h s m l}, Range (u := b.u) lo hi c h s m l →
        Fixed (fun i => w (c i)) →
        ∀ {M n} (C : Catalog R M n) (p : Boot C b B (fun i => w (c i))),
          Nonempty (Cert p 0 (iheft () h) s m l) := by
  rw [iff_issue]
  constructor
  · intro H α b B hb hB c hc h s m l r hf M n C p
    exact H hb hB hc r hf C p 0 rfl
  · intro H α b B hb hB c hc h s m l r hf M n C p d e
    have : d = 0 := by cases d; cases e; rfl
    rw [this]
    exact H hb hB hc r hf C p

end Germ.Supplies

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
