module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Ports
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Projector.Projector

/-!
Base interface: representatives, lengths, bands and passage of operations to
full macroscopic objects. `peek_ten`, `peek_perm` and `peek_act` describe how
tensor products, relabeling and actions pass to a band.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Roll

variable {I : Type} {e : Macro I} {J K : Span}
variable {α β γ δ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

variable (x y : e.Roll J α) (z : e.Roll J β)
variable (A : Strip (I × ℕ) α)

lemma rep_peek : (x.peek A).Rep (x.views A) := by
  exact Projector.rep_peek x A

lemma caps_peek : (x.peek A).Caps J.lo J.hi := by
  exact Projector.caps_peek x A

lemma digits_peek {A B : Strip (I × ℕ) α} (h : e.full.Fits B A) :
    (x.peek A).digits B = x.peek B := by
  exact Projector.digits_peek x h

lemma rep_of_rated {A : Strip (I × ℕ) α} {P : e.full.Flock A.L}
    (h : ∀ᶠ i in e.filter, (x.p i).Rated (fun n => P (i,n))) :
    (x.peek A).Rep P := by
  exact Projector.rep_of_rated x h

lemma D_peek_le : (x.peek A).D (y.peek A) ≤ x.full.D y.full := by
  exact Projector.D_peek_le x y A

lemma d2_peek_le : (x.peek A).d2 (y.peek A) ≤ x.full.d2 y.full := by
  exact Projector.d2_peek_le x y A

lemma len_full :
    x.full.len = x.len + e.full.scale (fun j => J.baseLen (film I α j)) := by
  exact Projector.len_full x

lemma D_full :
    x.full.D y.full = e.dense (fun i => (x.p i).gap (y.p i)) := by
  exact Projector.D_full x y

lemma d2_full :
    x.full.d2 y.full = e.dense (fun i => dist (x.p i) (y.p i) ^ 2) := by
  exact Projector.d2_full x y

lemma full_low : (x.low y).full = x.full ⊓ y.full := by
  exact Projector.full_low x y

lemma full_high : (x.high y).full = x.full ⊔ y.full := by
  exact Projector.full_high x y

lemma full_clip (h : K ≤ J) :
    (x.clip h).full = x.full.clip K.lo K.hi := by
  exact Projector.full_clip x h

lemma peek_ten (B : Strip (I × ℕ) (α ⊕ β)) :
    ((x.peek B.left).tensor (z.peek B.right)).Iso (Wire.bundle B) ((x.ten z).peek B) := by
  exact Projector.peek_ten x z B

lemma peek_perm (a : α ≃ β) (B : Strip (I × ℕ) β) :
    (x.peek (fun j => B j ∘ a)).Iso (Wire.relabel a B) ((x.perm a).peek B) := by
  exact Projector.peek_perm x a B

lemma peek_act {A B : Strip (I × ℕ) α} {g : I → Matrix α α ℝ}
    (h : e.full.Carries A B (fun j => g j.1)) :
    (x.peek A).Iso (Wire.run A B (fun j => g j.1)) ((x.act g).peek B) := by
  exact Projector.peek_act x h

end BSD.Ad.Macro.Roll

end OAI.NumberTheory.BirchSwinnertonDyer
