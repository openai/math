module

public import OAI.NumberTheory.Langlands.BlochKato.World.PoiseCorrect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CrossUse

/-!
# Single-place neutrality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World

open ArithmeticIntersections Packet Mega

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
  {p : Nat.Primes} {z : W.Visit p}

variable [HaveCross]

theorem tip_apart_cut {X : Cut W.mega.space} (d : Apart z X)
    (f : (W.stage.gauge 0).cut X ≠ ⊤) : W.tip p z X = 0 := by
  obtain ⟨t,hz,_,l,r,⟨c⟩⟩ := W.mega.exists_split d
  obtain ⟨_,a,b,e⟩ := l
  obtain ⟨y,h⟩ := c.exists_sendL hz (show Lives t z from ⟨_,b,a,e⟩)
  rw [tip, ← h]
  exact W.full.realizes.margin_zero _ y r f

variable [E.Regular]

theorem tip_correct {u} (h : Local u) (s : Supports u z) (b : IsScalarBound 0 z) :
    ∃ D, Convolution.Price.Correct (W.stage.gauge 0) (W.tip p z) u D := by
  let I := {q // q = p}
  let Z : ∀ q : I, W.Visit q.val := fun ⟨q,e⟩ => e.symm ▸ z
  let : Unique I := ⟨⟨⟨p,rfl⟩⟩,fun q => Subtype.ext q.property⟩
  have e : W.tip p z = W.poise Z := by
    funext X
    rw [poise, Fintype.sum_unique]
    rfl
  rw [e]
  apply W.poise_correct Z h
  · rintro ⟨_,rfl⟩
    exact s
  · rintro ⟨_,rfl⟩
    exact b

end World
end OAI.NumberTheory.Langlands.BlochKato
