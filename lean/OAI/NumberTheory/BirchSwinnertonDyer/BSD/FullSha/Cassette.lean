module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage.Volume

/-! # The marker alphabet

`Cassette s Γ` consists of a box address x, a pad z, and a digit b.
`tag q e` reads q(x)+z+b q(e), vector/digit via unsigned val.
At zero this ignores the digit.

Also `bump`, adding or subtracting an auxiliary spectator digit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open Obs

variable {k : Knob}

abbrev Cassette (s : Stage k) (Γ : Type) :=
  ((Fin s.m → ZMod s.W) × Γ) × ZMod s.r

namespace Cassette

variable {s : Stage k} {Γ : Type}

instance (s : Stage k) : BitSpace (ZMod s.W) := ⟨30000 * k.u^3 * s.n, by
  rw [Nat.card_eq_fintype_card, ZMod.card]; exact s.pow_two_eq 30000⟩

instance (s : Stage k) : BitSpace (Fin s.m → ZMod s.W) := by
  obtain ⟨n, hn⟩ := BitSpace.pow2 (α := ZMod s.W)
  exact ⟨n * s.m, by rw [Nat.card_fun, hn, Nat.card_fin, pow_mul]⟩

def address (x : Fin s.m → ZMod s.W) : Fin s.m → ℤ := fun i => ((x i).val : ℤ)

section
variable [AddCommGroup Γ]
variable (q : (Fin s.m → ℤ) →+ Γ) (e : Fin s.m → ℤ)

def rootTag (a : (Fin s.m → ZMod s.W) × Γ) : Γ := q (address a.1) + a.2

def tag (a : Cassette s Γ) : Γ := rootTag q a.1 + a.2.val • q e

@[simp] theorem tag_zero (a : Cassette s Γ) : tag q 0 a = rootTag q a.1 := by
  simp [tag]

theorem tag_expand (a : Cassette s Γ) :
    tag q e a = q (address a.1.1) + a.1.2 + a.2.val • q e := rfl

theorem tag_congr {e e' : Fin s.m → ℤ} (h : q e = q e') :
    tag q e = tag q e' := funext fun _ => by rw [tag, tag, h]

end

section
variable (s : Stage k) (Γ Y : Type)

def bumpPerm : Cassette s Γ × (Y × ZMod s.r) ≃ Cassette s Γ × (Y × ZMod s.r) where
  toFun w := ((w.1.1, w.1.2 - w.2.2), w.2)
  invFun w := ((w.1.1, w.1.2 + w.2.2), w.2)
  left_inv w := by simp
  right_inv w := by simp

@[simp] theorem bumpPerm_apply (w) :
    bumpPerm s Γ Y w = ((w.1.1, w.1.2 - w.2.2), w.2) := rfl

@[simp] theorem bumpPerm_symm_apply (w) :
    (bumpPerm s Γ Y).symm w = ((w.1.1, w.1.2 + w.2.2), w.2) := rfl

variable {Y} [AddCommGroup Y] (tick : ZMod s.r →+ Y)

def spinPerm : Y × ZMod s.r ≃ Y × ZMod s.r where
  toFun w := (w.1 + tick w.2, w.2)
  invFun w := (w.1 - tick w.2, w.2)
  left_inv w := by simp
  right_inv w := by simp

@[simp] theorem spinPerm_apply (w) :
    spinPerm s tick w = (w.1 + tick w.2, w.2) := rfl

@[simp] theorem spinPerm_symm_apply (w) :
    (spinPerm s tick).symm w = (w.1 - tick w.2, w.2) := rfl

end

end Cassette
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
