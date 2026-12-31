module

public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Rank of compressed primitive layer; triangular block rank
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]
variable (ℓ : Length C ℝ) {X Y U V : C}

theorem primitive (a : Mor X Y) (b : Mor Y X) :
    ℓ.rk ((a ≫ₐ b).ker.incl ≫ₐ a ≫ₐ (b ≫ₐ a).range.proj) =
      ℓ.rk a - ℓ.rk (a ≫ₐ b) - ℓ.rk (b ≫ₐ a) + ℓ.rk ((b ≫ₐ a) ≫ₐ b) := by
  let K := (a ≫ₐ b).ker
  let R := (b ≫ₐ a).range
  have e : a.push K = a.range ⊓ b.ker := Sb.ext (fun _ => by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩, by simpa [K] using hx⟩
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x, by simpa [K] using hx, rfl⟩)
  have lt : R ≤ a.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨b x,by simp⟩
  have h := ℓ.sb_push_add R.proj (a.push K)
  rw [R.ker_proj,e,inf_comm _ R, ← inf_assoc, inf_eq_left.mpr lt] at h
  rw [ℓ.rk_incl_seq, Mor.seq_push, e]
  linarith [ℓ.rk_seq_add a b, ℓ.rk_seq_add (b ≫ₐ a) b]

theorem triangular (f : Mor (bip X U) (bip Y V))
    (a : Mor X Y) (b : Mor U V) (c : Mor X V)
    (hf : ∀ x y, f (bip.pair x y) = bip.pair (a x) (c x + b y)) :
    ℓ.rk f = ℓ.rk a + ℓ.rk b + ℓ.rk (a.ker.incl ≫ₐ c ≫ₐ b.range.proj) := by
  have fst : f ≫ₐ bip.fst = bip.fst ≫ₐ a := by
    apply Mor.ext
    intro z
    rw [← bip.pair_eta z]
    simp [hf,-bip.pair_eta]
  let T := c.push a.ker
  have e : f.range ⊓ bip.fst.ker = bip.inr.push (T ⊔ b.range) := by
    refine Sb.ext fun z => ?_
    constructor
    · rintro ⟨⟨u,rfl⟩,h⟩
      rw [← bip.pair_eta u,hf] at h ⊢
      obtain h' : a (bip.fst.act u) = 0 := by simpa using h
      rw [h']
      exact ⟨_, ⟨_, ⟨_,h',rfl⟩, _,⟨_,rfl⟩,rfl⟩, bip.inr_apply _⟩
    · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,rfl⟩,rfl⟩,rfl⟩
      rw [bip.inr_apply]
      exact ⟨⟨bip.pair x y, by rw [hf, show a x = 0 from hx]⟩,by simp⟩
  have j := ℓ.sb_push_add b.range.proj T
  rw [Sb.ker_proj] at j
  rw [← ℓ.rk_seq_add f bip.fst, fst,e,
    ℓ.sb_push_monic (bip.short_inr ..).monic,
    ℓ.rk_epic_seq (bip.short_inr ..).epic,
    ℓ.rk_incl_seq,Mor.seq_push]
  change _ = _ + ℓ.sb b.range + _
  linarith [ℓ.modular T b.range]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
