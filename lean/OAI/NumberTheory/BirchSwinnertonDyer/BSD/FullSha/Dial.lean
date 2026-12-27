module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitSpace
public import Mathlib.Data.ZMod.Basic

/-!
# A dial carrying bins for horizontal markers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Obs
variable {k : Knob}

structure Dial (s : Stage k) where
  Y : Type
  [group : AddCommGroup Y]
  [bits : BitSpace Y]
  tick : ZMod s.r →+ Y
  short : Nat.card Y ≤ s.pow (k.u ^ 8)

namespace Dial
attribute [instance] group bits
variable {s : Stage k} (d : Dial s)

instance finite : Finite d.Y := BitSpace.finite

lemma log_card_le : Real.log (Nat.card d.Y) ≤ (k.u : ℝ)^8 * Real.log s.P := by
  have h := Nat.cast_le (α := ℝ) |>.mpr d.short
  rw [s.cast_pow, Nat.cast_pow] at h
  simpa [Real.log_rpow s.P_pos] using Real.log_le_log (by exact_mod_cast BitSpace.card_pos d.Y) h

/-- A binning, e.g. for one archimedean place. -/
structure Bin where
  read : d.Y → ZMod s.r
  jump : ∀ y, Function.Bijective fun b => read (y + d.tick b)
  list : ∀ x z, ∃ i j, ∀ y, read y = read x →
    read (y+z) = i ∨ read (y+z) = j

namespace Bin
variable {d} (b : d.Bin)

lemma surjective : Function.Surjective b.read :=
  fun i => by
    obtain ⟨j, h⟩ := (b.jump 0).2 i
    exact ⟨_, h⟩

lemma balanced (i : ZMod s.r) :
    s.r * Nat.card {y // b.read y = i} = Nat.card d.Y := by
  let f : ZMod s.r × {y // b.read y = i} → d.Y := fun (j, y) => y - d.tick j
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j, y⟩ ⟨j', y'⟩ h
      change y.val - _ = y'.val - _ at h
      have : j = j' := (b.jump (y.val - d.tick j)).1 (by
        dsimp only
        rw [sub_add_cancel, h, sub_add_cancel, y.property, y'.property])
      subst j'
      exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp h))
    · intro y
      obtain ⟨j, h⟩ := (b.jump y).2 i
      exact ⟨(j,⟨_, h⟩), add_sub_cancel_right ..⟩
  simpa [Nat.card_prod] using Nat.card_congr (Equiv.ofBijective f hf)

lemma card_eq (i j : ZMod s.r) :
    Nat.card {y // b.read y = i} = Nat.card {y // b.read y = j} :=
  Nat.eq_of_mul_eq_mul_left s.r_pos ((b.balanced i).trans (b.balanced j).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dial.Bin
