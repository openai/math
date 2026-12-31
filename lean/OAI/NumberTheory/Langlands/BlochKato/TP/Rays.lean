module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Profiles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc
public import Mathlib.Algebra.Group.Idempotent

/-! # Homogeneous profiles, dilation and bit lifting -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Band

/-- Integer dilation. -/
@[simps!] def stretch (I : Band) (n : ℕ) (hn : 0 < n) : Band :=
  I.scale n (Nat.cast_pos.mpr hn)

theorem Pos.stretch {I : Band} (h : I.Pos) (n : ℕ) (hn : 0 < n) :
    (I.stretch n hn).Pos :=
  h.scale _ _

theorem stretch_one (I : Band) : I.stretch 1 Nat.zero_lt_one = I :=
  Band.ext (by simp) (by simp)

theorem stretch_add (I : Band) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    I.stretch (m + n) (add_pos hm hn) = I.stretch m hm + I.stretch n hn :=
  Band.ext (by simp [add_mul]) (by simp [add_mul])

theorem stretch_stretch (I : Band) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (I.stretch m hm).stretch n hn = I.stretch (n * m) (mul_pos hn hm) :=
  Band.ext (by simp [mul_assoc]) (by simp [mul_assoc])

end Band

variable {R : Type} [CommRing R] {U : Type}

namespace Layer

variable {A : Spectrum R} [Preorder U] [SMul ℝ U] (L : Layer A U)

/-- Homogeneous profile. -/
abbrev ray (I : Band) (d : U) : AddSubgroup R :=
  L.family I (fun r => r • d)

end Layer

namespace Budget

variable [AddCommGroup U] [Lattice U] [SMul ℝ U] (B : Budget R U)

abbrev ray (I : Band) (d : U) : AddSubgroup R := B.layer.ray I d

/-- Lift an arbitrary high slice to a truncated idempotent on the same ray. -/
def Luminous : Prop :=
  ∀ ⦃d : U⦄ ⦃x : R⦄, x ∈ B.ray .high d →
    ∃ y : B.Trunc, IsIdempotentElem y ∧ y.val ∈ B.ray .unit d ∧ B.slice .high y.val = x

/-- Lift to a truncated idempotent on some ray. -/
def Shimmers : Prop :=
  ∀ ⦃d : U⦄ ⦃x : R⦄, x ∈ B.wire .high d →
    ∃ (e : U) (y : B.Trunc), IsIdempotentElem y ∧
      y.val ∈ B.ray .unit e ∧ B.slice .high y.val = x

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
