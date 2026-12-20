module

public import OAI.NumberTheory.BSD.C14.Register.Bank
public import OAI.NumberTheory.BSD.C14.Scale
public import OAI.NumberTheory.BSD.C14.Signed.SubGate
public import OAI.NumberTheory.BSD.C14.Separate.Sizes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14

open ShaFiniteness HeckeWeil.AR

variable {σ : Type*}

/-- Word `y` representing a torsion point and cut `X` on bit addresses that include this word. -/
structure Separator (u : Param) (B : Bank σ) where
  I : Finset ℕ
  y : Reg u.Γ
  X : B.L
  sub : y.bits ⊆ I
  here : B.Here (bits I) X

namespace Separator
variable {u : Param} {B : Bank σ} (s : Separator u B)

/-- Cut pulled back by replacing `s.y` by `s.y + f`, assuming a fresh control `f`. -/
def translate (f : TapeBits → u.Γ) : B.L := B.gate (s.y.subGate f) s.X

def Absorbs (m : Meter B.X) : Prop :=
  ∀ ⦃J : Finset ℕ⦄, Disjoint s.I J →
  ∀ ⦃α : Type⦄ ⦃r : TapeBits → α⦄, Balanced r → DependsOn r J →
  ∀ f : α → u.Γ,
    let z := cadd (dil u.X (m.read r)) (indic s.X)
    dist z (B.act (s.y.subGate (f ∘ r)) z) ≤ u.X ^ (-0.25 : ℝ)

/-- Detection part of Property 2. -/
def Detects (m : ℕ) : Prop :=
  ∀ b : Reg (Fin m), Disjoint s.I b.bits →
  ∃ t : u.Γ, 0.001 ≤ len s.X - len (s.X ⊓ s.translate fun w => (b w).val • t)

@[simp] theorem len_translate (f : TapeBits → u.Γ) :
    len (s.translate f) = len s.X := (B.gate _).len_eq s.X

@[simp] theorem translate_zero : s.translate 0 = s.X := by
  rw [translate, Reg.subGate_zero, map_one]; rfl

theorem translate_add {f g : TapeBits → u.Γ} (hf : s.y.Control f) (hg : s.y.Control g) :
    s.translate (f + g) = B.gate (s.y.subGate f) (s.translate g) := by
  rw [translate, hf.subGate_add hg, map_mul]; rfl

theorem here_translate {J : Finset ℕ} {f : TapeBits → u.Γ} (hf : DependsOn f J) :
    B.Here (bits (s.I ∪ J)) (s.translate f) :=
  (s.here.mono (bits_mono Finset.subset_union_left)).gate
    (Reg.subGate_on (fun _ h => Finset.mem_union_left _ (s.sub h))
      (fun _ _ e => hf fun _ h => e _ (Finset.mem_union_right _ h)))
    (show bits (s.I ∪ J) ⊆ _ from le_rfl)

end Separator
end OAI.NumberTheory.BSD.C14
