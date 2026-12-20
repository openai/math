module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep
public import OAI.NumberTheory.HeckeWeil.G.Stage

/-!
# Separation for metric stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G


abbrev slots (d : ℕ) [NeZero d] := Slots.of (Fin d)

section
variable {F : Frame} [Copies F] {W : Web F} {A : F} [BlockData W]

/-- Repeat flag `X` in direct sum. -/
abbrev repped (I J : Slots) (X : W (F.copy J ▣ A)) : W (F.copy (I.prod J) ▣ A) :=
  ((F.assoc ..)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A) ▷ᵍ stack I (fun _ => X)

/-- Displacement of the repetition. -/
def displ {D : ℕ} [NeZero D] (X : W (F.copy (slots D) ▣ A))
    (k : ℕ) [NeZero k] (g : Mixer k D) : ℝ :=
  let xx := repped (slots k) (slots D) X
  dist xx (mix ((slots k).prod (slots D)) g xx)
end

/-- Separation property in a stage. -/
def StageSep {P : Type} {ν : P → ℝ} (D₀ : ℕ → ℕ) (T : Stage ν) : Prop :=
  ∀ r : Request, D₀ r.p ≤ r.D →
    ∃ (A : T.F) (X : T.X (T.F.copy (slots r.D) ▣ A)),
      shift 0 (-20) ≤ X ∧ X ≤ shift 0 20 ∧ T.h X = 0 ∧
      Meets r (displ X)

end OAI.NumberTheory.BSD.RADCOM.Sep
