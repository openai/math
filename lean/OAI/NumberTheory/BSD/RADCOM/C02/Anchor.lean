module
public import OAI.NumberTheory.HeckeWeil.EN.Frame
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

variable {s : Scale} {P : Type} {ν : P → ℝ}

section
variable {F : Frame} {W : Web F}
  (r : Recode (frame s) F) {A B : Reg s} {D : F}

/-- A gate acting on an external tensor of assigned registers. -/
def joint (g : Gate (A ×ₑ B) (A ×ₑ B)) : r A ▣ r B ⟶ᵍ r A ▣ r B :=
  r.zip A B ≫ᵍ r.map g.up ≫ᵍ (r.zip A B)⁻¹ᵍ

/-- Emission, i.e., invariance under the associated shear. -/
def Emits (x : W (r A)) (f : Value A B) (y : W (r B)) : Prop :=
  joint r (Gate.shear f) ▷ᵍ (x ⊗ᵍ y) = x ⊗ᵍ y

/-- As `joint`, allowing an arbitrary register tensored into the first factor. -/
def extra (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    (D ▣ r A) ▣ r B ⟶ᵍ (D ▣ r A) ▣ r B :=
  F.assoc D (r A) (r B) ≫ᵍ F.id D ⊠ᵍ joint r g ≫ᵍ (F.assoc D (r A) (r B))⁻¹ᵍ

/-- Displacement of a joint operation with an extra register. -/
def defect (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (D ▣ r A)) (y : W (r B)) : ℝ :=
  dist (x ⊗ᵍ y) (extra r g ▷ᵍ (x ⊗ᵍ y))

end

section
variable {F : Frame}

/-- Laws for anchor families. Used with positive or all temperatures. -/
structure AnchorLaws {W : Web F} (r : Recode (frame s) F)
    (c : ∀ A : Reg s, ℝ → W (r A)) (ok : ℝ → Prop) : Prop where
  zero (A) : c A 0 = 0
  speed (A : Reg s) {t u} (ht : ok t) (hu : ok u) :
    dist (c A t) (c A u) ^ 2 = A.rate * (t - u) ^ 2
  center (A) {t} (ht : ok t) : Center (c A t)
  act {A B} (g : Gate A B) {t} (ht : ok t) : r.map g.up ▷ᵍ c A t = c B t
  ten (A B) {t} (ht : ok t) :
    r.zip A B ▷ᵍ (c A t ⊗ᵍ c B t) = c (A ×ₑ B) t
  control {A B : Reg s} (f : ∀ i, A i → (B i ≃ B i))
      {t u} (ht : ok t) (hu : ok u) (h : u ≤ t) :
    joint r (Gate.ctrl (A := A) (B := B) (C := B) f) ▷ᵍ (c A t ⊗ᵍ c B u) =
      c A t ⊗ᵍ c B u
  ea {A B C : Reg s} {D : F} (x : W (D ▣ r A))
      (f : Value A B) (p : ∀ i, B i → (C i ≃ C i)) {t} (ht : ok t) :
    defect r (Gate.ctrl (fun i a => p i (f i a))) x (c C t) ≤
      16 * defect r (Gate.shear f) x (c B t)

end

/-- Anchor families in a stage. -/
structure Tempered (s : Scale) (T : Stage ν) (ok : ℝ → Prop) where
  r : Recode (frame s) T.F
  gen (A : Reg s) (t : ℝ) : T.X (r A)
  loc (v : P) (A : Reg s) (t : ℝ) : T.Y v (r A)
  gen_laws : AnchorLaws r gen ok
  loc_laws (v) : AnchorLaws r (loc v) ok
  solar (v A) {t} (ht : ok t) : T.R v (gen A t) = loc v A t
  clean (A) {t} (ht : ok t) : T.h (gen A t) = 0

abbrev Anchored (s : Scale) (T : Stage ν) := Tempered s T (0 ≤ ·)

end OAI.NumberTheory.BSD.RADCOM.C02
