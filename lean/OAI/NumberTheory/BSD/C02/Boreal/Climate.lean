module

public import OAI.NumberTheory.HeckeWeil.EN.Anchors
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G Ent

variable {s : Scale} {F : Frame} {r : Recode (frame s) F}
variable {W : Web F}

/-- Displacement on a state product by a gate on the active registers. -/
def shot (r : Recode (frame s) F) {Q : F} {A B : Reg s}
    (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (Q ▣ r A)) (y : W (r B)) : ℝ :=
  let z := (F.assoc Q (r A) (r B) ≫ᵍ F.id Q ⊠ᵍ r.zip A B) ▷ᵍ (x ⊗ᵍ y)
  dist z ((F.id Q ⊠ᵍ r.map g.up) ▷ᵍ z)

/-- Temperature parametrizations on all assigned registers. -/
abbrev Temps (r : Recode (frame s) F) (W : Web F) :=
  (A : Reg s) → ℝ → W (r A)

/-- Temperature hypotheses on parameter domain `D`. -/
structure IsTemps (L : Temps r W) (D : Set ℝ) : Prop where
  zero (A) : L A 0 = 0
  center (A) {t} : t ∈ D → Center (L A t)
  speed (A) {t u} : t ∈ D → u ∈ D →
    dist (L A t) (L A u) = |t - u| * Real.sqrt (Reg.rate A)
  act {A B} (g : Gate A B) {t} : t ∈ D → r.map g.up ▷ᵍ L A t = L B t
  ten (A B) {t} : t ∈ D → r.zip A B ▷ᵍ (L A t ⊗ᵍ L B t) = L (A ×ₑ B) t
  control {A B : Reg s} (f : ∀ i, A i → (B i ≃ B i)) {t u} :
    t ∈ D → u ∈ D → u ≤ t →
    r.map (Gate.ctrl (A := A) (B := B) (C := B) f).up ▷ᵍ
      r.zip A B ▷ᵍ (L A t ⊗ᵍ L B u) =
      r.zip A B ▷ᵍ (L A t ⊗ᵍ L B u)
  ea {A B C : Reg s} {Q : F} (x : W (Q ▣ r A)) (f : Value A B)
      (p : ∀ i, B i → (C i ≃ C i)) {t} : t ∈ D →
    shot r (Gate.ctrl (fun i a => p i (f i a))) x (L C t) ≤
      16 * shot r (Gate.shear f) x (L B t)

variable {P : Type} {ν : P → ℝ}

/-- Assignment of anchors to a stage. Local temperatures are given by
specialization. -/
structure Climate (s : Scale) (S : Stage ν) (D : Set ℝ) where
  r : Recode (frame s) S.F
  line : Temps r S.X
  isTemps : IsTemps line D
  loc_isTemps (v : P) :
    IsTemps (fun A t => S.R v (line A t) : Temps r (S.Y v)) D
  free (A) {t} : t ∈ D → S.h (line A t) = 0

/-- Specialized temperatures. -/
abbrev Climate.localLine {S : Stage ν} {D} (c : Climate s S D) (v : P) :
    Temps c.r (S.Y v) :=
  fun A t => S.R v (c.line A t)

end OAI.NumberTheory.BSD.C02
