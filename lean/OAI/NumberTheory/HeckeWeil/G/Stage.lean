module
public import OAI.NumberTheory.HeckeWeil.G.Copies
public import OAI.NumberTheory.HeckeWeil.AR.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type}

/-- Bare stage: a compatible system of generic and local geometries.

This structure incorporates trivial centering and tightness on the
generic side. We use **full** local spaces, not assumed tight.
We allow infinitely many measured places; costs and inequalities
are tested with finitely supported references. The weights are taken
positive (`Arithmetic` also makes sense with zero weights but e.g.
the transverse construction uses positivity).
-/
structure Bare (ν : P → ℝ) where
  F : Frame
  [copies : Copies F]
  pos : ∀ v, 0 < ν v

  X : Web F
  [lat : Lat X]
  [blocks : Blocks X]
  [cone : Conic X]
  [tight : AllTight X]
  [trivialCenter : TrivialCenter X]

  Y : P → Web F
  [locLat : ∀ v, Lat (Y v)]
  [locBlocks : ∀ v, Blocks (Y v)]

  R : ∀ {A : F} (v : P), X A → Y v A
  solar {A : F} (v : P) : AxialSolar (R (A := A) v)
  R_act {A B : F} (v) (g : A ⟶ᵍ B) (x : X A) :
    R v (g ▷ᵍ x) = g ▷ᵍ R v x
  R_ten {A B : F} (v) (x : X A) (y : X B) :
    R v (x ⊗ᵍ y) = R v x ⊗ᵍ R v y
  R_stack {A : F} (v) (I : Slots) (x : I → X A) :
    R v (stack I x) = stack I (fun i => R v (x i))
  R_mix {A : F} (v) (I : Slots) (g : I.GLQ) (x : X (F.copy I ▣ A)) :
    R v (mix I g x) = mix I g (R v x)

attribute [instance] Bare.copies Bare.lat Bare.blocks Bare.cone Bare.tight
  Bare.trivialCenter Bare.locLat Bare.locBlocks

variable {ν : P → ℝ}

/-- Height field (probability normalized). Used as e.g. an argument
`h : HeightFn S`. -/
abbrev HeightFn (S : Bare ν) := ∀ {A : S.F}, S.X A → WithTop ℝ

/-- The laws for the height on a stage. -/
structure IsHeight (S : Bare ν) (h : HeightFn S) : Prop where
  arith {A : S.F} : Arithmetic ν S.R (h (A := A))
  h_act {A B : S.F} (g : A ⟶ᵍ B) (x : S.X A) : h (g ▷ᵍ x) = h x
  h_ten {A B : S.F} (x : S.X A) (y : S.X B) : h (x ⊗ᵍ y) = h x + h y
  h_stack {A : S.F} (I : Slots) (x : I → S.X A) :
    h (stack I x) = ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, h (x i)
  h_mix {A : S.F} (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    h (mix I g x) = h x

/-- A stage with height. -/
structure Stage (ν : P → ℝ) extends Bare ν where
  h : HeightFn toBare
  isHeight : IsHeight toBare h

abbrev Stage.arith (S : Stage ν) {A : S.F} : Arithmetic ν S.R (S.h (A := A)) :=
  S.isHeight.arith

end OAI.NumberTheory.HeckeWeil.G
