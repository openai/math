module
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Stages over given webs

Helpers to keep definitional control of the components.
-/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {F : Frame} [Copies F]

/-- Solar operations compatible with the webs. -/
structure Beam (X : Web F) (Y : P → Web F)
    [Lat X] [Blocks X] [Conic X] [∀ v, Lat (Y v)] [∀ v, Blocks (Y v)] where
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

variable {X : Web F} {Y : P → Web F}
    [Lat X] [Blocks X] [Conic X] [AllTight X] [TrivialCenter X]
    [∀ v, Lat (Y v)] [∀ v, Blocks (Y v)]

variable {ν : P → ℝ}

@[implicit_reducible] def Beam.bare (b : Beam X Y) (pos : ∀ v, 0 < ν v) : Bare ν where
  F := F
  X := X
  Y := Y
  pos := pos
  R := b.R
  solar := b.solar
  R_act := b.R_act
  R_ten := b.R_ten
  R_stack := b.R_stack
  R_mix := b.R_mix

abbrev Bare.beam (S : Bare ν) : Beam S.X S.Y where
  R := S.R
  solar := S.solar
  R_act := S.R_act
  R_ten := S.R_ten
  R_stack := S.R_stack
  R_mix := S.R_mix

variable (X Y ν) in
/-- Completing the data to a stage. -/
structure Setup where
  pos : ∀ v, 0 < ν v
  beam : Beam X Y
  h : HeightFn (beam.bare pos)
  isHeight : IsHeight (beam.bare pos) h

@[implicit_reducible] def Setup.stage (s : Setup X Y ν) : Stage ν where
  toBare := s.beam.bare s.pos
  h := s.h
  isHeight := s.isHeight

abbrev Stage.setup (S : Stage ν) : Setup S.X S.Y ν where
  pos := S.pos
  beam := S.beam
  h := S.h
  isHeight := S.isHeight

end OAI.NumberTheory.HeckeWeil.G
