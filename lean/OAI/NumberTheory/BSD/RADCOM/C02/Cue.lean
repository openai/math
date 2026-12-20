module
public import OAI.NumberTheory.HeckeWeil.G.Copies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {F : Frame} [Copies F]

/-- Syntax of test rays (HW.G.Bare.Testable constructors). -/
inductive Cue : (A : F) → Type 1
  | anchor (A : F) (s : ℝ) : Cue A
  | act {A B : F} (g : A ⟶ᵍ B) (m : Cue A) : Cue B
  | ten {A B : F} (m : Cue A) (n : Cue B) : Cue (A ▣ B)
  | stack {A : F} (I : Slots) (m : I → Cue A) : Cue (F.copy I ▣ A)
  | mix {A : F} (I : Slots) (g : I.GLQ) (m : Cue (F.copy I ▣ A)) : Cue (F.copy I ▣ A)


/-- Interpret a test at time `t` (intended nonnegative). -/
def Cue.run (W : Web F) [Lat W] [BlockData W] : {A : F} → Cue A → ℝ → W A
  | _, .anchor _ s, t => AR.anchor (t * s)
  | _, .act g m, t => g ▷ᵍ m.run W t
  | _, .ten m n, t => m.run W t ⊗ᵍ n.run W t
  | _, .stack I m, t => G.stack I (fun i => (m i).run W t)
  | _, .mix I g m, t => G.mix I g (m.run W t)

/-- Signature for further rays with target costs.
A signature gives any family of names at each register. -/
structure Signals (F : Frame) where
  Var : F → Type 1
  cost : ∀ {A}, Var A → ℝ

abbrev Run (S : Signals F) (W : Web F) :=
  ∀ {A}, S.Var A → ℝ → W A

/-- Syntax of product rays in an enlarged signature. -/
inductive Broadcast (S : Signals F) : (A : F) → Type 1
  | var {A} (x : S.Var A) (s : ℝ) (hs : 0 < s) : Broadcast S A
  | cue {A} (m : Cue A) : Broadcast S A
  | ten {A B} (x : Broadcast S A) (y : Broadcast S B) : Broadcast S (A ▣ B)

variable {S : Signals F} {W : Web F}

def Broadcast.cost : {A : F} → Broadcast S A → ℝ
  | _, .var x s _ => s * S.cost x
  | _, .cue _ => 0
  | _, .ten x y => x.cost + y.cost

/-- Run a product word given ray interpretations `r`. -/
def Broadcast.run [Lat W] [BlockData W] (r : Run S W) :
    {A : F} → Broadcast S A → ℝ → W A
  | _, .var x s _, t => r x (t * s)
  | _, .cue m, t => m.run W t
  | _, .ten x y, t => x.run r t ⊗ᵍ y.run r t

end OAI.NumberTheory.BSD.RADCOM.C02
