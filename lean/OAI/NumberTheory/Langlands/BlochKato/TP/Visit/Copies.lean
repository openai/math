module

public import OAI.NumberTheory.Langlands.BlochKato.TP.VolumeCloud

/-!
# Repeated reels and their main properties
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

variable {E : Point}

/-- Independent copies, with coordinatewise ball constraints. -/
def Tin.copies (T : Tin E) (J : Type) : Tin E where
  X := J → T.X
  B r := {x | ∀ j, x j ∈ T.B r}

def Reel.copies (R : Reel E) (J : Type) : Reel E where
  T v := (R.T v).copies J
  i u v := LinearMap.pi fun j => (R.i u v).comp (LinearMap.proj j)
  cut v u p := LinearMap.pi fun j => (R.cut v u p).comp (LinearMap.proj j)

def Reel.Mists (R : Reel E) : Prop := ∀ v, 0 < span v → (R.T v).Cloud

structure Spins.On (R : Reel E) (k : ℕ) (m : ℝ) : Prop where
  split : R.Splits
  price : R.Price k m
  stamp : R.Stamp k m
  bottle : R.Bottle k m
  cloud : R.Mists
