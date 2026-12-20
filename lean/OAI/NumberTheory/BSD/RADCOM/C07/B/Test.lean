module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {Λ ι : Type*}

namespace Sheet.Ob

variable {C : Sheet}

/-- Horizontal simplex kernel for a tuple of labels at total depth e. -/
def horizontal (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut)
    (Z : Finset ℕ) (g : ℕ → Λ) (e : ℝ) : C.Cut :=
  sInf (insert X.full <|
    (fun d : ℕ → ℝ => fjoin ⊥ Z fun i => p i (g i) (d i)) ''
    {d | (∀ i ∈ Z, 0 ≤ d i) ∧ ∑ i ∈ Z, d i ≤ e})

def horizontalTest [C.Tensor] [C.Rectangle] (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut)
    (Z : Finset ℕ) (M : C.Ob) (s : Finset ι)
    (τ : ι → ℕ → Λ) (K : ι → C.Cut) (e : ℝ) : C.Cut :=
  fmeet (X*M).full s fun i => X.cross M (X.horizontal p Z (τ i) e) (K i)

end Sheet.Ob

namespace Cones.Loom

variable {W : Coh} (l : Loom W Λ)

abbrev horizontal (Z : Finset ℕ) (g : ℕ → Λ) (e : ℝ) : W.G.Cut :=
  (W.η.ob l.Z).horizontal l.packZ Z g e

abbrev horizontalTest (Z : Finset ℕ) (M : W.G.Ob) (s : Finset ι)
    (τ : ι → ℕ → Λ) (K : ι → W.G.Cut) (e : ℝ) : W.G.Cut :=
  (W.η.ob l.Z).horizontalTest l.packZ Z M s τ K e

def pairedTest [Add Λ] (B : Box) (w : ℝ) (Y : Finset ℕ) (j : ℕ → ℕ)
    (M : W.G.Ob) (s : Finset ι)
    (τ : ι → ℕ → Λ) (K : ι → W.G.Cut) (e a : ℝ) : W.G.Cut :=
  let X := W.η.ob (l.obj B w)
  fmeet (X*M).full s fun i =>
    X.cross M ((l.net B w).cone B (.offset Y j (τ i)) (.const Y e a)) (K i)

end Cones.Loom

end OAI.NumberTheory.BSD.RADCOM
