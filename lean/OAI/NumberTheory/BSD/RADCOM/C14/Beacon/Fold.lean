module

public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Flags
public import OAI.NumberTheory.BSD.RADCOM.C14.Affordable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open Sheet

variable {W : Coh} [W.Metric]

abbrev Fl (W : Coh) [W.Metric] := W.G.Back.NFlag

variable {σ : Type}

/-- Family of finite neutral flags on a register. -/
structure Family (W : Coh) [W.Metric] (A : W.C.Ob) (x : σ → Fl W) : Prop where
  reg : W.Register A
  test (i) : W.TestF A (x i)

/-- Centered family, scores in [-1,1]. -/
structure Good (W : Coh) [W.Metric] (A : W.C.Ob) (x : σ → Fl W) : Prop
    extends Family W A x where
  small (i) : (x i).InCap (-1) 1
  mean (i) : (x i).mean = 0

/-- Operator from sector-indexed flags. -/
structure Fold (W : Coh) [W.Metric] (σ : Type) where
  apply : W.C.Ob → (σ → Fl W) → Fl W

instance : CoeFun (Fold W σ) (fun _ => W.C.Ob → (σ → Fl W) → Fl W) where
  coe := Fold.apply

namespace Fold
variable (P : Fold W σ)

structure Valid : Prop where
  host {A x} : Family W A x → (P A x).host = W.H A
  small {A x} : Good W A x → (P A x).InCap (-1) 1
  mean {A x} : Good W A x → (P A x).mean = 0
  affordable {A x} : Good W A x → ∀ s : ℝ,
    -1 ≤ s → W.Affordable A 2 ((P A x).cut s)
  d₁ {A x y e} : Family W A x → Family W A y →
    (∀ i, (x i).d₁ (y i) ≤ e) → (P A x).d₁ (P A y) ≤ e
  const {A x} : W.Register A → W.TestF A x → P A (fun _ => x) = x
  iso {A B x} {f : W.C.Back.Arr} : Family W A x →
    W.Register B → f :ₒ A.back ⟶ B.back → f.Iso →
    P B (fun i => (W.Harr f).act (x i)) = (W.Harr f).act (P A x)
  mul {A B x y} : W.Register A → W.TestF A x → Family W B y →
    P (A*B) (fun i => x * y i) = x * P B y

end Fold
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
