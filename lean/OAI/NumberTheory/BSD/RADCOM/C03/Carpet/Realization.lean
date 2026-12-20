module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Render
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Standard
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Sheet

variable {S : Studio}

structure Realization (P : Carpet S) (W : Coh) extends Render P W.G where
  bun {A} : Link A → W.C.Ob
  bundle {A} (l : Link A) : W.Bundle (bun l)
  eta {A} (l : Link A) : W.η.ob (bun l) = ob l
  bun_zero : bun zero = 0
  bun_one : bun one = 1
  bun_plus {A B} (l : Link A) (m : Link B) : bun (plus l m) = bun l ⊞ bun m
  bun_mul {A B} (l : Link A) (m : Link B) : bun (mul l m) = bun l * bun m
  d {A} (l : Link A) : W.d (bun l) = P.total A
  reg {A} (l : Link A) (x) : W.Reg (bun l) (cut l x) ↔ P.Reg x
  deg {A} (l : Link A) {x} : P.Reg x → W.deg (bun l) (cut l x) = P.deg x
  integral {A B} (l : Link A) (m : Link B) (f) :
    W.Integral (bun l) (bun m) (arr l m f) ↔ P.Integral f

variable {P : Carpet S}

def Render.Generated {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
    (R : P.Render G) : Prop :=
  ∀ X : G.Ob, ∃ A, ∃ (l : R.Link A), ∃ lo hi f, lo ≤ hi ∧ hi ≤ (R.ob l).full ∧
    (f :ₒ (R.ob l).cell lo hi ⟶ X) ∧ f.Iso

def Realization.Spans {W : Coh} (R : P.Realization W) : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, ∃ (l : R.Link A) (K : W.C.Ob) (i p : W.C.Arr),
    W.Bundle K ∧
    (i :ₒ K ⟶ R.bun l) ∧ i.Mono ∧ W.Saturated (R.bun l) i.im ∧
    (p :ₒ K ⟶ B) ∧ p.Epi

class RealizationTheory : Prop where
  realize {S : Studio} {P : Carpet S} : P.Ready →
    ∃ (W : Coh) (_ : W.Strict), W.Metric ∧ W.Dense ∧ W.Trimmed ∧ W.G.FreeShape ∧
      (P.Upper → W.TensorCompat) ∧ ∃ R : P.Realization W, R.Generated ∧ R.Spans

end OAI.NumberTheory.BSD.RADCOM.Carpet
