module

public import OAI.NumberTheory.BSD.RADCOM.C14.Param
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

/-- Inputs to a comparison rule. -/
structure Offer {W : Coh} [W.Metric] {R : Type*} (rel : Setoid R)
    (A : W.C.Ob) (x : R → W.G.Back.NFlag) : Prop where
  register : W.Register A
  test (r) : W.TestF A (x r)
  invariant {r s} : rel.r r s → x r = x s

/-- Centered, bounded inputs. -/
structure Bid {W : Coh} [W.Metric] {R : Type*} (rel : Setoid R)
    (A : W.C.Ob) (x : R → W.G.Back.NFlag) (M : ℝ) : Prop extends Offer rel A x where
  mean (r) : (x r).mean = 0
  cap (r) : (x r).InCap (-M) M

/-- A comparison rule. -/
structure Price (W : Coh) [W.Metric] (R : Type*) where
  aux : W.C.Ob
  eval : W.C.Ob → (R → W.G.Back.NFlag) → W.G.Back.NFlag

namespace Price
variable {W : Coh} [W.Metric] {R : Type*} [Fintype R] (P : Price W R)

structure Good (rel : Setoid R) : Prop where
  register : W.Register P.aux
  test {A x} : Offer rel A x → W.TestF (P.aux * A) (P.eval A x)
  mean {A x} : Offer rel A x → (P.eval A x).mean = 𝔼 r, (x r).mean
  mono {A x y} : Offer rel A x → Offer rel A y → (∀ r, x r ≤ y r) →
    P.eval A x ≤ P.eval A y
  shift {A x} (t : ℝ) : Offer rel A x →
    P.eval A (fun r => (x r).shift t) = (P.eval A x).shift t
  act {A x B} {f : W.C.Back.Arr} : Offer rel A x → W.Register B →
    f :ₒ A.back ⟶ B.back → f.Iso →
    P.eval B (fun r => (W.Harr f).act (x r)) =
      ((W.H P.aux).id * W.Harr f).act (P.eval A x)
  tensor {A x B y} : Offer rel A x → W.Register B → W.TestF B y →
    P.eval (A * B) (fun r => x r * y) = P.eval A x * y

end Price

structure Lodge (W : Coh) (R : Type*) where
  rel : Setoid R
  pkt : W.C.Ob
  sep : W.C.Ob
  g : R → W.C.Back.Arr
  X : W.G.Back.Cut
  Z : Sector W R

namespace Lodge
variable {W : Coh} {R : Type*} (L : Lodge W R)

def shift (r : R) : W.G.Back.Arr := W.Harr (L.g r)

def atShift (A : W.C.Ob) (r : R) : W.G.Back.Arr := (W.H A).id * L.shift r

structure Good [Fintype R] [AddCommGroup R] (v : W.Place) : Prop where
  pkt : W.Register L.pkt
  sep : W.Register L.sep
  regular : W.Regular L.sep L.X
  even : L.Z.Even
  here : L.Z.Here v
  on (r) : L.g r :ₒ (L.pkt * L.sep).back ⟶ (L.pkt * L.sep).back
  iso (r) : (L.g r).Iso
  zero : L.g 0 = (L.pkt * L.sep).back.id
  add (r s) : L.g (r+s) = L.g r ⊚ L.g s

variable [W.Metric]

def flag : W.G.Back.NFlag := (W.H L.sep).indic L.X

structure Tags (p : Param) (ρ : ℝ) (H : R → W.G.Back.NFlag) : Prop
    extends Bid L.rel L.pkt H (p.L ^ 2) where
  fixed (r s) : (L.shift s).act ((H r).rr (W.H L.sep)) = (H r).rr (W.H L.sep)
  motion (r) :
    let y := ((p.L/2) • H r) * L.flag
    ((L.shift r).act y).d₁ y ≤ ρ

variable [Fintype R]

def due (v : W.Place) (T : ℝ) (A : W.C.Ob) (x : W.G.Back.NFlag) : ℝ :=
  L.Z.priceF v T (A * L.pkt * L.sep)
    (fun r => (L.atShift A r).act (x * L.flag))

def WinPrice (p : Param) (v : W.Place) (b ρ err : ℝ) : Prop :=
  ∀ (H : R → W.G.Back.NFlag), L.Tags p ρ H →
    ∀ (s : Finset ℝ), s.Nonempty → (∀ c ∈ s, 0 < c) →
    ∀ M : ℝ, 0 ≤ M →
    ∃ P : Price W R, P.Good L.rel ∧
      ∀ c ∈ s, ∀ A x, Bid L.rel A x M →
        L.due v p.T (P.aux * A)
          ((p.P * p.alpha / (b*c)) •
            P.eval (A * L.pkt) (fun r => x r * (c • H r))) ≤ err

end Lodge
end OAI.NumberTheory.BSD.RADCOM.C14
