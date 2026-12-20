module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Prism
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C14

namespace Compare

structure Wing (W : Coh) (Λ : Type*) where
  obj : W.C.Ob
  pkt : Λ → ℝ → W.G.Back.Cut

structure Pane (W : Coh) (Λ : Type*) where
  obj : W.C.Back.Ob
  pkt : Λ → ℝ → W.C.Back.Cut

variable {W : Coh} {Λ : Type*}

def Wing.bar (X : Wing W Λ) (v : W.Place) (h : ℝ) : Pane W Λ where
  obj := v.bred h X.obj
  pkt g x := v.bar h X.obj (X.pkt g x)

/-- Very narrow box starting at frequency a. -/
structure Thin (B : Box) (a : ℝ) : Prop where
  lo : B.nuLo = a
  hi : B.nuHi ≤ (1 + 1 / 10^220) * a
  pos : 0 < B.h
  le : B.h ≤ B.ell
  ell : B.ell ≤ 1 / 10^220

variable (V X : Pane W Λ)

abbrev whole := (V.obj * X.obj).full
abbrev lhs (g : Λ) (x : ℝ) := V.pkt g x ⊛ X.obj.full
abbrev rhs (g : Λ) (x : ℝ) := V.obj.full ⊛ X.pkt g x

def grid (s : Finset Λ) : W.C.Back.Cut :=
  s.sup fun g => V.pkt g δ ⊛ X.pkt g 0.002

/-- Size condition on a label set for grid generation of the cone. -/
def Enough (s : Finset Λ) : Prop := 3 ≤ (s.card : ℝ) * δ

/-- Local thin cone properties. -/
structure Profile [Zero Λ] (c : W.C.Back.Cut) : Prop where
  /-- Compatible packets. -/
  compat : CompatibleDFans (whole V X) 1 1 (lhs V X) (rhs V X)
  /-- Existence also of an auxiliary cone for this pair. -/
  prism : ∃ d, Prism W.bmass (whole V X) (lhs V X) (rhs V X) d
  /-- Origin rectangle contained in the thin cone. -/
  contains : V.pkt 0 0.00099 ⊛ X.pkt 0 (1/10^8) ≤ c
  /-- Intersection at horizontal origin lies in vertical origin packet. -/
  inf_le : c ⊓ rhs V X 0 (1/10^8) ≤ lhs V X 0 0.00105
  /-- Covered by any large enough grid. -/
  le_grid : ∀ s, Enough s → c ≤ grid V X s

end Compare
open Compare

variable {W : Coh} {E : Curve}

def C14.Packets.wing (P : Packets W 1 E) (B : Box) (w : ℝ) : Wing W E.dyadic :=
  ⟨P.D.S B w, P.pkt B w 0⟩

namespace Compare

/-- Thin cone across all widths. -/
structure Beam [W.Here] (P : Packets W 1 E) (B : Box) (X : Wing W E.dyadic) (C : ℝ) where
  cut : Drum.Strip W
  le (w) : cut w ≤ (W.H (P.D.S B w * X.obj)).full
  rad {u w} : u ≤ w → ((P.D.extend X.obj).del P.D.p B w u).map (cut w) = cut u
  regular : W.Regular (P.D.S B B.mass * X.obj) (cut B.mass)
  cost :
    W.cost (P.D.S B B.mass * X.obj) (cut B.mass) ≤
      C * W.r (P.D.S B B.mass * X.obj)
  profile (w) : ∀ {r : Nat.Primes}, r ∈ P.D.primes → ∀ {h}, 0 < h →
    Profile ((P.wing B w).bar (W.place r) h) (X.bar (W.place r) h)
      ((W.place r).bar h (P.D.S B w * X.obj) (cut w))

end Compare
end OAI.NumberTheory.BSD.RADCOM
