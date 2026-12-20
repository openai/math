module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect

open LitMult

/-- A wall shortening datum. -/
structure Step (E : Curve) where
  v : QRow ℕ
  g : E.dyadic
  r : ℚ

namespace Step
variable {E : Curve}

structure Valid (f : Step E) (s : Finset ℕ) : Prop where
  integral : f.v.Integral True (fun _ => .E) color
  cols : f.v.Cols s
  ne : f.v ≠ 0
  pos : 0 < f.r

def dec (f : Step E) : HMat ℕ := f.r • f.v.sq

def m (f : Step E) : LitMult E := wall E .E f.v f.g.val f.r

def Probe (c : QCol ℕ) : Prop :=
  c.Integral True color (fun _ => .E)

variable {ι : Type}

def Independent (h : ι → Step E) : Prop :=
  ∀ i, ∃ c, Probe c ∧ (h i).v * c ≠ 0 ∧ ∀ j, j ≠ i → (h j).v * c = 0

/-- There is a transverse direction for the first wall.
And a common direction along the first wall transverse to all the others. -/
def Transverse (g : Step E) (h : ι → Step E) : Prop :=
  (∃ c, Probe c ∧ g.v * c ≠ 0) ∧
  ∃ c, Probe c ∧ g.v * c = 0 ∧ ∀ i, (h i).v * c ≠ 0

variable [Fintype ι]

structure Hit (f : Step E) (h : ι → Step E) : Prop where
  comb : ∃ a : ι → ℤ,
    (∑ i, a i • (h i).v) = f.v ∧ (∑ i, a i • (h i).g) = f.g
  thick : ∑ i, (h i).r ≤ f.r

structure ManyHit (f g : Step E) (h : ι → Step E) : Prop where
  comb (i) : ∃ a b : ℤ,
    a • g.v + b • (h i).v = f.v ∧ a • g.g + b • (h i).g = f.g
  thick : ∑ i, (g.r + (h i).r) ≤ f.r

end Step

class Kernel : Prop where
  /-- Rectangle test. -/
  rectangle {E : Curve} {ι : Type} [Fintype ι] [Nonempty ι]
    {f : Step E} {h : ι → Step E} {s A} (even : ∀ i ∈ s, color i = .E)
    (hf : f.Valid s) (hh : ∀ i, (h i).Valid s)
    (hi : Step.Independent h) (hit : f.Hit h)
    (w : HMat.Width A s) (pd : (A - ∑ i, (h i).dec).PosDefOn s) :
    ImgLE A f.dec f.m (fun i => (h i).dec) (fun i => (h i).m)

  /-- Two-generator test with product generator. -/
  product {E : Curve} {ι : Type} [Fintype ι] [Nonempty ι]
    {f g : Step E} {h : ι → Step E} {s A} (even : ∀ i ∈ s, color i = .E)
    (hf : f.Valid s) (hg : g.Valid s) (hh : ∀ i, (h i).Valid s)
    (hi : g.Transverse h) (hit : f.ManyHit g h)
    (w : HMat.Width A s) (pd : (A - g.dec - ∑ i, (h i).dec).PosDefOn s) :
    ImgLE A f.dec f.m ![g.dec, ∑ i, (h i).dec] ![g.m, ∏ i, (h i).m]

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
