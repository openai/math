module

public import OAI.NumberTheory.BSD.RADCOM.EC.Local.High
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Overlap
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Labels
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal

/-!
# A one-column model for the three-point estimate

Notation specialized to the vertical bundle. Inside the diagonal proof
we may hold the matrix and scalar widths fixed. We use data at the
given box and at subboxes.

Here we define the inputs at just **one** box. They yield a
quantitative three-point estimate with error term depending on the
band width; to remove this error we use subdivision in the application.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

open Set Sheet Filter OAI.NumberTheory.HeckeWeil.AR

/-- Bundle, prefix kernels, packet kernels. -/
structure Kite (W : Coh) (E : Curve) where
  amb : W.C.Ob
  age : ℝ → W.G.Cut
  pkt : E.Point KB → ℝ → W.G.Cut

namespace Kite
variable {W : Coh} {E : Curve} (K : Kite W E)

abbrev gen : W.G.Ob := W.η.ob K.amb
abbrev rank : ℝ := K.gen.rk
abbrev cod (X : W.G.Cut) : ℝ := K.gen.codim X
abbrev cost (X : W.G.Cut) : ℝ := W.qdeg K.amb X

/-- Packet at depth normalized by span. -/
def atDepth (a : ℝ) (P : E.Point KB) (y : ℝ) := K.pkt P (a*y)

variable [W.Zonal]

abbrev spec (p : Nat.Primes) (z : ℝ) (X : W.G.Cut) : W.C.Cut :=
  (W.place p).spec z K.amb X

/-- Laws at one box. Here `a` is vertical span; `pkt` takes actual
depth (not divided by span). -/
structure Laws (Ps : GoodSet) (B : Box) (a : ℝ) : Prop where
  apos : 0 < a
  good {p} : p ∈ Ps → E.Good p
  bundle : W.Bundle K.amb
  reg_age {u} : u ∈ Icc 0 B.h → W.Reg K.amb (K.age u)
  anti_age : AntitoneOn K.age (Icc 0 B.h)
  age_zero : K.age 0 = K.gen.full
  age_end : K.age B.h = ⊥
  reg {P} : P ∈ E.labels → ∀ d, W.Reg K.amb (K.pkt P d)
  anti {P} : P ∈ E.labels → Antitone (K.pkt P)
  size {P} : P ∈ E.labels → ∀ d, ∀ u ∈ Icc 0 B.h,
    K.cod (K.age u ⊔ K.pkt P d) = K.cod (K.age u) * unitCut (d/a)
  triple {P Q R} : P ∈ E.labels → Q ∈ E.labels → R ∈ E.labels →
    P ≠ Q → P ≠ R → Q ≠ R →
    ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = a →
      K.pkt P x ⊓ K.pkt Q y ⊓ K.pkt R z = ⊥
  exact_age {p u P z} : p ∈ Ps → u ∈ Icc 0 B.h → P ∈ E.labels → 0 < z → ∀ d,
    K.spec p z (K.age u ⊔ K.pkt P d)
      = K.spec p z (K.age u) ⊔ K.spec p z (K.pkt P d)
  contact {p} : p ∈ Ps → ∀ {F : NF} (s : Sector F (some p)) {P Q d d' u v l δ z},
    P ∈ E.labels → Q ∈ E.labels → P ∈ E.rational F → Q ∈ E.rational F →
    E.contact s.lift (P-Q) = l → 0 < l → 0 < δ → z = B.nuLo * δ * l →
    0 ≤ u → u ≤ v → v ≤ B.h → 0 ≤ d → v + d + δ ≤ u + d' →
    W.part s.zone ((W.place p).red z K.amb)
      (K.spec p z (K.age u) ⊓ K.spec p z (K.pkt Q d')) ≤
      K.spec p z (K.age v) ⊔ K.spec p z (K.pkt P d)
  price (k : ℕ) {d} : 0 < d → d < a →
    ∃ c : ℝ, ∀ P ∈ E.rational (E.packetField k),
      K.cost (K.pkt P d) ≤ K.cod (K.pkt P d) * (B.nuHi * a * E.height P) + c

/-- Linear age ranks, used only in applying the diagonal estimate. -/
def Uniform (B : Box) : Prop :=
  ∀ u ∈ Icc 0 B.h, K.cod (K.age u) * B.h = K.rank * u

end Kite

/-- Quota excess in a generic quotient. -/
def excess {W : Coh} (A : W.C.Ob) (T : ℝ) (X : W.G.Cut) : ℝ :=
  (W.slope (W.post A X)).call T

/-- Linearly moving label. -/
structure Move (E : Curve) where
  origin : E.Point KB
  label : origin ∈ E.labels
  q : ℚ
  ne : q ≠ 0

variable {E : Curve}

def Move.point (m : Move E) (n : ℕ) : E.Point KB :=
  m.origin + E.shift E.seed m.q n

def Move.height (m : Move E) (n : ℕ) : ℝ :=
  (n : ℝ)^2 * ((m.q:ℝ)^2 * E.height E.seed)

/-- Excess negligible for the strike proportional to the moving-height scale. -/
def Light {W : Coh} (A : W.C.Ob) (c : ℝ) (m : Move E) (X : ℕ → W.G.Cut) : Prop :=
  Tendsto (fun n => excess A (c * m.height n) (X n) / m.height n)
    highFilter (nhds 0)

/-- All moving rectangles at rational relative depths have negligible excess. -/
def Kite.Light {W : Coh} (K : Kite W E) (B : Box) (a : ℝ) : Prop :=
  ∀ u ∈ Icc 0 B.h, ∀ (d : ℚ) (m : Move E),
    Diagonal.Light K.amb (B.nuHi * a) m
      (fun n => K.age u ⊔ K.atDepth a (m.point n) d)

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
