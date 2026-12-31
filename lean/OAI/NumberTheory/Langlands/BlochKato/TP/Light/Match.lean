module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Lace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Mark

/-!
# Light: packet API

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D]
namespace Film
variable (p : Film K E A D)

/-- Bad kernel (joint on each tooth). -/
def bad (c : Comb K) (a b : Pole K) (d : D) :=
  p.w d ⊓ ⨅ i, p.joint a b (c.F i) d

/-- Stitching spec. -/
def Stitch (c : Comb K) (d : D) (x : c.I → A) (y : A) : Prop :=
  y ∈ p.w d ∧ ∀ i, y - x i ∈ p.z (c.F i) d

structure Pie (c : Comb K) (a b : Pole K) (d : D) : Prop where
  le : p.joint a b c.P d ≤ p.bad c a b d
  small : Peb (p.bad c a b d)
  small_joint : Peb (p.joint a b c.P d)
  gap : (E.length (p.bad c a b d)).toReal - (E.length (p.joint a b c.P d)).toReal ≤
    c.loss * (Pole.width a + Pole.width b) * p.f d

/-- Safe common threshold. -/
def slack (c : Comb K) (a b : Pole K) :=
  4 * (c.r + Pole.width a + Pole.width b)

structure Match (R : Rates K) : Prop where
  stitch {c : Comb K} {d} : c.OK R → p.Wide c.r d →
    ∀ x, (∀ i, x i ∈ p.w (d - p.cut c.bill)) → ∃ y, p.Stitch c d x y
  pie {c : Comb K} {a b d} : c.OK R → a ⊓ c.bill false = 0 → b ⊓ c.bill true = 0 →
    p.Wide (slack c a b) d →
    p.Pie c a b d
  anchor {c : Comb K} {a b : Lace K} {d x y z} :
    c.OK R → p.Wide (slack c a.total b.total) d →
    p.Stitch c d x y → z ∈ p.w d →
    (∀ i j k, Spots (a.cell j) (b.cell k) (c.F i) →
      z - x i ∈ p.joint (a.pole j) (b.pole k) (c.F i) d) →
    y - z ∈ p.bad c a.total b.total d

end Film

def MatchAPI (R : Rates K) : Prop :=
  ∀ {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
    {D : Type} [AddCommGroup D] {p : Film K E A D},
    p.Lit R → p.Match R

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
