module

public import OAI.NumberTheory.Langlands.BlochKato.Yield
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Form

/-!
# Price flow kit

The D1–2 tools used for the last step of price assembly. The basic
erasure ("slide") only needs very special grading along a quotient:
each component *individually* split up to a gate over that quotient,
and the gate becomes invisible after sufficient warming. D2 + a
price-Lipschitz estimate proves this through replication. This
avoids needing the full grading/splitting theory for assembly
(specifically the PayLaw/YieldLaw part).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}

/-- Slot slide. -/
def Tone.Slide (t : Tone (U.prod V)) (u : Tone U) (v : Tone V) : Prop :=
  ∃ g : Gate (U.prod V) (U.prod V), (∀ x, (g x).1 = x.1) ∧
    (u.product v).pull g = t ∧
    ∀ᶠ T in atTop, ((u.shift T).product v).pull g = (u.shift T).product v

/-- Remote slide. -/
def Remote.Slide {X : Geo finiteKit} (z : State X (U.prod V))
    (x : State X U) (y : State X V) : Prop :=
  ∃ g : Gate (U.prod V) (U.prod V), (∀ a, (g a).1 = a.1) ∧
    EN.push g (x ⊗ₑ y) = z ∧
    ∀ᶠ T in atTop, EN.push g (warm x T ⊗ₑ y) = warm x T ⊗ₑ y

namespace Engine

/-- Price in a chart. -/
def line (E : Engine B) (d : ι → B.D) (t : ι → Tone A)
    (z : E.remote.Refs A) : ℝ :=
  E.pay ⟨Script.chart d t, z⟩

structure Flow (E : Engine B) : Prop where
  pay_zero (A : Lab finiteKit) : E.pay (0 : Act E.remote A) = 0
  relabel {ι : Type} [Fintype ι] {A U : Lab finiteKit} {d : ι → B.D}
    {t : ι → Tone A} (ht : Script.Good d t) (z : E.remote.Refs A)
    (g : Gate A U) :
    E.line d (fun j => (t j).pull g.symm) (E.remote.push g z) = E.line d t z

  spacer {ι : Type} [Fintype ι] {A : Lab finiteKit} {d : ι → B.D}
    {t : ι → Tone A} (ht : Script.Good d t) (z : E.remote.Refs A)
    (V : Lab finiteKit) :
    E.line d (fun j => (t j).product 0) (E.remote.tens z (A' := V) 0) = E.line d t z
  slide {ι : Type} [Fintype ι] {U V : Lab finiteKit} {d : ι → B.D}
    {u : ι → Tone U} (hu : Script.Good d u) {v : ι → Tone V} (hv : Script.Good d v)
    {t : ι → Tone (U.prod V)} (ht : ∀ j, (t j).Slide (u j) (v j))
    {z x y} (hz : ∀ i p, Remote.Slide (z i p) (x i p) (y i p)) :
    E.line d t z ≤ E.line d (fun j => (u j).product (v j)) (E.remote.tens x y)
  gain {ι : Type} [Fintype ι] {U V : Lab finiteKit} {d : ι → B.D}
    {u : ι → Tone U} (hu : Script.Good d u) {v : Tone V} (hv : v.Good)
    (x : E.remote.Refs U) {y : E.remote.Refs V} (hy : y = 0 ∨ v = Tone.full V 1)
    {c : ι → ℝ} (hc : 0 ≤ c) :
    let z := E.remote.tens x y
    let D := ∑ j, c j • d j
    E.line d (fun j => (u j).product (c j • v)) z -
      E.line d (fun j => (u j).product 0) z =
        dist (v.state E.X) 0 ^ 2 * B.form D +
          ∑ i, B.D.deg D (!i) * E.remote.bill i y

end Engine
end OAI.NumberTheory.Langlands.BlochKato
