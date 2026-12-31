module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Criteria
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Thermos
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Globe
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Chase

/-!
## Interface for producing criteria from Globe inputs

Use `BladeAPI.pod` in a tour.
Closure target: `Show`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')

/-- Day analogue of Mill.Splits. -/
def DaySplits (a : ∀ i, ((Q.mill w t t' le).A i).L p) : Prop :=
  ∀ i, ∃ h s, (Q.restore i (Q.wide w t)).Γ.L p (a i) =
    ((Q.vx i).up Q.wide_le_hot).Γ.L p h + ((Q.vx i).up Q.wide_le_sunStake).Γ.L p s

variable {t t' w le}

structure SplitReflection {X : Ob A.E.R} (G : Globe (Q.mill w t t' le) p X)
    (r : X → Prop) : Prop extends G.Rules where
  beam (e) : r e → ∃ a, G.a a - G.base e ∈ G.read ∧
    Q.DaySplits w t t' le a ∧
    ((Q.mill w t t' le).Splits p a → e = 0) ∧
    ∀ b, (∀ i, b i = ((Q.mill w t t' le).evy i).L p (a i.y) -
        ((Q.mill w t t' le).evx i).L p (a i.x)) →
    (Q.mill w t t' le).Frayed p b

end Bench

structure Bench.Pod (Q : Bench A p I)
    {W : Nominal A.E.R} {B : Album W}
    {ι κ : Type} [Fintype ι] [Fintype κ] {ink : Ink p ι κ} {h : ℝ}
    (c : B.Checked A.b) (hs : Scene Q.S h) (v : ↥Q.S) (hi : ink.Good Q.S v)
    (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') : Prop where
  bound
    (z : ↥Q.S) (r : ℕ) (lit : B.Lit) (card : 2 ≤ Q.S.card) (seed : ink.Seed z r)
    (G : Globe (Q.mill w t t' le) p ((c.toOperates.examTower hs v hi Q.J).L p))
    (globe : Q.SplitReflection G (c.toOperates.Reflected hs v hi Q.J z)) :
    Q.Trim w t t' le (B.rate Q.S h v ink Q.J) r ∧
    Q.Steam w t t' le (fun n => Ob.of _ (B.exam Q.S h (ink.a n) v (ink.l n) Q.J))
  detect
    (G : Globe (Q.mill w t t' le).unrestored p ((c.toOperates.examTower hs v hi Q.J).L p))
    (globe : G.Strict) :
    Rack.Detect (Q.rack w t t' le) p (B.rate Q.S h v ink Q.J)

class BladeAPI : Prop where
  pod
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    (Q : Bench A p I)
    {W : Nominal A.E.R} {B : Album W}
    {ι κ : Type} [Fintype ι] [Fintype κ] {ink : Ink p ι κ} {h : ℝ}
    (c : B.Checked A.b) (hs : Scene Q.S h) (v : ↥Q.S) (hi : ink.Good Q.S v)
    (hj : 4 ≤ Q.J.card) {ok} (tour : Q.Tour ok)
    {w : VPlace} (hw : w ∈ Q.S) (hne : w ≠ arch) :
    ∀ᶠ t in atTop, ∀ᶠ t' in atTop,
      Q.Hot w t ∧ Q.Hot w t' ∧ LongTrip Q.toRoute ok w t t' ∧
      ∃ le : t ≤ t', Q.Pod c hs v hi w t t' le

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
