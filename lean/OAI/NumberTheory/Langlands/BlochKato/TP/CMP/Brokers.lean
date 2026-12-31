module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Affix
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Exam

/-!
# Changing roots with a controlled loss in depth
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

def blanket (S : Finset VPlace) (d : ℝ) : Holes :=
  Finsupp.onFinset S (fun v => if v ∈ S then d else 0) (by
    intro v h
    by_contra hv
    exact h (ite_eq_right hv))

@[simp] lemma blanket_apply (S d v) :
    blanket S d v = if v ∈ S then d else 0 := rfl

namespace Affix

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {W : Nominal R}
variable {F : Coef → Fabric R (Paint K)} {B : Album W} (A : Affix F B)

structure Brokers : Prop where
  kill {N : Coef} {a : Dye N} : a.Action → ∀ {X Y} (p : X ≤ Y) z,
    (A.plain N p).f z = 0 → (A.shift a p).f z = 0
  buys {S h} : Scene S h → ∀ {N : Coef} {a : Dye N}, a.Good S →
    ∀ {T : ℝ}, 1 ≤ T → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {M : ℝ}, 1 ≤ M → ∀ {X Y : Fan} (p : X ≤ Y), X.Short h →
    X.root ≠ Y.root →
    (∀ t, X.win Y.root t ≤ M) → ∀ {l : ℝ}, |l| ≤ T →
    (∀ t, 0 < X.win Y.root t → l ≤ t ∧ |t| ≤ T) →
    ∀ {d d'}, 0 ≤ d →
    Real.exp (-l + 1/M) * d + C * M^3 ≤ d' →
    let r := A.place N Y.test (A.uncolored Y)
    let s := A.place N X.test (A.uncolored X)
    let α := A.shift a (Fan.test_mono p)
    ∃ f : Hold (F N) (Y.cut K) Y.root (blanket S d') ⟶d
            Hold (F N) (X.cut K) X.root (blanket S d),
      r.Fits s α f ∧ ∀ v, r.raft.Moves s.raft α v (blanket S d' v) (blanket S d v)

end Affix
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
