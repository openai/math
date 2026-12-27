module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Drum.DrumDepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ArcBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Spec

/-!
# Branch transfer data

API between Closing and RAM. A rational change of coordinates of
marker×spectator for each branch. It must fare well on the charged
lattice of that branch, from the perspective of poles and events; the
family must obey the ramification budget (having arc control at
certain contacts); each transfer must preserve stable cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat P2 P2.H
open scoped SimpleScore

variable {A : Arith} {V M : A.C} {K₀ K K' : Level} {p : Nat.Primes}
    {k : Knob} (s : Stage k) (Q : Pins K p → SimpleScore (Cut V))

/-- Cylinder condition for one transfer. -/
def Keeps (e : RIso (V ⊗ M) (V ⊗ M)) : Prop :=
  ∀ {D : A.C} [Bundle D] (x : Cut (D ⊗ V)), StableFor Q x →
    (e.left D).push (pushCut (α_ D V M).hom (x ⊗ₖ ⊤)) =
    pushCut (α_ D V M).hom (x ⊗ₖ ⊤)

variable [Shifts A]

namespace Stage

variable {h : K₀ ≤ K} [Bundle V]

/-- Transfer at the cell lattice. -/
def cellTrans (σ : Branch h) (e : RIso (V ⊗ M) (V ⊗ M)) :=
  ((RIso.lattice _ (s.liftCut_cell Q σ)).symm.right M).conjIso e

variable [Bundle M]


variable {s Q} in
/-- Disagreement with the target, measured on the cell lattice. -/
def InkOK.miss (hQ : s.InkOK Q) (σ : Branch h)
    (e : RIso (V ⊗ M) (V ⊗ M)) (g : Gate V M) (Y : SimpleScore (Cut M))
    (hg : ∀ v, g.Fixes (Q v)) (hY : Y.Rational) (d : Depth A) : ℝ :=
  ((s.cellTrans Q σ e ▶ᵣ Y.cylR _).spec d ((hY.cylR _).act _)).d₁
    ((hQ.gate σ g hg ▶ₐ Y.cylR _).spec d ((hY.cylR _).slideIso _))

end Stage

variable [Neutral V] [Neutral M]
    (h : K₀ ≤ K) (h' : K ≤ K') (d : Drum s p K')
    (U : d.Point → Gate V M) (Y : SimpleScore (Cut M))

/-- Transfer system in a band. -/
structure Loaded where
  massV : mass V = 1
  massM : mass M = 1
  ink : s.InkOK Q
  unram : K.Unram p
  fixes (i v) : (U i).Fixes (Q v)
  rational : Y.Rational
  lower : 0 ≤ Y
  upper : Y ≤ SimpleScore.const (3*s.L)
  cost : Y.cost ≤ s.P ^ (10*k.a)

  move : Branch h → RIso (V ⊗ M) (V ⊗ M)
  keeps (σ) : Keeps Q (move σ)
  pole (σ) : (s.cellTrans Q σ (move σ)).hom.pole ⊤ ≤ s.P^(0.6-10*k.a)
  toll : Toll s K' (resource K) (Branch h)
  flat {u σ τ} : toll.Active u σ → Linked h' u σ τ → toll.credit u σ = toll.credit u τ
  valid {u σ} : toll.Active u σ → (move σ).Valid (A.shiftAt K' u).zone
  test {u σ τ} : toll.Active u σ → Linked h' u σ τ →
    move σ = move τ ∨ ∃ κ, toll.License u σ κ (OrbitSmall h h' u) ∧
      Arc s (A.shiftAt K' u) κ (move σ ▶ᵣ Y.cylR V) (move τ ▶ᵣ Y.cylR V)
  accurate (i) : ∃ bad : Finset (Branch h),
    (bad.card : ℝ) ≤ Nat.card (Branch h)*s.P^(-300:ℝ) ∧
    ∀ σ, σ ∉ bad →
      ink.miss σ (move σ) (U i) Y (fixes i) rational (d.depth A i) ≤
        (d.depth A i).cost*s.L^(-20:ℝ)

/-- At this stage, loaded implies admits priced bands. -/
def Stage.BandReady (s : Stage k) (K₀ : Level) (T : Tape A) : Prop :=
  ∀ {K K'} {h : K₀ ≤ K} {h' : K ≤ K'} {p} {V M : A.C} [Neutral V] [Neutral M] {Q}
    {d : Drum s p K'} {U : d.Point → Gate V M} {Y},
    Loaded s Q h h' d U Y → Band s Q T h (d.events A) U Y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
