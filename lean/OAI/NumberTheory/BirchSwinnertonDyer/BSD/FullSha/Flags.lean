module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Loaded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Links
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic

/-!
# Branch flags

Separated tensor scores for the band argument; statement of the
joint bound on switching cost through the separated presentation
(including the change in the length term).

The length term measures overlap between branches. At each threshold,
push the saturated flag levels of all branches into the common target
and take the length of their join. Integrating this length gives `gain`.
For the joint bound, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.gain_ok`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits
open P2 P2.H SharedCat P2.SimpleScore
open Classical

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable {K₀ K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'} {p : Nat.Primes}
variable {V M : A.C} [Neutral V] [Neutral M]
variable {Q : Pins K p → SimpleScore (Cut V)} {d : Drum s p K'}
variable {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
variable (L : Loaded s Q h h' d U Y)
variable (c : Cubby s h) (T : Tape A) [T.Base] (i : d.Point) (σ : Branch h)

namespace Cubby

variable (Q M)

/-- One summand in the separated presentation. -/
abbrev twig : A.C := c.branch T σ ⊗ ((s.cell Q σ : A.C) ⊗ M)

def drain : c.twig M Q T σ ⟶ c.total T ⊗ (V ⊗ M) :=
  ((c.part T).ι σ ≫ c.vent T) ⊗ₘ ((s.cell Q σ).arrow ▷ M)

variable {Q M}

def drainSize (f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ))) (t : ℝ) :=
  subdeg (Finset.univ.sup fun σ =>
    (P2.H.sat ((f σ).level t)).push (c.drain M Q T σ))

lemma integrable_drainSize {f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ))}
    (hf : ∀ σ, (f σ).Rational) :
    MeasureTheory.IntegrableOn (c.drainSize T f) (Set.Ioc 0 (4*s.L)) := by
  have he : Antitone (c.drainSize T f) := by
    intro x y hxy
    rw [drainSize, drainSize, ← size_eq_subdeg, ← size_eq_subdeg]
    apply size_mono
    apply Finset.sup_mono_fun
    intro σ _
    exact Subobject.push_mono _ (((f σ).sat (hf σ)).antitone hxy)
  exact (he.intervalIntegrable ..).1

/-- Gain in the separation index, image length integrated in the
score parameter over the common bounds [0,4L]. -/
def gain (f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ))) : ℝ :=
  ∫ t in Set.Ioc (0:ℝ) (4*s.L), c.drainSize T f t

end Cubby

namespace Loaded

section

-- The three inputs on the cell tensor spectator.
def cellBase (_L : Loaded s Q h h' d U Y) (σ : Branch h) := Y.cylR (s.cell Q σ : A.C)

def cellMove := s.cellTrans Q σ (L.move σ) ▶ᵣ L.cellBase σ

def cellTarget := (L.ink.gate σ (U i) (L.fixes i)) ▶ₐ L.cellBase σ

lemma rational_cellBase : (L.cellBase σ).Rational := L.rational.cylR _

lemma rational_cellMove : (L.cellMove σ).Rational := (L.rational_cellBase σ).act _

lemma rational_cellTarget : (L.cellTarget i σ).Rational :=
  (L.rational_cellBase σ).slideIso _

include L in
lemma cyl_bounds (X : A.C) : 0 ≤ Y.cylR X ∧ Y.cylR X ≤ const (3*s.L) := by
  constructor
  · rw [← cylR_zero X]
    exact cylR_mono L.lower
  · rw [← cylR_const X]
    exact cylR_mono L.upper

lemma cellBase_bounds :
    0 ≤ L.cellBase σ ∧ L.cellBase σ ≤ const (3*s.L) :=
  L.cyl_bounds _

lemma cellMove_bounds :
    0 ≤ L.cellMove σ ∧ L.cellMove σ ≤ const (3*s.L) := by
  rw [cellMove, RIso.zero_le_act, RIso.act_le_const]
  exact L.cellBase_bounds σ

lemma cellTarget_bounds :
    0 ≤ L.cellTarget i σ ∧ L.cellTarget i σ ≤ const (3*s.L) := by
  rw [cellTarget, ← RIso.act_map, RIso.zero_le_act, RIso.act_le_const]
  exact L.cellBase_bounds σ

end

/-- Switched flag. -/
def F : SimpleScore (Cut (c.twig M Q T σ)) :=
  c.dawnB T σ ⊠ₐ L.cellMove σ

/-- Starting flag. -/
def G : SimpleScore (Cut (c.twig M Q T σ)) :=
  c.dawnB T σ ⊠ₐ L.cellBase σ

/-- Target flag at an event. -/
def H : SimpleScore (Cut (c.twig M Q T σ)) :=
  0 ⊠ₐ L.cellTarget i σ

lemma rational_F : (L.F c T σ).Rational :=
  (c.rational_dawnB T σ).tensor (L.rational_cellMove σ)

lemma rational_G : (L.G c T σ).Rational :=
  (c.rational_dawnB T σ).tensor (L.rational_cellBase σ)

omit [T.Base] in
lemma rational_H : (L.H c T i σ).Rational :=
  rational_zero.tensor (L.rational_cellTarget i σ)

omit [Shifts A] in
lemma tensor_bounds {X Z : A.C} {x : SimpleScore (Cut X)} {z : SimpleScore (Cut Z)}
    (hx : 0 ≤ x) (hx' : x ≤ const (1/s.P))
    (hz : 0 ≤ z ∧ z ≤ const (3*s.L)) :
    0 ≤ x ⊠ₐ z ∧ x ⊠ₐ z ≤ const (4*s.L) := by
  constructor
  · simpa using tensor_mono hx hz.1
  · refine (tensor_mono hx' hz.2).trans ?_
    rw [tensor_const_const]
    exact const_mono (by linarith only [s.one_lt_L, (div_le_one s.P_pos).mpr s.one_lt_P.le])

lemma F_bounds : 0 ≤ L.F c T σ ∧ L.F c T σ ≤ const (4*s.L) :=
  tensor_bounds (c.dawnB_nonneg T σ) (c.dawnB_le T σ) (L.cellMove_bounds σ)

lemma G_bounds : 0 ≤ L.G c T σ ∧ L.G c T σ ≤ const (4*s.L) :=
  tensor_bounds (c.dawnB_nonneg T σ) (c.dawnB_le T σ) (L.cellBase_bounds σ)

omit [T.Base] in
lemma H_bounds : 0 ≤ L.H c T i σ ∧ L.H c T i σ ≤ const (4*s.L) :=
  tensor_bounds le_rfl (const_mono (by positivity)) (L.cellTarget_bounds i σ)

lemma F_eq :
    L.F c T σ = (s.cellTrans Q σ (L.move σ)).left (c.branch T σ) ▶ᵣ L.G c T σ :=
  (RIso.act_left ..).symm

lemma size_F (t : ℝ) :
    size ((L.F c T σ).level t) = size ((L.G c T σ).level t) := by
  rw [L.F_eq, RIso.level_act]
  exact RIso.size_push ..

/-- Mismatch at an event; fee contribution is half this. -/
def discrepancy : ℝ :=
  ((L.F c T σ).spec (d.depth A i) (L.rational_F c T σ)).d₁
    ((L.H c T i σ).spec (d.depth A i) (L.rational_H c T i σ))

end Loaded

/-- At this stage, all separated branch comparisons meet budget. -/
def Stage.GainOK (s : Stage k) (A : Arith) [Shifts A] : Prop :=
  ∀ {K₀ K K'} {h : K₀ ≤ K} {h' : K ≤ K'} {p}
    {V M : A.C} [Neutral V] [Neutral M] {Q}
    {d : Drum s p K'} {U : d.Point → Gate V M} {Y}
    (L : Loaded s Q h h' d U Y)
    (c : Cubby s h) (T : Tape A) [T.Base],
    c.Links T h' →
    c.gain T (L.F c T) - c.gain T (L.G c T) +
      ∑ σ, ((L.F c T σ).cost - (L.G c T σ).cost + (∑ i, L.discrepancy c T i σ)/2) ≤
    c.μ*s.θ*s.L^(-11:ℝ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
