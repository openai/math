module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic
import OAI.ArithmeticGeometry.Langlands.IntegerMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates.Sensor

/-!
# The data of a K quiver, irrespective of spelling

We can recode the sensors. It is enough to know their actual readings,
in AlgClosure ℚ (after colors), on actual letters. This file defines
a pattern for a quiver, insensitive to such recoding, and proves
that it specifies the measurements uniquely. In particular also for the
integer readings in the marker, for which any palette will do.
Patterns don't include the sensors' `W` cost parameters.
Patterns also ignore which apartment is used for the sensor test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

open ArithmeticGeometry.Langlands

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem]

structure Print (C L : Type) where
  pole : Pole
  band : Band
  tick : C
  value : L → AlgClosure ℚ

structure Pattern (V : Venue) (C L : Type) where
  site : (C → ℝ) → Book V.N
  code : Code L
  flags : Multiset (Print C L)

variable {V : Venue} {C L : Type}

def Pennant.ink (s : Pennant V C L) (x : s.X) : AlgClosure ℚ :=
  s.P.F.emb (s.P.color (s.value x : s.P.F))

def Pennant.print (s : Pennant V C L) : Print C L :=
  ⟨s.pole, s.band, s.tick, s.ink ∘ s.anchor⟩

def Rod.pattern (r : Rod V C L) : Pattern V C L :=
  ⟨r.site, r.code, (Multiset.ofList r.flags).map Pennant.print⟩

def Quiver.patterns (q : Quiver V C L) : Multiset (Pattern V C L) :=
  q.map Rod.pattern

variable [Finite L]

open PF

private def Print.panel (s : Print C L) (c : Code L) (u : ℝ) (σ : C → ℝ) : Pad V L :=
  Pad.vert (fun p i =>
    let y : Quotient c.rel → AlgClosure ℚ := s.value ∘ Quotient.out
    ((V.cross.loc p i).test V.ap 0
      (Reading.physical (letter ∘ V.cross.emb p i ∘ y))
      (fun q => (σ s.tick)⁺ * s.band.tent s.pole q)).pull c.read) u

private def Pattern.board (r : Pattern V C L) (σ : C → ℝ) :=
  record (r.site σ) r.code ⊔
  (r.flags.map fun s => Print.panel (V := V) s r.code (r.site σ).2 σ).sup

private lemma test_pull {p : ℕ} [Fact p.Prime] {X : Type} [Finite X] [TestAPI]
    (a : LocalScene p V.N) (ap)
    (b : L → X) (x : X → unitBall (Cp p)) {d} (hd : IsDepth d) :
    (a.test ap 0 (Reading.physical x) d).pull b =
      (a.test ap 0 (Reading.physical (x ∘ b ∘ Quotient.out)) d).pull (info b).read := by
  rw [← Reading.pull_physical, a.test_pull _ _ _ (Reading.valid_physical _) hd,
    State.pull_sup, Scene.pull_record, ← State.pull_comp]
  have eq : (b ∘ Quotient.out) ∘ (info b).read = b :=
    funext fun l => Quotient.exact (Quotient.out_eq ((info b).read l))
  rw [eq]
  symm
  exact sup_eq_right.mpr ((a.D.record_eq _ ((info b).read_eq)).le.trans
    (a.record_le_test_pull ..))

variable [TestAPI]

omit [Finite L] in
lemma Pennant.physical (s : Pennant V C L) (p i) :
    Reading.arith (s.P.emb V.cross p i) 1 s.value =
    Reading.physical (letter ∘ V.cross.emb p i ∘ s.ink) := by
  apply Reading.branch_one
  intro x
  have int : IsIntegral ℤ (s.P.color (s.value x : s.P.F)) :=
    (s.value x).property.map (s.P.color.restrictScalars ℤ)
  have h := norm_le_one_of_isIntegral (int.map
    ((V.cross.emb p i).comp s.P.F.emb).toIntAlgHom)
  dsimp only [Function.comp_apply]
  rw [AinfOrder.eval_right, val_letter (by exact h)]
  rfl

private lemma Pennant.decoded (s : Pennant V C L) (y : Dial C) (σ) :
    s.panel y σ = Print.panel s.print (info s.anchor) (y σ) σ := by
  unfold Pennant.panel Pennant.tent Print.panel Ordinary.Tent.raw
  congr 1
  funext p i
  dsimp only
  rw [s.physical, Coordinates.test_tent _ s.ap V.ap]
  apply test_pull
  apply IsDepth.of_continuous
  unfold Band.tent Pole.v
  fun_prop

private lemma Rod.decoded (r : Rod V C L) (σ) :
    r.board σ = Pattern.board r.pattern σ := by
  rw [Rod.split]
  unfold Rod.sled Rod.lid Pattern.board Rod.pattern
  dsimp only
  rw [Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun s h => ?_
  dsimp only [Function.comp_apply]
  rw [s.decoded, (r.agrees s h).2]
  rfl

lemma Quiver.board_eq {q q' : Quiver V C L} (e : q.patterns = q'.patterns) :
    q.board = q'.board := by
  funext σ
  have k (q : Quiver V C L) : q.board σ =
      (q.patterns.map fun r => Pattern.board r σ).sup := by
    simp only [board, Rod.decoded, patterns, Multiset.map_map, Function.comp_def]
  rw [k,k,e]

omit [TestAPI] in
/-- Omitting a test: the corresponding factor in the board is just
the record, so can be left out. -/
lemma Rod.test_zero (r : Rod V C L) {s} (hs : s ∈ r.flags)
    (σ : C → ℝ) (h : σ s.tick = 0) :
    s.panel r.y σ = record (r.site σ) r.code := by
  rw [Pennant.panel, h]
  obtain ⟨hx, he⟩ := r.agrees s hs
  have z : (s.tent 0 0).raw 0 = record (0,0) (V := V) (info s.anchor) := by
    rw [record_info]
    funext p i
    simp only [Ordinary.Tent.raw, posPart_zero, zero_mul]
    rw [show (fun _ : Plane => (0 : ℝ)) = 0 from rfl, LocalScene.test_zero, Scene.pull_record]
    rfl
  rw [z, vert_record, he, r.site_axis hx]
  simp [higher]


end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
