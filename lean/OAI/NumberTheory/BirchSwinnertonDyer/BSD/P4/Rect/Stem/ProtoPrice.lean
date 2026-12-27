module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Proto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot.MultiknotPrice

/-!

# Rectangular prototype estimates

Uniform over pools, one fixed coefficient. Price rational operations
in the strong plot.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stem
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {I : Type} {u : I → ℝ}

private lemma paid_sum {X Z : I → Raw C.R.AQ} {ι : Type} [Fintype ι]
    {f : ∀ i, ι → (X i ⟶ Z i)}
    (x : (Budget.basic u).Fits (fun i => (X i).shape))
    (z : (Budget.basic u).Fits (fun i => (Z i).shape))
    (h : ∀ j, (cold C).Good (.basic u) (VP.matrices (fun i => f i j))) :
    (cold C).Good (.basic u) (VP.matrices (fun i => ∑ j, f i j)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Plot.Good.zero z x
  | @insert j s n ih =>
    simp only [Finset.sum_insert n]
    exact (h j).add ih

variable {S T : I → Stem C} (P : I → Pool C) {Y : Primary}

/-- Integral input prices at contributing grades. -/
abbrev Rate (u : I → ℝ) (S : I → Stem C) (Y : Primary) : Prop :=
  ∀ j, 0 < j → j ≤ Y.height → C.R.plot.Good (.basic u)
    (VP.pmatrix (fun i => (S i).z j))

lemma Rate.reed (h : Rate u S Y) :
    C.R.plot.Good (.basic u) (VP.pmatrix (fun i => (S i).reed (P i) Y)) :=
  Multiknot.good_sum (fun j => h j (pos j) (high j))
    (fun j => (Pool.shows_chip C Y j).good.reindex P
      (.of_same_scale (Bound.Poly.const _ 0) rfl))

lemma Rate.prototype (h : Rate u S Y) :
    (cold C).Good (.basic u) (VP.pmatrix (fun i => (S i).prototype (P i) Y)) :=
  (aCold C).map_good (h.reed P)

lemma Rate.blade (h : Rate u S Y) (j : Index Y) :
    Knot.Tame (cold C) (.basic u) (fun i => (S i).blade (P i) Y j) := by
  have k : Knot.Tame C.R.plot (.basic u) (fun i => (S i).bladeZ (P i) Y j) :=
    Multiknot.tame_blade (h.reed P) j
  exact ⟨(aCold C).map_good k.hom,(aCold C).map_good k.inv⟩

private lemma paid_id (Y : Primary) :
    (cold C).Good (.basic u) (VP.matrices (fun i => 𝟙 ((P i).D Y).rational)) :=
  (aCold C).map_good ((Pool.showsD C Y).good.reindex P
    (.of_same_scale (Bound.Poly.const _ 0) rfl))

lemma Rate.link (h : Rate u S Y) (k : Rate u T Y) (f : ∀ i, (S i).Links (T i))
    (hf : ∀ j, 0 < j → j ≤ Y.height →
      (cold C).Good (.basic u) (VP.matrices (fun i => f i j))) :
    (cold C).Good (.basic u) (VP.matrices (fun i => (S i).link (T i) (P i) Y (f i))) := by
  unfold Stem.link
  exact paid_sum (h.prototype P).col (k.prototype P).row (fun j =>
    (h.blade P j).map (k.blade P j) (hf j (pos j) (high j)) (paid_id P Y))

variable {P} {n : ℕ} {M : I → Raw C.R.AQ}
variable {H : ∀ i, Knot ((S i).q n) ((P i).D Y).rational (M i)}

lemma Rate.shot (h : Rate u S Y) (highY : Y.height ≤ n)
    (k : Knot.Tame (cold C) (.basic u) H)
    (r : ∀ j, 0 < j → ∀ l : j ≤ n,
      (cold C).Good (.basic u) (VP.matrices (fun i => (S i).res l))) :
    (cold C).Good (.basic u) (VP.matrices (fun i => (S i).shot (P i) Y (H i))) := by
  unfold Stem.shot pour
  apply paid_sum k.hom.row (h.prototype P).row
  intro j
  exact k.map (h.blade P j)
    ((r j (pos j) ((high j).trans highY)).congr (fun i => by
      unfold VP.matrices down; simp [show (j:ℕ) ≤ n from (high j).trans highY]))
    (paid_id P Y)

lemma Rate.rack (h : Rate u S Y) (highY : Y.height ≤ n)
    (k : Knot.Tame (cold C) (.basic u) H) (v : ∀ i, (S i).Hooks n)
    (r : ∀ j, 0 < j → ∀ l : j ≤ n,
      (cold C).Good (.basic u) (VP.matrices (fun i => v i l))) :
    (cold C).Good (.basic u) (VP.matrices
      (fun i => (S i).rack (P i) Y (H i) highY (v i))) := by
  unfold Stem.rack
  exact paid_sum (h.prototype P).col k.hom.row (fun j =>
    (h.blade P j).map k (r j (pos j) ((high j).trans highY)) (paid_id P Y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stem
