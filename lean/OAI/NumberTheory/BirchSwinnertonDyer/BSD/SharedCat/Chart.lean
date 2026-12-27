module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Ring.NegOnePow


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

abbrev Patch := {s : Set Bool // s.Nonempty}

namespace Patch

def left : Patch := ⟨{false}, Set.singleton_nonempty false⟩
def right : Patch := ⟨{true}, Set.singleton_nonempty true⟩
def both : Patch := ⟨Set.univ, Set.univ_nonempty⟩

lemma le_both (p : Patch) : p ≤ both := Set.subset_univ _

lemma cases (p : Patch) : p = left ∨ p = right ∨ p = both := by
  by_cases hf : false ∈ p.1 <;> by_cases ht : true ∈ p.1
  · right; right
    ext b
    cases b <;> simp [both, *]
  · left
    ext b
    cases b <;> simp [left, *]
  · right; left
    ext b
    cases b <;> simp [right, *]
  · obtain ⟨b, hb⟩ := p.2
    cases b
    · exact (hf hb).elim
    · exact (ht hb).elim

lemma eq_of_le {p q : Patch} (h : p ≤ q) (hq : q ≠ both) : p = q := by
  obtain (rfl|rfl|rfl) := cases q
  · exact Subtype.ext (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨p.2, h⟩)
  · exact Subtype.ext (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨p.2, h⟩)
  · contradiction

end Patch

/-- Chart index. Wrapper avoids category diamond (`Π` category vs preorder category). -/
@[ext] structure Chart (I : Type*) where
  toFun : I → Patch

variable {I : Type*}

instance : CoeFun (Chart I) (fun _ => I → Patch) := ⟨Chart.toFun⟩

namespace Chart

lemma ext' {x y : Chart I} (h : ∀ i, x i = y i) : x = y := Chart.ext (funext h)

instance : PartialOrder (Chart I) := PartialOrder.lift toFun (fun _ _ => Chart.ext)

lemma le_iff {x y : Chart I} : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

instance [Finite I] : Finite (Chart I) := Finite.of_injective toFun (fun _ _ => Chart.ext)

variable [Finite I]

/-- Axes on overlap patch LR. -/
def both (x : Chart I) : Finset I := (Set.toFinite {i | x i = Patch.both}).toFinset

/-- Axes on right-only patch. -/
def rights (x : Chart I) : Finset I := (Set.toFinite {i | x i = Patch.right}).toFinset

@[simp] lemma mem_both (x : Chart I) (i) : i ∈ x.both ↔ x i = Patch.both := by simp [both]
@[simp] lemma mem_rights (x : Chart I) (i) : i ∈ x.rights ↔ x i = Patch.right := by simp [rights]

lemma both_mono : Monotone (both (I := I)) := by
  intro x y h i hi
  rw [mem_both] at *
  exact le_antisymm (Patch.le_both _) (hi ▸ h i)

lemma both_bij (x y : Chart I) (hxy : x ≤ y) :
    Set.BijOn both (Set.Icc x y) (Set.Icc x.both y.both) := by
  classical
  refine ⟨fun z h => ⟨both_mono h.1, both_mono h.2⟩, ?_, ?_⟩
  · intro z hz w hw h
    apply ext'
    intro i
    have hi : z i = Patch.both ↔ w i = Patch.both := by
      rw [← mem_both, ← mem_both, h]
    by_cases hj : z i = Patch.both
    · exact hj.trans (hi.mp hj).symm
    · exact (Patch.eq_of_le (hz.1 i) hj).symm.trans (Patch.eq_of_le (hw.1 i) (mt hi.mpr hj))
  intro s hs
  let z : Chart I := ⟨fun i => if i ∈ s then Patch.both else x i⟩
  refine ⟨z, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · dsimp [z]
    split
    · exact Patch.le_both _
    · rfl
  · dsimp [z]
    split
    next hi => exact ((y.mem_both _).mp (hs.2 hi)).ge
    next => exact hxy i
  ext i
  rw [mem_both]
  dsimp [z]
  split
  · simp_all
  · exact ⟨fun h => hs.1 ((x.mem_both _).mpr h), fun hi => by contradiction⟩

end Chart

/-- Čech incidence cell. Differential sign on changing patch i is
(-1)^(number of earlier overlaps), times an additional minus on the right patch.
Indeed reorientation contributes the additional minus exactly when removing an axis
from the rights-only set. -/
def cech (I : Type*) [LinearOrder I] [Finite I] : Cell (Chart I) :=
  ((cubeLess I).localPull Chart.both Chart.both_bij).reorient
    (fun x => Int.negOnePow x.rights.card)

@[simp] lemma cech_deg [LinearOrder I] [Finite I] (x : Chart I) :
    (cech I).deg x = x.both.card := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
