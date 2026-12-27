module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sector
import Mathlib.Tactic.Linarith

/-!
# Forgetting times

The difference-wall sector language admits quantifier elimination:
if we require that times on some variables can be completed to times
satisfying a sector constraint, this is itself a sector.

We eliminate one variable at a time, using one-dimensional Fourier–Motzkin
with both open and closed inequalities. To save on explicit disjunctive normal
forms, strengthen induction to allow an arbitrary context that is already
known projectable in the presence of conjunctions of interval constraints
on the eliminated variable.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
variable {ι : Type*} {I J : Finset ι} {s t : Set (ι → ℝ)}

noncomputable section
namespace SectorProjection

structure Bound (I : Finset ι) where
  i : I
  c : ℝ
  openEnd : Bool

abbrev Rel (b : Bool) (x y : ℝ) := if b then x < y else x ≤ y

def Bound.lower (a : Bound I) (x : ι → ℝ) (y : ℝ) : Prop :=
  Rel a.openEnd (x a.i + a.c) y
def Bound.upper (a : Bound I) (x : ι → ℝ) (y : ℝ) : Prop :=
  Rel a.openEnd y (x a.i + a.c)

lemma sandwich_iff (b b' : Bool) (x z : ℝ) :
    (∃ y, Rel b x y ∧ Rel b' y z) ↔ Rel (b || b') x z := by
  constructor
  · rintro ⟨y, h, h'⟩
    cases b <;> cases b' <;> simp [Rel] at * <;> linarith
  · intro h
    use (x+z)/2
    cases b <;> cases b' <;> simp [Rel] at * <;> constructor <;> linarith

abbrev Pred (ι : Type*) := (ι → ℝ) → ℝ → Prop

@[simp] def Lower : Option (Bound I) → Pred ι
  | none => fun _ _ => True
  | some a => a.lower

@[simp] def Upper : Option (Bound I) → Pred ι
  | none => fun _ _ => True
  | some a => a.upper

lemma lower_mono {a : Option (Bound I)} {x y z} (hy : Lower a x y) (le : y ≤ z) :
    Lower a x z := by
  cases a with
  | none => trivial
  | some a =>
    simp only [Lower, Bound.lower, Rel] at *
    split at hy <;> rename_i e
    · rw [_root_.ite_eq_left e]; exact hy.trans_le le
    · rw [_root_.ite_eq_right e]; exact hy.trans le

lemma upper_mono {a : Option (Bound I)} {x y z} (hz : Upper a x z) (le : y ≤ z) :
    Upper a x y := by
  cases a with
  | none => trivial
  | some a =>
    simp only [Upper, Bound.upper, Rel] at *
    split at hz <;> rename_i e
    · rw [_root_.ite_eq_left e]; exact le.trans_lt hz
    · rw [_root_.ite_eq_right e]; exact le.trans hz

def Good (I : Finset ι) (P : Pred ι) : Prop :=
  ∀ l u : Option (Bound I), IsSector I {x | ∃ y, P x y ∧ Lower l x y ∧ Upper u x y}

lemma good_true : Good I (fun _ _ => True) := by
  intro l u
  rcases l with _|a <;> rcases u with _|b <;>
    simp only [Lower, Upper, true_and, and_true, Bound.lower, Bound.upper]
  · simpa using (IsSector.univ (I := I))

  · convert (IsSector.univ (I := I)) using 1
    ext x
    refine iff_of_true ⟨x b.i + b.c - 1, ?_⟩ trivial
    unfold Rel; split <;> linarith
  · convert (IsSector.univ (I := I)) using 1
    ext x
    refine iff_of_true ⟨x a.i + a.c + 1, ?_⟩ trivial
    unfold Rel; split <;> linarith
  · simp only [sandwich_iff, Rel]
    by_cases h : (a.openEnd || b.openEnd) = true
    · simp only [_root_.ite_eq_left h]
      convert IsSector.lt a.i.property b.i.property (b.c - a.c) using 1
      ext x; simp only [_root_.Set.mem_ofPred]; constructor <;> intro <;> linarith
    · simp only [_root_.ite_eq_right h]
      convert IsSector.le a.i.property b.i.property (b.c - a.c) using 1
      ext x; simp only [_root_.Set.mem_ofPred]; constructor <;> intro <;> linarith

def Allowed (I : Finset ι) (P : Pred ι) : Prop :=
  ∀ R, Good I R → Good I (fun x y => R x y ∧ P x y)

namespace Allowed

variable {P Q : Pred ι}

lemma and (hP : Allowed I P) (hQ : Allowed I Q) :
    Allowed I (fun x y => P x y ∧ Q x y) := by
  intro R hR
  simpa only [and_assoc] using hQ _ (hP _ hR)

lemma or (hP : Allowed I P) (hQ : Allowed I Q) :
    Allowed I (fun x y => P x y ∨ Q x y) := by
  intro R hR l u
  convert (hP _ hR l u).union (hQ _ hR l u) using 1
  ext x
  simp only [_root_.Set.mem_ofPred, Set.mem_union, and_or_left, or_and_right, exists_or]

lemma base (hs : IsSector I s) : Allowed I (fun x _ => x ∈ s) := by
  intro R hR l u
  convert (hR l u).inter hs using 1
  ext x
  exact ⟨fun ⟨y, ⟨h,h'⟩, k⟩ => ⟨⟨y,h,k⟩,h'⟩, fun ⟨⟨y,h,k⟩,h'⟩ => ⟨y,⟨h,h'⟩,k⟩⟩

lemma const (b : Prop) : Allowed I (fun _ _ => b) := by
  by_cases h : b
  · simp only [h]; exact base .univ
  · simp only [h]; exact base .empty

lemma lower (l₀ : Option (Bound I)) : Allowed I (Lower l₀) := by
  intro R hR l u
  convert (hR l u).inter (hR l₀ u) using 1
  ext x
  refine ⟨fun ⟨y, ⟨h,h'⟩, k, k'⟩ => ⟨⟨y,h,k,k'⟩, ⟨y,h,h',k'⟩⟩, ?_⟩
  rintro ⟨⟨y,hy,hl,hu⟩,⟨z,hz,hl',hu'⟩⟩
  rcases le_total y z with le|ge
  · exact ⟨z, ⟨hz,hl'⟩, lower_mono hl le, hu'⟩
  · exact ⟨y, ⟨hy,lower_mono hl' ge⟩, hl, hu⟩

lemma upper (u₀ : Option (Bound I)) : Allowed I (Upper u₀) := by
  intro R hR l u
  convert (hR l u).inter (hR l u₀) using 1
  ext x
  refine ⟨fun ⟨y, ⟨h,h'⟩, k, k'⟩ => ⟨⟨y,h,k,k'⟩, ⟨y,h,k,h'⟩⟩, ?_⟩
  rintro ⟨⟨y,hy,hl,hu⟩,⟨z,hz,hl',hu'⟩⟩
  rcases le_total z y with le|ge
  · exact ⟨z, ⟨hz,hu'⟩, hl', upper_mono hu le⟩
  · exact ⟨y, ⟨hy,upper_mono hu' ge⟩, hl, hu⟩

end Allowed

open Function
variable [DecidableEq ι] {i : ι}

lemma allowed (hs : IsSector (insert i I) s) :
    Allowed I (fun x y => update x i y ∈ s) ∧ Allowed I (fun x y => update x i y ∉ s) := by
  induction hs with
  | empty => exact ⟨.const False, .const (¬ False)⟩
  | inter _ _ ih kh =>
    simp only [Set.mem_inter_iff, not_and_or]
    exact ⟨ih.1.and kh.1, ih.2.or kh.2⟩
  | compl _ ih => simpa using ih.symm
  | @le j k hj hk c =>
    simp only [_root_.Set.mem_ofPred]
    by_cases ej : j = i <;> by_cases ek : k = i
    · subst j k; simp only [sub_self]; exact ⟨.const _, .const _⟩

    · subst j
      have h := (Finset.mem_insert.mp hk).resolve_left ek
      simp only [update_self, update_of_ne ek, sub_le_iff_le_add', not_le]
      exact ⟨.upper (some ⟨⟨k,h⟩, c, false⟩), .lower (some ⟨⟨k,h⟩, c, true⟩)⟩
    · subst k
      have h := (Finset.mem_insert.mp hj).resolve_left ej
      simp only [update_self, update_of_ne ej, show ∀ a b : ℝ, a - b ≤ c ↔ a + -c ≤ b from
        fun _ _ => by constructor <;> intro <;> linarith, not_le]
      exact ⟨.lower (some ⟨⟨j,h⟩, -c, false⟩), .upper (some ⟨⟨j,h⟩, -c, true⟩)⟩
    · have h := IsSector.le ((Finset.mem_insert.mp hj).resolve_left ej)
        ((Finset.mem_insert.mp hk).resolve_left ek) c
      simp only [update_of_ne ej, update_of_ne ek]
      exact ⟨.base h, .base h.compl⟩

end SectorProjection
end

public section
namespace IsSector

open Function

lemma congr_mem_of_eq (hs : IsSector I s) {x y} (e : ∀ i ∈ I, x i = y i) :
    x ∈ s ↔ y ∈ s :=
  hs.congr_mem fun i hi j hj => by rw [e i hi, e j hj]

lemma exists_update [DecidableEq ι] {i : ι} (hs : IsSector (insert i I) s) :
    IsSector I {x | ∃ y, update x i y ∈ s} := by
  simpa using (SectorProjection.allowed hs).1 _ SectorProjection.good_true none none

lemma project_of_subset (hs : IsSector J s) (hIJ : I ⊆ J) :
    IsSector I {x | ∃ y ∈ s, ∀ i ∈ I, y i = x i} := by
  classical
  induction J using Finset.strongInductionOn generalizing s with
  | _ J ih =>
    rcases eq_or_ne I J with rfl | ne
    · convert hs using 1
      ext x
      exact ⟨fun ⟨_,hy,e⟩ => (hs.congr_mem_of_eq e).mp hy, fun hx => ⟨_,hx,fun _ _ => rfl⟩⟩
    obtain ⟨i,hi,hi'⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hIJ ne)
    rw [← Finset.insert_erase hi] at hs
    have hne : ∀ j ∈ I, j ≠ i := by rintro _ hj rfl; contradiction
    convert ih _ (Finset.erase_ssubset hi) hs.exists_update
      (fun j hj => Finset.mem_erase.mpr ⟨hne _ hj, hIJ hj⟩) using 1
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨y, ⟨y i, (update_eq_self i y).symm ▸ hy⟩, e⟩
    · rintro ⟨y,⟨z,hz⟩,e⟩
      exact ⟨_, hz, fun j hj => (update_of_ne (hne _ hj) ..).trans (e j hj)⟩

/-- Projection to any face: retaining a variable not in `J` has no effect. -/
lemma project (hs : IsSector J s) (I : Finset ι) :
    IsSector I {x | ∃ y ∈ s, ∀ i ∈ I, y i = x i} := by
  classical
  exact (hs.mono Finset.subset_union_left).project_of_subset Finset.subset_union_right

end IsSector
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
