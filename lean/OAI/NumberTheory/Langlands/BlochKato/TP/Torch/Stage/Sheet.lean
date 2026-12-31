module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Scene entropy: internal sets in ultrapowers

Auxiliary for P9 Torch (cf. Synthetic I literal counting).
Only uniform codomains needed. We exploit countable incompleteness of a
free ultrafilter on ℕ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

namespace Stage

variable {u : Ultrafilter ℕ} {α β : Type}

abbrev Lens (u : Ultrafilter ℕ) (α : Type) := Germ (u : Filter ℕ) α

def sheet (u : Ultrafilter ℕ) (S : ℕ → Set α) : Set (Lens u α) :=
  { x | x.liftOn (fun f => ∀ᶠ n in u, f n ∈ S n) (by
      intro f g h
      apply propext
      apply eventually_congr
      filter_upwards [h] with n hn
      rw [hn]) }

lemma mem_sheet {S : ℕ → Set α} {f : ℕ → α} :
    (↑f : Lens u α) ∈ sheet u S ↔ ∀ᶠ n in u, f n ∈ S n := Iff.rfl

def send (u : Ultrafilter ℕ) (f : ℕ → α → β) : Lens u α → Lens u β :=
  Germ.map' (fun x n => f n (x n)) (by
    intro x y h; filter_upwards [h] with n hn using congrArg (f n) hn)

lemma send_apply (f : ℕ → α → β) (x : ℕ → α) :
    send u f x = ↑(fun n => f n (x n)) := rfl

lemma often_choose {P : ℕ → α → Prop} (h : ∀ᶠ n in u, ∃ x, P n x) :
    ∃ f : ℕ → α, ∀ᶠ n in u, P n (f n) := by
  classical
  obtain ⟨_, x, _⟩ := h.exists
  refine ⟨fun n => if e : ∃ y, P n y then e.choose else x, ?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

lemma sheet_sub {S T : ℕ → Set α} :
    sheet u S ⊆ sheet u T ↔ ∀ᶠ n in u, S n ⊆ T n := by
  constructor
  · intro h
    by_contra e
    obtain ⟨x, hx⟩ := often_choose ((Ultrafilter.eventually_not.2 e).mono
      fun _ hi => Set.not_subset.mp hi)
    have h1 := mem_sheet.1 (h (mem_sheet.2 (hx.mono fun _ hi => hi.1)))
    obtain ⟨_, ⟨_, hi⟩, ht⟩ := (hx.and h1).exists
    exact hi ht
  · intro h x
    induction x using Germ.inductionOn
    rw [mem_sheet, mem_sheet]
    exact fun hx => (h.and hx).mono fun _ hs => hs.1 hs.2

lemma sheet_inter (S T : ℕ → Set α) :
    sheet u (fun n => S n ∩ T n) = sheet u S ∩ sheet u T := by
  ext x
  induction x using Germ.inductionOn
  rw [mem_sheet, Set.mem_inter_iff, mem_sheet, mem_sheet]
  exact eventually_and

lemma sheet_singleton (x : ℕ → α) :
    sheet u (fun n => {x n}) = {(↑x : Lens u α)} := by
  ext y
  induction y using Germ.inductionOn
  rw [mem_sheet, Set.mem_singleton_iff, Germ.coe_eq]; rfl

lemma sheet_preimage (S : ℕ → Set β) (f : ℕ → α → β) :
    sheet u (fun n => f n ⁻¹' S n) = send u f ⁻¹' sheet u S := by
  ext x
  induction x using Germ.inductionOn
  rfl

lemma sheet_image (S : ℕ → Set α) (f : ℕ → α → β) :
    sheet u (fun n => f n '' S n) = send u f '' sheet u S := by
  apply Set.Subset.antisymm
  · intro y
    induction y using Germ.inductionOn
    rw [mem_sheet]
    intro he
    obtain ⟨x, hx⟩ := often_choose he
    exact ⟨x, mem_sheet.2 (hx.mono fun _ hi => hi.1),
      Germ.coe_eq.mpr (hx.mono fun _ hi => hi.2)⟩
  · rintro _ ⟨x, hx, rfl⟩
    induction x using Germ.inductionOn
    exact mem_sheet.2 ((mem_sheet.1 hx).mono fun _ hi => ⟨_, hi, rfl⟩)


/-- Countable intersection of internal sets. -/
def Nested (X : Set (Lens u α)) : Prop :=
  ∃ S : ℕ → ℕ → Set α, Antitone S ∧ X = ⋂ i, sheet u (S i)

lemma nested_sheet (S : ℕ → Set α) : Nested (sheet u S) :=
  ⟨fun _ => S, antitone_const, (Set.iInter_const _).symm⟩

lemma nested_univ : Nested (Set.univ : Set (Lens u α)) := by
  have : sheet u (fun _ => (Set.univ : Set α)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    induction x using Germ.inductionOn
    exact mem_sheet.2 (Eventually.of_forall fun _ => trivial)
  rw [← this]
  exact nested_sheet _

lemma nested_singleton (x : Lens u α) : Nested ({x} : Set (Lens u α)) := by
  induction x using Germ.inductionOn
  rw [← sheet_singleton]
  exact nested_sheet _

lemma Nested.inter {X Y : Set (Lens u α)} (hx : Nested X) (hy : Nested Y) : Nested (X ∩ Y) := by
  obtain ⟨S, hS, rfl⟩ := hx
  obtain ⟨T, hT, rfl⟩ := hy
  refine ⟨fun i n => S i n ∩ T i n,
    fun _ _ h _ => Set.inter_subset_inter (hS h _) (hT h _), ?_⟩
  simp only [sheet_inter, Set.iInter_inter_distrib]

lemma Nested.preimage {X : Set (Lens u α)} (hx : Nested X) (f : ℕ → β → α) :
    Nested (send u f ⁻¹' X) := by
  obtain ⟨S, hS, rfl⟩ := hx

  refine ⟨fun i n => f n ⁻¹' S i n, fun _ _ h _ => Set.preimage_mono (hS h _), ?_⟩
  simp only [Set.preimage_iInter, sheet_preimage]

lemma nested_many {X : ℕ → Set (Lens u α)} (h : ∀ i, Nested (X i)) :
    ∃ S : ℕ → ℕ → Set α, Antitone S ∧ (⋂ i, X i) = ⋂ i, sheet u (S i) ∧
      ∀ i, (⋂ j ≤ i, X j) ⊆ sheet u (S i) := by
  choose S ha hs using h
  let T (i n : ℕ) := {x | ∀ j ≤ i, x ∈ S j i n}
  have sub (i : ℕ) : (⋂ j ≤ i, X j) ⊆ sheet u (T i) := by
    intro x
    induction x using Germ.inductionOn
    simp only [hs, Set.mem_iInter, mem_sheet]
    intro h'
    apply (eventually_all_finite (Set.finite_Iic i)).2
    exact fun j hj => h' j hj i
  refine ⟨T, fun i k hik n _ hn j hj => ha j hik n (hn j (hj.trans hik)),
    Set.Subset.antisymm ?_ ?_, sub⟩
  · exact Set.subset_iInter fun i => (Set.subset_iInter fun j =>
      Set.subset_iInter fun _ => Set.iInter_subset X j).trans (sub i)
  · refine Set.subset_iInter fun j => ?_
    rw [hs]
    refine Set.subset_iInter fun k => (Set.iInter_subset _ (j ⊔ k)).trans ?_
    apply sheet_sub.2
    exact Eventually.of_forall fun n _ hx => ha j le_sup_right n (hx j le_sup_left)

lemma nested_iInter {X : ℕ → Set (Lens u α)} (h : ∀ i, Nested (X i)) :
    Nested (⋂ i, X i) := by
  obtain ⟨S, ha, he, _⟩ := nested_many h
  exact ⟨S, ha, he⟩

variable (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma diagonal {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ n in u, P i n) :
    ∃ k : ℕ → ℕ, Tendsto k (u : Filter ℕ) atTop ∧ ∀ᶠ n in u, P (k n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => P j n) n, tendsto_atTop.2 (fun i => ?_), ?_⟩
  · filter_upwards [(eventually_ge_atTop i).filter_mono hu, h i] with n hin hn
    exact Nat.le_findGreatest hin hn
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P := fun j => P j n) (Nat.zero_le n) hn

lemma compact_sheet {S : ℕ → ℕ → Set α} (ha : Antitone S) {T : ℕ → Set α}
    (h : (⋂ i, sheet u (S i)) ⊆ sheet u T) :
    ∃ i, sheet u (S i) ⊆ sheet u T := by
  by_contra! hh
  obtain ⟨k, kt, ke⟩ := diagonal hu fun i =>
    Ultrafilter.eventually_not.2 (mt sheet_sub.2 (hh i))
  have : sheet u (fun n => S (k n) n) ⊆ sheet u T := by
    refine Set.Subset.trans (Set.subset_iInter fun i => sheet_sub.2 ?_) h
    filter_upwards [kt.eventually (eventually_ge_atTop i)] with n hn
    exact ha hn n
  exact Ultrafilter.eventually_not.1 ke (sheet_sub.1 this)

lemma compact_nested {X : ℕ → Set (Lens u α)} (hx : ∀ i, Nested (X i)) (ha : Antitone X)
    {T : ℕ → Set α} (h : (⋂ i, X i) ⊆ sheet u T) : ∃ i, X i ⊆ sheet u T := by
  obtain ⟨S, hS, hs, sub⟩ := nested_many hx
  rw [hs] at h
  obtain ⟨i, hi⟩ := compact_sheet hu hS h
  exact ⟨i, (Set.subset_iInter fun j => Set.subset_iInter fun (hj : j ≤ i) => ha hj).trans
    ((sub i).trans hi)⟩

lemma lifts_sheet {S : ℕ → ℕ → Set α} (ha : Antitone S)
    {f : ℕ → α → β} {T : ℕ → Set β}
    (h : ∀ i, sheet u T ⊆ sheet u (fun n => f n '' S i n)) :
    ∃ U, sheet u U ⊆ (⋂ i, sheet u (S i)) ∧ ∀ᶠ n in u, T n ⊆ f n '' U n := by
  obtain ⟨k, kt, ke⟩ := diagonal hu fun i => sheet_sub.1 (h i)
  refine ⟨fun n => S (k n) n, Set.subset_iInter fun i => sheet_sub.2 ?_, ke⟩
  filter_upwards [kt.eventually (eventually_ge_atTop i)] with n hn
  exact ha hn n

lemma Nested.lifts {X : Set (Lens u α)} (hx : Nested X) {f : ℕ → α → β} {T : ℕ → Set β}
    (h : sheet u T ⊆ send u f '' X) :
    ∃ U, sheet u U ⊆ X ∧ ∀ᶠ n in u, T n ⊆ f n '' U n := by
  obtain ⟨S, ha, rfl⟩ := hx
  refine lifts_sheet hu ha fun i => h.trans ?_
  rw [sheet_image]
  exact Set.image_mono (Set.iInter_subset _ i)

lemma Nested.image {X : Set (Lens u α)} (hx : Nested X) (f : ℕ → α → β) :
    Nested (send u f '' X) := by
  obtain ⟨S, ha, rfl⟩ := hx
  refine ⟨fun i n => f n '' S i n, fun _ _ h _ => Set.image_mono (ha h _),
    Set.Subset.antisymm (Set.subset_iInter fun i => ?_) ?_⟩
  · rw [sheet_image]; exact Set.image_mono (Set.iInter_subset _ i)
  · intro y
    induction y using Germ.inductionOn with
    | _ y =>
      intro hy
      let T (n : ℕ) : Set β := {y n}
      have ht : ∀ i, sheet u T ⊆ sheet u (fun n => f n '' S i n) := by
        intro i
        rw [sheet_singleton, Set.singleton_subset_iff]
        exact Set.mem_iInter.1 hy i
      obtain ⟨U, sub, hf⟩ := lifts_sheet hu ha ht
      refine Set.image_mono sub ?_
      rw [← sheet_image]
      exact mem_sheet.2 (hf.mono fun _ hn => hn rfl)

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
