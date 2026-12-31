module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Around

/-!
# Growing zones one edge at a time
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


variable {x y : ℕ} {A B : Set Pair}

/-- One step of growing a zone. -/
structure Step (x y : ℕ) (A B : Set Pair) : Prop where
  ne : x ≠ y
  fresh ⦃r⦄ : r ∈ Pair.within {x,y} → r ∉ A
  eq : B = A ∪ Pair.within {x,y}

theorem Step.sub (h : Step x y A B) : A ⊆ B := by rw [h.eq]; exact Set.subset_union_left

theorem Step.within (h : Step x y A B) : Pair.within {x,y} ⊆ B := by
  rw [h.eq]; exact Set.subset_union_right

theorem Step.flip (h : Step x y A B) : Step y x A B := by
  refine ⟨h.ne.symm, ?_, ?_⟩
  · rw [Set.pair_comm]; exact h.fresh
  · rw [Set.pair_comm]; exact h.eq

theorem zone_induction (C : Set Pair → Prop) (emp : C ∅)
    (step : ∀ ⦃x y A B⦄, Step x y A B → C A → C B)
    (a : Finset Pair) : C a := by
  induction a using Finset.induction_on with
  | empty => simpa
  | @insert r a hn ih =>
    refine step (x := r.i) (y := r.j) ⟨r.ne, ?_, ?_⟩ ih
    · simpa only [within_pair, Set.mem_singleton_iff, forall_eq, Finset.mem_coe]
    · rw [within_pair, Set.union_comm, Set.singleton_union, Finset.coe_insert]

theorem eventually_within (a : Finset ℕ) :
    ∀ᶠ b : Finset Pair in atTop, Pair.within (a : Set ℕ) ⊆ b := by
  have hi : Injective (fun r : Pair ↦ (r.i, r.j)) :=
    fun _ _ h ↦ Pair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hf : (Pair.within (a : Set ℕ)).Finite :=
    (a.finite_toSet.prod a.finite_toSet).preimage hi.injOn
  exact (eventually_ge_atTop hf.toFinset).mono fun _ h _ hr ↦ h (hf.mem_toFinset.mpr hr)

theorem within_empty (h : Pair.within {x,y} ⊆ ∅) : x = y := by
  rcases lt_trichotomy x y with e | e | e
  · exact (h (a := ⟨x,y,e⟩) (by simp)).elim
  · exact e
  · exact (h (a := ⟨y,x,e⟩) (by simp)).elim

namespace Space

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]
variable {I : ℕ → Type}

def Zoned (A : Set Pair) (d : Plan P S I) : Prop :=
  ∀ᶠ n in Scale.uf.f, ∀ i, ∀ r ∉ A, (d n i).2 r = 0

variable {d : Plan P S I}

theorem Zoned.mono (h : Zoned A d) (hA : A ⊆ B) : Zoned B d :=
  Eventually.mono h fun _ h i r hr ↦ h i r fun h ↦ hr (hA h)

theorem zoned_empty : Zoned ∅ d ↔ Rect d := by
  simp [Zoned, Rect, Finsupp.ext_iff]

variable [PartialOrder S] [Turn S]

abbrev zone (s : Space P S) (A : Set Pair) : Domain P S :=
  fun _ d ↦ s.Good d ∧ Zoned A d

variable {s : Space P S}

theorem zone_mono (h : s.zone A I d) (hA : A ⊆ B) : s.zone B I d :=
  ⟨h.1, h.2.mono hA⟩

theorem zone_empty : s.zone ∅ = s.rectDomain := by
  funext I d
  simp only [zone, zoned_empty, rectDomain]

theorem zone_rect (h : s.Good d) (hr : Rect d) : s.zone A I d :=
  zone_mono ⟨h, zoned_empty.mpr hr⟩ (Set.empty_subset _)

theorem Good.eventually_zone (hd : s.Good d) :
    ∀ᶠ a : Finset Pair in atTop, s.zone a I d := by
  obtain ⟨b,hb⟩ := hd.axes
  have h : Zoned (Pair.within (b : Set ℕ)) d :=
    hb.mono fun _ h i ↦ (Twist.axes_subset.mp (h i)).2
  exact (eventually_within b).mono fun _ ha ↦ ⟨hd,h.mono ha⟩

end Space

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
