module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Book

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Lamps for multiplexing; uniform estimate for adding more lamps. -/
namespace Forge

open Feature Bell
open T
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

/-- A full (zero-containing) menu of lamps, of bounded radius. -/
def Dish (r : ℝ) (u : Finset Site) : Prop :=
  0 ∈ u ∧ ∀ a ∈ u, ‖a‖ ≤ r

variable {u t : Finset Site} {r : ℝ}

lemma enlarge (hr : 0 ≤ r) (ht : ∀ a ∈ t, ‖a‖ ≤ r)
    {s : Set Site} (hs : s.Finite) (p : ∀ a ∈ s, ‖a‖ ≤ r) :
    ∃ u, Dish r u ∧ t ⊆ u ∧ s ⊆ (u : Set Site) := by
  refine ⟨insert 0 (t ∪ hs.toFinset), ⟨by simp, ?_⟩,
    Finset.subset_union_left.trans (Finset.subset_insert ..), ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset] at ha
    rcases ha with rfl | h | h
    · simpa using hr
    · exact ht a h
    · exact p a h
  · intro a ha; simp [ha]

section
variable {A B : Type} {F : Feat A} {G : Feat B}

lemma joint (hr : 0 ≤ r) (ht : ∀ a ∈ t, ‖a‖ ≤ r)
    (f : F.Short r) (g : G.Short r) :
    ∃ u, Dish r u ∧ t ⊆ u ∧ F.Local u ∧ G.Local u := by
  unfold Local
  simp_rw [← Set.union_subset_iff]
  exact enlarge hr ht (F.v.fin.union G.v.fin) (fun a => Or.rec (f a) (g a))

lemma local_mono (f : F.Local t) (h : t ⊆ u) : F.Local u :=
  Set.Subset.trans f (Finset.coe_subset.mpr h)

end

section
variable {A S : Type} [Zero S] {F G : Feature S A} {t u : Finset S} {a : S}

lemma mux_rel (ha : a ∈ u) {x y} :
    (F.mux G u).v.rel a x y ↔ sr (F.v.rel a) (G.v.rel a) x y :=
  ⟨fun h => h (.inr (Finset.mem_insert_of_mem ha)), fun h _ => h⟩

lemma mux_zero :
    (F.mux G t).v.Has 0 Sum.isRight := by
  rintro (_ | _) (_ | _) h <;> try rfl
  all_goals exact False.elim (h (.inr (Finset.mem_insert_self ..)))

lemma forget (h : t ⊆ u) {x y} (k : (F.mux G u).v.rel a x y) :
    (F.mux G t).v.rel a x y :=
  fun l => k (l.imp id (fun x => Finset.insert_subset_insert _ h x))

lemma swap_rel {x y} :
    (F.mux G t).v.rel a x y ↔ (G.mux F t).v.rel a x.swap y.swap := by
  have e : F.lamps G (insert 0 t) = G.lamps F (insert 0 t) := by
    rw [lamps, lamps, Set.union_comm F.v.supp G.v.supp]
  cases x <;> cases y <;> exact imp_congr (by rw [e]) Iff.rfl

end

variable [Quiet T] [SaleAPI]

lemma mux_ge : bell P F ≤ bell P (F.mux G t) := by
  refine select Sum.inl (fun _ _ _ => mux_left.mp) ?_ (fun _ => rfl) (fun _ _ => le_rfl)
  rintro (x | x) _ h
  · exact ⟨_, rfl⟩
  · obtain ⟨_, h⟩ := h 0
    cases mux_zero h

lemma mux_swap : bell P (F.mux G t) = bell P (G.mux F t) :=
  eq_congr Sum.swap (fun x => ⟨_, x.swap_swap⟩) (fun _ _ _ => swap_rel)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

lemma mux_le (h : t ⊆ u) : bell P (F.mux G t) ≤ bell P (F.mux G u) :=
  select id (fun _ _ _ => forget h) (fun _ _ _ => ⟨_, rfl⟩)
    (fun _ => rfl) (fun _ _ => le_rfl)

variable [Price.ScoreRules]

lemma ghz_zero {I : Type} [Fintype I] [Nonempty I] (hu : u.Nonempty) :
    sale P (ghz K hu (fun _ : I => 0)) =
      ((width u * Real.log (Fintype.card I) : ℝ) : EReal) := by
  rw [ghz_Fin, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]
  simp [-WithBot.coe_mul, -EReal.coe_mul]

/-- Branch-tag GHZ pays to add lamps on u. -/
lemma mux_addlamps (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) :
    bell P (F.mux G u) ≤ bell P (F.mux G t) * cash (width u * Real.log 2) := by
  have e := ghz_zero (P := P) (I := Bool) ⟨_, hu⟩
  rw [Fintype.card_bool, Nat.cast_ofNat] at e
  rw [← scalar_attach _ _ e]
  refine select (fun x => (x.isRight, x)) ?_ ?_ (fun _ => one_smul ..)
    (fun _ _ => (zero_add _).ge)
  · intro a x y h
    by_cases ha : a ∈ u
    · obtain z := h.1 ha
      cases x <;> cases y <;> try cases z
      · exact mux_left.mpr (mux_left.mp h.2)
      · exact mux_right.mpr (mux_right.mp h.2)
    exact (local_iff ..).mp (f.mux hu g) a ha x y
  · rintro ⟨i, x⟩ _ h
    obtain ⟨y, hy⟩ := h 0
    exact ⟨x, Prod.ext ((mux_zero hy.2).trans (hy.1 hu).symm) rfl⟩

lemma mux_self (hu : 0 ∈ u) (f : F.Local u) :
    bell P (F.mux F u) = bell P F * cash (width u * Real.log 2) := by
  have e := ghz_zero (P := P) (I := Bool) ⟨_, hu⟩
  rw [Fintype.card_bool, Nat.cast_ofNat] at e
  rw [← scalar_attach _ _ e]
  refine eq_congr (Sum.elim (false, ·) (true, ·)) ?_ ?_
    (by rintro (_ | _) <;> exact (zero_add _).symm)
    (by rintro (_ | _) <;> exact (one_smul ..).symm)
  · rintro ⟨_ | _, x⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr x, rfl⟩
  · intro a x y
    by_cases ha : a ∈ u
    · rw [mux_rel ha]
      cases x <;> cases y
      · exact (and_iff_right fun _ => rfl).symm
      · exact ⟨False.elim, fun h => by cases h.1 ha⟩
      · exact ⟨False.elim, fun h => by cases h.1 ha⟩
      · exact (and_iff_right fun _ => rfl).symm
    exact iff_of_true ((local_iff ..).mp (f.mux hu f) a ha _ _)
      ⟨fun h => (ha h).elim, (local_iff ..).mp f a ha _ _⟩

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
