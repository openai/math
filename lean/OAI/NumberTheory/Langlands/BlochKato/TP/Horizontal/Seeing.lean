module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Parallax

/-!
# Parallax by a finite family of tests

Horizontal comparison core, TP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

variable {F : Fabric R D} {K : Set D} {s t u a b c : D}

lemma guard_add_same (ha : 0 ≤ a) (hc : 0 ≤ c)
    (g : F.Guard (insert a K) b) :
    F.Guard (insert (a+c) K) (b+c) where
  nonneg := add_nonneg g.nonneg hc
  le d := by
    apply (g.le d).trans
    rw [F.den_insert ha, F.den_insert (add_nonneg ha hc),
      show d+(b+c)-(a+c) = d+b-a by abel]
    exact sup_le_sup le_rfl (F.den_mono _ (by rw [← add_assoc]; exact le_add_of_nonneg_right hc))

lemma guard_mono (g : F.Guard K b) (h : b ≤ c) : F.Guard K c :=
  ⟨g.nonneg.trans h, fun d => (g.le d).trans (F.den_mono _ (add_le_add le_rfl h))⟩

omit [IsOrderedAddMonoid D] in
lemma guard_cover (g : F.Guard (insert a K) b) :
    F.Covers (insert b K) (insert a K) := by
  apply Covers.ofGuards
  intro c hc hc'
  rcases hc with e|hc
  · exact e.symm ▸ g
  exact F.guard_mem (Set.mem_insert_of_mem _ hc) hc'

omit [IsOrderedAddMonoid D] in
lemma guard_cut (g : F.Guard (insert a K) b) {x}
    (h : (F.cut K b t).f x = 0) : (F.cut K a t).f x = 0 := by
  have e : ((guard_cover g).map t).f ((F.cut K b t).f x) =
      (F.cut K a t).f x := To.map_trans (F.to_res (Set.subset_insert ..) _) ((guard_cover g).to t) _
  rw [← e,h,map_zero]

lemma cut_after (F : Fabric R D) (K : Set D) (a : D) (h : s ≤ t) (x) :
    (F.cut K a t).f ((F.up K h).f x) =
      (F.up (insert a K) h).f ((F.cut K a s).f x) :=
  F.res_up (Set.subset_insert ..) h x

lemma cut_add_zero (hb : 0 ≤ b) (mon : F.Monic (insert b K) a) {x}
    (ha : (F.cut K a t).f x = 0)
    (hb' : (F.cut K b t).f x = 0) :
    (F.cut K (a+b) t).f x = 0 := by
  obtain ⟨y,rfl⟩ := (F.exact_cut K mon.nonneg t x).mp ha
  rw [cut_after] at hb'
  have : (F.cut K b (t-a)).f y = 0 := mon.inj t (by rw [hb',map_zero])
  obtain ⟨z,rfl⟩ := (F.exact_cut K hb _ y).mp this
  rw [F.up_up]
  apply (F.exact_cut K (add_nonneg mon.nonneg hb) t _).mpr
  refine ⟨(F.up K (by rw [sub_add_eq_sub_sub])).f z, F.up_up ..⟩

variable {ι : Type*} {q : Finset ι} {m : ι → D}

/-- Pairwise waiver suffices for joint detection at the sum. No regularity
needed over multiple dots. -/
lemma cut_sum_zero (h : ∀ i ∈ q, 0 ≤ m i)
    (sep : ∀ i ∈ q, ∀ j ∈ q, i ≠ j → F.Waive (insert (m i) K) (m j))
    {x} (hx : ∀ i ∈ q, (F.cut K (m i) t).f x = 0) :
    (F.cut K (∑ i ∈ q, m i) t).f x = 0 := by
  classical
  have add (L : Set D) (p : Finset ι) (w : ∀ i ∈ p, F.Waive L (m i)) :
      F.Waive L (∑ i ∈ p, m i) := by
    induction p using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Waive.zero ..
    | @insert i p hi ih =>
      rw [Finset.sum_insert hi]
      exact (w _ (Finset.mem_insert_self ..)).add (ih fun _ hj =>
        w _ (Finset.mem_insert_of_mem hj))
  induction q using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    let L := insert (0:D) K
    have g : F.Guard L 0 := F.guard_mem (Set.mem_insert ..) le_rfl
    simpa only [F.up_self] using g.zero (le_refl t) (add_zero t).le ((F.cut K 0 t).f x)
  | @insert i q hi ih =>
    have hi' := Finset.mem_insert_self i q
    have s := Finset.subset_insert i q
    rw [Finset.sum_insert hi, add_comm]
    refine cut_add_zero (h i hi') (add _ _ (fun j hj => sep i hi' j (s hj) ?_)).monic
      (ih (fun _ hj => h _ (s hj))
        (fun _ hj _ hk => sep _ (s hj) _ (s hk))
        (fun _ hj => hx _ (s hj))) (hx i hi')
    rintro rfl
    exact hi hj

lemma parallax {test} (hst : s ≤ t) (mon : F.Monic K (t-s))
    (h : ∀ i ∈ q, 0 ≤ m i)
    (sep : ∀ i ∈ q, ∀ j ∈ q, i ≠ j → F.Waive (insert (m i) K) (m j))
    (tot : F.Guard (insert (t-s) K) (∑ i ∈ q, m i))
    (refund : ∀ i ∈ q, ∃ u, test (m i) u ∧ t ≤ u ∧ F.Waive (insert (m i) K) (u-t)) :
    Parallax F K s t test where
  le := hst
  inj := mon.inj_of hst (by rw [add_sub_cancel])
  focus x r := by
    have joint : ∀ i ∈ q, (F.cut K (m i) t).f x = 0 := by
      intro i hi
      obtain ⟨u,tr,tu,hu⟩ := refund i hi
      apply hu.monic.inj_of tu (by rw [add_sub_cancel])
      rw [map_zero, ← cut_after]
      exact r _ _ tr tu
    obtain ⟨y,ey⟩ := (F.exact_cut K mon.nonneg t x).mp (guard_cut tot (cut_sum_zero h sep joint))
    refine ⟨(F.up K (by rw [sub_sub_cancel])).f y, (F.up_up ..).trans ey⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
