module
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite left-continuous steps

`Stepped f`, `f : ℝ → α`, means constant between points on some finite
grid (with the interval endpoint included on the right).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Set Filter Topology

variable {α β γ ι : Type*}

/-- Left-continuous steps with grid `s`. -/
def OnGrid (s : Finset ℝ) (f : ℝ → α) : Prop :=
  ∀ ⦃x y : ℝ⦄, (∀ t ∈ s, x ≤ t ↔ y ≤ t) → f x = f y

/-- Finite left-continuous steps. -/
def Stepped (f : ℝ → α) : Prop := ∃ s, OnGrid s f

/-- Right-hand value. -/
def after (f : ℝ → α) (x : ℝ) : α := by
  classical
  exact if h : ∃ a, ∀ᶠ y in 𝓝[>] x, f y = a then h.choose else f x

variable {f : ℝ → α} {g : ℝ → β} {s r : Finset ℝ} {x y : ℝ}

namespace OnGrid

theorem stepped (hf : OnGrid s f) : Stepped f := ⟨s,hf⟩

theorem mono (hf : OnGrid s f) (h : s ⊆ r) : OnGrid r f :=
  fun _ _ h' => hf (fun t ht => h' t (h ht))

theorem map (hf : OnGrid s f) (k : α → β) : OnGrid s (fun x => k (f x)) :=
  fun _ _ h => congrArg k (hf h)

theorem eq_of_min (hf : OnGrid s f) (h : x ≤ y)
    (hy : ∀ t ∈ s, x ≤ t → y ≤ t) : f x = f y :=
  hf (fun t ht => ⟨hy t ht, h.trans⟩)

theorem eq_of_last (hf : OnGrid s f) {b : α} (hb : ∀ᶠ x in atTop, f x = b)
    (h : ∀ t ∈ s, t < x) : f x = b := by
  obtain ⟨y,hxy,hy⟩ := ((eventually_ge_atTop x).and hb).exists
  exact (hf.eq_of_min hxy fun t ht hxt => (not_le.mpr (h t ht) hxt).elim).trans hy

theorem pick (hf : OnGrid s f) {b : α} (hb : ∀ᶠ x in atTop, f x = b)
    (hne : f x ≠ b) : ∃ t ∈ s, x ≤ t ∧ f x = f t := by
  obtain ⟨u,hu,hxu⟩ : ∃ u ∈ s, x ≤ u := by
    by_contra! hh
    exact hne (hf.eq_of_last hb hh)
  obtain ⟨t,ht,ht'⟩ := (s.filter (x ≤ ·)).exists_min_image id
    ⟨u,Finset.mem_filter.mpr ⟨hu,hxu⟩⟩
  obtain ⟨ht,hxt⟩ := Finset.mem_filter.mp ht
  exact ⟨t,ht,hxt,hf.eq_of_min hxt fun _ hv hxv => ht' _ (Finset.mem_filter.mpr ⟨hv,hxv⟩)⟩

theorem left_all (s : Finset ℝ) : ∀ᶠ x in atBot, ∀ t ∈ s, x ≤ t :=
  s.eventually_all.mpr fun _ _ => eventually_le_atBot _

theorem right_all (s : Finset ℝ) : ∀ᶠ x in atTop, ∀ t ∈ s, t < x :=
  s.eventually_all.mpr fun _ _ => eventually_gt_atTop _

theorem right (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, ∀ t ∈ s, y ≤ t ↔ x < t := by
  refine s.eventually_all.mpr fun t _ => ?_
  by_cases h : x < t
  · exact (eventually_mem_set.mpr (Ioc_mem_nhdsGT h)).mono fun _ hy => iff_of_true hy.2 h
  · have h' : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    exact h'.mono fun _ hy => iff_of_false (fun hyt => h (hy.trans_le hyt)) h

end OnGrid

namespace Stepped

theorem has_atBot (hf : Stepped f) : ∃ a, ∀ᶠ x in atBot, f x = a := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨x,hx⟩ := (OnGrid.left_all s).exists
  exact ⟨f x, (OnGrid.left_all s).mono fun _ hy => h fun _ ht =>
    iff_of_true (hy _ ht) (hx _ ht)⟩

theorem has_atTop (hf : Stepped f) : ∃ b, ∀ᶠ x in atTop, f x = b := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨x,hx⟩ := (OnGrid.right_all s).exists
  exact ⟨f x, (OnGrid.right_all s).mono fun _ hy => h fun _ ht =>
    iff_of_false (hy _ ht).not_ge (hx _ ht).not_ge⟩

theorem finite (hf : Stepped f) : (Set.range f).Finite := by
  obtain ⟨b,hb⟩ := hf.has_atTop
  obtain ⟨s,h⟩ := hf
  refine ((s.finite_toSet.image f).insert b).subset ?_
  rintro _ ⟨x,rfl⟩
  by_cases he : f x = b
  · subst b; exact mem_insert _ _
  obtain ⟨t,ht,-,e⟩ := h.pick hb he
  exact mem_insert_of_mem _ ⟨t,ht,e.symm⟩

theorem left (hf : Stepped f) (x : ℝ) : ∀ᶠ y in 𝓝[≤] x, f y = f x := by
  obtain ⟨s,h⟩ := hf
  refine (show ∀ᶠ y in 𝓝[≤] x, ∀ t ∈ s, y ≤ t ↔ x ≤ t from ?_).mono fun y hy => h hy
  refine s.eventually_all.mpr fun t _ => ?_
  by_cases h : x ≤ t
  · have h' : ∀ᶠ y in 𝓝[≤] x, y ≤ x := self_mem_nhdsWithin
    exact h'.mono fun _ hy => iff_of_true (hy.trans h) h
  · exact eventually_nhdsWithin_of_eventually_nhds
      ((eventually_gt_nhds (not_le.mp h)).mono fun _ hy => iff_of_false hy.not_ge h)

theorem right (hf : Stepped f) (x : ℝ) : ∀ᶠ y in 𝓝[>] x, f y = after f x := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨z,hz⟩ := (OnGrid.right s x).exists
  have h' : ∃ a, ∀ᶠ y in 𝓝[>] x, f y = a :=
    ⟨f z, (OnGrid.right s x).mono fun _ hy => h fun _ ht =>
      (hy _ ht).trans (hz _ ht).symm⟩
  rw [after, dite_eq_left h']
  exact h'.choose_spec

theorem exists_after (hf : Stepped f) (x : ℝ) : ∃ y, x < y ∧ f y = after f x :=
  (Eventually.and (show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin) (hf.right x)).exists

theorem after_exists_le (hf : Stepped f) (h : x < y) :
    ∃ z, x < z ∧ z ≤ y ∧ f z = after f x := by
  obtain ⟨z,⟨h1,h2⟩,h3⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT h)).and (hf.right x)).exists
  exact ⟨z,h1,h2,h3⟩

theorem after_le [Preorder α] (hf : Stepped f) (ha : Antitone f) (x) : after f x ≤ f x := by
  obtain ⟨y,h,e⟩ := hf.exists_after x
  exact e ▸ ha h.le

theorem le_after [Preorder α] (hf : Stepped f) (ha : Antitone f) (h : x < y) :
    f y ≤ after f x := by
  obtain ⟨z,-,h',e⟩ := hf.after_exists_le h
  exact e ▸ ha h'

theorem of_fibers (hf : Stepped f) (h : ∀ ⦃x y⦄, f x = f y → g x = g y) : Stepped g :=
  let ⟨s,hf⟩ := hf
  ⟨s, fun _ _ h' => h (hf h')⟩

theorem map (hf : Stepped f) (k : α → β) : Stepped (fun x => k (f x)) :=
  hf.of_fibers fun _ _ e => congrArg k e

theorem after_map (hf : Stepped f) (k : α → β) (x : ℝ) :
    after (fun y => k (f y)) x = k (after f x) := by
  obtain ⟨_,e,h⟩ := (((hf.map k).right x).and (hf.right x)).exists
  exact e.symm.trans (congrArg k h)

theorem const (a : α) : Stepped (fun _ => a) := ⟨∅,fun _ _ _ => rfl⟩

theorem pair (hf : Stepped f) (hg : Stepped g) : Stepped (fun x => (f x, g x)) := by
  obtain ⟨s,hf⟩ := hf
  obtain ⟨r,hg⟩ := hg
  exact ⟨s ∪ r, fun _ _ h => Prod.ext (hf.mono Finset.subset_union_left h)
    (hg.mono Finset.subset_union_right h)⟩

theorem zip (hf : Stepped f) (hg : Stepped g) (k : α → β → γ) :
    Stepped (fun x => k (f x) (g x)) :=
  (hf.pair hg).map (fun p => k p.1 p.2)

theorem test (a : ℝ) : Stepped (fun x => x ≤ a) :=
  ⟨{a},fun _ _ h => propext (h a (Finset.mem_singleton_self a))⟩

theorem cases_le {g : ℝ → α} (hf : Stepped f) (hg : Stepped g) (a : ℝ) :
    Stepped (fun x => if x ≤ a then f x else g x) := by
  refine ((test a).pair (hf.pair hg)).of_fibers ?_
  simp only [Prod.mk.injEq]
  rintro x y ⟨h0,h1,h2⟩
  simp only [h0,h1,h2]

theorem pi [Finite ι] {α : ι → Type*} {f : ℝ → ∀ i, α i}
    (h : ∀ i, Stepped fun x => f x i) : Stepped f := by
  let := Fintype.ofFinite ι
  choose s hs using h
  exact ⟨Finset.univ.biUnion s, fun _ _ h' => funext fun i => hs i fun _ ht =>
    h' _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ht⟩)⟩

theorem of_finset {F : ι → ℝ → α} {I : Finset ι} (hf : ∀ i ∈ I, Stepped (F i))
    (h : ∀ ⦃x y⦄, (∀ i ∈ I, F i x = F i y) → g x = g y) : Stepped g := by
  have h' : Stepped (fun x (i : I) => F i x) := pi fun i => hf i i.property
  exact h'.of_fibers fun _ _ e => h fun i hi => congrFun e ⟨i,hi⟩

theorem comp (hf : Stepped f) {k : ℝ → ℝ} (h : ∀ t, Stepped (fun x => k x ≤ t)) :
    Stepped (fun x => f (k x)) := by
  obtain ⟨s,hf⟩ := hf
  exact of_finset (fun t (_ : t ∈ s) => h t) fun _ _ h' =>
    hf fun t ht => Iff.of_eq (h' t ht)

theorem comp_adj (hf : Stepped f) {k : ℝ → ℝ} (r : ℝ → ℝ)
    (h : ∀ x t, k x ≤ t ↔ x ≤ r t) : Stepped (fun x => f (k x)) :=
  hf.comp fun t => by simp only [h]; exact test _

theorem shift (hf : Stepped f) (c : ℝ) : Stepped (fun x => f (x-c)) :=
  hf.comp_adj (· + c) (fun _ _ => sub_le_iff_le_add)

theorem shift' (hf : Stepped f) (c : ℝ) : Stepped (fun x => f (x+c)) := by
  simpa only [sub_neg_eq_add] using hf.shift (-c)

theorem add [Add α] {g : ℝ → α} (hf : Stepped f) (hg : Stepped g) :
    Stepped (fun x => f x + g x) := hf.zip hg (· + ·)

theorem sub [Sub α] {g : ℝ → α} (hf : Stepped f) (hg : Stepped g) :
    Stepped (fun x => f x - g x) := hf.zip hg (· - ·)

theorem mul [Mul α] {g : ℝ → α} (hf : Stepped f) (hg : Stepped g) :
    Stepped (fun x => f x * g x) := hf.zip hg (· * ·)

theorem inf [Min α] {g : ℝ → α} (hf : Stepped f) (hg : Stepped g) :
    Stepped (fun x => f x ⊓ g x) := hf.zip hg (· ⊓ ·)

theorem sup [Max α] {g : ℝ → α} (hf : Stepped f) (hg : Stepped g) :
    Stepped (fun x => f x ⊔ g x) := hf.zip hg (· ⊔ ·)

end Stepped

theorem OnGrid.of_separates
    (h : ∀ ⦃x y⦄, x ≤ y → f x ≠ f y → ∃ t ∈ s, x ≤ t ∧ t < y) : OnGrid s f := by
  intro x y h'
  by_contra hne
  rcases le_total x y with hxy | hyx
  · obtain ⟨t,ht,hx,hy⟩ := h hxy hne
    exact hy.not_ge ((h' t ht).mp hx)
  · obtain ⟨t,ht,hy,hx⟩ := h hyx (Ne.symm hne)
    exact hx.not_ge ((h' t ht).mpr hy)

theorem Stepped.of_anti [PartialOrder α] (ha : Antitone f) (hfin : (range f).Finite)
    (hl : ∀ x, ∀ᶠ y in 𝓝[≤] x, f y = f x) : Stepped f := by
  let bound a := sSup {x | f x = a}
  refine ⟨(hfin.image bound).toFinset, OnGrid.of_separates ?_⟩
  intro x y hxy hne
  refine ⟨bound (f x), Finite.mem_toFinset _ |>.mpr (mem_image_of_mem _ (mem_range_self _)), ?_⟩
  obtain ⟨l,hl',hl⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp (hl y)
  have hu : ∀ z ∈ {z | f z = f x}, z ≤ l := by
    intro z hz
    change f z = f x at hz
    by_contra! hlz
    have e : f (min z y) = f y := hl ⟨lt_min hlz hl', min_le_right _ _⟩
    have h := ha (min_le_left z y)
    rw [hz,e] at h
    exact hne (h.antisymm (ha hxy))
  exact ⟨le_csSup ⟨l,fun _ h => hu _ h⟩ rfl, (csSup_le (s := {z | f z = f x}) ⟨x,rfl⟩ hu).trans_lt hl'⟩

namespace OnGrid
variable [AddCommGroup β] {a b : α}

/-- Telescoping sum over the grid points. -/
theorem expand_filter (hf : OnGrid s f) (hb : ∀ᶠ x in atTop, f x = b)
    (k : α → β) (x : ℝ) :
    ∑ t ∈ s with x ≤ t, (k (f t) - k (after f t)) = k (f x) - k b := by
  generalize he : s.filter (x ≤ ·) = r
  induction r using Finset.induction_on_min generalizing x with
  | empty =>
    have hx : ∀ t ∈ s, t < x := fun t ht => lt_of_not_ge fun h =>
      Finset.notMem_empty t (he ▸ Finset.mem_filter.mpr ⟨ht,h⟩)
    rw [Finset.sum_empty, hf.eq_of_last hb hx, sub_self]
  | insert t r hmin ih =>
    have hr (u) : u ∈ s ∧ x ≤ u ↔ u = t ∨ u ∈ r := by
      simpa using congrArg (u ∈ ·) he
    obtain ⟨_,hxt⟩ := (hr t).mpr (Or.inl rfl)
    have hhead : f x = f t := hf.eq_of_min hxt (by
      intro u hu hxu
      rcases (hr u).mp ⟨hu,hxu⟩ with rfl | h
      · exact le_rfl
      · exact (hmin _ h).le)
    obtain ⟨y,hy,hy'⟩ := ((right s t).and (hf.stepped.right t)).exists
    have htail : s.filter (y ≤ ·) = r := by
      ext u
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hu,hyu⟩
        have htu := (hy u hu).mp hyu
        exact ((hr u).mp ⟨hu,hxt.trans htu.le⟩).resolve_left htu.ne'
      · intro h
        have hu := ((hr u).mpr (Or.inr h)).1
        exact ⟨hu,(hy u hu).mpr (hmin _ h)⟩
    rw [Finset.sum_insert (fun h => lt_irrefl _ (hmin _ h)), ih y htail,
      hy', sub_add_sub_cancel, hhead]

theorem expand (hf : OnGrid s f) (hb : ∀ᶠ x in atTop, f x = b) (k : α → β) (x : ℝ) :
    k (f x) = k b + ∑ t ∈ s, if x ≤ t then k (f t) - k (after f t) else 0 := by
  rw [← Finset.sum_filter, hf.expand_filter hb, add_sub_cancel]

theorem telescope (hf : OnGrid s f) (ha : ∀ᶠ x in atBot, f x = a)
    (hb : ∀ᶠ x in atTop, f x = b) (k : α → β) :
    ∑ t ∈ s, (k (f t) - k (after f t)) = k a - k b := by
  obtain ⟨x,e,hx⟩ := (ha.and (left_all s)).exists
  have h := hf.expand_filter hb k x
  rwa [e, Finset.filter_true_of_mem hx] at h

theorem mem (hf : OnGrid s f) (hne : f x ≠ after f x) : x ∈ s := by
  obtain ⟨y,h,e⟩ := ((right s x).and (hf.stepped.right x)).exists
  by_contra hh
  apply hne
  refine (hf ?_).trans e
  intro t ht
  rw [h t ht]
  exact ⟨fun le => le.lt_of_ne (fun he => hh (he ▸ ht)), le_of_lt⟩

end OnGrid

/-- The minimal grid. -/
def jumps (f : ℝ → α) : Finset ℝ := by
  classical
  exact if h : {x | f x ≠ after f x}.Finite then h.toFinset else ∅

theorem Stepped.mem_jumps (hf : Stepped f) : x ∈ jumps f ↔ f x ≠ after f x := by
  obtain ⟨s,h⟩ := hf
  have hfin : {x | f x ≠ after f x}.Finite := s.finite_toSet.subset fun _ hx => h.mem hx
  rw [jumps, dite_eq_left hfin]
  exact Finite.mem_toFinset _

theorem Stepped.grid (hf : Stepped f) : OnGrid (jumps f) f := by
  classical
  obtain ⟨b,hb⟩ := hf.has_atTop
  obtain ⟨s,h⟩ := hf
  intro x y hxy
  by_contra hne
  let k z : ℝ := if f x = z then 1 else 0
  have e : k (f x) = k (f y) := by
    rw [h.expand hb k x, h.expand hb k y]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => ?_)
    by_cases ht : f t = after f t
    · simp only [ht, sub_self, ite_self]
    · simp only [hxy t (h.stepped.mem_jumps.mpr ht)]
  simp [k,hne] at e

theorem Stepped.pick (hf : Stepped f) {b : α} (hb : ∀ᶠ x in atTop, f x = b)
    (hne : f x ≠ b) : ∃ t ∈ jumps f, x ≤ t ∧ f x = f t :=
  hf.grid.pick hb hne

theorem Stepped.jump_lower (hf : Stepped f) {a : ℝ} {b : α}
    (ha : ∀ y ≤ a, f y = b) (h : x ∈ jumps f) : a ≤ x := by
  by_contra! hh
  obtain ⟨y,_,hya,e⟩ := hf.after_exists_le hh
  exact hf.mem_jumps.mp h (by rw [← e, ha _ hh.le, ha _ hya])

theorem Stepped.jump_upper (hf : Stepped f) {a : ℝ} {b : α}
    (ha : ∀ y, a < y → f y = b) (h : x ∈ jumps f) : x ≤ a := by
  by_contra! hh
  obtain ⟨y,hxy,e⟩ := hf.exists_after x
  exact hf.mem_jumps.mp h (by rw [← e, ha _ hh, ha _ (hh.trans hxy)])

end OAI.NumberTheory.BSD.RADCOM.C14
