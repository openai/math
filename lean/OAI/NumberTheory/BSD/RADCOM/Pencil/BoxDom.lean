module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask

/-!
# Box domains

`boxDom` is pointwise addition of sets, usually on disjoint supports.
Then decomposition unique, coordinates given by `onSet`.
For `Domain` factors, the upper hull always projects into the factors;
the intersection of that hull with split widths is the box itself.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open HMat Filter

variable {S U V : Finset ℕ}
variable {D D' E E' K : Set (HMat ℕ)}
variable {u u' v v' w : HMat ℕ}

theorem boxDom_mono (hd : D ⊆ D') (he : E ⊆ E') : boxDom D E ⊆ boxDom D' E' := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact mem_boxDom (hd hu) (he hv)

theorem boxDom_nonempty (hd : D.Nonempty) (he : E.Nonempty) : (boxDom D E).Nonempty := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := he
  exact ⟨u+v, mem_boxDom hu hv⟩

@[simp] theorem boxDom_nonempty_iff : (boxDom D E).Nonempty ↔ D.Nonempty ∧ E.Nonempty := by
  refine ⟨?_, fun h => boxDom_nonempty h.1 h.2⟩
  rintro ⟨_, u,hu,v,hv,-⟩
  exact ⟨⟨_,hu⟩, ⟨_,hv⟩⟩

theorem boxDom_comm (D E) : boxDom D E = boxDom E D := by
  ext
  constructor <;> rintro ⟨u,hu,v,hv,rfl⟩ <;> rw [add_comm] <;> exact mem_boxDom hv hu

theorem boxDom_assoc (D E K) : boxDom (boxDom D E) K = boxDom D (boxDom E K) := by
  ext
  constructor
  · rintro ⟨_, ⟨u,hu,v,hv,rfl⟩, w,hw,rfl⟩
    rw [add_assoc]; exact mem_boxDom hu (mem_boxDom hv hw)
  · rintro ⟨u,hu, _, ⟨v,hv,w,hw,rfl⟩, rfl⟩
    rw [← add_assoc]; exact mem_boxDom (mem_boxDom hu hv) hw

theorem add_width_union (hu : u.Width S) (hv : v.Width U) : (u+v).Width (S ∪ U) :=
  (hu.mono Finset.subset_union_left).add (hv.mono Finset.subset_union_right)

theorem Widths.boxDom (hd : Widths S D) (he : Widths U E) :
    Widths (S ∪ U) (boxDom D E) := by
  constructor
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact add_width_union (hd.width hu) (he.width hv)

theorem Grid.boxDom (hd : Grid S D) (he : Grid U E) (hs : Disjoint S U) :
    Grid (S ∪ U) (boxDom D E) where
  toWidths := hd.toWidths.boxDom he.toWidths
  lower := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨q,hq,h₁⟩ := hd.lower hu
    obtain ⟨r,hr,h₂⟩ := he.lower hv
    refine ⟨min q r, lt_min hq hr, ?_⟩
    rw [diagId_union hs, smul_add, add_sub_add_comm]
    exact mem_boxDom (hd.sub_diag_of_le h₁ (min_le_left ..)) (he.sub_diag_of_le h₂ (min_le_right ..))
  step := by
    rintro _ i ⟨u,hu,v,hv,rfl⟩ hi q hq
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [add_right_comm]
      exact mem_boxDom (hd.step hu hi hq) hv
    · rw [add_assoc]
      exact mem_boxDom hu (he.step hv hi hq)

theorem Cofinal.boxDom (hd : Cofinal S D) (he : Cofinal U E) (hs : Disjoint S U) :
    Cofinal (S ∪ U) (boxDom D E) := by
  intro w hw
  obtain ⟨q,_,hq⟩ := bound_diag hw.on
  rw [diagId_union hs, smul_add] at hq
  obtain ⟨u,hu,wu,h₁⟩ := hd _ ((Width.diagId S).rat_smul q)
  obtain ⟨v,hv,wv,h₂⟩ := he _ ((Width.diagId U).rat_smul q)
  exact ⟨_, mem_boxDom hu hv, add_width_union wu wv, hq.trans (add_le_add h₁ h₂)⟩

theorem boxDom_eventually_diag (hd : ∀ᶠ q : ℚ in atTop, q • diagId S ∈ D)
    (he : ∀ᶠ q : ℚ in atTop, q • diagId U ∈ E) (hs : Disjoint S U) :
    ∀ᶠ q : ℚ in atTop, q • diagId (S ∪ U) ∈ boxDom D E := by
  filter_upwards [hd, he] with q hu hv
  rw [diagId_union hs, smul_add]
  exact mem_boxDom hu hv

/-! ## Projections -/

theorem onSet_width (h : w.Allowed) (S : Finset ℕ) : (w.onSet S).Width S := by
  refine ⟨?_, on_onSet_coe ..⟩
  rw [onSet_coe]
  exact h.pull (.diagId S)

theorem onSet_eq_zero (hu : u.On S) (hs : Disjoint S U) : u.onSet U = 0 := by
  have he : u.onSet S = u := by simpa
  rw [← he, onSet_onSet, ← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.mp hs]
  simp

theorem onSet_add_left (hu : u.On S) (hv : v.On U) (hs : Disjoint S U) :
    (u+v).onSet S = u := by
  rw [onSet_add, onSet_eq_zero hv hs.symm, add_zero]
  simpa

theorem onSet_add_right (hu : u.On S) (hv : v.On U) (hs : Disjoint S U) :
    (u+v).onSet U = v := by
  rw [add_comm]
  exact onSet_add_left hv hu hs.symm

theorem split_unique (hu : u.On S) (hv : v.On U) (hu' : u'.On S) (hv' : v'.On U)
    (hs : Disjoint S U) (h : u+v = u'+v') : u = u' ∧ v = v' := by
  have e : u = u' := by rw [← onSet_add_left hu hv hs, h, onSet_add_left hu' hv' hs]
  subst u'; exact ⟨rfl, add_left_cancel h⟩

section
variable (hd : Widths S D) (he : Widths U E) (hs : Disjoint S U)
include hd he hs

theorem mem_boxDom_iff :
    w ∈ boxDom D E ↔ w.onSet S ∈ D ∧ w.onSet U ∈ E ∧ w = w.onSet S + w.onSet U := by
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have wu := (hd.width hu).on
    have wv := (he.width hv).on
    rw [onSet_add_left wu wv hs, onSet_add_right wu wv hs]
    exact ⟨hu, hv, rfl⟩
  · rintro ⟨hu,hv,eq⟩
    exact ⟨_,hu,_,hv,eq⟩

theorem add_mem_boxDom (hu : u.On S) (hv : v.On U) :
    u+v ∈ boxDom D E ↔ u ∈ D ∧ v ∈ E := by
  rw [mem_boxDom_iff hd he hs, onSet_add_left hu hv hs, onSet_add_right hu hv hs]
  simp

theorem boxDom_inter (hd' : Widths S D') (he' : Widths U E') :
    boxDom (D ∩ D') (E ∩ E') = boxDom D E ∩ boxDom D' E' := by
  refine Set.Subset.antisymm (Set.subset_inter
    (boxDom_mono Set.inter_subset_left Set.inter_subset_left)
    (boxDom_mono Set.inter_subset_right Set.inter_subset_right)) ?_
  rintro _ ⟨⟨u,hu,v,hv,rfl⟩,h⟩
  obtain ⟨hu',hv'⟩ :=
    (add_mem_boxDom hd' he' hs (hd.width hu).on (he.width hv).on).mp h
  exact mem_boxDom ⟨hu,hu'⟩ ⟨hv,hv'⟩

theorem uncurryBox_add {α : Sort*} (a : HMat ℕ → HMat ℕ → α) (hu : u ∈ D) (hv : v ∈ E) :
    uncurryBox D E a (u+v) = a u v := by
  let P := fun p : HMat ℕ × HMat ℕ => p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 + p.2 = u+v
  let p := Classical.epsilon P
  obtain ⟨hu',hv',e⟩ : P p := Classical.epsilon_spec (p := P) ⟨(u,v), hu,hv,rfl⟩
  obtain ⟨l,r⟩ := split_unique (hd.width hu').on (he.width hv').on
    (hd.width hu).on (he.width hv).on hs e
  change a p.1 p.2 = _
  rw [l,r]

end

/-! ## Upper hull and projections -/

section
variable (hd : Domain S D) (he : Domain U E) (hs : Disjoint S U)
include hd he hs

theorem Domain.hull_boxDom : Domain (S ∪ U) (hull (S ∪ U) (boxDom D E)) :=
  (hd.grid.boxDom he.grid hs).hull

theorem onSet_of_mem_hull_boxDom (hw : w ∈ hull (S ∪ U) (boxDom D E)) :
    w.onSet S ∈ D ∧ w.onSet U ∈ E := by
  obtain ⟨ww, x, hx, le⟩ := hw
  obtain ⟨hu,hv,-⟩ := (mem_boxDom_iff hd.toWidths he.toWidths hs).mp hx
  exact ⟨hd.upper hu (onSet_width ww.allowed S) (onSet_mono _ le),
    he.upper hv (onSet_width ww.allowed U) (onSet_mono _ le)⟩

theorem add_mem_hull_boxDom (hu : u.On S) (hv : v.On U) :
    u+v ∈ hull (S ∪ U) (boxDom D E) ↔ u ∈ D ∧ v ∈ E := by
  constructor
  · intro h
    have := onSet_of_mem_hull_boxDom hd he hs h
    rwa [onSet_add_left hu hv hs, onSet_add_right hu hv hs] at this
  · rintro ⟨hu',hv'⟩
    exact (hd.toWidths.boxDom he.toWidths).subset_hull (mem_boxDom hu' hv')

end

/-- No width entry crosses the indicated set of marks. -/
def SplitAt (S : Finset ℕ) (w : HMat ℕ) : Prop :=
  ∀ ⦃i j⦄, w.mat i j ≠ 0 → (i ∈ S ↔ j ∈ S)

theorem SplitAt.inter (h : SplitAt S w) (h' : SplitAt U w) : SplitAt (S ∩ U) w := by
  intro i j ne
  rw [Finset.mem_inter, Finset.mem_inter, h ne, h' ne]

theorem SplitAt.union (h : SplitAt S w) (h' : SplitAt U w) : SplitAt (S ∪ U) w := by
  intro i j ne
  rw [Finset.mem_union, Finset.mem_union, h ne, h' ne]

theorem SplitAt.of_on (h : w.On S) : SplitAt S w :=
  fun _ _ ne => iff_of_true (h.1 ne) (h.2 ne)

theorem SplitAt.of_disjoint (h : w.On U) (hs : Disjoint S U) : SplitAt S w :=
  fun _ _ ne => iff_of_false (fun hi => Finset.disjoint_left.mp hs hi (h.1 ne))
    (fun hj => Finset.disjoint_left.mp hs hj (h.2 ne))

theorem SplitAt.add (hu : SplitAt S u) (hv : SplitAt S v) : SplitAt S (u+v) := by
  intro i j ne
  by_cases hz : u.mat i j = 0
  · apply hv
    intro h
    change u.mat i j + v.mat i j ≠ 0 at ne
    exact ne (by rw [hz,h,add_zero])
  · exact hu hz

theorem SplitAt.onSet (h : SplitAt S w) (I : Set ℕ) : SplitAt S (w.onSet I) :=
  fun _ _ ne => h ((onSet_ne_zero_iff ..).mp ne).2.2

theorem SplitAt.eq (h : SplitAt S w) (hw : w.On (S ∪ U)) (hs : Disjoint S U) :
    w = w.onSet S + w.onSet U := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  change _ = (w.onSet S).mat i j + (w.onSet U).mat i j
  simp only [onSet_apply, Finset.mem_coe]
  by_cases hz : w.mat i j = 0
  · simp [hz]
  rcases Finset.mem_union.mp (hw.1 hz) with hi|hi
  · have hj := (h hz).mp hi
    have n := Finset.disjoint_left.mp hs hi
    simp [hi, hj, n]
  · have n := Finset.disjoint_left.mp hs.symm hi
    have hj : j ∈ U := (Finset.mem_union.mp (hw.2 hz)).resolve_left (mt (h hz).mpr n)
    simp [hi, hj, n]

theorem Widths.splitAt (hd : Widths S D) (he : Widths U E) (hs : Disjoint S U)
    (hw : w ∈ Pen.boxDom D E) : SplitAt S w := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hw
  exact (SplitAt.of_on (hd.width hu).on).add (.of_disjoint (he.width hv).on hs)

theorem Domain.boxDom_iff_splitAt (hd : Domain S D) (he : Domain U E) (hs : Disjoint S U)
    (hw : w ∈ hull (S ∪ U) (boxDom D E)) : w ∈ boxDom D E ↔ SplitAt S w := by
  refine ⟨hd.toWidths.splitAt he.toWidths hs, fun h => ?_⟩
  obtain ⟨hu,hv⟩ := onSet_of_mem_hull_boxDom hd he hs hw
  exact ⟨_,hu,_,hv,h.eq hw.1.on hs⟩

/-! ## Associativity of hull products -/

theorem hull_boxDom_hull_left (hd : Widths S D) (E) (V) :
    hull V (boxDom (hull S D) E) = hull V (boxDom D E) := by
  refine Set.Subset.antisymm ?_ (hull_mono _ (boxDom_mono hd.subset_hull Set.Subset.rfl))
  rintro w ⟨ww, _, ⟨_, ⟨-,u,hu,hle⟩, v,hv,rfl⟩, le⟩
  exact ⟨ww, _, mem_boxDom hu hv, (add_le_add hle le_rfl).trans le⟩

theorem hull_boxDom_hull_right (he : Widths U E) (D) (V) :
    hull V (boxDom D (hull U E)) = hull V (boxDom D E) := by
  rw [boxDom_comm, hull_boxDom_hull_left he, boxDom_comm]

end OAI.NumberTheory.BSD.RADCOM.Pen
