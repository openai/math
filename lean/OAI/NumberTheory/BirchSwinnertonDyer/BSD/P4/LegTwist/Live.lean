module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Box

/-!
# Live support of leg twists
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat


namespace LegTwist

variable {I J K P S L : Type*} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup L] [PartialOrder L]
variable (r : P) (d e : LegTwist I P S L)

theorem notMem_live {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (d : LegTwist I P S L) (i : I) :
    i ∉ d.live r ↔
      d.twist.pole i = r ∧ (∀ j, d.twist.seam i j = 0) ∧ d.leg i = 0 := by
  simp [live, Twist.notMem_live, and_assoc]

@[simp] theorem live_base {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) : (base r : LegTwist I P S L).live r = ∅ := by
  simp [live]

@[simp] theorem base_zero {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] : (base 0 : LegTwist I P S L) = 0 := rfl

@[simp] theorem live_zero : (0 : LegTwist I P S L).live 0 = ∅ := live_base 0

@[simp] theorem live_plain (x : Twist I P S) :
    (plain (L := L) x).live r = x.live r := by simp [live]

@[simp] theorem live_rectangle (p : I → P) :
    (rectangle (S := S) (L := L) p).live r = {i | p i ≠ r} := by
  ext; rw [← not_iff_not]; simp [notMem_live]


theorem live_unary (i : I) (p : P) :
    (unary (S := S) (L := L) i p).live 0 ⊆ {i} := by
  rw [unary_eq_plain, live_plain, Twist.live, Twist.base_zero, sub_zero]
  exact Twist.support_unary i p

theorem live_pair (i j : I) (s : S) :
    (pair (P := P) (L := L) i j s).live 0 ⊆ {i,j} := by
  rw [pair_eq_plain, live_plain, Twist.live, Twist.base_zero, sub_zero]
  exact Twist.support_pair i j s

theorem live_oneLeg (i : I) (l : L) :
    (oneLeg (P := P) (S := S) i l).live 0 ⊆ {i} := by
  intro j
  contrapose
  simp [notMem_live]
  intro h
  simp [h]

theorem live_add : (d + e).live r ⊆ d.live r ∪ e.live 0 := by
  intro i
  contrapose
  simp only [Set.mem_union, not_or, notMem_live]
  rintro ⟨⟨h,h',h''⟩, ⟨k,k',k''⟩⟩
  simp [h,h',h'',k,k',k'']

@[simp] theorem live_neg : (-d).live 0 = d.live 0 := by
  ext; rw [← not_iff_not]; simp [notMem_live]

theorem live_sub : (d - e).live r ⊆ d.live r ∪ e.live 0 := by
  simpa [sub_eq_add_neg] using live_add r d (-e)

theorem live_sub_zero : (d - e).live 0 ⊆ d.live r ∪ e.live r := by
  intro i; contrapose
  simp only [Set.mem_union, not_or, notMem_live]
  rintro ⟨⟨h,h',h''⟩, ⟨k,k',k''⟩⟩
  simp [*]


theorem live_sum_subset (t : Finset J) (x : J → LegTwist I P S L) (s : Set I)
    (h : ∀ j ∈ t, (x j).live 0 ⊆ s) :
    (∑ j ∈ t, x j).live 0 ⊆ s := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (live_add ..).trans (Set.union_subset (h j (by simp))
      (ih (fun k hk => h k (by simp [hk]))))

theorem live_interval {d e x : LegTwist I P S L} (h : d ≤ x) (k : x ≤ e) :
    x.live r ⊆ d.live r ∪ e.live r := by
  intro i; contrapose
  simp only [Set.mem_union, not_or, notMem_live]
  rintro ⟨⟨d₁,d₂,d₃⟩, ⟨e₁,e₂,e₃⟩⟩
  exact ⟨le_antisymm ((k.1.1 i).trans e₁.le) (d₁.ge.trans (h.1.1 i)),
    fun j => le_antisymm ((k.1.2 i j).trans (e₂ j).le) ((d₂ j).ge.trans (h.1.2 i j)),
    le_antisymm ((k.2 i).trans e₃.le) (d₃.ge.trans (h.2 i))⟩

@[simp] theorem live_sub_base : (d - base r).live 0 = d.live r := by
  ext; rw [← not_iff_not]; simp [notMem_live, sub_eq_zero]

theorem boxplus_eq {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (d e : LegTwist I P S L) : d.boxplus r e = d + (e - base r) :=
  LegTwist.ext (add_sub_assoc ..) (by simp)


@[simp] theorem boxplus_base : d.boxplus r (base r) = d := by simp [boxplus_eq]

theorem boxplus_comm {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (d e : LegTwist I P S L) : d.boxplus r e = e.boxplus r d :=
  LegTwist.ext (Twist.boxplus_comm ..) (add_comm ..)

@[simp] theorem base_boxplus : (base r).boxplus r d = d := by
  rw [boxplus_comm, boxplus_base]

theorem boxplus_assoc {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (d e : LegTwist I P S L) (x) :
    (d.boxplus r e).boxplus r x = d.boxplus r (e.boxplus r x) :=
  LegTwist.ext (Twist.boxplus_assoc ..) (add_assoc ..)

theorem live_boxplus_subset : (d.boxplus r e).live r ⊆ d.live r ∪ e.live r := by
  rw [boxplus_eq, ← live_sub_base r e]
  exact live_add ..

theorem live_restrict (f : J → I) :
    (d.restrict f).live r ⊆ f ⁻¹' d.live r := by
  intro i
  contrapose
  simp [notMem_live]; aesop


section Restrict
variable (f : J → I)

def restrictHom : LegTwist I P S L →+o LegTwist J P S L where
  toFun d := d.restrict f
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => ⟨Twist.restrict_mono f h.1,fun _ => h.2 _⟩

@[simp] theorem restrictHom_apply : restrictHom f d = d.restrict f := rfl

@[simp] theorem restrict_zero {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (f : J → I) : (0 : LegTwist I P S L).restrict f = 0 := rfl

@[simp] theorem restrict_add {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (d e : LegTwist I P S L) (f : J → I) : (d+e).restrict f = d.restrict f + e.restrict f := rfl

@[simp] theorem restrict_neg {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (d : LegTwist I P S L) (f : J → I) : (-d).restrict f = -d.restrict f := rfl

@[simp] theorem restrict_sub {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (d e : LegTwist I P S L) (f : J → I) : (d-e).restrict f = d.restrict f - e.restrict f := rfl

@[simp] theorem restrict_sum (t : Finset K) (x : K → LegTwist I P S L) :
    (∑ j ∈ t, x j).restrict f = ∑ j ∈ t, (x j).restrict f :=
  map_sum (restrictHom f) _ _

theorem restrict_mono : Monotone (fun x : LegTwist I P S L => x.restrict f) :=
  (restrictHom f).monotone'

@[simp] theorem restrict_plain (x : Twist I P S) :
    (plain (L := L) x).restrict f = plain (x.restrict f) := rfl

@[simp] theorem restrict_rectangle (p : I → P) :
    (rectangle (S := S) (L := L) p).restrict f = rectangle (p ∘ f) := rfl

@[simp] theorem restrict_base {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (f : J → I) : (base r : LegTwist I P S L).restrict f = base r := rfl

@[simp] theorem restrict_boxplus {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (d e : LegTwist I P S L) (f : J → I) :
    (d.boxplus r e).restrict f = (d.restrict f).boxplus r (e.restrict f) := rfl


@[simp] theorem restrict_id {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (d : LegTwist I P S L) : d.restrict id = d := rfl

@[simp] theorem restrict_restrict {I J K P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (d : LegTwist I P S L) (f : J → I) (g : K → J) :
    (d.restrict f).restrict g = d.restrict (f ∘ g) := rfl

@[simp] theorem restrict_unary (f : J ↪ I) (i : J) (p : P) :
    (unary (S := S) (L := L) (f i) p).restrict f = unary i p :=
  LegTwist.ext (Twist.restrict_unary ..) rfl

@[simp] theorem restrict_pair (f : J ↪ I) (i j : J) (s : S) :
    (pair (P := P) (L := L) (f i) (f j) s).restrict f = pair i j s :=
  LegTwist.ext (Twist.restrict_pair ..) rfl

@[simp] theorem restrict_oneLeg (f : J ↪ I) (i : J) (l : L) :
    (oneLeg (P := P) (S := S) (f i) l).restrict f = oneLeg i l :=
  LegTwist.ext rfl (by
    classical
    funext; simp)

theorem eq_base_of_live_eq_empty {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]
    (r : P) (d : LegTwist I P S L) (h : d.live r = ∅) : d = base r := by
  simp [live] at h
  exact LegTwist.ext (Twist.eq_base_of_live_eq_empty h.1) h.2

theorem restrict_of_disjoint (h : Disjoint (Set.range f) (d.live r)) :
    d.restrict f = base r := by
  apply eq_base_of_live_eq_empty
  exact Set.eq_empty_of_forall_notMem (fun i hi =>
    Set.disjoint_left.mp h (Set.mem_range_self i) (d.live_restrict r f hi))

end Restrict
end LegTwist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
