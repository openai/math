module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BSDDepthGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Completion

/-!
# Row-finite matrices

Any depth matrix system has a subsystem of row-finite matrices.
If prefix projections belong to the system, they endow this
subcategory with a prefix system, so we can speak of completion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth

variable {C : Type*} [Category C] [Preadditive C]

namespace Mat

variable {X Y Z : DSeq C}

def RowFinite (F : Mat X Y) : Prop :=
  ∀ i, {j | F i j ≠ 0}.Finite

namespace RowFinite

lemma zero : RowFinite (0 : Mat X Y) := by simp [RowFinite]

lemma diag {S : Shape} {x y : S.ι → C} (f : ∀ i, x i ⟶ y i) :
    RowFinite (diag f) := by
  intro i
  exact (Set.finite_singleton i).subset fun j h =>
    by_contradiction fun he => h (diag_ne _ (Ne.symm he))

lemma id (X : DSeq C) : (Mat.id X).RowFinite := diag _

variable {F G : Mat X Y}

lemma add (h : F.RowFinite) (h' : G.RowFinite) : (F + G).RowFinite := by
  intro i
  refine ((h i).union (h' i)).subset fun j hj => ?_
  change F i j ≠ 0 ∨ G i j ≠ 0
  by_contra! he
  exact hj (by simp [he])

lemma neg (h : F.RowFinite) : (-F).RowFinite := by
  simpa [RowFinite] using h

lemma sub (h : F.RowFinite) (h' : G.RowFinite) : (F - G).RowFinite := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma comp [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {G : Mat Y Z} (h : F.RowFinite) (h' : G.RowFinite) : (F.comp G).RowFinite := by
  intro i
  refine ((h' i).biUnion (fun k _ => h k)).subset fun j he => ?_
  obtain ⟨k, hk, hg⟩ := exists_of_comp_ne_zero he
  exact Set.mem_iUnion₂.mpr ⟨k, hg, hk⟩

lemma bound (h : F.RowFinite) (n : ℕ) :
    ∃ m, ∀ i j, (Y.d i).natAbs ≤ n → F i j ≠ 0 → (X.d j).natAbs ≤ m := by
  have hfin : {i | (Y.d i).natAbs ≤ n}.Finite :=
    Set.finite_coe_iff.mp (Y.finite _)
  obtain ⟨m, hm⟩ := ((hfin.biUnion fun i _ => h i).image
    (fun j => (X.d j).natAbs)).bddAbove
  exact ⟨m, fun i j hi he => hm ⟨j, Set.mem_iUnion₂.mpr ⟨i, hi, he⟩, rfl⟩⟩

end RowFinite

lemma rowFinite_of_bounded (F : Mat X Y)
    (h : ∀ i, ∃ m, ∀ j, F i j ≠ 0 → (X.d j).natAbs ≤ m) : F.RowFinite := by
  intro i
  obtain ⟨m, hm⟩ := h i
  have hfin : {j | (X.d j).natAbs ≤ m}.Finite :=
    Set.finite_coe_iff.mp (X.finite _)
  exact hfin.subset (fun j => hm j)

lemma Nondec.rowFinite {F : Mat X Y} (h : F.Nondec) (hX : X.Nonneg) : F.RowFinite := by
  apply rowFinite_of_bounded
  intro i
  refine ⟨(Y.d i).natAbs, fun j he => ?_⟩
  have := h he
  have := hX j
  omega

def preMask (X : DSeq C) (n : ℕ) : Mat X X :=
  diag fun i => if (X.d i).natAbs ≤ n then 𝟙 _ else 0

lemma rowFinite_preMask (X : DSeq C) (n : ℕ) : (preMask X n).RowFinite :=
  RowFinite.diag _

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

lemma preMask_comp_apply (n : ℕ) (F : Mat X Y) (i j) :
    (preMask X n).comp F i j =
      if (X.d j).natAbs ≤ n then F i j else 0 := by
  rw [preMask, diag_comp_apply]
  split <;> simp

lemma comp_preMask_apply (F : Mat X Y) (n : ℕ) (i j) :
    F.comp (preMask Y n) i j =
      if (Y.d i).natAbs ≤ n then F i j else 0 := by
  rw [preMask, comp_diag_apply]
  split <;> simp

lemma preMask_step (X : DSeq C) {n m} (h : n ≤ m) :
    (preMask X m).comp (preMask X n) = preMask X n := by
  ext i j
  rw [comp_preMask_apply]
  by_cases hij : i = j
  · subst j
    simp only [preMask, diag_self]
    split
    · next hi => rw [_root_.ite_eq_left (hi.trans h)]
    · rfl
  · simp [preMask, hij]

lemma RowFinite.continuous {F : Mat X Y} (h : F.RowFinite) (n : ℕ) :
    ∃ m, (preMask X m).comp (F.comp (preMask Y n)) = F.comp (preMask Y n) := by
  obtain ⟨m, hm⟩ := h.bound n
  refine ⟨m, ?_⟩
  ext i j
  rw [preMask_comp_apply, comp_preMask_apply]
  by_cases he : F i j ≠ 0
  · split
    · rfl
    · next hj => rw [_root_.ite_eq_right (fun hi => hj (hm i j hi he))]
  · simp [not_ne_iff.mp he]

end Mat

namespace MatSystem

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]
  {O : Type*} (S : MatSystem C O)

/-- The row-finite subsystem. -/
abbrev rf : MatSystem C O where
  seq := S.seq
  good F := S.good F ∧ F.RowFinite

variable [S.Law]

instance : S.rf.Law where
  isTop := Law.isTop S
  id X := ⟨Law.id X, Mat.RowFinite.id _⟩
  zero X Y := ⟨Law.zero X Y, Mat.RowFinite.zero⟩
  add h h' := ⟨Law.add h.1 h'.1, h.2.add h'.2⟩
  neg h := ⟨Law.neg h.1, h.2.neg⟩
  comp h h' := ⟨Law.comp h.1 h'.1, h.2.comp h'.2⟩
  pair h h' := Law.pair (S := S) h.1 h'.1
  triple h h' h'' := Law.triple (S := S) h.1 h'.1 h''.1

@[instance_reducible, simps]
def rfForget : S.rf.Cat ⥤ S.Cat where
  obj X := ⟨X.out⟩
  map f := ⟨f.mat, f.good.1⟩

instance : S.rfForget.Additive where
  map_add := by intros; rfl

instance : S.rfForget.Faithful where
  map_injective h := by
    have := congrArg Hom.mat h
    exact hom_ext this

open P5.Delta

@[simps]
def prefixRF (hp : ∀ (X : O) n, S.good (Mat.preMask (S.seq X) n)) :
    PrefixSystem S.rf.Cat where
  p X n := ⟨_, hp X.out n, Mat.rowFinite_preMask _ _⟩
  step _ _ _ h := hom_ext (Mat.preMask_step _ h)
  continuous f n := by
    obtain ⟨m, h⟩ := f.good.2.continuous n
    exact ⟨m, hom_ext h⟩

end MatSystem

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
