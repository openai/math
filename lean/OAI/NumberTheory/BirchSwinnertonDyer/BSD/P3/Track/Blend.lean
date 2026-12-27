module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
Glue subobjects over a finite partition of unity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]

/-- Static finite partition of unity. -/
structure Partition (X : C) (ι : Type*) [Fintype ι] where
  e : ι → (X ⟶ X)
  idem (i) : e i ≫ e i = e i
  orth {i j} : i ≠ j → e i ≫ e j = 0
  full : ∑ i, e i = 𝟙 X

namespace Partition
variable {X Y : C} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (P : Partition X ι)

/-- Image of a subobject by an event. -/
def part (i : ι) (S : Subobject X) : Subobject X :=
  S.push (P.e i)

theorem part_mono (i : ι) : Monotone (P.part i) :=
  fun _ _ h => Subobject.push_mono _ h

@[simp] theorem part_bot (i) : P.part i ⊥ = ⊥ := Subobject.push_bot _

theorem part_sup (i) (S T) : P.part i (S ⊔ T) = P.part i S ⊔ P.part i T :=
  Subobject.push_sup ..

theorem part_idem (i) (S) : P.part i (P.part i S) = P.part i S := by
  rw [part, part, ← Subobject.push_comp, P.idem]

theorem part_orth {i j} (h : i ≠ j) (S) : P.part i (P.part j S) = ⊥ := by
  rw [part, part, ← Subobject.push_comp, P.orth h.symm, Subobject.push_zero]

theorem le_of_parts {S T} (h : ∀ i, P.part i S ≤ T) : S ≤ T := by
  rw [← Subobject.push_id S, ← P.full]
  refine Finset.sum_induction _ (fun f => S.push f ≤ T) ?_ (by simp) (fun i _ => h i)
  exact fun _ _ ha hb => (Subobject.push_add_le ..).trans (sup_le ha hb)

theorem push_part (Q : Partition Y ι) (f : X ⟶ Y)
    (h : ∀ i, P.e i ≫ f = f ≫ Q.e i) (i) (S) :
    (P.part i S).push f = Q.part i (S.push f) := by
  rw [part, ← Subobject.push_comp, h, Subobject.push_comp]; rfl

def Stable (S : Subobject X) := ∀ i, P.part i S ≤ S

theorem stable_bot : P.Stable ⊥ := fun _ => by simp

theorem stable_top : P.Stable ⊤ := fun _ => le_top

theorem stable_image (Q : Partition Y ι) (f : Y ⟶ X)
    (h : ∀ i, Q.e i ≫ f = f ≫ P.e i) : P.Stable (imageSubobject f) := by
  intro i
  rw [← Subobject.push_top, ← Q.push_part P f h]
  exact Subobject.push_mono _ le_top

def blend (S : ι → Subobject X) : Subobject X :=
  Finset.univ.sup (fun i => P.part i (S i))

theorem blend_le {S T} (h : ∀ i, P.part i (S i) ≤ T) : P.blend S ≤ T :=
  Finset.sup_le fun i _ => h i

theorem part_le_blend (i) (S) : P.part i (S i) ≤ P.blend S :=
  Finset.le_sup (f := fun i => P.part i (S i)) (Finset.mem_univ _)

theorem blend_cmp {S T} (h : ∀ i, P.part i (S i) ≤ P.part i (T i)) :
    P.blend S ≤ P.blend T :=
  P.blend_le fun i => (h i).trans (P.part_le_blend i T)

theorem blend_mono : Monotone P.blend :=
  fun _ _ h => P.blend_cmp fun i => P.part_mono _ (h i)

theorem blend_sup (S T) : P.blend (fun i => S i ⊔ T i) = P.blend S ⊔ P.blend T := by
  refine le_antisymm ?_
    (sup_le (P.blend_mono fun _ => le_sup_left) (P.blend_mono fun _ => le_sup_right))
  refine P.blend_le fun i => ?_
  rw [P.part_sup]
  exact sup_le_sup (P.part_le_blend _ _) (P.part_le_blend _ _)

theorem blend_const {S} (h : P.Stable S) : P.blend (fun _ => S) = S :=
  le_antisymm (P.blend_le h) (P.le_of_parts fun i => P.part_le_blend i _)

omit [Fintype κ] in
theorem part_sup_finset (i) (S : κ → Subobject X) (s : Finset κ) :
    P.part i (s.sup S) = s.sup (fun j => P.part i (S j)) :=
  Subobject.push_finset_sup ..

@[simp] theorem part_blend (i) (S) : P.part i (P.blend S) = P.part i (S i) := by
  apply le_antisymm
  · rw [blend, part_sup_finset]
    refine Finset.sup_le fun j _ => ?_
    by_cases h : i = j
    · rw [h, P.part_idem]
    · rw [P.part_orth h]
      exact bot_le
  · simpa only [P.part_idem] using P.part_mono i (P.part_le_blend i S)

theorem stable_blend (S) : P.Stable (P.blend S) := by
  intro i; rw [part_blend]; exact P.part_le_blend _ _

theorem push_blend (Q : Partition Y ι) (f : X ⟶ Y)
    (h : ∀ i, P.e i ≫ f = f ≫ Q.e i) (S) :
    (P.blend S).push f = Q.blend (fun i => (S i).push f) := by
  simp [blend, Subobject.push_finset_sup, P.push_part Q f h]

theorem blend_refine (Q : Partition X κ) (l : κ → ι)
    (hl : ∀ j, P.e (l j) ≫ Q.e j = Q.e j)
    (hr : ∀ j, Q.e j ≫ P.e (l j) = Q.e j)
    (S) (h : ∀ i, Q.Stable (S i)) :
    Q.blend (fun j => S (l j)) = P.blend S := by
  have h' (j : κ) (T) : Q.part j (P.part (l j) T) = Q.part j T := by
    rw [part, part, ← Subobject.push_comp, hl]; rfl
  apply le_antisymm
  · refine Q.blend_le fun j => ?_
    apply le_trans _ (P.part_le_blend (l j) S)
    have e := P.part_mono (l j) (h (l j) j)
    rw [part, part, ← Subobject.push_comp, hr] at e
    exact e
  · refine Q.le_of_parts fun j => ?_
    rw [← h', P.part_blend, h']
    exact Q.part_le_blend _ _

variable {S T : Subobject X}

theorem disjoint_blend {S T}
    (h : ∀ i, Disjoint (P.part i (S i)) (P.part i (T i))) :
    Disjoint (P.blend S) (P.blend T) :=
  fun _ hS hT => P.le_of_parts fun i => h i
    (by simpa using P.part_mono i hS) (by simpa using P.part_mono i hT)

variable [Length C]

theorem size_blend (S) : size (P.blend S) = ∑ i, size (P.part i (S i)) := by
  classical
  unfold blend
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : Disjoint (P.part i (S i)) (s.sup (fun j => P.part j (S j))) := by
      refine fun _ h₁ h₂ => P.le_of_parts fun k => ?_
      by_cases h : k = i
      · apply (P.part_mono _ h₂).trans
        rw [h, part_sup_finset]
        exact Finset.sup_le (fun j hj => (P.part_orth (ne_of_mem_of_not_mem hj hi).symm _).le)
      · exact (P.part_mono _ h₁).trans (P.part_orth h _).le
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih, ← size_inf_add_size_sup,
      hd.eq_bot, size_bot, zero_add]

theorem size_inf_blend (S T) :
    size (P.blend S ⊓ P.blend T) = ∑ i, size (P.part i (S i) ⊓ P.part i (T i)) := by
  apply add_right_cancel (b := size (P.blend S ⊔ P.blend T))
  rw [size_inf_add_size_sup, ← blend_sup, size_blend, size_blend, size_blend,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part_sup, size_inf_add_size_sup]

theorem size_parts (h : P.Stable S) : size S = ∑ i, size (P.part i S) := by
  simpa only [P.blend_const h] using P.size_blend (fun _ => S)

theorem size_part_compl (hs : P.Stable S) (ht : P.Stable T)
    (h : IsCompl S T) (i) :
    size (P.part i S) + size (P.part i T) = size (P.part i ⊤) := by
  rw [← size_inf_add_size_sup, (h.disjoint.mono (hs i) (ht i)).eq_bot, size_bot, zero_add,
    ← part_sup, h.sup_eq_top]

end Partition

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
variable {x y : X}

theorem plus_size (h : Disjoint x y) : size x + size y = size (x ⊔ y) := by
  rw [← size_inf_add_size_sup, h.eq_bot, size_bot, zero_add]

theorem plus_disjoint (h : size x + size y = size (x ⊔ y)) : Disjoint x y := by
  rw [disjoint_iff, ← size_eq_zero]
  linarith [size_inf_add_size_sup x y]

theorem plus_compl (h : x ⊔ y = ⊤) (k : size x + size y = size (⊤ : X)) : IsCompl x y :=
  ⟨plus_disjoint (by rw [h]; exact k), codisjoint_iff.mpr h⟩

theorem twice_dist (hs : size x = size y) :
    dist x y = 2 * (size x - size (x ⊓ y)) := by
  rw [LengthLattice.dist_eq]
  linarith [size_inf_add_size_sup x y]

theorem plus_component {a : X} (h : x ≤ a) (k : Disjoint y a) : (x ⊔ y) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ h, k.eq_bot, sup_bot_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
