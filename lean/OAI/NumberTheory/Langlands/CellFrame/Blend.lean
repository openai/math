module

public import OAI.NumberTheory.Langlands.CellFrame
public import Mathlib.Order.Closure
/-!
# Direct sums in modular lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CellFrame

variable {L : Type*} [CompleteLattice L] {ι κ : Type*} (A : CellFrame L ι)

/-- Complementary summand. -/
def other (i : ι) := A ({i}ᶜ)

@[simp] lemma other_sup (i : ι) : A.other i ⊔ A.cell i = ⊤ := by
  rw [other, cell, ← A.union, Set.compl_union_self, univ]

@[simp] lemma other_inf (i : ι) : A.other i ⊓ A.cell i = ⊥ := by
  simp [other, cell, ← A.inter]

lemma cell_le_other {i j} (h : j ≠ i) : A.cell j ≤ A.other i := A.cell_le h

def proj (i : ι) (x : L) := (A.other i ⊔ x) ⊓ A.cell i

variable {x y : L}

lemma proj_cell (i x) : A.proj i x ≤ A.cell i := inf_le_right
lemma inf_le_proj (i x) : x ⊓ A.cell i ≤ A.proj i x :=
  inf_le_inf le_sup_right le_rfl

lemma proj_mono (i) : Monotone (A.proj i) :=
  fun _ _ h => inf_le_inf (sup_le_sup le_rfl h) le_rfl

lemma proj_zero {i} (h : x ≤ A.other i) : A.proj i x = ⊥ := by simp [proj, h]

/-- Direct sum of listed components. -/
def blend (g : ι → L) := ⨆ i, g i ⊓ A.cell i

lemma blend_le {g : ι → L} : A.blend g ≤ x ↔ ∀ i, g i ⊓ A.cell i ≤ x := iSup_le_iff

lemma at_le_blend (g : ι → L) (i) : g i ⊓ A.cell i ≤ A.blend g :=
  A.blend_le.mp le_rfl i

lemma blend_mono : Monotone A.blend :=
  fun _ _ h => iSup_mono fun i => inf_le_inf (h i) le_rfl

/-- A split element, sum of its components. -/
def Framed (x : L) : Prop := A.blend (fun _ => x) = x

lemma framed_bot : A.Framed ⊥ := by simp [Framed, blend]

variable [IsModularLattice L]

lemma sup_proj (i x) : A.proj i x ⊔ A.other i = A.other i ⊔ x := by
  rw [proj, inf_sup_assoc_of_le _ le_sup_left, sup_comm (A.cell i)]
  simp

lemma proj_eq {i} (h : x ≤ A.cell i) : A.proj i x = x := by
  rw [proj, sup_comm, sup_inf_assoc_of_le _ h]; simp

lemma proj_le {i} : A.proj i x ≤ y ↔ x ≤ (y ⊓ A.cell i) ⊔ A.other i := by
  constructor
  · intro h
    exact le_sup_right.trans ((A.sup_proj i x).symm.trans_le
      (sup_le_sup (le_inf h (A.proj_cell ..)) le_rfl))
  · intro h
    apply (A.proj_mono i h).trans
    rw [proj, sup_comm, sup_assoc, sup_idem, sup_inf_assoc_of_le _ inf_le_right,
      other_inf, sup_bot_eq]
    exact inf_le_left

lemma proj_gc (i) : GaloisConnection (A.proj i) (fun y => (y ⊓ A.cell i) ⊔ A.other i) :=
  fun _ _ => A.proj_le

lemma proj_sup (i x y) : A.proj i (x ⊔ y) = A.proj i x ⊔ A.proj i y :=
  (A.proj_gc i).l_sup

@[simp] lemma proj_blend (g : ι → L) (i) : A.proj i (A.blend g) = g i ⊓ A.cell i := by
  refine le_antisymm ?_ (le_trans (le_inf (A.at_le_blend ..) inf_le_right) (A.inf_le_proj ..))
  apply A.proj_le.mpr
  rw [inf_assoc, inf_idem]
  rw [A.blend_le]
  intro j
  by_cases h : j = i
  · exact h ▸ le_sup_left
  · exact inf_le_right.trans ((A.cell_le_other h).trans le_sup_right)

@[simp] lemma blend_cell (g : ι → L) (i) :
    A.blend g ⊓ A.cell i = g i ⊓ A.cell i :=
  le_antisymm ((A.inf_le_proj ..).trans_eq (A.proj_blend ..)) (le_inf (A.at_le_blend ..) inf_le_right)

lemma framed_blend (g : ι → L) : A.Framed (A.blend g) :=
  iSup_congr (A.blend_cell g)

/-- Test an upper bound on each projection. -/
lemma le_of_proj [Finite ι] (h : ∀ i, A.proj i x ≤ y) : x ≤ y := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, x ≤ A ↑s → x ≤ y from this .univ (by simp)
  intro s
  induction s using Finset.induction generalizing x with
  | empty => simp; rintro rfl; exact bot_le
  | @insert i s hi ih =>
    intro hx
    have p := A.proj_cell i x
    set z := A.proj i x ⊔ x
    have hi' := A.cell_le (s := ↑(insert i s : Finset ι)) (i := i) (by simp)
    have hz : z ⊓ A.other i ≤ A s :=
      (inf_le_inf (sup_le (p.trans hi') hx) le_rfl).trans (by
        rw [other, ← A.inter]; apply A.mono; simp; grind)
    have zl : z ≤ A.proj i x ⊔ A.other i :=
      sup_le le_sup_left (le_sup_right.trans_eq (A.sup_proj i x).symm)
    rw [← inf_eq_right] at zl
    rw [sup_inf_assoc_of_le _ (show A.proj i x ≤ z from le_sup_left),
      inf_comm _ z] at zl
    refine le_sup_right.trans (zl.symm.trans_le (sup_le (h i) (ih ?_ hz)))
    intro j
    by_cases hj : i = j
    · subst j; rw [A.proj_zero inf_le_right]; exact bot_le
    · apply (A.proj_mono j inf_le_left).trans
      rw [show z = _ from rfl, proj_sup, A.proj_zero (p.trans (A.cell_le_other hj)), bot_sup_eq]
      exact h j

variable [Finite ι]

lemma le_blend {g : ι → L} : x ≤ A.blend g ↔ ∀ i, A.proj i x ≤ g i :=
  ⟨fun h i => ((A.proj_mono i h).trans_eq (A.proj_blend ..)).trans inf_le_left,
   fun h => A.le_of_proj fun i => (le_inf (h i) (A.proj_cell ..)).trans (A.at_le_blend ..)⟩

lemma blend_gc : GaloisConnection (fun x i => A.proj i x) A.blend :=
  fun _ _ => A.le_blend.symm

lemma blend_inf (g h : ι → L) : A.blend (g ⊓ h) = A.blend g ⊓ A.blend h :=
  A.blend_gc.u_inf

lemma blend_top : A.blend ⊤ = ⊤ := A.blend_gc.u_top

lemma framed_iff : A.Framed x ↔ ∀ i, A.proj i x ≤ x :=
  Iff.trans ⟨Eq.ge, le_antisymm (A.blend_le.mpr (fun _ => inf_le_left))⟩ A.le_blend

lemma framed_top : A.Framed ⊤ := A.blend_top

lemma framed_part (s : Set ι) : A.Framed (A s) := by
  rw [framed_iff]
  intro i
  by_cases hi : i ∈ s
  · exact (A.proj_cell ..).trans (A.cell_le hi)
  · rw [A.proj_zero]
    exact bot_le
    exact A.mono fun j hj => ne_of_mem_of_not_mem hj hi

variable {A}

lemma Framed.bound (h : A.Framed x) : ∀ i, A.proj i x ≤ x := A.framed_iff.mp h

lemma Framed.proj (h : A.Framed x) (i) : A.proj i x = x ⊓ A.cell i :=
  le_antisymm (le_inf (h.bound i) (A.proj_cell ..)) (A.inf_le_proj ..)

lemma Framed.inf (h : A.Framed x) (k : A.Framed y) : A.Framed (x ⊓ y) :=
  A.framed_iff.mpr fun i => le_inf ((A.proj_mono i inf_le_left).trans (h.bound i))
    ((A.proj_mono i inf_le_right).trans (k.bound i))

lemma Framed.sup (h : A.Framed x) (k : A.Framed y) : A.Framed (x ⊔ y) :=
  A.framed_iff.mpr fun i => (A.proj_sup ..).trans_le (sup_le_sup (h.bound i) (k.bound i))

lemma framed_iSup {κ : Sort*} {f : κ → L} (h : ∀ j, A.Framed (f j)) :
    A.Framed (⨆ j, f j) :=
  A.framed_iff.mpr fun i => (A.proj_gc i).l_iSup.trans_le (iSup_mono fun j => (h j).bound i)

lemma framed_iInf {κ : Sort*} {f : κ → L} (h : ∀ j, A.Framed (f j)) :
    A.Framed (⨅ j, f j) :=
  A.framed_iff.mpr fun i => le_iInf fun j => (A.proj_mono i (iInf_le f j)).trans ((h j).bound i)

lemma Framed.proj_le_iff (k : A.Framed y) : (∀ i, A.proj i x ≤ A.proj i y) ↔ x ≤ y :=
  ⟨fun h => A.le_of_proj fun i => (h i).trans (k.bound i), fun h i => A.proj_mono i h⟩

lemma Framed.ext (h : A.Framed x) (k : A.Framed y) (e : ∀ i, A.proj i x = A.proj i y) :
    x = y :=
  le_antisymm (k.proj_le_iff.mp fun i => (e i).le) (h.proj_le_iff.mp fun i => (e i).ge)

lemma blend_sup {g h : ι → L} (hg : ∀ i, A.Framed (g i)) (hh : ∀ i, A.Framed (h i)) :
    A.blend (g ⊔ h) = A.blend g ⊔ A.blend h :=
  (A.framed_blend _).ext ((A.framed_blend _).sup (A.framed_blend _)) fun i => by
    simp only [proj_sup, proj_blend, Pi.sup_apply, ← (hg i).proj, ← (hh i).proj]
    exact (((hg i).sup (hh i)).proj i).symm.trans (A.proj_sup ..)

lemma blend_iSup {κ : Sort*} {f : κ → ι → L} (h : ∀ j i, A.Framed (f j i)) :
    A.blend (fun i => ⨆ j, f j i) = ⨆ j, A.blend (f j) :=
  (A.framed_blend _).ext (framed_iSup fun _ => A.framed_blend _) fun i => by
    simp only [proj_blend, ← (framed_iSup fun j => h j i).proj, (A.proj_gc i).l_iSup]
    exact iSup_congr fun j => (h j i).proj i

variable (A)

lemma closure_blend (c : ClosureOperator L) (inf : ∀ x y, c (x ⊓ y) = c x ⊓ c y)
    (bot : c ⊥ = ⊥) (g : ι → L) :
    c (A.blend g) = A.blend (c ∘ g) := by
  have cell (i) : c (A.cell i) = A.cell i := by
    refine le_antisymm ?_ (c.le_closure _)
    have e : A.other i ⊓ c (A.cell i) ≤ ⊥ := by
      rw [← bot, ← A.other_inf i, inf]
      exact inf_le_inf (c.le_closure _) le_rfl
    rw [← top_inf_eq (c _), ← A.other_sup i, sup_comm, sup_inf_assoc_of_le _ (c.le_closure _)]
    exact sup_le le_rfl (e.trans bot_le)
  apply le_antisymm
  · rw [A.le_blend]
    intro i
    unfold proj
    apply (inf_le_inf (show A.other i ⊔ c _ ≤ c (A.other i ⊔ A.blend g) from
      sup_le (le_sup_left.trans (c.le_closure _)) (c.monotone le_sup_right)) (cell i).ge).trans
    rw [← inf]
    exact c.monotone ((A.proj_blend g i).trans_le inf_le_left)
  · rw [A.blend_le]
    intro i
    rw [Function.comp_apply, ← cell, ← inf]
    exact c.monotone (A.at_le_blend ..)

lemma framed_closure (c : ClosureOperator L) (inf : ∀ x y, c (x ⊓ y) = c x ⊓ c y)
    (bot : c ⊥ = ⊥) (h : A.Framed x) : A.Framed (c x) :=
  (A.closure_blend c inf bot _).symm.trans (congrArg c h)

variable {A}

lemma blend_push {f : κ → L} (hf : ∀ j, A.Framed (f j)) (g : ι → κ) :
    (A.push g).blend f = A.blend (f ∘ g) := by
  refine le_antisymm ((A.push g).blend_le.mpr ?_) (A.blend_le.mpr ?_)
  · intro j
    rw [A.le_blend]
    intro i
    by_cases h : j = g i
    · subst j; exact (A.proj_mono i inf_le_left).trans ((hf _).bound i)
    · rw [A.proj_zero]; exact bot_le
      refine inf_le_right.trans (A.mono ?_)
      exact fun k (hk : g k = j) (e : k = i) => h (hk.symm.trans (congrArg g e))
  · exact fun i => (inf_le_inf le_rfl (A.cell_le_push g i)).trans
      ((A.push g).at_le_blend f (g i))

lemma Framed.push (h : A.Framed x) (g : ι → κ) : (A.push g).Framed x :=
  (blend_push (fun _ => h) g).trans h

end OAI.NumberTheory.Langlands.CellFrame
