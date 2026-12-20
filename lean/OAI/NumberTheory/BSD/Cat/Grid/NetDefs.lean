module

public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Order.Hom.BoundedLattice
public import OAI.NumberTheory.HeckeWeil.AR.Gap

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace LowerSet

variable {ι : Type*} [PartialOrder ι]

section
variable [Finite ι]

/-- Cells contained in a downset. -/
def cells (s : LowerSet ι) : Finset ι := (Set.toFinite (s : Set ι)).toFinset

@[simp] theorem mem_cells {s : LowerSet ι} {i : ι} : i ∈ s.cells ↔ i ∈ s :=
  Set.Finite.mem_toFinset _

@[simp] theorem cells_bot : (⊥ : LowerSet ι).cells = ∅ := by ext; simp

@[simp] theorem cells_top [Fintype ι] : (⊤ : LowerSet ι).cells = Finset.univ := by ext; simp

theorem cells_mono : Monotone (cells (ι := ι)) := fun _ _ h _ hi =>
  mem_cells.mpr (h (mem_cells.mp hi))

end

/-- One-cell step between downsets. -/
structure Single (i : ι) (s t : LowerSet ι) : Prop where
  out : i ∉ s
  mem_iff {j : ι} : j ∈ t ↔ j = i ∨ j ∈ s

theorem single_Iio_Iic (i : ι) : Single i (Iio i) (Iic i) :=
  ⟨lt_irrefl i, le_iff_eq_or_lt⟩

namespace Single

variable {i : ι} {s t : LowerSet ι}

theorem mem (h : Single i s t) : i ∈ t := h.mem_iff.mpr (.inl rfl)

theorem le (h : Single i s t) : s ≤ t := fun _ hj => h.mem_iff.mpr (.inr hj)

theorem Iic_le (h : Single i s t) : Iic i ≤ t :=
  fun _ hji => t.lower (mem_Iic_iff.mp hji) h.mem

theorem Iio_le (h : Single i s t) : Iio i ≤ s := by
  intro j hji
  have hj := mem_Iio_iff.mp hji
  exact (h.mem_iff.mp (t.lower hj.le h.mem)).resolve_left hj.ne

theorem sup_Iic (h : Single i s t) : s ⊔ Iic i = t := by
  refine le_antisymm (sup_le h.le h.Iic_le) ?_
  intro j hj
  rcases h.mem_iff.mp hj with rfl | hj'
  · exact Or.inr le_rfl
  · exact Or.inl hj'

theorem inf_Iic (h : Single i s t) : s ⊓ Iic i = Iio i := by
  refine le_antisymm ?_ (le_inf h.Iio_le (fun _ hj => (mem_Iio_iff.mp hj).le))
  intro j hj
  exact lt_of_le_of_ne (mem_Iic_iff.mp hj.2) (by rintro rfl; exact h.out hj.1)

theorem cells_insert [Finite ι] [DecidableEq ι] (h : Single i s t) :
    t.cells = insert i s.cells := by ext; simp [h.mem_iff]

theorem sum_cells [Finite ι] {G : Type*} [AddCommMonoid G] (h : Single i s t)
    (f : ι → G) : t.cells.sum f = s.cells.sum f + f i := by
  classical
  rw [h.cells_insert, Finset.sum_insert (by simpa using h.out), add_comm]

end Single

/-- Induction along the interval from `s` to `t`, by adding cells. -/
theorem single_le_induction [Finite ι] {s t : LowerSet ι}
    (hst : s ≤ t) (P : LowerSet ι → Prop)
    (start : P s) (step : ∀ i a b, Single i a b → s ≤ a → b ≤ t → P a → P b) : P t := by
  classical
  suffices H : ∀ b, b ≤ t → s ≤ b → P b from H t le_rfl hst
  intro b
  induction b using (measure (fun a : LowerSet ι => a.cells.card)).wf.induction with
  | h b ih =>
    intro hbt hsb
    by_cases h : ∃ j, j ∈ b ∧ j ∉ s
    · obtain ⟨j,hjb,hjs⟩ := h
      have ne : (b.cells \ s.cells).Nonempty := ⟨j, by simpa using And.intro hjb hjs⟩
      obtain ⟨i, hib, hmax⟩ := Finset.exists_maximal ne
      simp only [Finset.mem_sdiff, mem_cells] at hib
      let a : LowerSet ι := ⟨{k | k ∈ b ∧ ¬ i ≤ k}, fun _ _ hle hk =>
        ⟨b.lower hle hk.1, fun he => hk.2 (he.trans hle)⟩⟩
      have ha : Single i a b := by
        refine ⟨fun h => h.2 le_rfl, ?_⟩
        intro k; constructor
        · intro hk
          by_cases hik : i ≤ k
          · have kdiff : k ∈ b.cells \ s.cells := by
              simp only [Finset.mem_sdiff, mem_cells]
              exact ⟨hk, fun h => hib.2 (s.lower hik h)⟩
            exact .inl (le_antisymm (hmax kdiff hik) hik)
          · exact .inr ⟨hk, hik⟩
        · rintro (rfl|h)
          · exact hib.1
          · exact h.1
      have hsa : s ≤ a := fun _ hk => ⟨hsb hk, fun h => hib.2 (s.lower h hk)⟩
      refine step i a b ha hsa hbt (ih a ?_ (ha.le.trans hbt) hsa)
      change a.cells.card < b.cells.card
      rw [ha.cells_insert, Finset.card_insert_of_notMem (by simpa using ha.out)]
      exact Nat.lt_succ_self _
    · have : s = b := hsb.antisymm fun j hj => by_contra fun hh => h ⟨j, hj, hh⟩
      exact this ▸ start

@[elab_as_elim]
theorem single_induction [Finite ι] {P : LowerSet ι → Prop}
    (empty : P ⊥) (step : ∀ i s t, Single i s t → P s → P t) (t : LowerSet ι) : P t :=
  single_le_induction bot_le P empty fun i a b h _ _ => step i a b h

/-- Pullback along a monotone map. -/
def pullAlong {κ : Type*} [PartialOrder κ] (f : ι → κ) (hf : Monotone f) :
    BoundedLatticeHom (LowerSet κ) (LowerSet ι) where
  toFun s := ⟨{i | f i ∈ s}, fun _ _ h hk => s.lower (hf h) hk⟩
  map_bot' := rfl
  map_top' := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp] theorem mem_pullAlong {κ : Type*} [PartialOrder κ]
    (f : ι → κ) (hf : Monotone f) (s) (i) : i ∈ pullAlong f hf s ↔ f i ∈ s := Iff.rfl

end LowerSet

namespace OAI.NumberTheory.BSD

/-- A poset-indexed filtration, via lower sets. -/
structure Net (ι L : Type*) [PartialOrder ι] [Lattice L] [BoundedOrder L] extends
    BoundedLatticeHom (LowerSet ι) L

namespace Net

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

section
variable {L : Type*} [Lattice L] [BoundedOrder L]

instance : FunLike (Net ι L) (LowerSet ι) L where
  coe N := N.toFun
  coe_injective := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg Net.mk (DFunLike.coe_injective h)

instance : BoundedLatticeHomClass (Net ι L) (LowerSet ι) L where
  map_inf N := N.map_inf'
  map_sup N := N.map_sup'
  map_bot N := N.map_bot'
  map_top N := N.map_top'

@[ext] theorem ext {N M : Net ι L} (h : ∀ s, N s = M s) : N = M := DFunLike.ext _ _ h

variable (N : Net ι L)

@[simp] theorem coe_forget :
    (N.toBoundedLatticeHom : LowerSet ι → L) = (N : LowerSet ι → L) := rfl

theorem mono : Monotone N := OrderHomClass.mono _

/-- Cell endpoints: the principal ideal, before and after adding the cell. -/
def lo (i : ι) := N (LowerSet.Iio i)
def hi (i : ι) := N (LowerSet.Iic i)

theorem lo_le_hi (i) : N.lo i ≤ N.hi i := N.mono (LowerSet.single_Iio_Iic i).le

theorem hi_le_lo {i j} (h : i < j) : N.hi i ≤ N.lo j :=
  N.mono fun _ hx => lt_of_le_of_lt (LowerSet.mem_Iic_iff.mp hx) h

theorem lo_mono : Monotone N.lo :=
  fun _ _ h => N.mono fun _ hx => (LowerSet.mem_Iio_iff.mp hx).trans_le h

theorem hi_mono : Monotone N.hi :=
  fun _ _ h => N.mono fun _ hx => (LowerSet.mem_Iic_iff.mp hx).trans h

theorem hi_le {i : ι} {s : LowerSet ι} (hi : i ∈ s) : N.hi i ≤ N s :=
  N.mono fun _ hx => s.lower (LowerSet.mem_Iic_iff.mp hx) hi

theorem sup_hi {i s t} (h : LowerSet.Single i s t) : N s ⊔ N.hi i = N t := by
  rw [hi, ← map_sup, h.sup_Iic]

theorem inf_hi {i s t} (h : LowerSet.Single i s t) : N s ⊓ N.hi i = N.lo i := by
  rw [hi, ← map_inf, h.inf_Iic, lo]

theorem le_iff [Finite ι] (s) (x) : N s ≤ x ↔ ∀ i ∈ s, N.hi i ≤ x := by
  refine ⟨fun h _ hi => (N.hi_le hi).trans h, ?_⟩
  induction s using LowerSet.single_induction with
  | empty => simp
  | step i s t h ih =>
    intro h'
    rw [← N.sup_hi h]
    exact sup_le (ih fun _ hj => h' _ (h.le hj)) (h' _ h.mem)

theorem eq_sup [Finite ι] (s) : N s = s.cells.sup N.hi :=
  eq_of_forall_ge_iff fun _ => by rw [le_iff, Finset.sup_le_iff]; simp

theorem hi_ext [Finite ι] {N M : Net ι L} (h : ∀ i, N.hi i = M.hi i) : N = M := by
  ext s
  rw [eq_sup, eq_sup, funext h]

/-- Apply a lattice map. -/
def map {L' : Type*} [Lattice L'] [BoundedOrder L']
    (f : BoundedLatticeHom L L') : Net ι L' := ⟨f.comp N.toBoundedLatticeHom⟩

section
variable {L' : Type*} [Lattice L'] [BoundedOrder L'] (f : BoundedLatticeHom L L')

@[simp] theorem map_apply (s) : N.map f s = f (N s) := rfl
@[simp] theorem map_hi (i) : (N.map f).hi i = f (N.hi i) := rfl
@[simp] theorem map_lo (i) : (N.map f).lo i = f (N.lo i) := rfl
end

/-- Push along a monotone map. -/
def push (f : ι → κ) (hf : Monotone f) : Net κ L :=
  ⟨N.toBoundedLatticeHom.comp (LowerSet.pullAlong f hf)⟩

@[simp] theorem push_apply (f : ι → κ) (hf : Monotone f) (s) :
    N.push f hf s = N (LowerSet.pullAlong f hf s) := rfl

open Classical
/-- All mass at one cell. -/
def single (i : ι) : Net ι L where
  toFun s := if i ∈ s then ⊤ else ⊥
  map_bot' := by simp
  map_top' := by simp
  map_inf' s t := by
    by_cases h : i ∈ s <;> simp [h]
  map_sup' s t := by
    by_cases h : i ∈ s <;> simp [h]


@[simp] theorem single_apply (i : ι) (s : LowerSet ι) :
    (single (L := L) i) s = if i ∈ s then ⊤ else ⊥ := rfl

/-- Build a net along a chain of cells. Takes prefix joins, so recovers the input
as the high endpoints when the input is monotone. -/
def chain {ι : Type*} [LinearOrder ι] [Finite ι]
    (f : ι → L) (ht : (⊤ : LowerSet ι).cells.sup f = ⊤) :
    Net ι L where
  toFun s := s.cells.sup f
  map_bot' := by simp
  map_top' := ht
  map_inf' s t := by
    rcases le_total s t with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (Finset.sup_mono (LowerSet.cells_mono h))]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (Finset.sup_mono (LowerSet.cells_mono h))]
  map_sup' s t := by
    rcases le_total s t with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (Finset.sup_mono (LowerSet.cells_mono h))]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (Finset.sup_mono (LowerSet.cells_mono h))]

theorem chain_hi {ι : Type*} [LinearOrder ι] [Finite ι]
    (f : ι → L) (hf : Monotone f) (ht) (i) : (chain f ht).hi i = f i := by
  change (LowerSet.Iic i).cells.sup f = _
  apply le_antisymm
  · simp only [Finset.sup_le_iff, LowerSet.mem_cells, LowerSet.mem_Iic_iff]
    intro j hj
    exact hf hj
  · exact Finset.le_sup (by simp)

/-- Build a net along a nonempty chain ending in ⊤. -/
def ofChain {ι : Type*} [LinearOrder ι] [OrderTop ι] [Finite ι]
    (f : ι → L) (_hf : Monotone f) (ht : f ⊤ = ⊤) : Net ι L :=
  chain f (top_unique (ht.ge.trans (Finset.le_sup (by simp))))

@[simp] theorem ofChain_hi {ι : Type*} [LinearOrder ι] [OrderTop ι] [Finite ι]
    (f : ι → L) (hf : Monotone f) (ht : f ⊤ = ⊤) (i) : (ofChain f hf ht).hi i = f i :=
  chain_hi _ hf _ _

end

section
variable {L : Type*} [ValLat L] [BoundedOrder L]
  (N : Net ι L)

/-- Weight of a cell. -/
def wt (i : ι) : ℝ := len (N.hi i) - len (N.lo i)

theorem wt_nonneg (i) : 0 ≤ N.wt i :=
  sub_nonneg.mpr (len_mono (N.lo_le_hi i))

theorem wt_eq {i s t} (h : LowerSet.Single i s t) :
    N.wt i = len (N t) - len (N s) := by
  rw [wt, ← N.inf_hi h, ← N.sup_hi h, inf_comm, sup_comm,
    ← gap_eq, ← gap_eq_sup]

theorem sum_wt [Finite ι] (s) :
    s.cells.sum N.wt = len (N s) - len (⊥ : L) := by
  induction s using LowerSet.single_induction with
  | empty => simp
  | step i s t h ih => rw [h.sum_cells, ih, N.wt_eq h]; ring

theorem sum_wt_top [Fintype ι] :
    ∑ i, N.wt i = len (⊤ : L) - len (⊥ : L) := by
  simpa using N.sum_wt ⊤

theorem sum_wt_sdiff [Finite ι] [DecidableEq ι] (s t : LowerSet ι) :
    (s.cells \ t.cells).sum N.wt = gap (N s) (N t) := by
  rw [gap_eq, ← map_inf]
  calc
    _ = s.cells.sum N.wt - (s ⊓ t).cells.sum N.wt := by
      rw [← Finset.sum_sdiff_eq_sub
        (LowerSet.cells_mono (show s ⊓ t ≤ s from inf_le_left))]
      congr 1
      ext
      simp
      grind
    _ = _ := by rw [sum_wt, sum_wt]; ring

theorem push_wt [Fintype ι] [DecidableEq κ] (f : ι → κ) (hf : Monotone f) (j : κ) :
    (N.push f hf).wt j = ∑ i with f i = j, N.wt i := by
  classical
  rw [wt, ← gap_of_ge ((N.push f hf).lo_le_hi _), hi, lo, push_apply, push_apply,
    ← sum_wt_sdiff]
  congr 1
  ext i
  simp
  exact ⟨fun h => h.1.eq_or_lt.resolve_right h.2, fun h => ⟨h.le, h.ge.not_gt⟩⟩

end

end Net
end OAI.NumberTheory.BSD
