module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import OAI.NumberTheory.BSD.C04.ColRat
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD

open Submodule

/-- Simultaneous independent walls, with thicknesses. -/
structure Face (ι R : Type*) [Zero R] [LE R] where
  thick : Wall ι →₀ R
  nonneg : ∀ w, 0 ≤ thick w
  indep : LinearIndepOn ℚ (fun w => w.col.vec ℚ) (thick.support : Set (Wall ι))

namespace Face

variable {ι R : Type*} [Zero R]

section
variable [LE R]

theorem thick_injective : Function.Injective (thick : Face ι R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl

@[ext] theorem ext {F G : Face ι R} (h : ∀ w, F.thick w = G.thick w) : F = G :=
  thick_injective (Finsupp.ext h)

/-- The walls present in the face. -/
def support (F : Face ι R) : Finset (Wall ι) := F.thick.support

@[simp] theorem support_thick (F : Face ι R) : F.thick.support = F.support := rfl

theorem mem_support {F : Face ι R} {w} : w ∈ F.support ↔ F.thick w ≠ 0 :=
  Finsupp.mem_support_iff

theorem thick_zero {F : Face ι R} {w} (h : w ∉ F.support) : F.thick w = 0 :=
  not_not.mp (mt mem_support.mpr h)

/-- Dimension of the tangent space for finite axes. -/
def dim (F : Face ι R) : ℕ := Nat.card ι - F.support.card

/-- Subspace spanned by the columns of the face. -/
def span (F : Face ι R) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ ((fun w => w.col.vec ℚ) '' (F.support : Set (Wall ι)))

theorem span_mono {F G : Face ι R} (h : F.support ⊆ G.support) : F.span ≤ G.span :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem span_congr {F G : Face ι R} (h : F.support = G.support) : F.span = G.span := by
  unfold span; rw [h]

theorem col_mem_span {F : Face ι R} {w : Wall ι} (h : w ∈ F.support) : w.col.vec ℚ ∈ F.span :=
  subset_span ⟨w, h, rfl⟩

/-- The column is independent of the face. -/
def Transverse (F : Face ι R) (c : Col ι) : Prop := c.vec ℚ ∉ F.span

theorem transverse_of_parallel {F : Face ι R} {c d : Col ι} (h : c.Parallel d) :
    F.Transverse c ↔ F.Transverse d := by
  rcases h with rfl | rfl <;> simp [Transverse]

theorem transverse_mono {F G : Face ι R} (h : F.support ⊆ G.support)
    {c : Col ι} (hf : G.Transverse c) :
    F.Transverse c := fun hn => hf (span_mono h hn)

/-- We may append this wall. -/
def Free (F : Face ι R) (w : Wall ι) : Prop := F.Transverse w.col

theorem free_mono {F G : Face ι R} (h : F.support ⊆ G.support)
    {w : Wall ι} (hw : G.Free w) : F.Free w :=
  transverse_mono h hw

theorem Free.notMem {F : Face ι R} {w : Wall ι} (hw : F.Free w) : w ∉ F.support :=
  fun hn => hw (col_mem_span hn)

theorem Free.alt {F : Face ι R} {w v : Wall ι} (hw : F.Free w) (h : w.Alt v) : F.Free v :=
  (transverse_of_parallel h.1).mp hw

@[simp] theorem free_wall {F : Face ι R} {c : Col ι} {i : ℤ} :
    F.Free (c.wall i) ↔ F.Transverse c :=
  transverse_of_parallel (Wall.col_parallel ..)

theorem free_of_extension {F G : Face ι R} (h : F.support ⊆ G.support)
    {w : Wall ι} (hw : w ∈ G.support) (hn : w ∉ F.support) : F.Free w :=
  ((linearIndepOn_insert hn).mp
    (G.indep.mono (Set.insert_subset_iff.mpr ⟨hw, Finset.coe_subset.mpr h⟩))).2

/-- Exact extension (retains thicknesses). -/
def Subset (F G : Face ι R) : Prop := ∀ w ∈ F.support, G.thick w = F.thick w

theorem Subset.support {F G : Face ι R} (h : F.Subset G) : F.support ⊆ G.support := by
  intro w hw
  rw [mem_support, h w hw]
  exact mem_support.mp hw

theorem Subset.trans {F G H : Face ι R} (h : F.Subset G) (k : G.Subset H) :
    F.Subset H := fun w hw => (k w (h.support hw)).trans (h w hw)

instance : LE (Face ι R) where
  le F G := F.support ⊆ G.support ∧ ∀ w ∈ F.support, G.thick w ≤ F.thick w

theorem le_def {F G : Face ι R} :
    F ≤ G ↔ F.support ⊆ G.support ∧ ∀ w ∈ F.support, G.thick w ≤ F.thick w := .rfl

theorem support_subset {F G : Face ι R} (h : F ≤ G) : F.support ⊆ G.support := h.1

theorem thick_le {F G : Face ι R} (h : F ≤ G) {w} (hw : w ∈ F.support) :
    G.thick w ≤ F.thick w := h.2 w hw

theorem dim_anti {F G : Face ι R} (h : F ≤ G) : G.dim ≤ F.dim :=
  Nat.sub_le_sub_left (Finset.card_le_card h.1) _

end

theorem Subset.le [Preorder R] {F G : Face ι R} (h : F.Subset G) : F ≤ G :=
  ⟨h.support, fun w hw => (h w hw).le⟩

instance [PartialOrder R] : PartialOrder (Face ι R) where
  le_refl F := ⟨fun _ h => h, fun _ _ => le_rfl⟩
  le_trans _ _ _ h k :=
    ⟨h.1.trans k.1, fun w hw => (k.2 w (h.1 hw)).trans (h.2 w hw)⟩
  le_antisymm F G h k := ext fun w => by
    by_cases hw : w ∈ F.support
    · exact le_antisymm (k.2 w (h.1 hw)) (h.2 w hw)
    · rw [thick_zero hw, thick_zero (show w ∉ G.support from fun h => hw (k.1 h))]

section Empty
variable [PartialOrder R]

instance : OrderBot (Face ι R) where
  bot := ⟨0, fun _ => le_rfl, by simp⟩
  bot_le F := by
    rw [le_def]
    change ((0 : Wall ι →₀ R).support ⊆ _) ∧ ∀ w ∈ (0 : Wall ι →₀ R).support, _
    simp

instance : Inhabited (Face ι R) := ⟨⊥⟩

@[simp] theorem thick_bot : (⊥ : Face ι R).thick = 0 := rfl
@[simp] theorem support_bot : (⊥ : Face ι R).support = ∅ := rfl
@[simp] theorem span_bot : (⊥ : Face ι R).span = ⊥ := by simp [span]
@[simp] theorem dim_bot : (⊥ : Face ι R).dim = Nat.card ι := by simp [dim]

@[simp] theorem bottom_transverse (c : Col ι) : (⊥ : Face ι R).Transverse c := by
  simp [Transverse]
@[simp] theorem bottom_free (w : Wall ι) : (⊥ : Face ι R).Free w := bottom_transverse _

theorem eq_bottom {F : Face ι R} (h : F.support = ∅) : F = ⊥ := by
  ext w
  simpa using thick_zero (F := F) (w := w) (by simp [h])

theorem thick_pos {F : Face ι R} {w} (hw : w ∈ F.support) : 0 < F.thick w :=
  (F.nonneg w).lt_of_ne (mem_support.mp hw).symm

end Empty


section Dimensions
variable [LE R]

theorem finrank_span (F : Face ι R) : Module.finrank ℚ F.span = F.support.card := by
  have h : LinearIndependent ℚ (fun w : F.support => w.val.col.vec ℚ) := F.indep
  unfold span
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card h).trans (Fintype.card_coe _)

variable [Finite ι]

theorem card_le (F : Face ι R) : F.support.card ≤ Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [← F.finrank_span, Nat.card_eq_fintype_card, ← Module.finrank_pi ℚ]
  exact F.span.finrank_le

theorem dim_add_card (F : Face ι R) : F.dim + F.support.card = Nat.card ι :=
  Nat.sub_add_cancel F.card_le

end Dimensions

section Erase
variable [PartialOrder R]

/-- Remove a wall, leaving other thicknesses unchanged. -/
def erase (F : Face ι R) (w : Wall ι) : Face ι R where
  thick := F.thick.erase w
  nonneg v := by
    classical
    rw [Finsupp.erase_apply]
    split <;> simp [F.nonneg]
  indep := by
    classical
    rw [Finsupp.support_erase]
    exact F.indep.mono (Finset.coe_subset.mpr <| Finset.erase_subset _ _)

theorem erase_apply [DecidableEq (Wall ι)] (F : Face ι R) (w v : Wall ι) :
    (F.erase w).thick v = if v = w then 0 else F.thick v := Finsupp.erase_apply

@[simp] theorem erase_self (F : Face ι R) (w : Wall ι) :
    (F.erase w).thick w = 0 := by
  classical
  simp [erase_apply]

theorem erase_of_ne (F : Face ι R) {w v : Wall ι} (h : v ≠ w) :
    (F.erase w).thick v = F.thick v := by
  classical
  rw [erase_apply, ite_eq_right h]

theorem support_erase [DecidableEq (Wall ι)] (F : Face ι R) (w : Wall ι) :
    (F.erase w).support = F.support.erase w := Finsupp.support_erase

@[simp] theorem mem_support_erase {F : Face ι R} {w v : Wall ι} :
    v ∈ (F.erase w).support ↔ v ≠ w ∧ v ∈ F.support := by
  classical
  rw [support_erase, Finset.mem_erase]

theorem erase_subset (F : Face ι R) (w : Wall ι) : (F.erase w).Subset F :=
  fun _ hv => (erase_of_ne _ (mem_support_erase.mp hv).1).symm

theorem erase_le (F : Face ι R) (w : Wall ι) : F.erase w ≤ F := (erase_subset F w).le

theorem free_erase {F : Face ι R} {w} (h : w ∈ F.support) : (F.erase w).Free w :=
  free_of_extension (F.erase_subset w).support h (by simp)

theorem dim_erase [Finite ι] {F : Face ι R} {w} (h : w ∈ F.support) :
    (F.erase w).dim = F.dim + 1 := by
  classical
  have hw : (F.erase w).support.card + 1 = F.support.card := by
    rw [support_erase, Finset.card_erase_add_one h]
  have := F.dim_add_card
  have := (F.erase w).dim_add_card
  omega

end Erase

section Add
variable [LinearOrder R]

open Classical in
/-- Append one free wall with a positive thickness.
Returns the original face if not free or thickness not positive. -/
def add (F : Face ι R) (w : Wall ι) (s : R) : Face ι R :=
  if h : F.Free w ∧ 0 < s then
    ⟨F.thick.update w s,
      by
        intro v
        rw [Finsupp.update_apply]
        split
        · exact h.2.le
        · exact F.nonneg _
      , by
        rw [Finsupp.support_update_ne_zero _ _ h.2.ne', Finset.coe_insert]
        exact (linearIndepOn_insert h.1.notMem).mpr ⟨F.indep, h.1⟩⟩
  else F

theorem add_of_not_free {F : Face ι R} {w} (h : ¬ F.Free w) (s : R) :
    F.add w s = F := by simp [add, h]

theorem add_of_nonpos (F : Face ι R) (w) {s : R} (h : s ≤ 0) :
    F.add w s = F := by simp [add, not_lt.mpr h]

@[simp] theorem add_zero (F : Face ι R) (w) : F.add w 0 = F := F.add_of_nonpos w le_rfl

theorem add_of_ne (F : Face ι R) {w v : Wall ι} (h : v ≠ w) (s : R) :
    (F.add w s).thick v = F.thick v := by
  classical
  unfold add
  split
  · simp [Finsupp.update_apply, h]
  · rfl

theorem Free.thick_zero {F : Face ι R} {w} (hw : F.Free w) :
    F.thick w = 0 := Face.thick_zero hw.notMem

theorem Free.add_self {F : Face ι R} {w} (hw : F.Free w) {s} (hs : 0 ≤ s) :
    (F.add w s).thick w = s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [add_zero, hw.thick_zero]
  classical
  simp [add, hw, hs, Finsupp.update_apply]

theorem Free.add_apply [DecidableEq (Wall ι)] {F : Face ι R} {w} (hw : F.Free w)
    {s} (hs : 0 ≤ s) (v) :
    (F.add w s).thick v = if v = w then s else F.thick v := by
  split
  · subst v; exact hw.add_self hs
  · exact add_of_ne _ ‹_› _

theorem subset_add (F : Face ι R) (w) (s) : F.Subset (F.add w s) := by
  by_cases hw : F.Free w
  · intro v hv
    exact add_of_ne F (by rintro rfl; exact hw.notMem hv) _
  rw [add_of_not_free hw]
  exact fun _ _ => rfl

theorem le_add (F : Face ι R) (w) (s) : F ≤ F.add w s := (subset_add F w s).le

theorem Free.support_add [DecidableEq (Wall ι)] {F : Face ι R} {w} (hw : F.Free w)
    {s} (hs : 0 < s) : (F.add w s).support = insert w F.support := by
  unfold add
  rw [dite_eq_left ⟨hw, hs⟩]
  exact Finsupp.support_update_ne_zero _ _ hs.ne'

theorem Free.mem_support_add {F : Face ι R} {w} (hw : F.Free w)
    {s} (hs : 0 < s) {v} :
    v ∈ (F.add w s).support ↔ v = w ∨ v ∈ F.support := by
  classical
  rw [hw.support_add hs, Finset.mem_insert]

theorem Free.erase_add {F : Face ι R} {w} (hw : F.Free w) (s) :
    (F.add w s).erase w = F := by
  ext v
  by_cases h : v = w
  · rw [h, erase_self, hw.thick_zero]
  · rw [erase_of_ne _ h, add_of_ne _ h]

@[simp] theorem add_erase (F : Face ι R) (w) :
    (F.erase w).add w (F.thick w) = F := by
  ext v
  by_cases h : v = w
  · subst v
    by_cases hw : w ∈ F.support
    · exact (free_erase hw).add_self (F.nonneg _)
    · rw [thick_zero hw, add_zero, erase_self]
  · rw [add_of_ne _ h, erase_of_ne _ h]

theorem Free.dim_add [Finite ι] {F : Face ι R} {w} (hw : F.Free w)
    {s} (hs : 0 < s) : (F.add w s).dim + 1 = F.dim := by
  rw [← dim_erase ((hw.mem_support_add hs).mpr (.inl rfl)), hw.erase_add]

/-- Induct by increasing support one wall at a time. -/
@[elab_as_elim]
theorem induction {motive : Face ι R → Prop} (F : Face ι R) (empty : motive ⊥)
    (append : ∀ (F : Face ι R) (w) (s), motive F → F.Free w → 0 < s → motive (F.add w s)) :
    motive F := by
  classical
  suffices h : ∀ n (G : Face ι R), G.support.card = n → motive G from h _ F rfl
  intro n
  induction n with
  | zero =>
    intro G h
    rw [eq_bottom (Finset.card_eq_zero.mp h)]
    exact empty
  | succ n ih =>
    intro G h
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (h ▸ Nat.succ_pos _ : 0 < G.support.card)
    rw [← add_erase G w]
    refine append _ _ _ (ih _ ?_) (free_erase hw) (thick_pos hw)
    rw [support_erase, Finset.card_erase_of_mem hw, h]
    rfl

open Classical in
/-- Set thicknesses from a new schedule on the support (nonpositive
values erase a wall). -/
def rerate (F : Face ι R) (r : Wall ι → R) : Face ι R where
  thick := Finsupp.onFinset F.support
      (fun w => if w ∈ F.support then max 0 (r w) else 0)
      (fun _ h => of_not_not fun hn => h (ite_eq_right hn))
  nonneg w := by
    rw [Finsupp.onFinset_apply]
    split <;> simp
  indep := by
    refine F.indep.mono ?_
    intro w hw
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hw
    exact of_not_not fun hn => hw (ite_eq_right hn)

theorem rerate_of_mem {F : Face ι R} (r) {w} (hw : w ∈ F.support) :
    (F.rerate r).thick w = max 0 (r w) := by simp [rerate, hw]

theorem rerate_of_notMem {F : Face ι R} (r) {w} (hw : w ∉ F.support) :
    (F.rerate r).thick w = 0 := by simp [rerate, hw]

@[simp] theorem mem_support_rerate {F : Face ι R} {r w} :
    w ∈ (F.rerate r).support ↔ w ∈ F.support ∧ 0 < r w := by
  rw [mem_support]
  by_cases hw : w ∈ F.support
  · rw [rerate_of_mem _ hw]; simp [hw]
  · rw [rerate_of_notMem _ hw]; simp [hw]

theorem support_rerate {F : Face ι R} {r} (h : ∀ w ∈ F.support, 0 < r w) :
    (F.rerate r).support = F.support := by
  ext w
  rw [mem_support_rerate]
  exact ⟨And.left, fun hw => ⟨hw, h w hw⟩⟩

theorem rerate_thick {F G : Face ι R} (h : G.support ⊆ F.support) :
    F.rerate G.thick = G := by
  ext w
  by_cases hw : w ∈ F.support
  · rw [rerate_of_mem _ hw, max_eq_right (G.nonneg _)]
  · rw [rerate_of_notMem _ hw, thick_zero (show w ∉ G.support from fun hn => hw (h hn))]

end Add

end Face

end OAI.NumberTheory.BSD
