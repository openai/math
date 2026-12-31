module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! State costs along ultrafilters; record decomposition. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State

open Filter Topology
open scoped ENNReal

variable {ι : Type*} (U : Ultrafilter ι) {D : ι → ProbeData} {L M : Type}
variable [Finite L] [Finite M] (x y z x' y' : ∀ i, State (D i) L)

/-- Ultralimit of directed costs to go from `x` to `y`. -/
def gapLim : ℝ≥0∞ := limUnder U fun i => gap (x i) (y i)

theorem tendsto_gap : Tendsto (fun i => gap (x i) (y i)) U (𝓝 (gapLim U x y)) :=
  (U.map _).le_nhds_lim

/-- Free passage along the ultrafilter. -/
def Free : Prop := gapLim U x y = 0

theorem free_iff : Free U x y ↔ Tendsto (fun i => gap (x i) (y i)) U (𝓝 0) :=
  limUnder_eq_iff ⟨_, tendsto_gap ..⟩

@[simp] theorem gapLim_self : gapLim U x x = 0 := (free_iff ..).mpr (by simp)

@[simp] theorem Free.refl : Free U x x := gapLim_self ..

theorem gapLim_triangle : gapLim U x z ≤ gapLim U x y + gapLim U y z :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) ((tendsto_gap ..).add (tendsto_gap ..))
    fun _ => gap_triangle ..

theorem gapLim_sup_le :
    gapLim U (x ⊔ x') (y ⊔ y') ≤ gapLim U x y + gapLim U x' y' :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) ((tendsto_gap ..).add (tendsto_gap ..))
    fun _ => gap_sup_le ..

@[simp] theorem gapLim_sup : gapLim U x (x ⊔ y) = gapLim U x y := by simp [gapLim]

theorem gapLim_sup_increment :
    gapLim U x (y ⊔ z) ≤ gapLim U x y + gapLim U (x ⊔ y) z :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) ((tendsto_gap ..).add (tendsto_gap ..))
    fun _ => gap_sup_increment ..

theorem gapLim_pull (f : M → L) :
    gapLim U (fun i => pull f (x i)) (fun i => pull f (y i)) ≤ gapLim U x y :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) (tendsto_gap ..) fun _ => gap_pull ..

@[simp]
theorem gapLim_const {d : ProbeData} (x y : State d L) :
    gapLim U (fun _ => x) (fun _ => y) = gap x y :=
  tendsto_const_nhds.limUnder_eq

@[simp]
theorem free_const {d : ProbeData} (x y : State d L) :
    Free U (fun _ => x) (fun _ => y) ↔ y ≤ x := by simp [Free]

variable {U x y z x' y'}

theorem gapLim_le {c} (h : ∀ᶠ i in U, gap (x i) (y i) ≤ c) : gapLim U x y ≤ c :=
  le_of_tendsto (tendsto_gap ..) h

theorem Free.of_eventually (h : ∀ᶠ i in U, y i ≤ x i) : Free U x y :=
  nonpos_iff_eq_zero.mp (gapLim_le (by simpa [nonpos_iff_eq_zero]))


theorem Free.of_le (h : y ≤ x) : Free U x y :=
  .of_eventually (Eventually.of_forall h)

theorem Free.gapLim_left (h : Free U x y) (z : ∀ i, State (D i) L) :
    gapLim U x z ≤ gapLim U y z := by
  simpa only [show gapLim U x y = 0 from h, zero_add] using gapLim_triangle U x y z

theorem Free.gapLim_right (h : Free U x y) (z : ∀ i, State (D i) L) :
    gapLim U z y ≤ gapLim U z x := by
  simpa only [show gapLim U x y = 0 from h, add_zero] using gapLim_triangle U z x y

theorem gapLim_mono (hx : x ≤ x') (hy : y ≤ y') :
    gapLim U x' y ≤ gapLim U x y' :=
  ((Free.of_le hx).gapLim_left y).trans ((Free.of_le hy).gapLim_right x)

theorem Free.trans (h : Free U x y) (k : Free U y z) : Free U x z :=
  nonpos_iff_eq_zero.mp ((h.gapLim_left z).trans_eq k)

theorem Free.mono (h : Free U x y) (hx : x ≤ x') (hy : y' ≤ y) : Free U x' y' :=
  (Free.of_le hx).trans (h.trans (.of_le hy))

theorem Free.pull (h : Free U x y) (f : M → L) :
    Free U (fun i => (x i).pull f) (fun i => (y i).pull f) :=
  nonpos_iff_eq_zero.mp ((gapLim_pull ..).trans_eq h)


theorem Free.sup (h : Free U x y) (h' : Free U x' y') : Free U (x ⊔ x') (y ⊔ y') := by
  unfold Free at *
  apply nonpos_iff_eq_zero.mp
  exact (gapLim_sup_le ..).trans_eq (by rw [h, h', zero_add])

theorem free_sup : Free U x (y ⊔ z) ↔ Free U x y ∧ Free U x z :=
  ⟨fun h => ⟨h.mono le_rfl le_sup_left, h.mono le_rfl le_sup_right⟩,
   fun h => (h.1.sup h.2).mono (sup_le le_rfl le_rfl) le_rfl⟩

theorem free_finsup {α : Type*} {s : Finset α} {y : α → ∀ i, State (D i) L} :
    Free U x (s.sup y) ↔ ∀ a ∈ s, Free U x (y a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Free.of_le (show (⊥ : ∀ i, State (D i) L) ≤ x from bot_le) (U := U)]
  | insert _ _ _ ih => simp [free_sup, ih]

theorem free_iSup {α : Sort*} [Finite α] {y : α → ∀ i, State (D i) L} :
    Free U x (⨆ a, y a) ↔ ∀ a, Free U x (y a) := by
  let s := (Set.finite_range y).toFinset
  have : (⨆ a, y a) = s.sup id := by
    apply eq_of_forall_ge_iff
    simp [s, Finset.sup_le_iff]
  simp [this, free_finsup, s]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {L M : Type}

open Classical in
/-- Encode subset membership by a bit. -/
def bitOf (u : Set L) (l : L) : Bool := decide (l ∈ u)

@[simp] theorem bitOf_true (u : Set L) (l) : bitOf u l = true ↔ l ∈ u := by simp [bitOf]

@[simp] theorem bitOf_false (u : Set L) (l) : bitOf u l = false ↔ l ∉ u := by simp [bitOf]

@[simp] theorem bitOf_preimage (f : L → M) (u : Set M) (l : L) :
    bitOf (f ⁻¹' u) l = bitOf u (f l) := by simp [bitOf]

@[simp] theorem bitOf_eq {u v : Set L} {l l'} :
    bitOf u l = bitOf v l' ↔ (l ∈ u ↔ l' ∈ v) := by simp [bitOf]

namespace Scene

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable (p : Scene C H good) (x : H × ℝ) [Finite L] [Finite M]

/-- Record bound by the join of any states recording enough jointly. -/
theorem record_span {ι : Type*} [Finite ι] {I : ι → Type} [∀ i, Finite (I i)] {f : L → M}
    (g : ∀ i, L → I i) (h : ∀ l l', (∀ i, g i l = g i l') → f l = f l') :
    p.record x f ≤ ⨆ i, p.record x (g i) := by
  let S := ⨆ i, p.record x (g i)
  have aux (s : Set ι) (hs : s.Finite) :
      ∃ (J : Type) (_ : Finite J) (b : L → J), p.record x b ≤ S ∧
        ∀ l l', b l = b l' → ∀ i ∈ s, g i l = g i l' := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => (), by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨J, fin, b, hb, hb'⟩ := ih
      refine ⟨J × I i, inferInstance, fun l => (b l, g i l), ?_, ?_⟩
      · rw [record_prod]
        exact sup_le hb (le_iSup (fun j => p.record x (g j)) i)
      · intro l l' he j hj
        rcases hj with rfl|hj
        · exact congrArg Prod.snd he
        · exact hb' l l' (congrArg Prod.fst he) j hj
  obtain ⟨J, fin, b, hb, hb'⟩ := aux Set.univ Set.finite_univ
  refine le_trans ?_ hb
  exact p.record_le _ fun l l' he => h l l' fun i => hb' l l' he i trivial

theorem record_bits (f : L → M) :
    p.record x f = ⨆ u : Set M, p.record x (bitOf (f ⁻¹' u)) := by
  apply le_antisymm
  · refine p.record_span x _ fun l l' h => ?_
    simpa using h {f l'}
  · refine iSup_le fun _ => p.record_le x fun l l' h => by simp [h]

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
