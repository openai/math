module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import Mathlib.Algebra.Order.Group.Lattice

/-! # Seating active axes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type}

/-- Support on a finite set of axes. -/
structure On [Zero P] (S : Finset Axis) (c : Cost P) : Prop where
  fst (i) : Sum.inl i ∉ S → c.1 i = 0
  snd (q) : Sum.inr q ∉ S → c.2 q = 0

variable {S T : Finset Axis}

section

variable [Zero P] {c : Cost P}

theorem on_zero : On S (0 : Cost P) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem On.mono (h : On S c) (hs : S ⊆ T) : On T c :=
  ⟨fun i hi => h.fst i (fun g => hi (hs g)),
   fun q hq => h.snd q (fun g => hq (hs g))⟩

theorem on_display {n : ℕ} : On (display n) c ↔ Supported n c := by
  rw [supported_iff]
  constructor
  · exact fun h => ⟨fun i hi => h.fst i (mt inl_mem.mp hi), fun q hq => h.snd q (mt inr_mem.mp hq)⟩
  · exact fun h => ⟨fun i hi => h.1 i (mt inl_mem.mpr hi), fun q hq => h.2 q (mt inr_mem.mpr hq)⟩

theorem On.sup [Lattice P] {d : Cost P} (h : On S c) (k : On S d) : On S (c ⊔ d) := by
  constructor
  · intro i hi; simp [h.fst i hi, k.fst i hi]
  · intro q hq; simp [h.snd q hq, k.snd q hq]

end

section

variable [AddCommGroup P] {c d : Cost P}

theorem On.add (h : On S c) (k : On S d) : On S (c + d) := by
  constructor
  · intro i hi; simp [h.fst i hi, k.fst i hi]
  · intro q hq; simp [h.snd q hq, k.snd q hq]

theorem On.neg (h : On S c) : On S (-c) := by
  constructor
  · intro i hi; simp [h.fst i hi]
  · intro q hq; simp [h.snd q hq]

theorem On.sub (h : On S c) (k : On S d) : On S (c - d) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem On.abs [Lattice P] (h : On S c) : On S |c| := h.sup h.neg

variable [Module ℝ P]

theorem On.smul (h : On S c) (r : ℝ) : On S (r • c) := by
  constructor
  · intro i hi; simp [h.fst i hi]
  · intro q hq; simp [h.snd q hq]

theorem on_poi {i : ℕ} (hi : .inl i ∈ S) (d : P) : On S (poi i d) := by
  refine ⟨fun j hj => ?_, fun _ _ => rfl⟩
  rw [poi_fst, Finsupp.single_apply, ite_eq_right]
  rintro rfl; exact hj hi

theorem on_mark {q : ℕ × ℕ} (hq : .inr q ∈ S) (a : ℝ × ℝ) :
    On S (mark P q a) := by
  refine ⟨fun _ _ => rfl, fun j hj => ?_⟩
  rw [mark_snd, Finsupp.single_apply, ite_eq_right]
  rintro rfl; exact hj hq

theorem On.gw [Lattice P] (h : On S c) (A : Chart P) {i : Axis} (hi : i ∉ S) :
    A.gw i c = 0 := by
  rcases i with i|q
  · rw [Chart.gw_inl, h.fst i hi, map_zero]
  · rw [Chart.gw_inr, h.snd q hi]
    exact add_zero _

end

variable {ι : Type} [Fintype ι] (f : ι ↪ ℕ)

/-- The active axes corresponding to a seating of arithmetic axes. -/
def row : Finset Axis := Finset.univ.map (f.trans .inl)

theorem mem_row {i : Axis} : i ∈ row f ↔ ∃ j, Sum.inl (f j) = i := by
  simp [row]

@[simp] theorem seat_mem_row (j : ι) : Sum.inl (f j) ∈ row f :=
  (mem_row f).mpr ⟨_, rfl⟩

@[simp] theorem card_row : (row f).card = Fintype.card ι :=
  Finset.card_map _

variable [AddCommGroup P] [Module ℝ P]

/-- Seating costs on a finite set of arithmetic axes. -/
def seat : (ι → P) →ₗ[ℝ] Cost P where
  toFun c := (Finsupp.embDomain f (Finsupp.equivFunOnFinite.symm c), 0)
  map_add' c d := by
    apply cost_ext
    · intro i
      simp only [Prod.fst_add, Finsupp.add_apply, Finsupp.embDomain_apply]
      split <;> simp
    · simp
  map_smul' r c := by
    apply cost_ext
    · intro i
      simp only [Prod.smul_fst, Finsupp.smul_apply, Finsupp.embDomain_apply]
      split <;> simp
    · simp

@[simp] theorem seat_fst (c : ι → P) (j : ι) : (seat f c).1 (f j) = c j := by
  simp [seat]

@[simp] theorem seat_snd (c : ι → P) : (seat f c).2 = 0 := rfl

theorem seat_off (c : ι → P) {i : ℕ} (hi : i ∉ Set.range f) :
    (seat f c).1 i = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ hi

theorem on_seat (c : ι → P) : On (row f) (seat f c) :=
  ⟨fun _ hi => seat_off f c (by rintro ⟨j,rfl⟩; exact hi (seat_mem_row f j)), fun _ _ => rfl⟩

@[simp] theorem seat_single [DecidableEq ι] (j : ι) (p : P) :
    seat f (Pi.single j p) = poi (f j) p := by
  apply cost_ext
  · intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hi
      simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
    · rw [seat_off _ _ hi, poi_fst, Finsupp.single_apply, ite_eq_right]
      intro h; exact hi ⟨j,h⟩
  · intro; rfl

variable [Lattice P]

@[simp] theorem seat_le_seat {c d : ι → P} : seat f c ≤ seat f d ↔ c ≤ d := by
  constructor
  · intro h i
    simpa using h.1 (f i)
  intro h
  refine ⟨fun i => ?_, le_rfl⟩
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    rw [seat_fst, seat_fst]
    exact h j
  rw [seat_off _ _ hi, seat_off _ _ hi]

@[simp] theorem seat_nonneg {c : ι → P} : 0 ≤ seat f c ↔ 0 ≤ c := by
  rw [← seat_le_seat f (d := c), map_zero]

@[simp] theorem seat_inf (c d : ι → P) :
    seat f (c ⊓ d) = seat f c ⊓ seat f d := by
  apply cost_ext
  · intro i
    change _ = (seat f c).1 i ⊓ (seat f d).1 i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hi
      rw [seat_fst, seat_fst, seat_fst]
      rfl
    rw [seat_off _ _ hi, seat_off _ _ hi, seat_off _ _ hi, inf_idem]
  · intro; simp

theorem gw_seat (A : Chart P) (j : ι) (c : ι → P) :
    A.gw (.inl (f j)) (seat f c) = A.width (c j) := by simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
