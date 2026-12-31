module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Displays and costs -/

@[expose] public section
noncomputable section
open Filter
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {n : ℕ}

def ax (n : ℕ) : Axes n ↪ Axis :=
  Fin.valEmbedding.sumMap (Fin.valEmbedding.prodMap Fin.valEmbedding)

@[simp] theorem ax_inl (i : Fin n) : ax n (.inl i) = .inl i := rfl

@[simp] theorem ax_inr (q : Fin n × Fin n) : ax n (.inr q) = .inr (q.1, q.2) := rfl

/-- The axes on display. -/
def display (n : ℕ) : Finset Axis := Finset.univ.map (ax n)

def dim (n : ℕ) : ℕ := Fintype.card (Axes n)

theorem card_display (n : ℕ) : (display n).card = dim n := Finset.card_map _

theorem mem_display (i : Axis) : i ∈ display n ↔ ∃ j, ax n j = i := by
  simp [display]

@[simp] theorem ax_mem (i : Axes n) : ax n i ∈ display n :=
  (mem_display _).mpr ⟨_, rfl⟩

@[simp] theorem inl_mem {i : ℕ} : Sum.inl i ∈ display n ↔ i < n := by
  rw [mem_display]
  refine ⟨?_, fun h => ⟨.inl ⟨i,h⟩, rfl⟩⟩
  rintro ⟨j|j, h⟩
  · rw [ax_inl, Sum.inl.injEq] at h
    exact h ▸ j.isLt
  · cases h

@[simp] theorem inr_mem {q : ℕ × ℕ} : Sum.inr q ∈ display n ↔ q.1 < n ∧ q.2 < n := by
  rw [mem_display]
  refine ⟨?_, fun h => ⟨.inr (⟨q.1,h.1⟩,⟨q.2,h.2⟩), rfl⟩⟩
  rintro ⟨j|j, h⟩
  · cases h
  · rw [ax_inr, Sum.inr.injEq] at h
    rw [← h]
    exact ⟨j.1.isLt, j.2.isLt⟩

theorem display_mono : Monotone display := by
  rintro _ _ h (i|q) hi
  · exact inl_mem.mpr ((inl_mem.mp hi).trans_le h)
  · exact inr_mem.mpr ⟨(inr_mem.mp hi).1.trans_le h, (inr_mem.mp hi).2.trans_le h⟩

theorem eventually_display (i : Axis) : ∀ᶠ n in atTop, i ∈ display n := by
  rcases i with i|q
  · exact (eventually_gt_atTop _).mono fun _ => inl_mem.mpr
  · exact ((eventually_gt_atTop _).and (eventually_gt_atTop _)).mono fun _ => inr_mem.mpr

variable {P : Type}

section

variable [Zero P] {c d : Cost P}

theorem cost_ext (h : ∀ i, c.1 i = d.1 i) (k : ∀ q, c.2 q = d.2 q) : c = d :=
  Prod.ext (Finsupp.ext h) (Finsupp.ext k)

theorem supported_iff : Supported n c ↔
    (∀ i, ¬ i < n → c.1 i = 0) ∧ (∀ q : ℕ × ℕ, ¬(q.1 < n ∧ q.2 < n) → c.2 q = 0) := by
  exact and_congr (forall_congr' fun _ => not_imp_comm) (forall_congr' fun _ => not_imp_comm)

theorem Supported.mono {m : ℕ} (h : Supported n c) (hn : n ≤ m) : Supported m c :=
  ⟨fun i hi => (h.1 i hi).trans_le hn,
   fun q hq => ⟨(h.2 q hq).1.trans_le hn, (h.2 q hq).2.trans_le hn⟩⟩

@[simp] theorem supported_zero : Supported n (0 : Cost P) :=
  supported_iff.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem exists_supported (c : Cost P) : ∃ n, Supported n c := by
  let f (q : ℕ × ℕ) := max q.1 q.2
  refine ⟨max (c.1.support.sup id) (c.2.support.sup f) + 1, ?_, ?_⟩
  · exact fun i hi => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hi)).trans (le_max_left ..))
  · exact fun q hq => max_lt_iff.mp (Nat.lt_succ_of_le
      ((Finset.le_sup (f := f) (Finsupp.mem_support_iff.mpr hq)).trans (le_max_right ..)))

theorem eventually_supported (c : Cost P) : ∀ᶠ n in atTop, Supported n c :=
  (exists_supported c).elim fun n h => (eventually_ge_atTop n).mono fun _ => h.mono

@[simp] theorem restrict_fst (n : ℕ) (c : Cost P) (i : Fin n) :
    (restrict n c).1 i = c.1 i := rfl

@[simp] theorem restrict_snd (n : ℕ) (c : Cost P) (q : Fin n × Fin n) :
    (restrict n c).2 q = c.2 (q.1, q.2) := rfl

theorem restrict_mono [Preorder P] (n : ℕ) : Monotone (restrict (P := P) n) :=
  fun _ _ h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩

theorem restrict_le [Preorder P] (hc : Supported n c) (hd : Supported n d) :
    restrict n c ≤ restrict n d ↔ c ≤ d := by
  refine ⟨fun h => ⟨fun i => ?_, fun q => ?_⟩, fun h => restrict_mono n h⟩
  · by_cases hi : i < n
    · exact h.1 ⟨i,hi⟩
    rw [(supported_iff.mp hc).1 i hi, (supported_iff.mp hd).1 i hi]
  · by_cases hq : q.1 < n ∧ q.2 < n
    · exact h.2 (⟨q.1,hq.1⟩,⟨q.2,hq.2⟩)
    rw [(supported_iff.mp hc).2 q hq, (supported_iff.mp hd).2 q hq]

@[simp] theorem restrict_zero (n : ℕ) : restrict n (0 : Cost P) = 0 := rfl

section
variable [Lattice P]

theorem Supported.inf (h : Supported n c) (k : Supported n d) : Supported n (c ⊓ d) := by
  rw [supported_iff] at h k ⊢
  constructor
  · intro i hi; simp [h.1 i hi, k.1 i hi]
  · intro q hq; simp [h.2 q hq, k.2 q hq]

@[simp] theorem restrict_inf (n : ℕ) (c d : Cost P) :
    restrict n (c ⊓ d) = (restrict n c) ⊓ (restrict n d) := rfl

theorem Supported.sup (h : Supported n c) (k : Supported n d) : Supported n (c ⊔ d) := by
  rw [supported_iff] at h k ⊢
  constructor
  · intro i hi; simp [h.1 i hi, k.1 i hi]
  · intro q hq; simp [h.2 q hq, k.2 q hq]

@[simp] theorem restrict_sup (n : ℕ) (c d : Cost P) :
    restrict n (c ⊔ d) = (restrict n c) ⊔ (restrict n d) := rfl

end

end

section

variable [AddCommGroup P] {c d : Cost P}

theorem Supported.add (h : Supported n c) (k : Supported n d) : Supported n (c + d) := by
  rw [supported_iff] at h k ⊢
  constructor
  · intro i hi; simp [h.1 i hi, k.1 i hi]
  · intro q hq; simp [h.2 q hq, k.2 q hq]

@[simp] theorem restrict_add (n : ℕ) (c d : Cost P) :
    restrict n (c + d) = (restrict n c) + (restrict n d) := rfl

theorem Supported.neg (h : Supported n c) : Supported n (-c) := by
  rw [supported_iff] at h ⊢
  constructor
  · intro i hi; simp [h.1 i hi]
  · intro q hq; simp [h.2 q hq]

@[simp] theorem restrict_neg (n : ℕ) (c : Cost P) :
    restrict n (-c) = -(restrict n c) := rfl

theorem Supported.sub (h : Supported n c) (k : Supported n d) : Supported n (c - d) := by
  rw [supported_iff] at h k ⊢
  constructor
  · intro i hi; simp [h.1 i hi, k.1 i hi]
  · intro q hq; simp [h.2 q hq, k.2 q hq]

@[simp] theorem restrict_sub (n : ℕ) (c d : Cost P) :
    restrict n (c - d) = (restrict n c) - (restrict n d) := rfl

variable [Module ℝ P]

theorem Supported.smul (h : Supported n c) (r : ℝ) : Supported n (r • c) := by
  rw [supported_iff] at h ⊢
  constructor
  · intro i hi; simp [h.1 i hi]
  · intro q hq; simp [h.2 q hq]

@[simp] theorem restrict_smul (n : ℕ) (r : ℝ) (c : Cost P) :
    restrict n (r • c) = r • (restrict n c) := rfl

/-- Single arithmetic-axis cost. -/
def poi (i : ℕ) : P →ₗ[ℝ] Cost P where
  toFun d := (Finsupp.single i d, 0)
  map_add' _ _ := Prod.ext (Finsupp.single_add ..) (zero_add _).symm
  map_smul' _ _ := Prod.ext (Finsupp.smul_single ..).symm (smul_zero _).symm

/-- Single marker-axis cost. -/
def mark (P : Type) [AddCommGroup P] [Module ℝ P] (q : ℕ × ℕ) :
    (ℝ × ℝ) →ₗ[ℝ] Cost P where
  toFun a := (0, Finsupp.single q a)
  map_add' _ _ := Prod.ext (zero_add _).symm (Finsupp.single_add ..)
  map_smul' _ _ := Prod.ext (smul_zero _).symm (Finsupp.smul_single ..).symm

@[simp] theorem poi_fst (i : ℕ) (d : P) : (poi i d).1 = Finsupp.single i d := rfl
@[simp] theorem poi_snd (i : ℕ) (d : P) : (poi i d).2 = 0 := rfl
@[simp] theorem mark_fst (q : ℕ × ℕ) (a : ℝ × ℝ) : (mark P q a).1 = 0 := rfl
@[simp] theorem mark_snd (q : ℕ × ℕ) (a : ℝ × ℝ) :
    (mark P q a).2 = Finsupp.single q a := rfl

theorem supported_poi {i : ℕ} (hi : i < n) (d : P) : Supported n (poi i d) := by
  refine supported_iff.mpr ⟨fun j hj => ?_, fun _ _ => rfl⟩
  rw [poi_fst, Finsupp.single_apply, ite_eq_right]
  rintro rfl; exact hj hi

theorem supported_mark {q : ℕ × ℕ} (hq : q.1 < n ∧ q.2 < n) (a : ℝ × ℝ) :
    Supported n (mark P q a) := by
  refine supported_iff.mpr ⟨fun _ _ => rfl, fun t ht => ?_⟩
  rw [mark_snd, Finsupp.single_apply, ite_eq_right]
  rintro rfl; exact ht hq

variable [Lattice P]

@[simp] theorem poi_le_poi {i : ℕ} {d e : P} : poi i d ≤ poi i e ↔ d ≤ e :=
  ⟨fun h => Finsupp.single_le_single.mp h.1, fun h => ⟨Finsupp.single_le_single.mpr h, le_rfl⟩⟩

@[simp] theorem mark_le_mark {q : ℕ × ℕ} {a b : ℝ × ℝ} :
    mark P q a ≤ mark P q b ↔ a ≤ b :=
  ⟨fun h => Finsupp.single_le_single.mp h.2, fun h => ⟨le_rfl, Finsupp.single_le_single.mpr h⟩⟩

@[simp] theorem poi_nonneg {i : ℕ} {d : P} : 0 ≤ poi i d ↔ 0 ≤ d := by
  rw [← poi_le_poi (i := i) (d := 0) (e := d), map_zero]

@[simp] theorem mark_nonneg {q : ℕ × ℕ} {a : ℝ × ℝ} : 0 ≤ mark P q a ↔ 0 ≤ a := by
  rw [← mark_le_mark (P := P) (q := q) (a := 0), map_zero]

@[simp] theorem poi_inf (i : ℕ) (d e : P) : poi i (d ⊓ e) = poi i d ⊓ poi i e := by
  ext
  all_goals simp [Finsupp.single_apply]
  split <;> simp

@[simp] theorem mark_inf (q : ℕ × ℕ) (a b : ℝ × ℝ) :
    mark P q (a ⊓ b) = mark P q a ⊓ mark P q b := by
  apply cost_ext
  · intro; simp
  intro; simp [Finsupp.single_apply]
  split <;> simp

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
