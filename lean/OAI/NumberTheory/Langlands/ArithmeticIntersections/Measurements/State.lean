module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# States and costs

A state is a probe which can be duplicated or deleted freely, and is
trivial on each individual label. Records and tests will be states.
States form a complete lattice: the binary join is multiplication;
the increasing supremum is that of underlying probes.

We also formalize the directed cost of going from one probe (or state)
to another. The cost is zero exactly for reverse order.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped ENNReal

variable {D : ProbeData} {L M N : Type} [Finite L] [Finite M] [Finite N]
variable {ι : Sort*}

namespace Probe

/-- Nonnegative robust cost to go **from** `x` **to** `y`. -/
def gap (x y : Probe D L) : ℝ≥0∞ := sInf {c | y ≤ x.shift c}

variable {x x' y y' : Probe D L} {c : ℝ≥0∞}

theorem gap_le (h : y ≤ x.shift c) : gap x y ≤ c := sInf_le h

theorem gap_le_iff (hc : c ≠ ∞) : gap x y ≤ c ↔ y ≤ x.shift c := by
  refine ⟨fun h => le_of_le_shift fun ε hε => ?_, gap_le⟩
  have h' : gap x y < c + ENNReal.ofReal ε :=
    h.trans_lt (ENNReal.lt_add_right hc (ENNReal.ofReal_pos.mpr hε).ne')
  obtain ⟨a, ha, ha'⟩ := sInf_lt_iff.mp h'
  rw [shift_shift]
  refine le_trans ha (shift_mono le_rfl ?_)
  simpa only [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hε.le] using
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr ha'.le

theorem gap_bound (h : gap x y ≠ ∞) : y ≤ x.shift (gap x y) :=
  (gap_le_iff h).mp le_rfl

theorem gap_le_ofReal {c : ℝ} (h : y ≤ x.shift c) : gap x y ≤ ENNReal.ofReal c :=
  gap_le (h.trans (shift_mono le_rfl
    (by rw [EReal.coe_ennreal_ofReal]; gcongr; exact le_max_left ..)))

theorem gap_le_ofReal_iff {c : ℝ} (hc : 0 ≤ c) :
    gap x y ≤ ENNReal.ofReal c ↔ y ≤ x.shift c := by
  rw [gap_le_iff ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, max_eq_left hc]

@[simp]
theorem gap_eq_zero : gap x y = 0 ↔ y ≤ x := by
  rw [← nonpos_iff_eq_zero, gap_le_iff (by simp), EReal.coe_ennreal_zero, shift_zero]

@[simp] theorem gap_self (x : Probe D L) : gap x x = 0 := gap_eq_zero.mpr le_rfl

theorem gap_mono (hx : x ≤ x') (hy : y ≤ y') : gap x' y ≤ gap x y' := by
  by_cases h : gap x y' = ∞
  · rw [h]; exact le_top
  exact gap_le (hy.trans ((gap_bound h).trans (shift_mono hx le_rfl)))

theorem gap_triangle (x y z : Probe D L) : gap x z ≤ gap x y + gap y z := by
  by_cases h : gap x y + gap y z = ∞
  · rw [h]; exact le_top
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp h
  apply gap_le
  rw [EReal.coe_ennreal_add, add_comm]
  exact le_shift_trans (gap_bound h₂) (gap_bound h₁)

theorem gap_mul (x y x' y' : Probe D L) :
    gap (x * x') (y * y') ≤ gap x y + gap x' y' := by
  by_cases h : gap x y + gap x' y' = ∞
  · rw [h]; exact le_top
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp h
  apply gap_le
  rw [EReal.coe_ennreal_add]
  exact le_shift_mul (gap_bound h₁) (gap_bound h₂)

theorem gap_pull (f : L → M) (x y : Probe D M) :
    gap (pull f x) (pull f y) ≤ gap x y := by
  by_cases h : gap x y = ∞
  · rw [h]; exact le_top
  apply gap_le
  simpa using pull_mono f (gap_bound h)

theorem gap_push (f : L → M) (x y : Probe D L) :
    gap (push f x) (push f y) ≤ gap x y := by
  by_cases h : gap x y = ∞
  · rw [h]; exact le_top
  apply gap_le
  simpa using push_mono f (gap_bound h)

theorem gap_iSup (x : Probe D L) (y : ι → Probe D L) :
    gap x (⨆ i, y i) = ⨆ i, gap x (y i) := by
  apply eq_of_forall_ge_iff
  intro c
  obtain rfl | hc := eq_or_ne c ∞
  · simp
  simp [iSup_le_iff, gap_le_iff hc]

end Probe

/-- A probe that is idempotent, dominates `1`, and trivial on each label.
The lattice join of states is probe multiplication. -/
structure State (D : ProbeData) (L : Type) [Finite L] where
  val : Probe D L
  one_le : 1 ≤ val
  mul_self : val * val = val
  point (l : L) : val.point l = 0

namespace State

instance : Coe (State D L) (Probe D L) := ⟨val⟩

variable {x y : State D L}

@[ext]
theorem ext (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

attribute [simp] point mul_self

/-- Build state if the probe squares down and singleton prices are not `⊤`. -/
@[expose]
def mk' (v : Probe D L) (one : 1 ≤ v) (mul : v * v ≤ v)
    (point : ∀ l, v.point l ≠ ⊤) : State D L where
  val := v
  one_le := one
  mul_self := le_antisymm mul ((one_mul v).symm.le.trans (by gcongr))
  point l := by
    have h : 0 ≤ v.point l := by simpa using Probe.point_mono one l
    have h' := Probe.point_mono mul l
    rw [Probe.point_mul] at h'
    refine le_antisymm ?_ h
    rw [← EReal.sub_self (point l) (by simp [ne_bot_of_le_ne_bot (by simp) h]),
        EReal.le_sub_iff_add_le (.inl (ne_bot_of_le_ne_bot (by simp) h)) (.inl (point l))]
    exact h'

instance : PartialOrder (State D L) :=
  .lift val fun _ _ => ext

@[gcongr]
theorem val_mono (h : x ≤ y) : x.val ≤ y.val := h

@[simp] theorem val_le : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

instance : OrderBot (State D L) where
  bot := ⟨1, le_rfl, one_mul _, Probe.point_one⟩
  bot_le := one_le

@[simp] theorem val_bot : (⊥ : State D L).val = 1 := rfl

instance : SemilatticeSup (State D L) where
  sup x y := {
    val := x.val * y.val
    one_le := by simpa using mul_le_mul' x.one_le y.one_le
    mul_self := by rw [mul_mul_mul_comm, mul_self, mul_self]
    point := by simp
  }
  le_sup_left x y := show x.val ≤ x.val * y.val from
    (mul_one x.val).symm.le.trans (by gcongr; exact y.one_le)
  le_sup_right x y := show y.val ≤ x.val * y.val from
    (one_mul y.val).symm.le.trans (by gcongr; exact x.one_le)
  sup_le x y z hx hy := show x.val * y.val ≤ z.val from
    (mul_le_mul' (val_mono hx) (val_mono hy)).trans z.mul_self.le

@[simp] theorem val_sup (x y : State D L) : (x ⊔ y).val = x.val * y.val := rfl

private def ofDirected [Nonempty ι] (s : ι → State D L) (h : Directed (· ≤ ·) s) :
    State D L :=
  mk' (⨆ i, (s i).val)
    (le_iSup_of_le (Classical.ofNonempty : ι) (one_le _))
    (by
      rw [Probe.iSup_mul]
      refine iSup_le fun i => ?_
      rw [Probe.mul_iSup]
      refine iSup_le fun j => ?_
      obtain ⟨k, hi, hj⟩ := h i j
      exact le_iSup_of_le k ((mul_le_mul' (val_mono hi) (val_mono hj)).trans (mul_self _).le))
    (by simp)

private theorem dir_finset {I : Type*} (s : I → State D L) :
    Directed (· ≤ ·) fun t : Finset I => t.sup s := by
  classical
  exact fun t u => ⟨t ∪ u, Finset.sup_mono Finset.subset_union_left,
    Finset.sup_mono Finset.subset_union_right⟩

@[no_expose]
instance : SupSet (State D L) where
  sSup s := ofDirected _ (dir_finset (fun x : s => x.val))

private theorem isLUB (s : Set (State D L)) : IsLUB s (sSup s) := by
  constructor
  · intro x hx
    change x.val ≤ ⨆ t : Finset s, (t.sup Subtype.val).val
    exact le_iSup_of_le {⟨x, hx⟩} (by simp)
  · intro y hy
    change (⨆ t : Finset s, (t.sup Subtype.val).val) ≤ y.val
    exact iSup_le fun _ => val_mono (Finset.sup_le fun x _ => hy x.property)

instance : CompleteLattice (State D L) where
  __ := instSemilatticeSup
  __ := instOrderBot
  __ := completeLatticeOfSup _ (by exact isLUB)

theorem val_iSup_of_directed [Nonempty ι] (s : ι → State D L)
    (h : Directed (· ≤ ·) s) :
    (⨆ i, s i).val = ⨆ i, (s i).val :=
  le_antisymm
    (show (⨆ i, s i) ≤ ofDirected s h from iSup_le fun i =>
      show (s i).val ≤ ⨆ j, (s j).val from le_iSup (fun j => (s j).val) i)
    (iSup_le fun i => val_mono (le_iSup s i))

theorem val_iSup {I : Type*} (s : I → State D L) :
    (⨆ i, s i).val = ⨆ t : Finset I, (t.sup s).val := by
  have h : (⨆ i, s i) = ⨆ t : Finset I, t.sup s :=
    le_antisymm (iSup_le fun i => le_iSup_of_le {i} (by simp))
      (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup s i)
  rw [h, val_iSup_of_directed _ (dir_finset s)]

/-- Pullback of states. -/
@[expose]
def pull (f : L → M) (x : State D M) : State D L where
  val := Probe.pull f x
  one_le := by simpa using Probe.pull_mono f x.one_le
  mul_self := by rw [← Probe.pull_mul, mul_self]
  point := by simp

@[simp]
theorem val_pull (f : L → M) (x : State D M) :
    (pull f x).val = Probe.pull f x := rfl

@[gcongr]
theorem pull_mono (f : L → M) {x y : State D M} (h : x ≤ y) : pull f x ≤ pull f y :=
  Probe.pull_mono _ h

@[simp] theorem pull_id (x : State D L) : pull id x = x := ext (Probe.pull_id x.val)

theorem pull_comp (f : L → M) (g : M → N) (x : State D N) :
    pull (g ∘ f) x = pull f (pull g x) :=
  ext (Probe.pull_comp ..)

@[simp] theorem pull_bot (f : L → M) : pull f (⊥ : State D M) = ⊥ := ext (Probe.pull_one f)

@[simp] theorem pull_sup (f : L → M) (x y : State D M) :
    pull f (x ⊔ y) = pull f x ⊔ pull f y := ext (Probe.pull_mul ..)

theorem pull_const (x : State D M) (m) : pull (fun _ : L => m) x = ⊥ :=
  ext (by rw [val_pull, Probe.pull_const, point, Probe.scalar_zero, val_bot])

@[simp] theorem pull_finset {I : Type*} (f : L → M) (s : I → State D M) (t : Finset I) :
    pull f (t.sup s) = t.sup (fun i => pull f (s i)) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, pull_sup, ih]

private theorem pull_iSup' {I : Type*} (f : L → M) (s : I → State D M) :
    pull f (⨆ i, s i) = ⨆ i, pull f (s i) :=
  ext (by
    rw [val_pull, val_iSup, val_iSup, Probe.pull_iSup]
    exact iSup_congr fun t => congrArg val (pull_finset f s t))

@[simp]
theorem pull_iSup (f : L → M) (s : ι → State D M) :
    pull f (⨆ i, s i) = ⨆ i, pull f (s i) := by
  rw [iSup, sSup_eq_iSup', pull_iSup']
  rw [iSup_subtype, iSup_range]

instance [Subsingleton L] : Subsingleton (State D L) where
  allEq a b := by
    cases isEmpty_or_nonempty L with
    | inl h => exact ext (Subsingleton.elim ..)
    | inr h =>
      obtain ⟨l⟩ := h
      have eq (s : State D L) : s = ⊥ := by
        simpa only [show (fun _ : L => l) = id from Subsingleton.elim .., pull_id]
          using pull_const (L := L) s l
      exact (eq _).trans (eq _).symm

/-- Directed state cost. -/
@[expose]
def gap (x y : State D L) : ℝ≥0∞ := x.val.gap y.val

theorem gap_le {c : ℝ≥0∞} (h : y.val ≤ x.val.shift c) : gap x y ≤ c :=
  Probe.gap_le h

theorem gap_le_iff {c : ℝ≥0∞} (hc : c ≠ ∞) :
    gap x y ≤ c ↔ y.val ≤ x.val.shift c :=
  Probe.gap_le_iff hc

@[simp]
theorem gap_eq_zero : gap x y = 0 ↔ y ≤ x := Probe.gap_eq_zero

@[simp] theorem gap_self (x : State D L) : gap x x = 0 := Probe.gap_self _

theorem gap_mono {x' y' : State D L} (hx : x ≤ x') (hy : y ≤ y') :
    gap x' y ≤ gap x y' :=
  Probe.gap_mono hx hy

theorem gap_triangle (x y z : State D L) : gap x z ≤ gap x y + gap y z :=
  Probe.gap_triangle ..

theorem gap_pull (f : L → M) (x y : State D M) :
    gap (pull f x) (pull f y) ≤ gap x y :=
  Probe.gap_pull ..

theorem gap_sup_le (x y x' y' : State D L) :
    gap (x ⊔ x') (y ⊔ y') ≤ gap x y + gap x' y' :=
  Probe.gap_mul ..

@[simp] theorem gap_sup (x y : State D L) : gap x (x ⊔ y) = gap x y :=
  le_antisymm (by simpa using gap_sup_le x x x y) (gap_mono le_rfl le_sup_right)

@[simp] theorem gap_sup' (x y : State D L) : gap x (y ⊔ x) = gap x y := by
  rw [sup_comm, gap_sup]

/-- Incremental cost bound. -/
theorem gap_sup_increment (x y z : State D L) :
    gap x (y ⊔ z) ≤ gap x y + gap (x ⊔ y) z := by
  calc gap x (y ⊔ z)
    _ = gap x ((x ⊔ y) ⊔ z) := by rw [sup_assoc, gap_sup]
    _ ≤ _ := by simpa using gap_triangle x (x ⊔ y) ((x ⊔ y) ⊔ z)

theorem gap_iSup_of_directed [Nonempty ι] (x : State D L) (s : ι → State D L)
    (h : Directed (· ≤ ·) s) :
    gap x (⨆ i, s i) = ⨆ i, gap x (s i) := by
  simp only [gap, val_iSup_of_directed s h, Probe.gap_iSup]

theorem gap_iSup {I : Type*} (x : State D L) (s : I → State D L) :
    gap x (⨆ i, s i) = ⨆ t : Finset I, gap x (t.sup s) := by
  simp only [gap, val_iSup, Probe.gap_iSup]

end State

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
