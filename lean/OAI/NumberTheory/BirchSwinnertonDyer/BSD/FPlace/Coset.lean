module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative

/-!
# Powers of Frobenius modulo inertia
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace

variable (K : Type) [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
variable (w : FPlace L)

/-- The inertia coset of the n-th power of arithmetic Frobenius. -/
def frobCoset (n : ℤ) : Set Gal(L/K) :=
  {g | (w.frobOver K ^ n)⁻¹ * g ∈ w.inertiaOver K}

variable {g h : Gal(L/K)} {n m : ℤ}

theorem mem_frobCoset :
    g ∈ w.frobCoset K n ↔ (w.frobOver K ^ n)⁻¹ * g ∈ w.inertiaOver K := Iff.rfl

theorem frob_mem_frobCoset (n : ℤ) : w.frobOver K ^ n ∈ w.frobCoset K n := by
  simp [mem_frobCoset]

@[simp] theorem frobCoset_zero : w.frobCoset K 0 = w.inertiaOver K := by
  ext; simp [mem_frobCoset]

theorem frobCoset_subset : w.frobCoset K n ⊆ w.decompOver K := by
  intro g hg
  have := (w.decompOver K).mul_mem ((w.decompOver K).zpow_mem (w.frobOver_mem K) n)
    (w.inertiaOver_le K ((w.mem_frobCoset K).1 hg))
  simpa using this

open scoped Pointwise in
omit [IsGalois K L] [NumberField K] in
theorem conj_inertiaOver (hg : g ∈ w.inertiaOver K) (hh : h ∈ w.decompOver K) :
    h * g * h⁻¹ ∈ w.inertiaOver K := by
  have hn : ((w.inertiaOver K).subgroupOf (w.decompOver K)).Normal := by
    change (w.asIdeal.inertia (MulAction.stabilizer Gal(L/K) w.asIdeal)).Normal
    infer_instance
  exact (Subgroup.normal_subgroupOf_iff (w.inertiaOver_le K)).mp hn g h hg hh

theorem mem_frobCoset_iff (hg : g ∈ w.frobCoset K n) :
    h ∈ w.frobCoset K n ↔ g⁻¹ * h ∈ w.inertiaOver K := by
  rw [mem_frobCoset, ← Subgroup.mul_mem_cancel_left
    (w.inertiaOver K) (y := g⁻¹ * h) ((w.mem_frobCoset K).1 hg)]
  simp [mul_assoc]

theorem mul_mem_frobCoset (hg : g ∈ w.frobCoset K n) (hh : h ∈ w.frobCoset K m) :
    g*h ∈ w.frobCoset K (n+m) := by
  rw [mem_frobCoset] at *
  rw [zpow_add, mul_inv_rev]
  have hf := (w.decompOver K).inv_mem ((w.decompOver K).zpow_mem (w.frobOver_mem K) m)
  simpa only [inv_inv, mul_assoc, mul_inv_cancel_left] using
    (w.inertiaOver K).mul_mem (w.conj_inertiaOver K hg hf) hh

theorem inv_mem_frobCoset (hg : g ∈ w.frobCoset K n) :
    g⁻¹ ∈ w.frobCoset K (-n) := by
  have hz := w.frobCoset_subset K hg
  rw [mem_frobCoset] at *
  rw [zpow_neg, inv_inv]
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using
    w.conj_inertiaOver K ((w.inertiaOver K).inv_mem hg) hz

@[simp] theorem inv_mem_frobCoset_iff :
    g⁻¹ ∈ w.frobCoset K n ↔ g ∈ w.frobCoset K (-n) :=
  ⟨fun h => by simpa using w.inv_mem_frobCoset K h,
   fun h => by simpa using w.inv_mem_frobCoset K h⟩

theorem zpow_mem_frobCoset (hg : g ∈ w.frobCoset K n) (m : ℤ) :
    g ^ m ∈ w.frobCoset K (n * m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add, zpow_one, mul_add, mul_one]
    exact w.mul_mem_frobCoset K ih hg
  | pred i ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg _ 1, zpow_one, mul_add, mul_neg _ 1, mul_one]
    exact w.mul_mem_frobCoset K ih (w.inv_mem_frobCoset K hg)

theorem card_frobCoset : Nat.card (w.frobCoset K n) = Nat.card (w.inertiaOver K) := by
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft (w.frobOver K ^ n)⁻¹)
    (fun _ => w.mem_frobCoset K))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace
