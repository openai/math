module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Probe layouts

A batch reservoir with both many blocks and long blocks, for simultaneous
probe selection.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open Real (exp log)

variable {I : Batch}

/-- Every block is long. -/
def LongBlocks (π : I.Blocks) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, exp (log (n : ℕ) ^ 400) ≤
    Fintype.card {j // π.pick n j = π.pick n i}

/-- Many distinct blocks (counting selected picks). -/
def ManyBlocks (π : I.Blocks) : Prop :=
  ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ 200) ≤
    Fintype.card {i // i = π.pick n i}

variable {π : I.Blocks}

lemma LongBlocks.large (h : LongBlocks π) :
    ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ 400) ≤ Fintype.card (I n) :=
  h.mono fun n hn => (hn (I.first n)).trans
    (Nat.cast_le.mpr (Fintype.card_subtype_le _))

lemma ManyBlocks.large (h : ManyBlocks π) :
    ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ 200) ≤ Fintype.card (I n) :=
  h.mono fun _ hn => hn.trans (Nat.cast_le.mpr (Fintype.card_subtype_le _))

lemma longBlocks_oneBlock (I : Batch) :
    LongBlocks I.oneBlock ↔ ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ 400) ≤ Fintype.card (I n) := by
  refine ⟨LongBlocks.large, fun h => h.mono ?_⟩
  intro n hn i
  refine hn.trans (Nat.cast_le.mpr ?_)
  exact Fintype.card_le_of_injective (fun j => ⟨j,rfl⟩)
    (fun _ _ h => congrArg Subtype.val h)

private def depth (n : ℕ) := exp (log n ^ 500)

private lemma depth_qp : QP' depth := by
  have e (k : ℕ) : uf.cls (fun n : ℕ => exp (log n ^ k)) = (N.log ^ k).exp := rfl
  unfold depth QP'
  rw [e]
  growth [huge_N]

private lemma ceil_depth_qp : QP' (fun n => ⌈depth n⌉₊) := by
  have h : QP' (fun n => depth n + 1) := QP'.add depth_qp
    (show QP' (fun _ => 1) from qp_one)
  apply QP.of_abs_le h
  ultra with n
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (show 0 ≤ depth n from (Real.exp_pos _).le)).le

/-- A deep batch reservoir. -/
@[no_expose] def well : Batch where
  idx n := Fin ⌈depth n⌉₊
  first n := ⟨0, Nat.ceil_pos.mpr (Real.exp_pos _)⟩
  small := by
    simpa only [Fintype.card_fin] using ceil_depth_qp

lemma well_card (n : ℕ) : Fintype.card (well n) = ⌈exp (log n ^ 500)⌉₊ :=
  Fintype.card_fin _

lemma well_large (k : ℕ) (hk : k ≤ 500) :
    ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ k) ≤ Fintype.card (well n) := by
  have h : ∀ᶠ n in uf.f, 1 ≤ log (n : ℕ) := by
    change 1 ≤ N.log
    growth [huge_N]
  filter_upwards [h] with n hn
  rw [well_card]
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hn hk)).trans (Nat.le_ceil _)

lemma LongBlocks.rowsOf {J : Batch}
    (h : ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ 400) ≤ Fintype.card (J n)) :
    LongBlocks (I.rowsOf J) := by
  refine h.mono fun n hn i => hn.trans (Nat.cast_le.mpr ?_)
  exact Fintype.card_le_of_injective (fun j => ⟨(i.1, j), rfl⟩)
    (fun _ _ h => (Prod.mk.inj (congrArg Subtype.val h)).2)

lemma ManyBlocks.rowsOf {J : Batch}
    (h : ∀ᶠ n in uf.f, exp (log (n : ℕ) ^ 200) ≤ Fintype.card (I n)) :
    ManyBlocks (I.rowsOf J) := by
  refine h.mono fun n hn => hn.trans (Nat.cast_le.mpr ?_)
  exact Fintype.card_le_of_injective (fun i => ⟨(i, J.first n), rfl⟩)
    (fun _ _ h => (Prod.mk.inj (congrArg Subtype.val h)).1)

lemma LongBlocks.rowsOf_well (I : Batch) : LongBlocks (I.rowsOf well) :=
  .rowsOf (well_large 400 (by decide))

lemma ManyBlocks.well_rowsOf (J : Batch) : ManyBlocks (well.rowsOf J) :=
  .rowsOf (well_large 200 (by decide))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
