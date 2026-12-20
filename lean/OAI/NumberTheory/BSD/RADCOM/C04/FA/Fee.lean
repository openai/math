module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Bay

/-! # Costs in the second-side lattice -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Bay

open scoped ENNReal

variable {B : Bay} {x y : B.L}

lemma fin_inf (hx : B.cost x ≠ ⊤) (hy : B.cost y ≠ ⊤) : B.cost (x ⊓ y) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
    (le_self_add.trans (B.good.submod ..))

lemma fin_sup (hx : B.cost x ≠ ⊤) (hy : B.cost y ≠ ⊤) : B.cost (x ⊔ y) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
    (le_add_self.trans (B.good.submod ..))

lemma fee_submod (hx : B.cost x ≠ ⊤) (hy : B.cost y ≠ ⊤) :
    B.fee (x ⊓ y) + B.fee (x ⊔ y) ≤ B.fee x + B.fee y := by
  unfold fee
  rw [← ENNReal.toReal_add (fin_inf hx hy) (fin_sup hx hy), ← ENNReal.toReal_add hx hy]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩) (B.good.submod ..)

lemma fee_eq_zero (hx : B.cost x = 0) : B.fee x = 0 := by simp [fee, hx]

lemma fee_inf (hx : B.cost x ≠ ⊤) (hy : B.cost y ≠ ⊤) :
    B.fee (x ⊓ y) ≤ B.fee x + B.fee y :=
  (le_add_of_nonneg_right (B.fee_nonneg _)).trans (fee_submod hx hy)

lemma fee_sup (hx : B.cost x ≠ ⊤) (hy : B.cost y ≠ ⊤) :
    B.fee (x ⊔ y) ≤ B.fee x + B.fee y :=
  (le_add_of_nonneg_left (B.fee_nonneg _)).trans (fee_submod hx hy)

lemma fin_finset_sup {ι : Type*} (s : Finset ι) {x : ι → B.L}
    (hx : ∀ i ∈ s, B.cost (x i) ≠ ⊤) : B.cost (s.sup x) ≠ ⊤ :=
  Finset.sup_induction (p := fun y => B.cost y ≠ ⊤)
    (by simp [B.good.bot]) (fun _ h _ h' => fin_sup h h') hx

lemma fee_finset_sup {ι : Type*} (s : Finset ι) {x : ι → B.L}
    (hx : ∀ i ∈ s, B.cost (x i) ≠ ⊤) : B.fee (s.sup x) ≤ ∑ i ∈ s, B.fee (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fee_eq_zero B.good.bot]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at hx
    exact (fee_sup hx.1 (fin_finset_sup s hx.2)).trans (add_le_add le_rfl (ih hx.2))

lemma fin_iSup {ι : Sort*} [Finite ι] {x : ι → B.L}
    (hx : ∀ i, B.cost (x i) ≠ ⊤) : B.cost (⨆ i, x i) ≠ ⊤ := by
  rw [← iSup_plift_down]
  cases nonempty_fintype (PLift ι)
  rw [← Finset.sup_univ_eq_iSup]
  exact fin_finset_sup _ (fun _ _ => hx _)

lemma fee_iSup {ι : Type*} [Fintype ι] {x : ι → B.L}
    (hx : ∀ i, B.cost (x i) ≠ ⊤) : B.fee (⨆ i, x i) ≤ ∑ i, B.fee (x i) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact fee_finset_sup _ (fun i _ => hx i)

variable {b : B.L}

lemma over_of_free (h : b ≤ x) (hx : B.cost x = 0) : B.Over b x :=
  ⟨h, by simp [hx]⟩

lemma Over.sup (hx : B.Over b x) (hy : B.Over b y) : B.Over b (x ⊔ y) :=
  ⟨le_sup_of_le_left hx.le, fin_sup hx.fin hy.fin⟩

lemma Over.inf (hx : B.Over b x) (hy : B.Over b y) : B.Over b (x ⊓ y) :=
  ⟨le_inf hx.le hy.le, fin_inf hx.fin hy.fin⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Bay
