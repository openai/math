module

public import OAI.NumberTheory.Langlands.FuelChainDefs
public import OAI.NumberTheory.Langlands.FuelAlgebra

/-!
Chain readouts and bonuses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlagChain

variable {L : Type*} [CompleteLattice L] {n : ℕ}
variable (C : FlagChain L n) (d e : L → ℝ) (s t : Fin n → ℝ)

def jump (s : Fin n → ℝ) (k : Fin (n+1)) : ℝ :=
  (Fin.cons 0 s : Fin (n+1) → ℝ) k - (Fin.snoc s 0 : Fin (n+1) → ℝ) k

theorem jump_nonneg {s : Fin n → ℝ} (hs : Antitone s)
    {k : Fin (n+1)} (h : k ≠ 0) (h' : k ≠ Fin.last n) :
    0 ≤ jump s k := by
  obtain ⟨i, hi⟩ : ∃ i, k = Fin.succ i := by
    cases k using Fin.cases
    · contradiction
    · exact ⟨_, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = Fin.castSucc j := by
    cases k using Fin.lastCases
    · contradiction
    · exact ⟨_, rfl⟩
  rw [jump, Fin.snoc_castSucc, hi, Fin.cons_succ]
  exact sub_nonneg.mpr (hs (le_of_lt (show i.succ ≤ j.castSucc from hi.ge)))

theorem readout_jump :
    C.readout d s = ∑ k, jump s k * d (C.cut k) := by
  simp_rw [readout, mul_sub, jump, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · conv_rhs => rw [Fin.sum_univ_succ]
    simp [hi]
  · conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [lo]

theorem readout_mono {d e : L → ℝ} {s} (hs : Antitone s)
    (hb : d ⊥ = e ⊥) (ht : d ⊤ = e ⊤)
    (hle : ∀ k, d (C.cut k) ≤ e (C.cut k)) :
    C.readout d s ≤ C.readout e s := by
  rw [readout_jump, readout_jump]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : k = 0
  · rw [h, cut_zero, hb]
  by_cases h' : k = Fin.last n
  · rw [h', cut_last, ht]
  exact mul_le_mul_of_nonneg_left (hle _) (jump_nonneg hs h h')

theorem add_readout :
    C.readout (fun x => d x + e x) s = C.readout d s + C.readout e s := by
  simp_rw [readout_jump, mul_add, Finset.sum_add_distrib]

theorem mul_readout (a : ℝ) :
    C.readout (fun x => a * d x) s = a * C.readout d s := by
  simp_rw [readout_jump, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem readout_add :
    C.readout d (fun i => s i + t i) = C.readout d s + C.readout d t := by
  simp_rw [readout, add_mul, Finset.sum_add_distrib]

theorem readout_mul (a : ℝ) :
    C.readout d (fun i => a * s i) = a * C.readout d s := by
  simp_rw [readout, mul_assoc, Finset.mul_sum]

theorem readout_const (a : ℝ) :
    C.readout d (fun _ => a) = a * (d ⊤ - d ⊥) := by
  rw [readout, ← Finset.mul_sum, sum_sub]

variable [Ranked L]

theorem bonus_eq_sum (x : L) :
    C.bonus s x = ∑ i, s i * rk (RankIcc.cut (C.le i) x) := by
  simp_rw [bonus, readout, rk_cut_cell]

theorem bonus_top : C.bonus s ⊤ = C.readout rk s := by simp [bonus]

@[simp] theorem bonus_bot : C.bonus s ⊥ = 0 := by simp [bonus, readout]

theorem bonus_supermod {s} (hs : Antitone s) (x y : L) :
    C.bonus s x + C.bonus s y ≤ C.bonus s (x ⊔ y) + C.bonus s (x ⊓ y) := by
  unfold bonus
  rw [← add_readout, ← add_readout]
  refine C.readout_mono hs (by simp) (by simp [rk_sup_add_rk_inf]) fun k => ?_
  let a := C.cut k
  rw [← rk_sup_add_rk_inf]
  refine add_le_add (rk_mono (sup_le (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_right))) ?_
  rw [inf_inf_inf_comm x a, inf_idem]

theorem bonus_slice (i) (x : C.Cell i) :
    C.bonus s x.val - C.bonus s (C.lo i) = s i * rk x := by
  rw [bonus, bonus, readout, readout, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [inf_eq_left.mpr x.upper, inf_eq_right.mpr x.lower,
      inf_eq_left.mpr (C.le i), inf_idem, RankIcc.rk_eq]
    ring
  · intro j _ h
    rcases lt_or_gt_of_ne h with h|h
    · have e := C.hi_le_lo h
      rw [inf_eq_right.mpr (e.trans x.lower),
        inf_eq_right.mpr ((C.le j).trans (e.trans x.lower)),
        inf_eq_right.mpr e, inf_eq_right.mpr ((C.le j).trans e), sub_self]
    · have e := C.hi_le_lo h
      rw [inf_eq_left.mpr ((x.upper.trans e).trans (C.le j)),
        inf_eq_left.mpr (x.upper.trans e),
        inf_eq_left.mpr (((C.le i).trans e).trans (C.le j)),
        inf_eq_left.mpr ((C.le i).trans e)]
      ring
  · simp

theorem bonus_hi_sub (i) :
    C.bonus s (C.hi i) - C.bonus s (C.lo i) = s i * C.mass i :=
  C.bonus_slice s i ⊤

theorem readout_bonus :
    C.readout (C.bonus s) s = C.normSq s := by
  simp_rw [readout, bonus_hi_sub, normSq, pow_two, mul_assoc]

theorem bonus_mul (a : ℝ) (x : L) :
    C.bonus (fun i => a * s i) x = a * C.bonus s x := C.readout_mul ..

theorem normSq_nonneg : 0 ≤ C.normSq s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (C.mass_nonneg _)

theorem normSq_mul (a : ℝ) :
    C.normSq (fun i => a * s i) = a ^ 2 * C.normSq s := by
  simp_rw [normSq, mul_pow, mul_assoc, Finset.mul_sum]

variable [CutOK L] {p : L → Prop}

theorem bonus_le {s} {b} (hb : ∀ i, s i ≤ b) (x : L) :
    C.bonus s x ≤ b * rk x := by
  rw [bonus_eq_sum, ← C.sum_rk_cut x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (rk_nonneg _)

theorem isRaw_bonus (hb : p ⊥) (ht : p ⊤) : IsRaw p (C.bonus s) where
  bot := hb
  top := ht
  zero := C.bonus_bot _
  bounded := by
    obtain ⟨b, hb⟩ := (Set.finite_range s).bddAbove
    exact ⟨|b| * rk (⊤ : L), fun x _ =>
      (C.bonus_le (fun i => (hb (Set.mem_range_self i)).trans (le_abs_self b)) x).trans
        (mul_le_mul_of_nonneg_left (rk_mono le_top) (abs_nonneg b))⟩

variable {d}

theorem isRaw_add_bonus (h : IsRaw p d) :
    IsRaw p (fun x => d x + C.bonus s x) :=
  h.add (C.isRaw_bonus s h.bot h.top)

theorem goodRaw_bonus {s} (hs : Antitone s) (h : GoodRaw p d) :
    GoodRaw p (C.bonus s) where
  toIsRaw := C.isRaw_bonus s h.bot h.top
  sup := h.sup
  inf := h.inf
  supermod _ _ := C.bonus_supermod hs _ _

theorem goodRaw_add_bonus {s} (hs : Antitone s) (h : GoodRaw p d) :
    GoodRaw p (fun x => d x + C.bonus s x) :=
  h.add (C.goodRaw_bonus hs h)

end OAI.NumberTheory.Langlands.FlagChain
