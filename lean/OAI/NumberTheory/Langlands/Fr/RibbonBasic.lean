module

public import OAI.NumberTheory.Langlands.Fr.Ribbon
public import OAI.NumberTheory.Langlands.Fr.Span

/-!
Decks and lags are the untruncated sum ingredients of melted modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

section Deck

variable [Fintype ι] [DecidableEq ι] {x y : Fr p ι} {M : Submodule (AinfC p) (ι → FrameC p)}

lemma span_eq (d : ℝ) (x : Fr p ι) :
    span d x = deck x ⊔ deep p ι d := rfl

lemma deck_le_span {d : ℝ} : deck x ≤ span d x := le_sup_left

lemma subAt_of_deck_le (h : deck x ≤ deck y) (d : ℝ) : SubAt d x y :=
  span_le.mp (sup_le_sup h le_rfl)

lemma mem_deck {z : ι → R} :
    z ∈ deck x ↔ ∀ i, ((x⁻¹).val *ᵥ z) i ∈ (algebraMap A R).range := by
  constructor
  · rintro ⟨a, rfl⟩ i
    rw [cols_apply, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose a ha using h
    refine ⟨a, ?_⟩
    have e : algebraMap A R ∘ a = (x⁻¹).val *ᵥ z := funext ha
    rw [cols_apply, e, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

lemma col_mem_deck (x : Fr p ι) (i : ι) : x.val.col i ∈ deck x :=
  ⟨_, cols_single _ _⟩

lemma deck_le : deck x ≤ M ↔ ∀ i, x.val.col i ∈ M := by
  refine ⟨fun h i => h (col_mem_deck ..), ?_⟩
  rintro h _ ⟨a, rfl⟩
  have e : ∑ i, a i • Pi.single i (1 : A) = a := by
    simpa using (Pi.basisFun A ι).sum_repr a
  rw [← e, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, cols_single]
  exact M.smul_mem _ (h i)

lemma deck_le_deck_iff :
    deck x ≤ deck y ↔ ∀ i j, (y⁻¹ * x).val i j ∈ (algebraMap A R).range :=
  deck_le.trans ((forall_congr' fun _ => mem_deck).trans forall_comm)

lemma deck_le_deck_iff' :
    deck x ≤ deck y ↔ ∃ m : Matrix ι ι A, x.val = y.val * m.map (algebraMap A R) := by
  rw [deck_le_deck_iff]
  constructor
  · intro h
    choose m hm using h
    have e : (of m).map (algebraMap A R) = (y⁻¹ * x).val := Matrix.ext hm
    exact ⟨_, by rw [e, ← Units.val_mul, mul_inv_cancel_left]⟩
  · rintro ⟨m, e⟩ i j
    rw [Units.val_mul, e, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
    exact ⟨_, rfl⟩

/-- Column line. -/
def thread (x : Fr p ι) (i : ι) : Mod := Submodule.span A {x.val.col i}

lemma thread_le {i : ι} : thread x i ≤ M ↔ x.val.col i ∈ M :=
  Submodule.span_singleton_le_iff_mem ..

lemma thread_le_deck (i : ι) : thread x i ≤ deck x :=
  thread_le.mpr (col_mem_deck ..)

lemma iSup_thread (x : Fr p ι) : ⨆ i, thread x i = deck x :=
  eq_of_forall_ge_iff fun _ => by simp only [iSup_le_iff, thread_le, deck_le]

end Deck

section Lag

variable {M N : Submodule (AinfC p) (ι → FrameC p)} {d e : ℝ} {q : ℚ}

open scoped Pointwise

lemma bracket_le_lag (h : d ≤ q * logP p) :
    boxBracket p q • M ≤ lag d M := le_iSup₂_of_le q h le_rfl

lemma lag_le : lag d M ≤ N ↔ ∀ q : ℚ, d ≤ q * logP p → boxBracket p q • M ≤ N :=
  iSup₂_le_iff

lemma lag_mono (h : M ≤ N) : lag d M ≤ lag d N :=
  lag_le.mpr fun _ hq => le_trans (Submodule.map_mono h) (bracket_le_lag hq)

lemma lag_anti (h : d ≤ e) : lag e M ≤ lag d M :=
  lag_le.mpr fun _ hq => bracket_le_lag (h.trans hq)

lemma lag_le_self : lag d M ≤ M := by
  refine lag_le.mpr fun q _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact M.smul_mem _ hx

lemma lag_nonpos (h : d ≤ 0) : lag d M = M := by
  refine le_antisymm lag_le_self ?_
  simpa using (bracket_le_lag (M := M) (d := d) (q := 0) (by simpa))

@[simp] lemma lag_zero (M : Mod) : lag 0 M = M := lag_nonpos le_rfl

lemma lag_sup (d : ℝ) (M N : Mod) : lag d (M ⊔ N) = lag d M ⊔ lag d N := by
  refine le_antisymm (lag_le.mpr fun q h => ?_)
    (sup_le (lag_mono le_sup_left) (lag_mono le_sup_right))
  rw [Submodule.smul_sup']
  exact sup_le_sup (bracket_le_lag h) (bracket_le_lag h)

lemma lag_iSup {κ : Sort*} (d : ℝ) (f : κ → Mod) : lag d (⨆ i, f i) = ⨆ i, lag d (f i) := by
  refine le_antisymm (lag_le.mpr fun q h => ?_) (iSup_le fun i => lag_mono (le_iSup f i))
  rw [Submodule.smul_iSup']
  exact iSup_mono fun i => bracket_le_lag h

lemma lag_q (q : ℚ) (M : Mod) : lag (q * logP p) M = boxBracket p q • M := by
  refine le_antisymm (lag_le.mpr fun s h => ?_) (bracket_le_lag le_rfl)
  obtain ⟨x, hx⟩ := boxBracket_dvd p (Rat.cast_le.mp ((mul_le_mul_iff_left₀ (logP_pos p)).mp h))
  rw [hx, mul_smul]
  refine Submodule.map_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact M.smul_mem _ hy

private lemma q_nonneg (h : 0 ≤ q * logP p) : 0 ≤ q :=
  Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left h (logP_pos p))

lemma lag_add_q (hd : 0 ≤ d) (hq : 0 ≤ q) (M : Mod) :
    lag (d + q * logP p) M = boxBracket p q • lag d M := by
  apply le_antisymm
  · refine lag_le.mpr fun s h => ?_
    have hs : d ≤ ((s - q : ℚ) : ℝ) * logP p := by
      rwa [Rat.cast_sub, sub_mul, le_sub_iff_add_le]
    rw [← add_sub_cancel q s, boxBracket_add p hq (q_nonneg (hd.trans hs)), mul_smul]
    exact Submodule.map_mono (bracket_le_lag hs)
  · unfold lag
    rw [Submodule.smul_iSup']
    refine iSup_le fun s => ?_
    rw [Submodule.smul_iSup']
    refine iSup_le fun h => ?_
    rw [← mul_smul, ← boxBracket_add p hq (q_nonneg (hd.trans h))]
    exact bracket_le_lag (by rw [Rat.cast_add, add_mul, add_comm]; exact add_le_add le_rfl h)

lemma lag_lag_le (d e : ℝ) (M : Mod) : lag d (lag e M) ≤ lag (d + e) M := by
  rcases le_total d 0 with hd | hd
  · exact lag_le_self.trans (lag_anti (add_le_of_nonpos_left hd))
  rcases le_total e 0 with he | he
  · rw [lag_nonpos he]
    exact lag_anti (add_le_of_nonpos_right he)
  refine lag_le.mpr fun q h => ?_
  rw [← lag_add_q he (q_nonneg (hd.trans h)), add_comm d]
  exact lag_anti (add_le_add le_rfl h)

lemma box_in_ideal (h : d ≤ q * logP p) :
    algebraMap A R (boxBracket p q) ∈ ideal p d := by
  rw [ideal, Witt.Frame.algebraMap_mem_ideal, boxBracket_eq, Witt.teichmuller_mem_bracket]
  change ‖Tilt.scale p (max q 0)‖ ≤ _
  rw [Tilt.norm_scale]
  exact (pRad_strictAnti p).antitone (((div_le_iff₀ (logP_pos p)).mpr h).trans
    (Rat.cast_le.mpr (le_max_left ..)))

lemma lag_le_deep : lag d M ≤ deep p ι d := by
  refine lag_le.mpr fun q h => ?_
  rintro _ ⟨x, _, rfl⟩
  change boxBracket p q • x ∈ deep p ι _
  rw [mem_deep]
  intro i
  rw [Pi.smul_apply, Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (box_in_ideal h)

lemma lag_deep_le (d e : ℝ) :
    lag d (deep p ι e) ≤ deep p ι (d + e) := by
  refine lag_le.mpr fun q h => ?_
  rintro _ ⟨x, hx, rfl⟩
  change boxBracket p q • x ∈ deep p ι _
  rw [mem_deep]
  intro i
  rw [Pi.smul_apply, Algebra.smul_def, ideal, add_div]
  exact Witt.Frame.mul_mem_ideal (box_in_ideal h) (mem_deep.mp hx i)

end Lag
end OAI.NumberTheory.Langlands.Fr
