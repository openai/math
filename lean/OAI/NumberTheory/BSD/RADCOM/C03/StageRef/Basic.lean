module
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef
public import OAI.NumberTheory.HeckeWeil.G.Fee
public import OAI.NumberTheory.HeckeWeil.G.Height
public import OAI.NumberTheory.HeckeWeil.AR.Arithmetic

/-!
# Degrees with references: calculus on flags

See `OAI.NumberTheory.BSD.RADCOM.C03.StageRef`. Everything here is in probability units.
We sum over places via finsum; for computations one can fix a
common finite support s and pass to a finite sum via `prize_eq`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage
open AR Web Finset Filter
open scoped BigOperators

variable {P : Type} {ν : P → ℝ}
variable {S : Stage ν} {A B : S.F}
variable {z : S.Ref A} {w : S.Ref B}

/-! ## Validity -/

theorem Valid.eventually_zero (h : S.Valid z) : ∀ᶠ v in cofinite, z v = 0 := h.finite

@[simp] theorem valid_zero (S : Stage ν) {A : S.F} : S.Valid (0 : S.Ref A) where
  finite := by simp
  cap _ := capped_zero

theorem Valid.act (h : S.Valid z) (g : A ⟶ᵍ B) : S.Valid (fun v => g ▷ᵍ z v) where
  finite := show (∀ᶠ v in cofinite, g ▷ᵍ z v = 0) from
    h.eventually_zero.mono fun v hv => by simp [hv]
  cap v := (h.cap v).gact g

theorem Valid.ten (h : S.Valid z) (k : S.Valid w) :
    S.Valid (fun v => z v ⊗ᵍ w v) where
  finite := show (∀ᶠ v in cofinite, z v ⊗ᵍ w v = 0) from
    (h.eventually_zero.and k.eventually_zero).mono fun v hv => by simp [hv.1, hv.2]
  cap v := (h.cap v).gten (k.cap v)

theorem Valid.mix {I : Slots} {z : S.Ref (S.F.copy I ▣ A)} (h : S.Valid z)
    (g : I.GLQ) : S.Valid (fun v => mix I g (z v)) where
  finite := show (∀ᶠ v in cofinite, G.mix I g (z v) = 0) from
    h.eventually_zero.mono fun v hv => by simp [hv]
  cap v := by
    obtain ⟨a, b, hlo, hhi⟩ := h.cap v
    refine ⟨a, b, ?_, ?_⟩ <;> rw [← mix_anchor I g] <;> simpa only [mix_le_iff]

theorem valid_stack (I : Slots) {z : I → S.Ref A} (h : ∀ i, S.Valid (z i)) :
    S.Valid (fun v => stack I (fun i => z i v)) where
  finite := show (∀ᶠ v in cofinite, stack I (fun i => z i v) = 0) from
    (eventually_all.mpr fun i => (h i).eventually_zero).mono fun v hv => by simp [hv]
  cap v := by
    obtain ⟨t, ht⟩ := (eventually_all.mpr fun i => ((h i).cap v).eventually).exists
    exact (inCap_stack I ht).capped

theorem Valid.shift (h : S.Valid z) {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0}) :
    S.Valid (fun v => shift (z v) (t v)) where
  finite := by
    change ∀ᶠ v in cofinite, AR.shift (z v) (t v) = 0
    filter_upwards [h.eventually_zero, show ∀ᶠ v in cofinite, t v = 0 from ht] with v hv hv'
    simp [hv, hv']
  cap v := (h.cap v).shift _

/-! ## Summing on common support -/

theorem Valid.supp (h : S.Valid z) :
    ∀ᶠ s : Finset P in atTop, ∀ v ∉ s, z v = 0 := by
  classical
  filter_upwards [eventually_ge_atTop h.finite.toFinset] with s hs v hv
  by_contra hc
  exact hv (hs (h.finite.mem_toFinset.mpr hc))

variable (S)

theorem prize_eq {s : Finset P} (hz : ∀ v ∉ s, z v = 0) (x : S.X A) :
    S.prize z x = ∑ v ∈ s, ν v * charge (S.R v) x (z v) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra e
  exact hv (by dsimp only; rw [hz v e, (S.solar v).charge_zero_right, mul_zero])

theorem vol_eq {s : Finset P} (hz : ∀ v ∉ s, z v = 0) :
    S.vol z = ∑ v ∈ s, ν v * len (z v) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra e
  exact hv (by simp [hz v e])

variable {S}

theorem Valid.prize (h : S.Valid z) :
    ∀ᶠ s : Finset P in atTop, ∀ x, S.prize z x = ∑ v ∈ s, ν v * charge (S.R v) x (z v) :=
  h.supp.mono fun _ hs => S.prize_eq hs

theorem Valid.vol (h : S.Valid z) :
    ∀ᶠ s : Finset P in atTop, S.vol z = ∑ v ∈ s, ν v * len (z v) :=
  h.supp.mono fun _ hs => S.vol_eq hs

/-! ## Structural operations -/

variable (S)

@[simp] theorem vol_zero : S.vol (0 : S.Ref A) = 0 := by simp [vol]

@[simp] theorem prize_zero (x : S.X A) : S.prize 0 x = 0 := by
  simp [prize, fun v => (S.solar (A := A) v).charge_zero_right]

@[simp] theorem prize_at_zero (z : S.Ref A) : S.prize z 0 = 0 := by
  simp [prize, fun v => (S.solar (A := A) v).charge_zero_left]

theorem prize_act (g : A ⟶ᵍ B) (z : S.Ref A) (x) :
    S.prize (fun v => g ▷ᵍ z v) (g ▷ᵍ x) = S.prize z x := by
  simp only [prize, Bare.charge_act]

theorem prize_mix (I : Slots) (g : I.GLQ) (z : S.Ref (S.F.copy I ▣ A)) (x) :
    S.prize (fun v => mix I g (z v)) (mix I g x) = S.prize z x := by
  simp only [prize, Bare.charge_mix]

theorem prize_stack (I : Slots) {z : I → S.Ref A} (h : ∀ i, S.Valid (z i))
    (x : I → S.X A) :
    S.prize (fun v => stack I (fun i => z i v)) (stack I x) =
      𝔼 i, S.prize (z i) (x i) := by
  classical
  obtain ⟨s, hs, hs'⟩ := ((valid_stack I h).prize.and
    (eventually_all.mpr fun i => (h i).prize)).exists
  simp only [hs, hs', Bare.charge_stack, expect_sum_comm, ← mul_expect]

theorem prize_ten (hz : S.Valid z) (hw : S.Valid w) (x : S.X A) (y : S.X B) :
    S.prize (fun v => z v ⊗ᵍ w v) (x ⊗ᵍ y) =
      S.prize z x + S.prize w y + len x * S.vol w + len y * S.vol z := by
  classical
  obtain ⟨s, hs, sz, sw⟩ := ((hz.ten hw).prize.and (hz.supp.and hw.supp)).exists
  rw [hs, S.prize_eq sz, S.prize_eq sw, S.vol_eq sw, S.vol_eq sz, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [Bare.charge_ten]
  ring

theorem vol_ten (hz : S.Valid z) (hw : S.Valid w) :
    S.vol (fun v => z v ⊗ᵍ w v) = S.vol z + S.vol w := by
  classical
  obtain ⟨s, hs, sz, sw⟩ := ((hz.ten hw).vol.and (hz.vol.and hw.vol)).exists
  simp only [hs, sz, sw, len_ten, mul_add, sum_add_distrib]

theorem prize_shift (hz : S.Valid z) (x : S.X A) (t : ℝ) :
    S.prize z (shift x t) = S.prize z x + t * S.vol z := by
  classical
  obtain ⟨s, hs, hs'⟩ := (hz.prize.and hz.vol).exists
  rw [hs, hs, hs', mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [(S.solar v).charge_shift_left]
  ring

theorem prize_anchor (hz : S.Valid z) (t : ℝ) :
    S.prize z (anchor t) = t * S.vol z := by
  rw [anchor, S.prize_shift hz, prize_at_zero, zero_add]

theorem prize_dil (hz : S.Valid z) (x : S.X A) {t : ℝ} (ht : 0 ≤ t) :
    S.prize z (dil t x) = t * S.prize z x := by
  classical
  obtain ⟨s, hs⟩ := hz.prize.exists
  rw [hs, hs, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [(S.solar v).charge_dil ht, mul_left_comm]

theorem prize_shift_ref (hz : S.Valid z) {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (x : S.X A) :
    S.prize (fun v => shift (z v) (t v)) x =
      S.prize z x + (∑ᶠ v, ν v * t v) * len x := by
  classical
  obtain ⟨s, hs, hs', hs''⟩ :=
    ((hz.shift ht).prize.and (hz.prize.and (eventually_ge_atTop ht.toFinset))).exists
  rw [hs, hs', finsum_eq_sum_of_support_subset (s := s), sum_mul, ← sum_add_distrib]
  · apply sum_congr rfl
    intro v _
    rw [(S.solar v).charge_shift_right]
    ring
  · intro v hv
    apply hs''
    apply ht.mem_toFinset.mpr
    exact right_ne_zero_of_mul hv

theorem prize_inc {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x y : S.X A} (h : x ≤ y) :
    S.prize u x - S.prize z x ≤ S.prize u y - S.prize z y := by
  classical
  obtain ⟨s, hs, hs'⟩ := (hz.prize.and hu.prize).exists
  simp only [hs, hs', ← sum_sub_distrib, ← mul_sub]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (S.pos v).le
  linarith only [(S.arith.ordered v).charge_mono_diff h (hle v)]

theorem prize_mono {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x : S.X A} (h : 0 ≤ x) : S.prize z x ≤ S.prize u x := by
  simpa using S.prize_inc hz hu hle h

/-- Uniform-in-cut continuity bound. -/
theorem prize_sub_le (hz : S.Valid z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : S.X A, S.prize z x - S.prize z y ≤ C * dist x y := by
  classical
  obtain ⟨s, hs⟩ := hz.prize.exists
  refine ⟨∑ v ∈ s, ν v * size (z v), sum_nonneg fun v _ =>
    mul_nonneg (S.pos v).le (size_nonneg _), ?_⟩
  intro x y
  rw [hs, hs, ← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro v _
  rw [← mul_sub, mul_assoc, mul_comm (size _)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mp ((S.solar v).abs_charge_sub_left ..)).2 (S.pos v).le

/-! ## Extended cost (negative degree) -/

/-- Negative degree in reference z, including infinite cost. -/
def expense (z : S.Ref A) (x : S.X A) : WithTop ℝ :=
  S.h x + ↑(- S.prize z x : ℝ)

theorem expense_cost (hz : S.Valid z) : BTCost (S.expense z) := by
  classical
  obtain ⟨s, hs⟩ := hz.prize.exists
  have : S.expense z = aug ν S.R S.h s z 0 := by
    funext x
    rw [expense, aug_zero_ref, hs]
  rw [this]
  exact S.arith.aug_bt ..

@[simp] theorem expense_top {x} :
    S.expense z x = ⊤ ↔ S.h x = ⊤ := by simp [expense]

theorem expense_eq {x} (h : S.h x ≠ ⊤) :
    S.expense z x = ↑(- S.val z x : ℝ) := by
  rw [expense, val, neg_sub, sub_eq_add_neg, WithTop.coe_add]
  congr 1
  cases e : S.h x with
  | top => contradiction
  | coe => rfl

theorem expense_le {x} {t : ℝ} :
    S.expense z x ≤ ↑(-t : ℝ) ↔ S.h x ≠ ⊤ ∧ t ≤ S.val z x := by
  by_cases h : S.h x = ⊤
  · simp [expense, h]
  rw [S.expense_eq h, WithTop.coe_le_coe, neg_le_neg_iff, and_iff_right h]

theorem h_inf_sup_finite {x y : S.X A} (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.h (x ⊓ y) ≠ ⊤ ∧ S.h (x ⊔ y) ≠ ⊤ := by
  have := (S.h_submod x y).trans_lt (show _ < ⊤ from lt_top_iff_ne_top.mpr (by simp [hx, hy]))
  simpa [lt_top_iff_ne_top] using this

theorem val_supermod (hz : S.Valid z) {x y} (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.val z x + S.val z y ≤ S.val z (x ⊓ y) + S.val z (x ⊔ y) := by
  obtain ⟨hi, hs⟩ := S.h_inf_sup_finite hx hy
  have := (S.expense_cost hz).submod x y
  rw [S.expense_eq hx, S.expense_eq hy, S.expense_eq hi, S.expense_eq hs,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at this
  linarith only [this]

@[simp] theorem val_at_zero (z : S.Ref A) : S.val z 0 = 0 := by
  simp [val, show S.h (0 : S.X A) = 0 from S.h_zero]

theorem val_anchor (hz : S.Valid z) (t : ℝ) :
    S.val z (anchor t) = t * S.vol z := by simp [val, S.prize_anchor hz, h_anchor]

theorem val_le_prize (z : S.Ref A) (x : S.X A) :
    S.val z x ≤ S.prize z x := by
  rw [val, sub_le_self_iff]
  have := S.h_nonneg x
  cases e : S.h x with
  | top => exact le_refl _
  | coe a =>
    rw [e] at this
    exact WithTop.coe_le_coe.mp this

theorem val_zero_nonpos (x : S.X A) : S.val 0 x ≤ 0 := by
  simpa using S.val_le_prize 0 x

theorem val_act (g : A ⟶ᵍ B) (z : S.Ref A) (x) :
    S.val (fun v => g ▷ᵍ z v) (g ▷ᵍ x) = S.val z x := by rw [val, val, prize_act, h_act]

theorem val_mix (I : Slots) (g : I.GLQ) (z : S.Ref (S.F.copy I ▣ A)) (x) :
    S.val (fun v => mix I g (z v)) (mix I g x) = S.val z x := by rw [val, val, prize_mix, h_mix]

theorem val_ten (hz : S.Valid z) (hw : S.Valid w) {x} {y}
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.val (fun v => z v ⊗ᵍ w v) (x ⊗ᵍ y) =
      S.val z x + S.val w y + len x * S.vol w + len y * S.vol z := by
  rw [val, S.prize_ten hz hw, S.h_ten, val, val]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [← ha, ← hb, ← WithTop.coe_add]
  simp only [WithTop.untopD_coe]
  ring

theorem val_stack (I : Slots) {z : I → S.Ref A} (h : ∀ i, S.Valid (z i))
    {x : I → S.X A} (hx : ∀ i, S.h (x i) ≠ ⊤) :
    S.val (fun v => stack I (fun i => z i v)) (stack I x) =
      𝔼 i, S.val (z i) (x i) := by
  choose a ha using fun i => WithTop.ne_top_iff_exists.mp (hx i)
  simp only [val, S.prize_stack I h, S.h_stack, ← ha, expect_sub_distrib,
    ← WithTop.coe_sum, ← WithTop.coe_mul, WithTop.untopD_coe]
  rw [Fintype.expect_eq_sum_div_card a, div_eq_inv_mul]

theorem val_shift (hz : S.Valid z) (x : S.X A) (t : ℝ) :
    S.val z (shift x t) = S.val z x + t * S.vol z := by
  rw [val, val, S.prize_shift hz, S.h_shift]
  ring

theorem val_shift_ref (hz : S.Valid z) {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (x : S.X A) :
    S.val (fun v => shift (z v) (t v)) x =
      S.val z x + (∑ᶠ v, ν v * t v) * len x := by
  rw [val, val, S.prize_shift_ref hz ht]
  ring

theorem val_inc {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x y : S.X A} (h : x ≤ y) :
    S.val u x - S.val z x ≤ S.val u y - S.val z y := by
  simpa [val] using S.prize_inc hz hu hle h

theorem val_mono {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x : S.X A} (h : 0 ≤ x) : S.val z x ≤ S.val u x := by
  simpa using S.val_inc hz hu hle h

theorem val_inc_le {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u)
    {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (hle : ∀ v, u v ≤ shift (z v) (t v))
    {x y : S.X A} (h : x ≤ y) :
    S.val u y - S.val z y - (S.val u x - S.val z x) ≤
      (∑ᶠ v, ν v * t v) * (len y - len x) := by
  have := S.val_inc hu (hz.shift ht) hle h
  rw [S.val_shift_ref hz ht, S.val_shift_ref hz ht] at this
  linarith only [this]

end OAI.NumberTheory.HeckeWeil.G.Stage
