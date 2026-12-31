module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base

/-!
# Rows and extended rows of a canopy

Reflecting proof, ADS §§qpackwall, qecho. The extended row differs in time
and energy; it's needed when refining the strip at the reference null cone.
The tube predicate at the wall permits both rows (using the sum of the
spaces, so it also works when they coincide).

Here we check basic energy and width bounds, including compatibility with
the row dimensions of the packet calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack

variable [Request] [Design] [Block] [Loom]

/-- Ray data. With `ext`, the extended row. -/
def row (C : Canopy) (ext : Bool) (w : Word) : RayRow where
  r := C.frm
  τ := if ext then C.time w / C.extRatio w else C.time w
  F := if ext then fun φ => C.F w φ * C.extRatio w else C.F w
  G := C.G w

/-- Ordinary wall tube, plus (if enabled) the extended wall tube. -/
def WTube (C : Canopy) (ext : Bool) (q u : K) (p : ℝ) (w : Word)
    (f : KCyl → KC) : Prop :=
  ∃ f₀ f₁,
    WallTube q u p (C.row false w) f₀ ∧
    WallTube q u p (C.row ext w) f₁ ∧
    Function.curry f = f₀ + f₁

variable {C : Canopy} {w : Word} {primary : Bool} {p a : ℝ}

theorem neg_row_tau (ext : Bool) :
    (C.row ext (-w)).τ = (C.row ext w).τ := by
  simp only [row, neg_time, neg_extRatio]

theorem neg_row_F (ext : Bool) (φ : K) :
    (C.row ext (-w)).F φ = -(C.row ext w).F φ := by
  cases ext
  · exact neg_F ..
  · change C.F (-w) φ * C.extRatio (-w) = -(C.F w φ * C.extRatio w)
    rw [neg_F, neg_extRatio, neg_mul]

theorem neg_row_G (ext : Bool) (φ : K) :
    (C.row ext (-w)).G φ = -(C.row ext w).G φ := neg_G ..

omit [Loom] in
private theorem int_low {x : K} (hi : IntK x) (hne : x ≠ 0) : Low 0 x := by
  apply (ExactPrice.one (A := K)).low.of_abs_le
  rw [abs_one]
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [abs_of_neg h, zero_add] using
      IntK.zero.add_one_le hi.neg (neg_pos.mpr h)
  · simpa only [abs_of_pos h, zero_add] using IntK.zero.add_one_le hi h

theorem piece_le_span (C : Canopy) (w : Word) (i : Clr) :
    |w i * C.f i 0| ≤ C.span w :=
  Finset.single_le_sum (f := fun i => |w i * C.f i 0|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem Fits.upper_span (hp : C.Fits p) (hw : C.Shot w) :
    Price (-2*p) (C.span w) := by
  apply Price.sum
  intro i _
  by_cases hi : w i = 0
  · rw [hi, zero_mul, abs_zero]
    exact .zero
  simpa only [zero_add] using ((hw.1.price i).mul (hp.upper (hw.uses hi).2.1)).abs

theorem Basic.lower_span (h : C.Basic primary) (hp : C.Fits p) (hw : C.Shot w) :
    Low (-1.5) (C.span w) := by
  obtain ⟨i, hi⟩ := hw.2
  have hi' := hi.2.1
  have f := (hp.lower hi').inv (inv_ne_zero (h.f_pos hi' 0).ne')
  rw [inv_inv] at f
  have g := (int_low (hw.1.int i) hi.1).mul f
  rw [zero_add] at g
  exact g.of_abs_le ((piece_le_span ..).trans (le_abs_self _))

theorem Basic.span_pos (h : C.Basic primary) (hw : C.Shot w) :
    0 < C.span w := by
  obtain ⟨i, hi⟩ := hw.2
  exact (abs_pos.mpr (mul_ne_zero hi.1 (h.f_pos hi.2.1 0).ne')).trans_le
    (piece_le_span ..)

theorem Basic.pos_or_neg (h : C.Basic primary) (hw : C.Shot w) :
    C.Positive w ∨ C.Positive (-w) := by
  have hn : C.F w 0 ≠ 0 := (div_ne_zero_iff.mp (h.F_span hw 0).ne_zero).1
  rcases lt_or_gt_of_ne hn with he | he
  · exact .inr ⟨hw.neg, by rw [neg_F]; exact neg_pos.mpr he⟩
  · exact .inl ⟨hw, he⟩

theorem Basic.price_time (h : C.Basic primary) (hw : C.Shot w) :
    Price 0 (C.time w) := by
  obtain ⟨_, hi⟩ := hw.2
  rw [h.time hi]
  exact h.τ_price hi.2.1

theorem Basic.exact_rad (h : C.Basic primary) (hw : C.Shot w) :
    ExactPrice 0 (C.rad w) := by
  obtain ⟨_, hi⟩ := hw.2
  rw [h.rad hi]
  exact h.b_price hi.2.1

theorem Basic.exact_impact (h : C.Basic primary) {i : Clr} (hi : C.flag i ≠ 0) :
    ExactPrice 0 (C.impact i) := by
  rw [impact]
  split
  · rw [mul_neg_one]
    exact (h.b_price hi).neg
  · rw [mul_one]
    exact h.b_price hi

omit [Loom] in
private theorem recover_exact {x y : K} (hc : ExactPrice 0 (x / y))
    (hy : ExactPrice a y) : ExactPrice a x := by
  simpa only [zero_add, div_mul_cancel₀ _ hy.ne_zero] using hc.mul hy

theorem Basic.exact_F (h : C.Basic primary) (hw : C.Shot w)
    (hs : ExactPrice a (C.span w)) (φ : K) :
    ExactPrice a (C.F w φ) :=
  recover_exact (h.F_span hw φ) hs

theorem Basic.exact_G (h : C.Basic primary) (hw : C.Shot w)
    (hs : ExactPrice a (C.span w)) (φ : K) :
    ExactPrice a (C.G w φ) :=
  recover_exact (h.G_span hw φ) hs

theorem Basic.exact_GF (h : C.Basic primary) (hw : C.Shot w) (φ : K) :
    ExactPrice 0 (C.G w φ / C.F w φ) := by
  obtain ⟨a, hs⟩ := exists_exact (h.span_pos hw).ne'
  simpa only [sub_self] using (h.exact_G hw hs φ).div (h.exact_F hw hs φ)

omit [Loom] in
private theorem exact_sq {x y : K} (hx : Price 0 x) (hy : ExactPrice 0 y) :
    ExactPrice 0 (x ^ 2 + y ^ 2) := by
  have y' := hy.pow 2
  have x' := hx.pow 2
  rw [mul_zero] at x' y'
  refine ⟨x'.add y'.price, y'.low.of_abs_le ?_⟩
  rw [abs_of_nonneg (sq_nonneg y)]
  exact (le_add_of_nonneg_left (sq_nonneg x)).trans (le_abs_self _)

theorem Basic.exact_ratio (h : C.Basic primary) (hw : C.Shot w) :
    ExactPrice 0 (C.extRatio w) := by
  have t := h.price_time hw
  rw [extRatio]
  simpa only [sub_self] using
    (exact_sq t (h.exact_GF hw 0)).div (exact_sq t (h.exact_rad hw))

theorem Basic.ratio_pos (h : C.Basic primary) (hw : C.Shot w) :
    0 < C.extRatio w :=
  lt_of_le_of_ne (div_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) (h.exact_ratio hw).ne_zero.symm

/-! ## Variation in longitude -/

theorem Basic.lip_term (h : C.Basic primary) (hw : C.Shot w)
    (hs : Price a (C.span w)) {φ ψ : K} (he : Price p (φ - ψ)) (i : Clr) :
    Price (a + p) (w i * (C.f i φ - C.f i ψ)) := by
  by_cases hi : w i = 0
  · rw [hi, zero_mul]
    exact .zero
  by_cases hφ : φ = ψ
  · rw [hφ, sub_self, mul_zero]
    exact .zero
  have hi' := (hw.uses hi).2.1
  have t := hs.of_abs_le ((piece_le_span C w i).trans (le_abs_self _))
  have g := t.mul ((h.f_lip hi' φ ψ).mul he)
  rw [zero_add, mul_assoc, ← mul_assoc (C.f i 0),
    mul_div_cancel₀ _ (h.f_pos hi' 0).ne', div_mul_cancel₀ _ (sub_ne_zero.mpr hφ)] at g
  exact g

theorem Basic.lip_F (h : C.Basic primary) (hw : C.Shot w)
    (hs : Price a (C.span w)) {φ ψ : K} (he : Price p (φ - ψ)) :
    Price (a + p) (C.F w φ - C.F w ψ) := by
  rw [F, F, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  rw [← mul_sub]
  exact h.lip_term hw hs he i

theorem Basic.lip_G (h : C.Basic primary) (hw : C.Shot w)
    (hs : Price a (C.span w)) {φ ψ : K} (he : Price p (φ - ψ)) :
    Price (a + p) (C.G w φ - C.G w ψ) := by
  rw [G, G, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  rw [← mul_sub]
  by_cases hi : w i = 0
  · rw [hi, zero_mul, zero_mul]
    exact .zero
  rw [mul_comm (w i), mul_assoc]
  simpa only [zero_add] using
    (h.exact_impact (hw.uses hi).2.1).price.mul (h.lip_term hw hs he i)

theorem F_congr (C : Canopy) (w : Word) {φ ψ : K}
    (e : ∀ i, w i ≠ 0 → C.f i φ = C.f i ψ) :
    C.F w φ = C.F w ψ := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [e i hi]

theorem G_congr (C : Canopy) (w : Word) {φ ψ : K}
    (e : ∀ i, w i ≠ 0 → C.f i φ = C.f i ψ) :
    C.G w φ = C.G w ψ := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · rw [hi, zero_mul, zero_mul, zero_mul]
  · rw [e i hi]

theorem Basic.period_F (h : C.Basic primary) (hw : C.Shot w)
    (φ : K) {n : K} (hn : IntK n) :
    C.F w (φ + K.pi * n) = C.F w φ :=
  F_congr C w (fun _ hi => h.f_period (hw.uses hi).2.1 φ n hn)

theorem Basic.period_G (h : C.Basic primary) (hw : C.Shot w)
    (φ : K) {n : K} (hn : IntK n) :
    C.G w (φ + K.pi * n) = C.G w φ :=
  G_congr C w (fun _ hi => h.f_period (hw.uses hi).2.1 φ n hn)

theorem Basic.const_F (h : C.Basic true) (hw : C.Shot w) (φ : K) :
    C.F w φ = C.F w 0 :=
  F_congr C w (fun _ hi => h.f_const rfl _ (hw.uses hi).2.1 φ)

theorem Basic.const_G (h : C.Basic true) (hw : C.Shot w) (φ : K) :
    C.G w φ = C.G w 0 :=
  G_congr C w (fun _ hi => h.f_const rfl _ (hw.uses hi).2.1 φ)

/-! ## Bounds for both rows -/

theorem Basic.price_row_tau (h : C.Basic primary) (hw : C.Shot w) (ext : Bool) :
    Price 0 (C.row ext w).τ := by
  cases ext
  · exact h.price_time hw
  · change Price 0 (C.time w / C.extRatio w)
    simpa only [sub_self] using (h.price_time hw).div (h.exact_ratio hw).low

theorem Basic.pos_row_F (h : C.Basic primary) (hw : C.Positive w)
    (ext : Bool) (φ : K) : 0 < (C.row ext w).F φ := by
  have hf : 0 < C.F w φ := by
    simpa only [zero_mul] using (lt_div_iff₀ hw.2).mp (h.F_ratio hw.1 φ)
  cases ext
  · exact hf
  · exact mul_pos hf (h.ratio_pos hw.1)

theorem Basic.exact_row_F (h : C.Basic primary) (hw : C.Shot w)
    (hs : ExactPrice a (C.span w)) (ext : Bool) (φ : K) :
    ExactPrice a ((C.row ext w).F φ) := by
  cases ext
  · exact h.exact_F hw hs φ
  · change ExactPrice a (C.F w φ * C.extRatio w)
    simpa only [add_zero] using (h.exact_F hw hs φ).mul (h.exact_ratio hw)

theorem Basic.lip_row_F (h : C.Basic primary) (hw : C.Shot w)
    (hs : Price a (C.span w)) {φ ψ : K} (he : Price p (φ - ψ)) (ext : Bool) :
    Price (a + p) ((C.row ext w).F φ - (C.row ext w).F ψ) := by
  cases ext
  · exact h.lip_F hw hs he
  · change Price _ (C.F w φ * C.extRatio w - C.F w ψ * C.extRatio w)
    rw [← sub_mul]
    simpa only [add_zero] using (h.lip_F hw hs he).mul (h.exact_ratio hw).price

theorem Basic.period_row_F (h : C.Basic primary) (hw : C.Shot w)
    (ext : Bool) (φ : K) {n : K} (hn : IntK n) :
    (C.row ext w).F (φ + K.pi * n) = (C.row ext w).F φ := by
  cases ext
  · exact h.period_F hw φ hn
  · exact congrArg (· * C.extRatio w) (h.period_F hw φ hn)

theorem Basic.rowGood (h : C.Basic primary) (ht : Tier p)
    (hp : C.Fits p) (hw : C.Positive w) (ext : Bool) :
    RowGood p (C.row ext w) := by
  obtain ⟨a, hs⟩ := exists_exact (h.span_pos hw.1).ne'
  have hf := h.exact_row_F hw.1 hs ext
  have upper := hp.upper_span hw.1
  have lower := hs.price.le (h.lower_span hp hw.1)
  have pc : -2*p + p = -p := by ring
  refine { time := h.price_row_tau hw.1 ext
           positive := h.pos_row_F hw ext
           upper := (hf 0).price.mono (upper.le hs.low)
           lower := (hf 0).inv.price.high ?_
           sizeF := ?_
           sizeG := ?_
           oscF := ?_
           oscG := ?_
           periodF := h.period_row_F hw.1 ext
           periodG := h.period_G hw.1 }
  · linarith only [lower, ht.2]
  · intro φ
    simpa only [sub_self] using (hf φ).div (hf 0)
  · intro φ
    change Price 0 (C.G w φ / _)
    simpa only [sub_self] using ((h.exact_G hw.1 hs φ).div (hf 0)).price
  · intro φ ψ he
    simpa only [pc] using h.lip_row_F hw.1 upper he ext
  · intro φ ψ he
    change Price _ (C.G w φ - C.G w ψ)
    simpa only [pc] using h.lip_G hw.1 upper he

/-! ## Separation of primary row times -/

theorem Basic.same_price (h : C.Basic true) {i j : Clr}
    (hi : C.flag i ≠ 0) (hj : C.flag j ≠ 0)
    (he : Price a (C.f i 0)) : Price a (C.f j 0) := by
  simpa only [zero_add, div_mul_cancel₀ _ (h.f_pos hi 0).ne'] using
    (h.same_scale rfl j i hj hi).mul he

theorem Basic.span_price (h : C.Basic true) (hw : C.Shot w) {i : Clr}
    (hi : C.flag i ≠ 0) :
    Price a (C.span w) ↔ Price a (C.f i 0) := by
  constructor
  · intro hs
    obtain ⟨j, hj⟩ := hw.2
    apply h.same_price hj.2.1 hi
    have hv := hs.of_abs_le ((piece_le_span C w j).trans (le_abs_self _))
    simpa only [mul_div_cancel_left₀ _ hj.1, sub_zero] using
      hv.div (int_low (hw.1.int j) hj.1)
  · intro he
    apply Price.sum
    intro j _
    by_cases hj : w j = 0
    · rw [hj, zero_mul, abs_zero]
      exact .zero
    simpa only [zero_add] using
      ((hw.1.price j).mul (h.same_price hi (hw.uses hj).2.1 he)).abs

theorem Basic.exact_primary (h : C.Basic true) (hw : C.Shot w)
    (hs : ExactPrice a (C.span w)) {i : Clr} (hi : C.flag i ≠ 0) :
    ExactPrice a (C.f i 0) :=
  ⟨(h.span_price hw hi).mp hs.price, by
    rintro ⟨_, hq, hv⟩
    exact hs.low ⟨_, hq, (h.span_price hw hi).mpr hv⟩⟩

theorem Basic.impact_opposite (h : C.Basic true) (hw : C.Shot w)
    {i j : Clr} (hi : w i ≠ 0) (hj : w j ≠ 0) (hne : j ≠ i) :
    C.impact j = - C.impact i := by
  have u := hw.uses hi
  have v := hw.uses hj
  have e : C.flag j = - C.flag i :=
    (abs_eq_abs.mp (u.2.2 j hj)).resolve_left
      (fun g => hne (h.single rfl j i v.2.1 g))
  rw [impact, impact, ← h.rad u, ← h.rad v, e]
  rcases lt_or_gt_of_ne u.2.1 with hf | hf
  · rw [ite_eq_left hf, ite_eq_right (not_lt.mpr (neg_pos.mpr hf).le), mul_neg, neg_neg]
  · rw [ite_eq_left (neg_neg_of_pos hf), ite_eq_right (not_lt.mpr hf.le), mul_neg]

theorem Basic.exact_gap (h : C.Basic true) (hw : C.Shot w)
    {i : Clr} (hi : w i ≠ 0) :
    ExactPrice 0 (C.G w 0 / C.F w 0 + C.impact i) := by
  obtain ⟨a, hs⟩ := exists_exact (h.span_pos hw).ne'
  have he := h.exact_F hw hs 0
  have hv := (hw.uses hi).2.1
  have e : C.G w 0 + C.impact i * C.F w 0 = (2 * C.impact i) * (w i * C.f i 0) := by
    rw [F, G, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · ring
    · intro j _ hne
      by_cases hj : w j = 0
      · simp only [hj, zero_mul, mul_zero, add_zero]
      rw [h.impact_opposite hw hi hj hne]
      ring
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  have ht : ExactPrice 0 (2 : K) := by
    refine ⟨Price.ofNat _, (ExactPrice.one (A := K)).low.of_abs_le ?_⟩
    norm_num
  have hx : ExactPrice 0 (w i) := ⟨hw.1.price i, int_low (hw.1.int i) hi⟩
  rw [← mul_div_cancel_right₀ (C.impact i) he.ne_zero, ← add_div, e]
  simpa only [zero_add, sub_self] using
    ((ht.mul (h.exact_impact hv)).mul (hx.mul (h.exact_primary hw hs hv))).div he

theorem Basic.ratio_gap (h : C.Basic true) (hw : C.Shot w) :
    C.extRatio w = 1 ∨ ExactPrice 0 (C.extRatio w - 1) := by
  obtain ⟨i, hi⟩ := hw.2
  have ei : C.impact i ^ 2 = C.rad w ^ 2 := by
    rw [impact, h.rad hi]
    split
    · rw [mul_neg_one, neg_sq]
    · rw [mul_one]
  have d := exact_sq (h.price_time hw) (h.exact_rad hw)
  by_cases hg : ∀ j, j ≠ i → w j = 0
  · left
    have he : C.G w 0 / C.F w 0 = C.impact i := by
      apply (div_eq_iff (div_ne_zero_iff.mp (h.F_span hw 0).ne_zero).1).mpr
      rw [G, F, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · rw [hji, mul_comm (w i), mul_assoc]
      · rw [hg j hji, zero_mul, zero_mul, mul_zero]
    rw [extRatio, he, ei, div_self d.ne_zero]
  · right
    obtain ⟨j, hj⟩ := not_forall.mp hg
    obtain ⟨hne, hv⟩ := Classical.not_imp.mp hj
    have e₂ := h.exact_gap hw hv
    rw [h.impact_opposite hw hi.1 hv hne, ← sub_eq_add_neg] at e₂
    have n := (h.exact_gap hw hi.1).mul e₂
    rw [zero_add, ← sq_sub_sq, ei] at n
    rw [extRatio, div_sub_one d.ne_zero, add_sub_add_left_eq_sub]
    simpa only [sub_self] using n.div d

/-- If both rows are used at the primary, the wall packets coincide or
are separated at the cell scale. -/
theorem Basic.row_gap (h : C.Basic true) (hw : C.Shot w) :
    C.row false w = C.row true w ∨
      ExactPrice 0 ((C.row false w).τ - (C.row true w).τ) := by
  rcases h.ratio_gap hw with e | g
  · left
    simp [row, e]
  · right
    have hr := h.exact_ratio hw
    have t : ExactPrice 0 (C.time w) := by
      obtain ⟨i, hi⟩ := hw.2
      rw [h.time hi]
      exact h.τ_exact rfl i hi.2.1
    change ExactPrice 0 (C.time w - C.time w / C.extRatio w)
    have d := (t.mul g).div hr
    rwa [zero_add, sub_self, mul_sub, mul_one, sub_div, mul_div_cancel_right₀ _ hr.ne_zero] at d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy
