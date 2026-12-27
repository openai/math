module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Tilt


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter
open Mirage Real Topology

namespace Recover

variable {K : Type} {P : K → Pencil}

def touched (t : Twist P) (m : ℕ) (y : TSec P → ℝ) :=
  t.mult fun σ a => y σ ^ Twist.copies a m

lemma touching (t : Twist P) (m : ℕ) : Continuous (touched t m) := by
  unfold touched
  induction t using Twist.induction with
  | zero => simp; fun_prop
  | step t σ a ih =>
    simp only [Twist.mult_add, Twist.mult_twist]
    exact ih.mul ((continuous_apply σ).pow (Twist.copies a m))

def score (a : ℝ) (p : Pt P) (v : AbsPlace) [Fintype K] [DecidableEq K] (σ : TSec P) :=
  log (v.abs (ptEval p σ.s) + exp (coarse σ - a))

variable [Fintype K] [DecidableEq K]

lemma tapped {t : Twist P} {m} (h : t.Good m) (a p v) :
    touched t m (fun σ => v.abs (ptEval p σ.s) + exp (coarse σ) * exp (-a)) =
      exp (m * t.meter (score a p v)) := by
  induction t using Twist.induction with
  | zero => simp [touched, Twist.meter]
  | step t σ b ih =>
    rw [Twist.good_add, Twist.good_twist] at h
    have e : (m:ℝ)*b = Twist.copies b m := by rw [mul_comm]; exact_mod_cast h.2.symm
    simp only [touched, Twist.meter, Twist.mult_add, Twist.mult_twist,
      Twist.total_add, Twist.total_twist]
    rw [mul_add, exp_add]
    apply congrArg₂ _ (ih h.1)
    rw [←mul_assoc, e, exp_nat_mul, score,
      exp_log (add_pos_of_nonneg_of_pos (v.abs.nonneg _) (exp_pos _)), ←exp_add]
    rfl

lemma touched_live (t : Twist P) (m) (p : Pt P) (v : AbsPlace) :
    touched t m (fun σ => v.abs (ptEval p σ.s)) =
      v.abs (ptEval p (t.atIndex m).s) := by
  induction t using Twist.induction <;> simp_all [touched]

namespace Batch
variable {d : Stage P} (b : Batch d)

def cap (_ : Batch d) (σ : TSec P) := exp (coarse σ)

def reserve (gap value : ℝ) := value - (value + b.cap b.σ) * gap

def Banked (g q : ℝ) (y : TSec P → ℝ) (ε : ℝ) : Prop :=
  let x := b.reserve g (touched d.t b.m y)
  0 < x ∧ touched d.t b.m (fun σ => y σ + b.cap σ * g) < exp (b.m * (q * log x + ε))

lemma bank_safe (ε) : IsOpen {z : (ℝ × ℝ) × _ | b.Banked z.1.1 z.1.2 z.2 ε} := by
  let R (z : (ℝ × ℝ) × (TSec P → ℝ)) := b.reserve z.1.1 (touched d.t b.m z.2)
  let T (z : (ℝ × ℝ) × (TSec P → ℝ)) := touched d.t b.m (fun σ => z.2 σ + b.cap σ * z.1.1)
  let B (z : (ℝ × ℝ) × (TSec P → ℝ)) := exp (b.m * (z.1.2 * log (R z) + ε))
  have r : Continuous R := by
    unfold R reserve; have := touching d.t b.m; fun_prop
  have t : Continuous T := (touching ..).comp (by fun_prop)
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨pos, lt⟩
  change 0 < R z at pos
  have k : ContinuousAt B z := by unfold B; fun_prop (disch := positivity)
  exact ((r.tendsto z).eventually (lt_mem_nhds pos)).and (t.continuousAt.eventually_lt k lt)

lemma bank_start {ε : ℝ} (he : 0 < ε) {y} (hy : 0 < touched d.t b.m y) : b.Banked 0 b.top y ε := by
  simp only [Banked, mul_zero, add_zero, reserve, sub_zero]
  refine ⟨hy, (Real.log_lt_iff_lt_exp hy).mp ?_⟩
  have := b.pos
  rw [mul_add, ← mul_assoc]
  simp [top, show (b.m:ℝ) ≠ 0 by positivity]
  positivity

/-- Strict estimates + compactness, uniformly on a box of point values.
The rate parameter tends to infinity, then the peeled fraction tends to one. -/
lemma banking {ε} (he : 0 < ε) (B : ℝ) :
    ∀ᶠ a in atTop, ∀ᶠ q : ℚ≥0 in 𝓝[<] b.top,
      ∀ y ∈ Set.Icc 0 b.cap, exp (-B) ≤ touched d.t b.m y → b.Banked (exp (-a)) q y ε := by
  obtain ⟨u, v, ou, _, start, ys, ready⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := ((0:ℝ), (b.top:ℝ))))
      ((isCompact_Icc (a := 0) (b := b.cap)).inter_right
        (isClosed_Ici (a := exp (-B)) |>.preimage (touching d.t b.m)))
      (b.bank_safe ε) (by
        rintro ⟨_, y⟩ ⟨(rfl : _ = _), _, hy⟩
        exact b.bank_start he ((exp_pos _).trans_le hy))
  have seq := (tendsto_exp_neg_atTop_nhds_zero).prodMap
    ((toReal.tendsto b.top).mono_left (nhdsWithin_le_nhds (s:=Set.Iio b.top)))
  rw [← nhds_prod_eq] at seq
  filter_upwards [(seq.eventually (ou.mem_nhds (start rfl))).curry] with a h
  filter_upwards [h] with q h y hy val
  exact ready (a:=((_, _), y)) ⟨h, ys ⟨hy, val⟩⟩

lemma norm_cap (σ) (v : AbsPlace) : norm v σ.s ≤ b.cap σ := by
  by_cases hv : v.IsArch
  · exact norm_arch_height _ hv
  · exact (norm_entire hv σ.entire).trans (Real.one_le_exp (coarse_nonneg _))

lemma fits (p : Pt P) (low : ∀ i, p i ∈ Low (P i)) (v : AbsPlace) :
    (fun σ => v.abs (ptEval p σ.s)) ∈ Set.Icc 0 b.cap := by
  refine ⟨fun σ => v.abs.nonneg _, fun σ => (fits_ptEval σ low v).trans (exp_le_exp.mpr ?_)⟩
  rw [Pole.smul_apply, Pole.H_inl]
  split
  · rw [mul_one]
  · rw [mul_zero]; exact coarse_nonneg _

lemma pluck (B : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ a in atTop, ∀ᶠ q in 𝓝[<] b.top, ∀ᶠ r in d.evidence,
      ∀ f, b.Ratio q r f →
      ∀ (v : AbsPlace) (p : Pt P), (∀ i, p i ∈ Low (P i)) →
        exp (-B) ≤ v.abs (ptEval p b.σ.s) →
        ∀ h,
          gauge v p a r.s ≤ exp (r.n.factorial * (h + d.t.meter (score a p v))) →
          gauge v p a f ≤ exp (r.n.factorial * (h + ε)) := by
  filter_upwards [b.banking he B] with a h
  filter_upwards [h] with q h
  filter_upwards [d.index.eventually (takes_real q)] with r times f ratio v p low live u bound
  rw [←touched_live] at live
  specialize h _ (b.fits p low v) live
  unfold Banked at h
  rw [touched_live] at h
  let x := v.abs (ptEval p b.σ.s)
  let R := b.reserve (exp (-a)) x
  have pos : 0 < R := h.1
  have price : d.t.meter (score a p v) ≤ q * log R + ε := by
    have := b.pos
    rw [← mul_le_mul_iff_right₀ (show 0 < (b.m:ℝ) by positivity), ←exp_le_exp, ←tapped b.clears]
    exact h.2.le
  have safe : R + (x + norm v b.σ.s) * exp (-a) ≤ x := by
    rw [add_comm, ←le_sub_iff_add_le]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (b.norm_cap _ v)) (exp_pos _).le).trans_eq
      (by simp [R, reserve])
  rw [ratio.2] at bound
  rw [← mul_le_mul_iff_right₀ (pow_pos pos (takes q r.n))]
  apply ((gauge_divide v p a b.σ.s pos.le safe _ _).trans bound).trans
  rw [←exp_log pos, ←exp_nat_mul, ←exp_add, exp_le_exp, times, mul_assoc, ←mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [price]) (by positivity)

end Batch

open Disk

omit [Fintype K] [DecidableEq K] in
lemma peak_equal (x : Qbar) :
    ∀ᶠ F in atTop, ∀ D : Disk P, D.F = F → ∀ v, D.here v → D.peak x ≤ v.abs x := by
  filter_upwards [Level.eventually_mem x] with F hx D e v hv
  subst F
  apply csSup_le (Set.Nonempty.image _ ⟨v, hv⟩)
  rintro _ ⟨w, (hw : D.here w), rfl⟩
  have eq : w.res D.F = v.res D.F := hw.trans hv.symm
  change w.abs (⟨x, hx⟩:D.F) ≤ v.abs (⟨x, hx⟩:D.F)
  rw [w.abs_coe, v.abs_coe, eq]
lemma refine_meter (p : Pt P) (t : Twist P) :
    ∀ᶠ F in atTop, ∀ D : Disk P, D.F = F → D.x = p →
      ∀ v, D.here v → t.meter D.g ≤ t.meter (score D.rate p v) := by
  induction t using Twist.induction with
  | zero => simp [Twist.meter]
  | step t σ r ih =>
    filter_upwards [ih, peak_equal (P:=P) (ptEval p σ.s)] with F h k D e d v hv
    subst p
    simp only [Twist.meter, Twist.total_add, Twist.total_twist]
    refine add_le_add (h D e rfl v hv) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (min_le_right ..).trans_eq (by
      rw [floorG, le_antisymm (k D e v hv) (D.le_peak _ hv)]
      rfl)

variable [∀ i, (P i).IsArith]

lemma Stage.spot (d : Stage P) (p : Pt P) (low : ∀ i, p i ∈ Low (P i))
    {ε a} (he : 0 < ε) (ha : 0 < a) (w : Place ℚ) :
    ∀ᶠ r in d.evidence, ∀ v : AbsPlace, v.base = w →
      gauge v p a r.s ≤ exp (r.n.factorial *
        (std d.X.1 (.inl v) + ε + d.t.meter (score a p v))) := by
  obtain ⟨F, h⟩ := (refine_meter p d.t).exists
  let D (x : Place F) : Disk P := ⟨p, low, F, x, a, ha⟩
  filter_upwards [(F.finite_base w).eventually_all.mpr (fun x _ => d.disk (D x) he)]
    with r s v hv
  apply (s _ ((v.below F).trans hv) v rfl).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_right_comm _ _ ε]
  exact add_le_add le_rfl (h _ rfl rfl v rfl)

public lemma Batch.listen {d : Stage P} (b : Batch d) (B : ℝ) {ε} (he : 0 < ε)
    (E : Finset (Place ℚ)) :
    ∃ a > 0, ∀ᶠ q in 𝓝[<] b.top, ∀ G : Finset (Pt P), (∀ p ∈ G, ∀ i, p i ∈ Low (P i)) →
      ∀ᶠ r in d.evidence,
        ∀ f, b.Ratio q r f →
        ∀ v : AbsPlace, v.base ∈ E →
          ∀ p ∈ G, exp (-B) ≤ v.abs (ptEval p b.σ.s) →
            gauge v p a f ≤ exp (r.n.factorial * (std d.X.1 (.inl v) + ε)) := by
  obtain ⟨a, ha, h⟩ := ((eventually_gt_atTop 0).and (b.pluck B (half_pos he))).exists
  refine ⟨a, ha, ?_⟩
  filter_upwards [h] with q h G low
  filter_upwards [h, (eventually_all_finset E).mpr (fun w _ =>
    (eventually_all_finset G).mpr (fun p hp => d.spot p (low p hp) (half_pos he) ha w))]
    with r h disk f hf v hv p hp val
  simpa only [add_assoc, add_halves] using h f hf v p (low p hp) val _ (disk _ hv p hp v rfl)

end Recover
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
