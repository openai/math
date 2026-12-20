module

public import OAI.NumberTheory.BSD.C09.Center.Increment
public import OAI.NumberTheory.BSD.C09.Center.Inputs
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology Function Real
open Sum
open scoped Quaternion Matrix Matrix.Norms.Frobenius

variable (N : Numerics)
variable {ι : Type} [Fintype ι]

section Fixed

section Split
omit [Fintype ι]

private def splitEquiv (i : ι) : ({j // j ≠ i} ⊕ Unit) ≃ ι :=
  Equiv.ofBijective (Sum.elim Subtype.val fun _ => i) ⟨by
    rintro (j|_) (j'|_) he
    · exact congrArg inl (Subtype.ext he)
    · exact (j.property he).elim
    · exact (j'.property he.symm).elim
    · rfl, by
    intro j
    rcases eq_or_ne j i with rfl | h
    · exact ⟨inr (), rfl⟩
    · exact ⟨inl ⟨j,h⟩, rfl⟩⟩

private theorem sub_split (A : WGraph ι) (i : ι) :
    A.sub (splitEquiv i) = (A.sub Subtype.val).aug (fun j => A j.1 i) :=
  (Edges.aug_self (A.sub (splitEquiv i))).symm

private theorem comp_split {α : Type} (k : ι → α) (i : ι) :
    k ∘ splitEquiv i = Sum.elim (k ∘ Subtype.val) (fun _ => k i) := by
  funext j; cases j <;> rfl

end Split

variable {α : Type} {l : Filter α} {ord : ι → ℕ}
variable {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι}

section Null

variable {N} [N.Basic] {κ : Type} [Fintype κ]

private theorem quiet_of_sub (e : κ ≃ ι) (h : N.Quiet l (fun n => (A n).sub e)) :
    N.Quiet l A := by
  intro B k s hs
  simpa only [← Edges.sub_add_edges, N.vol_reindex] using
    h (B.sub e) (k ∘ e) s (by rwa [N.vol_reindex])

private theorem quiet_sub (e : κ ≃ ι) (h : N.Quiet l A) :
    N.Quiet l (fun n => (A n).sub e) := by
  apply quiet_of_sub e.symm
  simpa only [Edges.sub_cancel]

/-- Keep only edges on `s`. -/
private def keep [DecidableEq ι] (s : Finset ι) (A : WGraph ι) : WGraph ι where
  edge i j := if i ∈ s ∧ j ∈ s then A i j else 0
  diag i := by simp
  rev i j := by simp only [and_comm]; split <;> simp

omit [Fintype ι] in
private theorem keep_erase [DecidableEq ι] (s : Finset ι) (i : ι) (A : WGraph ι) :
    (keep (s.erase i) A).sub (splitEquiv i) =
      ((keep s A).sub Subtype.val).aug 0 := by
  rw [sub_split]
  congr 1
  · ext j j'
    simp [keep, j.property, j'.property]
  · ext j
    simp [keep]

variable [N.CenterInputs]

private theorem null_keep [DecidableEq ι] (h : N.Centering l ord A k 0)
    (s : Finset ι) :
    N.Quiet l (fun n => keep s (A n)) := by
  refine s.strongInductionOn fun s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have he (n) : keep ∅ (A n) = 0 := by ext; simp [keep]
    intro B k t h
    exact Eventually.of_forall (fun n => by simpa [he])
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image ord hs
  apply quiet_of_sub (splitEquiv i)
  simp only [sub_split]
  apply N.quiet_aug
  · simpa only [keep_erase] using quiet_sub (splitEquiv i) (ih _ (Finset.erase_ssubset hi))
  · intro j
    by_cases hj : j.val ∈ s
    · simpa [keep, hi, hj] using N.discrepancy_tendsto_add (h.q j.property) (h.err _ _) 0 0
    · simp [keep, hj, tendsto_const_nhds]
  · unfold probeFee
    rw [show (0 : ℝ) = ∑ _ : {j // j ≠ i}, 0 by simp]
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hj : j.val ∈ s
    · simp only [keep, ite_eq_left (And.intro hj hi)]
      simpa only [← WaveSum.mass_star, Edges.rev] using h.forward (hmin _ hj)
    · simp [keep, hj, tendsto_const_nhds]

/-- Null stripping: induct on vertices touched by the addition. -/
private theorem null_quiet (h : N.Centering l ord A k 0) :
    N.Quiet l A := by
  classical
  have e (n) : keep Finset.univ (A n) = A n := by ext; simp [keep]
  simpa only [e] using null_keep h Finset.univ

end Null

variable [N.Basic] [N.CenterInputs]

section Convergence

variable [N.Compare] (B : WGraph ι)

private theorem upper_fixed (h : N.Centering l ord A k D)
    (Q : WGraph ι) {s : ℝ} (hs : N.vol (B + Q) (N.width D) +
      2 * (exp 1 * N.M D) * N.mismatch Q D < s) :
    ∀ᶠ n in l, N.vol (B + A n) (N.width D) < s := by
  obtain ⟨o, ho, h⟩ := h.resolve
  -- Center opposite mixed degrees, independently
  let C := canon o (-D)
  let L := l ×ˢ (atTop : Filter ℕ)
  have hc := (N.canon_spec (-D) ho).comp (show Tendsto Prod.snd L atTop from tendsto_snd)
  -- combined addition gives a null centering
  have hzero := (h.comp tendsto_fst).add hc
  rw [add_neg_cancel] at hzero
  obtain ⟨r, hr, hs⟩ := exists_between (lt_sub_iff_add_lt.mpr hs)
  rw [lt_sub_iff_add_lt] at hs
  have hm := hc.mismatch_tendsto_add Q 0
  rw [zero_sub, neg_neg] at hm
  rw [← map_fst_prod l (atTop : Filter ℕ), eventually_map]
  filter_upwards [null_quiet hzero (B + Q) (N.width D) r hr,
    ((hm.const_mul _).const_add r).eventually_lt_const hs] with n hn hm
  have hi := N.vol_increment (B + A n.1) (Q + C n.2) (N.width D)
  rw [add_add_add_comm B] at hi
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mp hi) ((add_lt_add_left hn _).trans hm)

private theorem convergence_fixed (h : N.Centering l ord A k D) :
    Tendsto (fun n => N.vol (B + A n) (N.width D)) l (𝓝 (N.V B D)) := by
  apply tendsto_order.mpr
  constructor
  · intro s hs
    have ht := (h.mismatch_tendsto_zero.const_mul (2 * (exp 1 * N.M D))).const_add s
    rw [mul_zero, add_zero] at ht
    filter_upwards [ht.eventually_lt_const hs] with n hn
    exact lt_of_add_lt_add_right (hn.trans_le (N.V_le_charge B D (A n)))
  · intro s hs
    rw [V] at hs
    obtain ⟨Q, hQ⟩ := exists_lt_of_ciInf_lt hs
    exact N.upper_fixed B h Q hQ

theorem centerLimit : N.CenterLimit where
  V_tendsto {ι α} _ {l ord A k D} B h := by
    simpa only [zero_add, sub_add_cancel] using
      (N.vol_tendsto_sub (fun n => B + A n) h.widths tendsto_const_nhds).add
        (N.convergence_fixed B h)

end Convergence

section Projection

omit [N.CenterInputs] in
private theorem aug_reindex {κ : Type} [Fintype κ]
    (B : WGraph ι) (p : ι → WaveSum) (k : ι → ℝ) (s : Unit → ℝ) (e : κ ≃ ι) :
    N.vol ((B.sub e).aug (p ∘ e)) (Sum.elim (k ∘ e) s) =
      N.vol (B.aug p) (Sum.elim k s) := by
  rw [← N.vol_reindex (B.aug p) _ (e.sumCongr (Equiv.refl Unit))]
  congr 1
  · ext (i|_) (j|_) <;> rfl
  · ext (i|_) <;> rfl

variable [DecidableEq ι]

private theorem ordinary_proj (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum)
    (i : ι) {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let f := (Subtype.val : {j // j ≠ i} → ι)
    N.vol (B.aug p) (Sum.elim (k + Pi.single i s) (fun _ => T)) -
      N.vol (B.aug p) (Sum.elim k (fun _ => T)) ≤
        (T - t) * (N.vol B (k + Pi.single i s) - N.vol B k) +
        s * N.vol ((B.sub f).aug (p ∘ f)) (Sum.elim
          (k ∘ f + baseFee (fun j => B (f j) i)) (fun _ => t + (p i).mass)) := by
  intro f
  rw [← N.aug_reindex B p _ _ (splitEquiv i), ← N.aug_reindex B p k _ (splitEquiv i)]
  have he : (k + Pi.single i s) ∘ splitEquiv i = Sum.elim (k ∘ f) (fun _ => k i + s) := by
    rw [comp_split]
    ext (j|_)
    · simp [j.property, f]
    · simp
  rw [← N.vol_reindex B _ (splitEquiv i), ← N.vol_reindex B k (splitEquiv i),
    sub_split, he, comp_split k, comp_split p]
  exact N.proj_last _ _ _ _ _ _ hs ht hT

variable [N.CenterLimit]

omit [N.Basic] [N.CenterInputs] [DecidableEq ι] in
private theorem tendsto_empty (h : N.Centering l ord A k D) :
    Tendsto (fun n => N.vol (A n) (k n)) l (𝓝 (N.V 0 D)) := by
  simpa using N.V_tendsto 0 h

private theorem projection (D : QHerm ι) (x : QCol ι)
    (i : ι) {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let E := D + .diagonal (Pi.single i (s / N.a))
    let f := (Subtype.val : {j // j ≠ i} → ι)
    N.V 0 (N.aug E x T) - N.V 0 (N.aug D x T) ≤
      (T - t) * (N.V 0 E - N.V 0 D)
        + s * N.V 0 (N.aug (D.submatrix f) (x.submatrix f id) t) := by
  intro E f
  -- varied vertex last
  obtain ⟨o, ho, hm⟩ := refine_order (fun j => if j = i then 1 else 0)
  have h := N.canon_spec D ho
  have h' := h.reset E (by intro j k hjk; simp [E, hjk])
  rw [show N.width E = N.width D + Pi.single i s by rw [width_add, width_single]] at h'
  -- width limits after deletion
  have hw : Tendsto (fun n => Sum.elim
      (N.width D ∘ f + baseFee (fun j => canon o D n (f j) i))
      (fun _ => t + (longProbe x n i).mass)) atTop
        (𝓝 (N.width (N.aug (D.submatrix f) (x.submatrix f id) t))) := by
    rw [width_aug, width_submatrix, tendsto_pi_nhds]
    rintro (j|_)
    · have hj : o (f j) ≤ o i := by
        by_contra! hc
        simpa [f, j.property] using hm i (f j) hc.le
      simpa [baseFee] using (h.forward hj).const_add (N.width D (f j))
    · simpa using (tendsto_mass_longProbe x i).const_add t
  have hd := ((h.sub f Subtype.val_injective).plusProbe
    (x.submatrix f id) t).changeWidths hw (fun _ _ _ => rfl)
  -- limit in ordinary inequality
  apply le_of_tendsto_of_tendsto'
    ((N.tendsto_empty (h'.plusProbe x T)).sub (N.tendsto_empty (h.plusProbe x T)))
    ((((N.tendsto_empty h').sub (N.tendsto_empty h)).const_mul _).add
      ((N.tendsto_empty hd).const_mul _))
  exact fun n => N.ordinary_proj (canon o D n) (N.width D) (longProbe x n) i hs ht hT

end Projection

variable [N.CenterLimit]

omit [N.Basic] [N.CenterInputs] in section

private theorem probeFee_long (x : QCol ι) :
    Tendsto (fun n => probeFee (longProbe x n)) atTop (𝓝 0) := by
  simpa [probeFee] using tendsto_finsetSum Finset.univ (fun i _ => tendsto_mass_longProbe x i)

private theorem raw_tendsto (B : WGraph ι)
    {A : ℕ → WGraph ι} {k : ℕ → ι → ℝ}
    (h : N.Centering atTop ord A k D) (x : QCol ι) (t : ℝ) :
    Tendsto (fun n => N.rawLoss (B + A n) (k n) (longProbe x n) t)
      atTop (𝓝 (N.Rt B D x t)) := by
  simp only [rawLoss_eq]
  simpa using (N.loss_tendsto B (h.plusProbe x t)).add
    ((probeFee_long x).mul (N.V_tendsto B h))

end

omit [N.Basic] in
private theorem raw_mono [DecidableEq ι]
    (B : WGraph ι) (D : QHerm ι) (x : QCol ι) {t : ℝ} (ht : 0 ≤ t)
    {d : ι → ℝ} (hd : 0 ≤ d) :
    N.Rt B D x t ≤ N.Rt B (D + .diagonal d) x t := by
  obtain ⟨ord, A, h⟩ := N.exists_centering D
  exact le_of_tendsto_of_tendsto' (N.raw_tendsto B h x t)
    (N.raw_tendsto B (h.add_diagonal d) x t) (fun n =>
      N.rawLoss_mono _ _ ht (le_add_of_nonneg_right fun i => mul_nonneg N.a_pos.le (hd i)))

theorem centerProj [N.CenterLoss] : N.CenterProj where
  Rt_add_diagonal B D x := N.raw_mono B D x
  R_add_diagonal B D x d hd := by
    apply le_of_tendsto_of_tendsto (N.Rt_tendsto ..) (N.Rt_tendsto ..)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact N.raw_mono B D x ht hd
  V_proj D x := N.projection D x

omit [N.Basic] in section

private theorem two_probe (B : WGraph ι) (D : QHerm ι) (x y : QCol ι)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    N.Rt (B.aug 0) (N.aug D y s)
      (Matrix.of (Sum.elim (fun i => x i) 0)) t ≤
    s * N.Rt B D x t := by
  obtain ⟨ord, A, h⟩ := N.exists_centering D
  have hf : Tendsto (fun n => s + probeFee (longProbe y n)) atTop (𝓝 s) := by
    simpa using (probeFee_long y).const_add s
  apply le_of_tendsto_of_tendsto' (N.raw_tendsto _ (h.plusProbe y s) _ t)
    (hf.mul (N.raw_tendsto B h x t))
  intro n
  have he : longProbe (Matrix.of (Sum.elim (fun i => x i) 0)) n =
      Sum.elim (longProbe x n) (0 : Unit → WaveSum) := by
    ext (i|_)
    · rfl
    · simp [longProbe]
  rw [← Edges.aug_add, zero_add, he]
  exact N.rawLoss_two _ _ _ _ hs ht

theorem centerTwo [N.CenterLoss] : N.CenterTwo where
  Rt_aug_le B D x y := N.two_probe B D x y
  R_aug_le B D x y s hs := by
    apply le_of_tendsto_of_tendsto (N.Rt_tendsto ..) ((N.Rt_tendsto ..).const_mul _)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact N.two_probe B D x y ht hs

end

end Fixed

section Large

/-- Residual after adding probe profiles u to a centering star for x. -/
private def residual (x : QCol ι) (u : ι → WaveSum) : ℝ :=
  (∑ i, N.discrepancy (u i) (-star (x i ())))^2

/-- Backward difference of the shifted center volume. -/
private def backDiff [DecidableEq ι] (B : WGraph ι) (D : QHerm ι)
    (w d : ι → ℝ) : ℝ :=
  N.V B (D + N.widthDiag d) - N.V B (D + N.widthDiag (d - w))

section Step

variable [N.Basic] [N.CenterLimit] [DecidableEq ι]
variable (B : WGraph ι) (D : QHerm ι)

omit [N.Basic] in
private theorem backDiff_limit {D : QHerm ι} {ord : ι → ℕ}
    {A : ℕ → WGraph ι} (h : N.Centering atTop ord A (fun _ => N.width D) D)
    (w d : ι → ℝ) :
    Tendsto (fun n => N.vol (B + A n) (N.width D + d) -
      N.vol (B + A n) (N.width D + d - w)) atTop (𝓝 (N.backDiff B D w d)) := by
  simp only [add_sub_assoc]
  exact (N.V_tendsto B (h.add_widthDiag d)).sub
    (N.V_tendsto B (h.add_widthDiag (d - w)))

private theorem backDiff_bound {H : ℝ} (hM : exp 1 * N.M D ≤ H)
    {w d : ι → ℝ} (hw : 0 ≤ w) (hd : d ≤ 0) :
    N.backDiff B D w d ∈ Set.Icc 0 (H * ∑ i, w i) := by
  obtain ⟨o, A, h⟩ := N.exists_centering D
  apply isClosed_Icc.mem_of_tendsto (N.backDiff_limit B h w d)
  refine Eventually.of_forall fun n => ⟨?_, ?_⟩
  · exact sub_nonneg.mpr (N.vol_mono _ (sub_le_self _ hw))
  apply (N.vol_shrink _ hw le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => hw i)
  refine le_trans ?_ hM
  exact mul_le_mul_of_nonneg_left (envelope_mono (add_le_of_nonpos_right hd)) (exp_pos 1).le

variable [N.Compare] [N.CenterInputs]

private theorem center_step {H : ℝ} (hM : exp 1 * N.M D ≤ H)
    (x : QCol ι) {u v : ι → WaveSum} (huv : ∀ i, Disjoint (u i).support (v i).support)
    {d : ι → ℝ} (hd : d ≤ 0)
    {t T : ℝ} (hu : probeFee u ≤ t) (hv : probeFee v ≤ t) (ht : t ≤ T) :
    N.Rt B (D + N.widthDiag d) x T - N.Rt B (D + N.widthDiag d) x t ≤
      H * N.residual x u + H * N.residual x v +
      (T-t) * (N.backDiff B D (baseFee u) d -
        N.backDiff B D (baseFee u) (d - baseFee v)) := by
  obtain ⟨o, A, h⟩ := N.exists_centering D
  have hr (s) := N.loss_tendsto B ((h.add_widthDiag d).plusProbe x s)
  have he (p : ι → WaveSum) :
      Tendsto (fun n => H * (∑ i, N.discrepancy ((longProbe x n + p) i) 0)^2)
        atTop (𝓝 (H * N.residual x p)) := by
    refine Tendsto.const_mul _ ((tendsto_finsetSum _ ?_).pow 2)
    intro i _
    simpa only [Pi.add_apply, add_comm] using N.tendsto_discrepancy_longProbe (p i) x i
  have hb := N.backDiff_limit B h (baseFee u) (d - baseFee v)
  simp only [← add_sub_assoc] at hb
  apply le_of_tendsto_of_tendsto' ((hr T).sub (hr t)) (((he u).add (he v)).add
    (((N.backDiff_limit B h (baseFee u) d).sub hb).const_mul _))
  intro n
  apply (N.loss_step _ _ _ huv hu hv ht).trans
  apply add_le_add _ le_rfl
  have hl (p : ι → WaveSum) :
      exp 1 * envelope (N.width D + d - baseFee p) ≤ H :=
    le_trans (mul_le_mul_of_nonneg_left (envelope_mono
      ((sub_le_self _ (baseFee_nonneg p)).trans (add_le_of_nonpos_right hd)))
      (exp_pos 1).le) hM
  apply add_le_add
  all_goals exact (N.loss_le ..).trans (mul_le_mul_of_nonneg_right (hl _) (sq_nonneg _))

end Step

section Windows

/-- A list of additions on the probe edges with the bounds needed
in a large-width step. -/
private structure Offsets (x : QCol ι) (u : ι → WaveSum) (s H : ℝ) : Prop where
  probe : probeFee u ≤ exp (8*s)
  base : ∑ i, baseFee u i ≤ exp (-7*s)
  resid : N.residual x u ≤ (N.C * (8*H)^2) / s
  supp (i : ι) : x i () = 0 → u i = 0

/-- Each of the two disjoint offset lists comes from a single
length-s window in [-16s,-14s], in the direction into the probe.
The total amplitude is at most 8H. -/
private theorem window {x : QCol ι} {s H a b : ℝ}
    (hx : ∑ i, ‖x i ()‖ ≤ H)
    (hs : 1 < s) (hsH : 16 * H ≤ s)
    (ha : -16*s ≤ a) (hb : b ≤ -14*s) (hlen : b - a = s) :
    N.Offsets x (fun i => .single (-star (x i ())) a b) s H := by
  have hl : 1 < b - a := by rwa [hlen]
  have hs' : 0 < s := zero_lt_one.trans hs
  have hx' : 0 ≤ ∑ i, ‖x i ()‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcoef : 8 * (∑ i, ‖x i ()‖) / s ≤ 1/2 := by cash only [hx, hsH, hs']
  have rate {p r : ℝ} (hp : p ≤ r) (q : ℝ) :
      (8 * (∑ i, ‖x i ()‖) / s) * (2 * (exp p - exp q)) ≤ exp r := by
    have h : 0 ≤ 8 * (∑ i, ‖x i ()‖) / s := by positivity
    cash only [h, hcoef, exp_pos p, exp_pos q, exp_le_exp.mpr hp]
  constructor
  · simp only [probeFee, WaveSum.mass_single _ hl, norm_neg, norm_star, hlen,
      ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    exact rate (by cash only [ha]) _
  · simp only [baseFee, WaveSum.comass_single _ hl, norm_neg, norm_star, hlen,
      ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    exact rate (by cash only [hb]) _
  · simp only [residual, discrepancy, WaveSum.q_single _ hl, sub_self, norm_zero,
      mul_zero, zero_add, WaveSum.err_single _ hl, norm_neg, norm_star, hlen,
      ← Finset.sum_div, ← Finset.mul_sum]
    have := N.C_nonneg
    rw [mul_pow, sq_sqrt this, div_pow, sq_sqrt hs'.le, ← mul_div_assoc]
    gcongr
  · intro i hi
    simp [hi]

private theorem windows {x : QCol ι} {s H : ℝ}
    (hx : ∑ i, ‖x i ()‖ ≤ H) (hs : 1 < s) (hsH : 16 * H ≤ s) :
    ∃ u v : ι → WaveSum, N.Offsets x u s H ∧ N.Offsets x v s H ∧
      ∀ i, Disjoint (u i).support (v i).support := by
  refine ⟨_, _, N.window hx hs hsH le_rfl (show -15*s ≤ -14*s by cash only [hs]) (by ring),
    N.window hx hs hsH (show -16*s ≤ -15*s by cash only [hs]) le_rfl (by ring), ?_⟩
  intro i
  refine Disjoint.mono (WaveSum.support_single_subset ..) (WaveSum.support_single_subset ..)
    (Set.disjoint_left.mpr ?_)
  exact fun z hz hz' => (hz.2.asymm hz'.1)

private theorem Offsets.small {N : Numerics} {x : QCol ι} {v : ι → WaveSum} {s H K : ℝ}
    (hv : N.Offsets x v s H) {e : ι → ℝ} (he : 0 ≤ e)
    (hsupp : ∀ i, x i () ≠ 0 → 1 ≤ e i)
    (hK : 1 ≤ K) :
    baseFee v ≤ (K * exp (-7*s)) • e := by
  intro i
  change _ ≤ _ * e i
  by_cases hi : x i () = 0
  · rw [baseFee, hv.supp i hi, WaveSum.comass_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hK) (exp_pos _).le) (he i)
  refine (Finset.single_le_sum (f := baseFee v) (fun j _ => baseFee_nonneg v j)
    (Finset.mem_univ i)).trans (hv.base.trans ?_)
  cash only [hsupp i hi, hK, exp_pos (-7*s)]

end Windows

variable [N.Basic] [N.CenterInputs] [N.Compare] [N.CenterLimit] [N.CenterBasic] [N.CenterProj]

private theorem large_step [DecidableEq ι] {H K : ℝ} (hK : 1 ≤ K) (hHK : H ≤ K)
    (hk : 2 * H * (N.C * (8 * H)^2) ≤ K)
    (B : WGraph ι) (D : QHerm ι) (x : QCol ι)
    (hM : exp 1 * N.M D ≤ H) (hx : ∑ i, ‖x i ()‖ ≤ H)
    {e : ι → ℝ} (he : 0 ≤ e) (hsupp : ∀ i, x i () ≠ 0 → 1 ≤ e i) :
    LargeStep (fun d => N.Rt B (D + N.widthDiag d) x) e (max 2 (16*H)) K where
  nonneg := he
  probe _ := N.Rt_mono ..
  base := by
    intro d d' hd t ht
    rw [← add_sub_cancel d d', widthDiag_add, ← add_assoc]
    exact N.Rt_add_diagonal _ _ _ ht (fun i => div_nonneg (sub_nonneg.mpr (hd i)) N.a_pos.le)
  step s hs := by
    have hH : 0 ≤ H := le_trans (mul_nonneg (exp_pos 1).le (N.M_pos D).le) hM
    obtain ⟨u, v, hu, hv, huv⟩ := N.windows hx (s := s) (by cash only [hs]) (le_of_max_le_right hs)
    let t := exp (8*s)
    let T := exp (9*s)
    have ht : t ≤ T := exp_le_exp.mpr (by cash only [hs])
    refine ⟨baseFee v, fun d => (T-t) * N.backDiff B D (baseFee u) d,
      baseFee_nonneg v, hv.small he hsupp hK, ?_⟩
    intro d hd
    obtain ⟨hl, hb⟩ := N.backDiff_bound B D hM (baseFee_nonneg u) hd
    refine ⟨mul_nonneg (sub_nonneg.mpr ht) hl, ?_, ?_⟩
    · calc
        _ ≤ exp (9*s) * (H * exp (-7*s)) :=
          mul_le_mul (sub_le_self _ (exp_pos _).le)
            (hb.trans (mul_le_mul_of_nonneg_left hu.base hH)) hl (exp_pos _).le
        _ = H * exp (2*s) := by
          rw [mul_left_comm, ← exp_add, show 9*s + -7*s = 2*s by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right hHK (exp_pos _).le
    · rw [add_assoc, ← sub_le_iff_le_add', ← mul_sub]
      apply (N.center_step B D hM x huv hd hu.probe hv.probe ht).trans
      apply add_le_add _ le_rfl
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hu.resid hH)
        (mul_le_mul_of_nonneg_left hv.resid hH))
      rw [← two_mul, ← mul_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hk (by cash only [hs])

/-- Large-width bound: a unit of precision pays for passing to infinite
width if we shift the diagonal by that much on the support of x.
Uniformly in dimension, with a bound on the envelope and column ℓ¹ norm. -/
theorem uniform_large {ε : ℝ} (hε : 0 < ε) (H : ℝ) :
    ∀ᶠ t in atTop, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (B : WGraph ι) (D : QHerm ι) (x : QCol ι),
      exp 1 * N.M D ≤ H → (∑ i, ‖x i ()‖) ≤ H →
      ∀ d : ι → ℝ, 0 ≤ d → (∀ i, x i () ≠ 0 → ε ≤ d i) →
        N.R B (D - .diagonal d) x ≤ N.Rt B D x t + ε := by
  obtain ⟨K, hK, hHK, hk⟩ :
      ∃ K, 1 ≤ K ∧ H ≤ K ∧ 2 * H * (N.C * (8 * H)^2) ≤ K :=
    ⟨max 1 (max H _), le_max_left .., le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  filter_upwards [LargeStep.uniform (max 2 (16*H)) (zero_le_one.trans hK) hε] with t ht
  intro ι _ _ B D x hM hx d hd hs
  let e := (N.a / ε) • d
  have he : 0 ≤ e := smul_nonneg (div_nonneg N.a_pos.le hε.le) hd
  have he' (i) (hi : x i () ≠ 0) : 1 ≤ e i := by
    have ha : (1 : ℝ) ≤ N.a := by exact_mod_cast (show 1 ≤ N.a from N.pos)
    change 1 ≤ N.a / ε * d i
    cash only [ha, hε, hs i hi]
  specialize ht (N.large_step hK hHK hk B D x hM hx he he')
  have hm : D + N.widthDiag (-(ε • e)) = D - .diagonal d := by
    rw [← zero_sub (ε • e), widthDiag_sub, widthDiag_zero]
    unfold e
    rw [smul_smul, mul_div_cancel₀ _ hε.ne', widthDiag_a, ← add_sub_assoc, add_zero]
  apply ciSup_le
  intro T
  simpa only [hm, widthDiag_zero, add_zero] using ht T

end Large

/-! ## Moving-width probe estimate -/

section Moving

variable [N.CenterBasic]
variable (B : WGraph ι) {α : Type} {l : Filter α} {A : α → WGraph ι} {D : QHerm ι}

section Absorb
variable {ord : ι → ℕ} {m : α → QHerm ι} {E : QHerm ι}

private theorem Rt_absorb (h : N.Centering l ord A 0 D)
    (hm : Tendsto m l (𝓝 E)) (x : QCol ι) (t : ℝ) :
    Tendsto (fun n => N.Rt (B + A n) (m n) x t) l (𝓝 (N.Rt B (D + E) x t)) := by
  have ha : N.Centering l (Sum.elim ord (fun _ => 0)) (fun n => (A n).aug 0) 0
      (N.aug D 0 0) := by
    have e : Sum.elim (0 : ι → ℝ) (fun _ : Unit => 0) = 0 := by ext (i|_) <;> rfl
    simpa only [Pi.zero_apply, e] using! h.withProbe (p := fun _ => 0) (x := 0) 0 0
      (by simp [tendsto_const_nhds]) (by simp [tendsto_const_nhds])
      (by simp [tendsto_const_nhds]) (by simp [tendsto_const_nhds])
  have hp : Tendsto (fun n => (m n,x,t)) l (𝓝 (E,x,t)) := hm.prodMk_nhds tendsto_const_nhds
  have hm' := (N.continuous_aug.tendsto _).comp hp
  simp only [Function.comp_def] at hm'
  unfold Rt
  refine ((N.V_absorb B h hm).const_mul t).sub ?_
  simpa only [← Edges.aug_add, ← N.aug_add, zero_add] using
    N.V_absorb (B.aug 0) ha hm'

end Absorb

variable [N.Basic] [N.CenterInputs] [N.Compare] [N.CenterLimit] [N.CenterLoss] [N.CenterProj]

/-- Bounding infinite-width centered losses when the backgrounds themselves
vary by centering additions. Apply the large-width bound at a single
sufficiently large width, shifting each diagonal by fixed ε. Then absorb
the base additions via the fixed-width limit. -/
private theorem upper_diag [DecidableEq ι] {ord : ι → ℕ} {k : α → ι → ℝ}
    (h : N.Centering l ord A k D)
    (x : QCol ι) {ε s : ℝ} (hε : 0 < ε)
    (hs : N.R B (D + .diagonal (fun _ => ε)) x < s) :
    ∀ᶠ n in l, N.R (B + A n) (N.widthDiag (k n)) x < s := by
  let d (_ : ι) := ε
  let m n := N.widthDiag (k n) + .diagonal d
  let E := N.widthDiag (N.width D)
  have hm : Tendsto m l (𝓝 (E + .diagonal d)) :=
    ((N.continuous_widthDiag.tendsto _).comp h.widths).add_const _
  obtain ⟨H, hH⟩ := exists_gt (max (exp 1 * N.M (E + .diagonal d)) (∑ i, ‖x i ()‖))
  obtain ⟨hM, hx⟩ := max_lt_iff.mp hH
  obtain ⟨δ, hδ, hδε, hsδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ N.R B (D + .diagonal d) x + δ < s :=
    ⟨min ε ((s - N.R B (D + .diagonal d) x)/2), by cash only [hε, hs],
      min_le_left .., by cash only [hs]⟩
  obtain ⟨t, ht⟩ := (N.uniform_large hδ H).exists
  have hn : N.Centering l ord A 0 (D - E) := by
    refine h.changeWidths ?_ (fun i j hij => by simp [E, widthDiag, hij])
    rw [width_sub, width_widthDiag, sub_self]
    exact tendsto_const_nhds
  have ha := N.Rt_absorb B hn hm x t
  rw [← add_assoc, sub_add_cancel] at ha
  have hrs : N.Rt B (D + .diagonal d) x t + δ < s :=
    lt_of_le_of_lt (add_le_add (N.Rt_le ..) le_rfl) hsδ
  filter_upwards [(((N.continuous_M.tendsto _).comp hm).const_mul (exp 1)).eventually_lt_const hM,
    (ha.add_const δ).eventually_lt_const hrs] with n hn hr
  rw [show N.widthDiag (k n) = m n - .diagonal d by simp [m]]
  exact lt_of_le_of_lt (ht _ _ _ hn.le hx.le d (fun _ => hε.le) (fun _ _ => hδε)) hr

theorem centerLarge : N.CenterLarge where
  R_le_shift {ε} hε M m := by
    filter_upwards [N.uniform_large hε (max (exp 1 * M) (m * M))] with t ht
    intro ι _ _ B D x S hS hx hM hxM
    apply ht
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left hM (exp_pos _).le)
    · apply le_max_of_le_right
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · apply (Finset.sum_le_sum (fun i _ => hxM i)).trans
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) ((N.M_pos D).le.trans hM)
      · intro i _ hi; simp [hx i hi]
    · intro i; by_cases hi : i ∈ S <;> simp [hi, hε.le]
    · intro i hi; simp [show i ∈ S from Classical.byContradiction fun hn => hi (hx i hn)]
  loss_eventually_lt {ι α} _ _ {l ord A k D x p} B h {ε s} hε hs := by
    obtain ⟨r, hr, hrs⟩ := exists_between hs
    have hrp := (N.R_nonneg ..).trans_lt hr
    have he : Tendsto (fun n => ∑ i, N.discrepancy (p n i) (star (x i ()))) l (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = ∑ _ : ι, 0 by simp]
      refine tendsto_finsetSum _ fun i _ => ?_
      simpa using N.discrepancy_tendsto_add (h.q (show inl i ≠ inr () by simp))
        (h.err (inl i) (inr ())) 0 (star (x i ()))
    have hk := (continuous_envelope.tendsto _).comp h.probeBase.widths
    have hv := (((hk.const_mul (exp 1)).sqrt).mul he).const_add (√r)
    rw [mul_zero, add_zero] at hv
    filter_upwards [N.upper_diag B h.probeBase x hε hr,
      hv.eventually_lt_const (sqrt_lt_sqrt hrp.le hrs)] with n hn he
    intro t
    by_contra! hc
    exact not_lt_of_ge (sqrt_le_sqrt hc) <| (N.sqrt_loss_le _ _ _ x t).trans_lt
      ((add_le_add (sqrt_le_sqrt ((N.Rt_le _ _ _ t).trans hn.le)) le_rfl).trans_lt he)

end Moving

/-- Assembly of numerical centering. -/
theorem centered [N.Basic] [N.Compare] [N.CenterInputs] : N.Centered := by
  let := N.centerLimit
  let := N.centerBasic
  let := N.centerLoss
  let := N.centerProj
  let := N.centerTwo
  let := N.centerLarge
  exact {}

end OAI.NumberTheory.BSD.C09.Numerics
