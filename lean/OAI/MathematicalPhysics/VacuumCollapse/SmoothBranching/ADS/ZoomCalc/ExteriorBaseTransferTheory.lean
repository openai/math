module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Identification of symbolic and raw calculus

Provider of `TransferTheory`, using `ArcTheory`.

The first-order step is via mean values: hypothesized derivative readings
at the point give control on a small neighbourhood by underspill, hence
control of secants. We can iterate this because tame profiles *and* their
derivatives have readings at all representatives, again by mean values.

To relate prices of derivative norms, test on unit vectors.
To prove analyticity, use the line criterion and a classical Taylor
estimate: passage to prices works because the derivative estimate can be
tested at every internal point of a segment. Conversely, with analyticity
we iterate the symbolic first-order estimate and use derivative identification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

section
namespace TransferProof
open Ultra

variable {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-! ## Mean values -/

theorem slope {g : R → S} {x w : R} {d : S} {t M : ℝ} (ht : t ≠ 0)
    (h : ∀ s : ℝ, |s| ≤ |t| → DifferentiableAt ℝ g (x + s • w) ∧
      ‖fderiv ℝ g (x + s • w) w - d‖ ≤ M) :
    ‖t⁻¹ • (g (x + t • w) - g x) - d‖ ≤ M := by
  rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr ht), mul_comm _ ‖t‖, ← norm_smul, smul_sub,
    smul_inv_smul₀ ht, sub_right_comm]
  let I := Set.Icc (-|t|) |t|
  let f := fun s : ℝ => g (x + s • w) - s • d
  let df := fun s : ℝ => fderiv ℝ g (x + s • w) w - d
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt f (df s) I s := by
    have hw : HasDerivAt (fun s : ℝ => x + s • w) w s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add x
    have hd : HasDerivAt (fun s : ℝ => s • d) d s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const d
    exact (((h s (abs_le.mpr hs)).1.hasFDerivAt.comp_hasDerivAt s hw).sub hd).hasDerivWithinAt
  simpa only [f, zero_smul, add_zero, sub_zero] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun s hs => (h s (abs_le.mpr hs)).2)
      (show 0 ∈ I by simp [I]) (abs_le.mp (le_refl |t|))

theorem slope_ev {g : Hy (R → S)} {x w : Hy R} {d : Hy S} {t M : Hy ℝ}
    (ht : Ev (t ≠ 0))
    (h : ∀ s : Hy ℝ, Ev (|s| ≤ |t|) → Ev (DifferentiableAt ℝ g (x + s • w)) ∧
      Ev (‖fderiv ℝ g (x + s • w) w - d‖ ≤ M)) :
    Ev (‖t⁻¹ • (g (x + t • w) - g x) - d‖ ≤ M) := by
  have ha : Ev (∀ s : ℝ, |s| ≤ |t| → DifferentiableAt ℝ g (x + s • w) ∧
      ‖fderiv ℝ g (x + s • w) w - d‖ ≤ M) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_and.mpr (h s hs)
  filter_upwards [ht, ha] with _ ht ha using slope ht ha

section Derivative

variable [Zoom] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]
  {g : Hy (R → S)} {f : A → B} {U : Set A} {a v : A} {x w : Hy R} {b : B}

theorem flat_change {y : Hy R} (hx : Reads a x) (hy : Reads a y)
    (h : ∀ ⦃z : Hy R⦄, Reads a z →
      Ev (DifferentiableAt ℝ g z) ∧ Moderate ‖fderiv ℝ g z‖) :
    Flat ‖g y - g x‖ := by
  have hw : Reads (0 : A) (y-x) := by simpa only [sub_self] using hy.sub hx
  apply flat_iff.mpr
  intro p
  have hh := slope_ev (g := g) (x := x) (w := y-x) (d := 0) (M := stepR (p+1))
    (.of_forall one_ne_zero)
  simp only [abs_one, sub_zero, inv_one, one_smul, add_sub_cancel] at hh
  have hb : Ev (‖g y - g x‖ ≤ stepR (p+1)) := by
    apply hh
    intro s hs
    have hm : Moderate s := Budget.Bound.of_abs_le (by simpa only [abs_one])
    obtain ⟨_, hs'⟩ := hm.exists_value
    have hz : Reads a (x + s • (y-x)) := by
      simpa only [smul_zero, add_zero] using hx.add (hs'.smul hw)
    refine ⟨(h hz).1, ?_⟩
    filter_upwards [((hw.flat_norm_iff.mpr rfl).mul_left (h hz).2).lt (p+1)] with _ hb
    exact (ContinuousLinearMap.le_opNorm ..).trans ((le_abs_self _).trans hb.le)
  filter_upwards [hb, stepR_lt (lt_add_one p)] with _ hb hs
  rw [abs_norm]
  exact hb.trans_lt hs

theorem model_first
    (h : ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x →
      Moderate ‖g x‖ ∧ Ev (DifferentiableAt ℝ g x) ∧ Moderate ‖fderiv ℝ g x‖) :
    ModelsOn (shadowZ A B g) g U :=
  fun a ha _ hx => (h ha (.rep a)).1.reads_ofZ.of_flat_norm
    (flat_change (.rep a) hx fun _ hz => (h ha hz).2)

theorem first
    (m : ModelsOn f g U) (ha : NearZ a U) (hw : Reads v w)
    (h : ∀ ⦃x : Hy R⦄, Reads a x →
      Ev (DifferentiableAt ℝ g x) ∧ Reads b (fderiv ℝ g x w)) :
    HasDifZ f a v b := by
  intro p
  obtain ⟨r, hr⟩ := (Reads.zero (A := K)).underspill
    (fun s : ℝ => DifferentiableAt ℝ g (rep a + s • w) ∧
      ‖fderiv ℝ g (rep a + s • w) w - rep b‖ ≤ stepR p) (by
        intro s hs
        have hx : Reads a (rep a + s • w) := by
          simpa only [zero_smul, add_zero] using (Reads.rep a).add (hs.smul hw)
        refine (h hx).1.and ?_
        have hf := ((h hx).2.sub (.rep b)).norm_lt_stepR (p := p)
          (by rw [sub_self]; exact .zero)
        exact hf.mono fun h => h.le)
  simp only [sub_zero, Real.norm_eq_abs] at hr
  have m₀ := m ha.mem (.rep a)
  obtain ⟨q, hq⟩ := ha
  obtain ⟨u, hu⟩ := PriceFinite.exists_price v
  obtain ⟨l, hl⟩ := exists_gt (max r (q-u))
  rw [max_lt_iff] at hl
  refine ⟨l, fun t ht hn => ?_⟩
  have htU : a + t • v ∈ U := by
    apply hq
    change High q _
    rw [add_sub_cancel_left]
    exact ⟨_, sub_lt_iff_lt_add.mp hl.2, ht.smul hu⟩
  have rt := Reads.rep t
  have m₁ := m htU ((Reads.rep a).add (rt.smul hw))
  refine (((rt.inv hn).smul (m₁.sub m₀)).sub (.rep b)).price_norm_iff.mpr
    (.of_le (.of_forall (norm_nonneg _)) ?_)
  refine slope_ev (ev_not.mpr fun h => hn (rt.eq .zero h)) fun s hs => ?_
  apply ev_and.mp
  filter_upwards [hs, rt.price_raw_iff.mp ht r hl.1, hr] with _ hs ht hr
  exact hr s (hs.trans ht.le)

/-! ## Iteration -/

theorem reads_disc {n : ℕ} {v : Fin n → A} {w : Hy (Fin n → R)} {p : ℝ}
    (m : ModelsOn f g (disc p a)) (t : TameZ g (disc p a)) (hx : Reads a x) (hw : Reads v w) :
    Reads (iterZ n f a v) (iteratedFDeriv ℝ n g x w) := by
  have ha := (NearZ.disc p a).mem
  induction n generalizing f g with
  | zero =>
    simp only [iterZ_zero, iteratedFDeriv_zero_apply]
    exact m ha hx
  | succ n ih =>
    let d : Hy (R → S) := fun y => fderiv ℝ g y (w (Fin.last n))
    have hr := hw (Fin.last n)
    have td : TameZ d (disc p a) := by
      refine tameZ_iff.mpr fun _ hb _ hy => ?_
      simpa only [mul_one] using (t.jet hb hy).fderiv.clm_apply_const hr.moderate_norm
    have ms : ModelsOn (shadowZ A B d) d (disc p a) :=
      model_first fun _ hb _ hy => ⟨td.value hb hy, td.differentiable hb hy, td.first hb hy⟩
    have md : ModelsOn (fun b => difZ f b (v (Fin.last n))) d (disc p a) := by
      intro b hb y hy
      have nh : NearZ b (disc p a) := ⟨p, by rw [disc_eq hb]⟩
      beta_reduce
      rw [(first m nh hr (fun _ hy => ⟨t.differentiable hb hy, ms hb hy⟩)).difZ]
      exact ms hb hy
    rw [iterZ_succ']
    refine (ih (w := Fin.init w) md td (fun i => hw i.castSucc)).congr ?_
    filter_upwards [(t.fderiv ha hx n).1] with _ cd
    let L := ContinuousLinearMap.apply ℝ S (w (Fin.last n))
    change iteratedFDeriv ℝ n (L ∘ fderiv ℝ g) x _ = _
    rw [iteratedFDeriv_succ_apply_right, L.iteratedFDeriv_comp_left cd le_rfl]
    rfl

theorem reads
    {n : ℕ} {v : Fin n → A} {w : Hy (Fin n → R)}
    (m : ModelsOn f g U) (t : TameZ g U) (ha : NearZ a U)
    (hx : Reads a x) (hw : Reads v w) :
    Reads (iterZ n f a v) (iteratedFDeriv ℝ n g x w) :=
  let ⟨_, ha⟩ := ha
  reads_disc (fun _ h => m (ha h)) (t.mono ha) hx hw

end Derivative

/-! ## Testing derivative norm by evaluation -/

section Testing

variable {n : ℕ}

public theorem norm_by_test {L : R [×n]→L[ℝ] S} {s M : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M)
    (h : ∀ v : Fin n → R, (∀ i, ‖v i‖ ≤ s) → ‖L v‖ ≤ M) :
    ‖L‖ ≤ M / s ^ n := by
  apply ContinuousMultilinearMap.opNorm_le_bound (div_nonneg hM (pow_nonneg hs.le n))
  intro w
  let c := fun i => ‖w i‖/s
  have hc (i) : 0 ≤ c i := div_nonneg (norm_nonneg _) hs.le
  let v := fun i => (c i)⁻¹ • w i
  have hw (i) : ‖v i‖ ≤ s ∧ c i • v i = w i := by
    by_cases hi : w i = 0
    · simp [v, hi, hs.le]
    have hpos : 0 < c i := div_pos (norm_pos_iff.mpr hi) hs
    refine ⟨?_, smul_inv_smul₀ hpos.ne' _⟩
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_le_iff₀ hpos]
    exact (div_mul_cancel₀ _ hs.ne').ge
  conv_lhs => rw [← funext fun i => (hw i).2]
  rw [L.map_smul_univ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => hc i))]
  refine (mul_le_mul_of_nonneg_left (h v (fun i => (hw i).1))
    (Finset.prod_nonneg (fun i _ => hc i))).trans ?_
  simp only [c, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm _ M]

theorem bound_prod {ι : Type} [Fintype ι] {f g : Hy (ι → ℝ)} {b : Budget}
    (h : ∀ i, f i ≲[b] g i) :
    (∏ i, f i) ≲[b] (∏ i, g i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .rfl
  | insert _ _ hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _).mul ih

theorem multilinear_bound_iff {L : Hy (R [×n]→L[ℝ] S)} {s M : Hy ℝ} {b : Budget}
    (hs : Ev (0 < s)) :
    ‖L‖ ≲[b] (M / s^n) ↔ ∀ v : Hy (Fin n → R), (∀ i, ‖v i‖ ≲[b] s) → ‖L v‖ ≲[b] M := by
  constructor
  · intro h v hv
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm v)))
      ((h.mul (bound_prod hv)).trans (.of_abs_le ?_))
    filter_upwards [hs] with _ hs
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_mul_cancel₀ _ (pow_pos hs n).ne']
  · intro h
    obtain ⟨C, hc, hp, hC⟩ := b.uniform (fun v => ∀ i, ‖v i‖ ≤ s) (fun v => ‖L v‖) (fun _ => M)
      (fun v hv => h v (fun i => .of_le (.of_forall (norm_nonneg _)) (hv.all i)))
    refine ⟨C, hc, hp, ?_⟩
    filter_upwards [hs, hp, hC] with _ hs hp hC
    rw [abs_norm, abs_div, abs_of_pos (pow_pos hs n), ← mul_div_assoc]
    exact norm_by_test hs (mul_nonneg hp.le (abs_nonneg _))
      fun v hv => (le_abs_self _).trans (hC v hv)

public theorem multilinear_unit_iff {L : Hy (R [×n]→L[ℝ] S)} {M : Hy ℝ} {b : Budget} :
    ‖L‖ ≲[b] M ↔ ∀ v : Hy (Fin n → R), (∀ i, ‖v i‖ ≲[b] 1) → ‖L v‖ ≲[b] M := by
  simpa only [one_pow, div_one] using
    (multilinear_bound_iff (L := L) (M := M) (b := b) (.of_forall zero_lt_one))

variable [Zoom] {p r : ℝ}

public theorem stepR_pow [UIdx] (p : ℝ) (n : ℕ) : stepR p ^ n = stepR (n*p) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, stepR_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, stepR_add]

theorem multilinear_rate_iff {L : Hy (R [×n]→L[ℝ] S)} :
    ‖L‖ ≲[thin] stepR (p-n*r) ↔
    ∀ v : Hy (Fin n → R), (∀ i, ‖v i‖ ≲[thin] stepR r) → ‖L v‖ ≲[thin] stepR p := by
  rw [← multilinear_bound_iff (.of_forall (stepR_pos r))]
  simp only [stepR_pow, sub_eq_add_neg, stepR_add, stepR_neg, div_eq_mul_inv]

theorem boxRate_const {ι : Type} [Fintype ι]
    {g : Hy ((ι → ℝ) → S)} {U : Set (ι → K)} :
    BoxRateZ g U p (fun _ => r) ↔ RateZ g U p r := by
  simp only [BoxRateZ, RateZ, multilinear_rate_iff, bound_pi_iff]

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]

theorem multilinear_price_iff {L : Hy (R [×n]→L[ℝ] S)} {F : (Fin n → A) → B}
    (h : ∀ ⦃v⦄ ⦃w : Hy (Fin n → R)⦄, Reads v w → Reads (F v) (L w)) :
    ‖L‖ ≲[thin] stepR (p-n*r) ↔ ∀ v, Price r v → Price p (F v) := by
  rw [multilinear_rate_iff]
  constructor
  · intro hL v hv
    have hw := Reads.rep v
    exact (h hw).price_norm_iff.mpr (hL _ (fun i => (hw i).price_norm_iff.mp (hv i)))
  · intro hF w hw
    choose v hv using fun i => (Moderate.of_thin (hw i)).exists_norm_value (A := A)
    exact (h (show Reads v w from hv)).price_norm_iff.mp
      (hF _ (fun i => (hv i).price_norm_iff.mpr (hw i)))

theorem unit_price {L : Hy (R [×n]→L[ℝ] S)} {F : (Fin n → A) → B}
    (h : ∀ ⦃v⦄ ⦃w : Hy (Fin n → R)⦄, Reads v w → Reads (F v) (L w)) :
    ‖L‖ ≲[thin] stepR p ↔ ∀ v, Price 0 v → Price p (F v) := by
  rw [← multilinear_price_iff h, mul_zero, sub_zero]

variable {f f' : A → B} {g g' : Hy (R → S)} {U U' : Set A} {a a' : A} {x x' : Hy R}

theorem price_iter
    (m : ModelsOn f g U) (t : TameZ g U) (ha : NearZ a U) (hx : Reads a x) :
    ‖iteratedFDeriv ℝ n g x‖ ≲[thin] stepR p ↔
      ∀ v, Price 0 v → Price p (iterZ n f a v) :=
  unit_price fun _ _ => reads m t ha hx

theorem price_iter_sub
    (m : ModelsOn f g U) (t : TameZ g U) (ha : NearZ a U) (hx : Reads a x)
    (m' : ModelsOn f' g' U') (t' : TameZ g' U') (ha' : NearZ a' U') (hx' : Reads a' x') :
    ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g' x'‖ ≲[thin] stepR p ↔
      ∀ v, Price 0 v → Price p (iterZ n f a v - iterZ n f' a' v) :=
  unit_price fun _ _ hw => (reads m t ha hx hw).sub (reads m' t' ha' hx' hw)

end Testing

/-! ## Taylor along lines -/

theorem path_deriv {g : R → S} {x w : R} {s t : ℝ} {k : ℕ}
    (h : ContDiffAt ℝ k g (x + s • (t • w))) :
    iteratedDeriv k (fun u => g (x + u • (t • w))) s =
      t ^ k • iteratedFDeriv ℝ k g (x + s • (t • w)) (fun _ => w) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (t • w)
  have hc : ContDiffAt ℝ k (fun y => g (x + y)) (L s) :=
    h.comp (L s) (contDiffAt_const.add contDiffAt_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have he := iteratedFDeriv_comp_clm L hc
  beta_reduce at he
  rw [iteratedFDeriv_comp_add_left] at he
  change iteratedFDeriv ℝ k (fun u => g (x + L u)) s _ = _
  rw [he]
  change iteratedFDeriv ℝ k g (x + s • (t • w)) (fun _ => (1 : ℝ) • (t • w)) = _
  simp only [one_smul]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem taylor {g : R → S} {x w : R} {t M : ℝ} {n : ℕ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n+1 : ℕ) g (x + s • (t • w)) ∧
      ‖t^(n+1) • iteratedFDeriv ℝ (n+1) g (x + s • (t • w)) (fun _ => w)‖ ≤ M) :
    ‖g (x + t • w) - ∑ i ∈ Finset.range (n+1),
      t^i • (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i g x (fun _ => w)‖ ≤ M := by
  let I := Set.Icc (0 : ℝ) 1
  let f := fun s : ℝ => g (x + s • (t • w))
  have hc (s) (hs : s ∈ I) : ContDiffAt ℝ (n+1 : ℕ) f s :=
    (h s hs).1.comp s (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hd (s) (hs : s ∈ I) (i : ℕ) (hi : i ≤ n+1) :
      iteratedDerivWithin i f I s =
        t^i • iteratedFDeriv ℝ i g (x + s • (t • w)) (fun _ => w) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hc s hs).of_le (Nat.cast_le.mpr hi)) hs]
    exact path_deriv ((h s hs).1.of_le (Nat.cast_le.mpr hi))
  have he : taylorWithinEval f n I 0 1 = ∑ i ∈ Finset.range (n+1),
      t^i • (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i g x (fun _ => w) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hd 0 ⟨le_rfl, zero_le_one⟩ i (Finset.mem_range.mp hi).le,
      zero_smul, add_zero, sub_zero, one_pow, mul_one, smul_comm]
  have hc' : ContDiffOn ℝ (n + 1) f I := by
    rw [← Nat.cast_succ]
    exact fun s hs => (hc s hs).contDiffWithinAt
  rw [← he, ← show f 1 = g (x + t • w) by simp only [f, one_smul]]
  refine (taylor_mean_remainder_bound (C := M) zero_le_one hc' ⟨zero_le_one, le_rfl⟩
    (fun s hs => ?_)).trans ?_
  · rw [hd s hs _ le_rfl]; exact (h s hs).2
  rw [sub_zero, one_pow, mul_one]
  exact div_le_self hM (by exact_mod_cast n.factorial_pos)

variable [Zoom] {B : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]

theorem arc_line (g : Hy (R → S)) (x w : Hy R) (p : ℝ) {f : K → B}
    (h : ∀ ⦃t⦄, t ∈ delta → ∀ ⦃s : Hy ℝ⦄, Reads t s →
      Reads (f t) (g (x + s • w)) ∧
      ∀ n : ℕ, Ev (ContDiffAt ℝ n g (x + s • w)) ∧
        ‖iteratedFDeriv ℝ n g (x + s • w) (fun _ => w)‖ ≲[thin] stepR p) :
    Arc f := by
  apply arc_of_approx
  intro r hr q
  have hc (i : ℕ) : ∃ c : B, Reads c
      ((i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i g x (fun _ => w)) := by
    have h₀ := ((h zero_mem_delta .zero).2 i).2
    simp only [zero_smul, add_zero] at h₀
    obtain ⟨_, he⟩ := (Moderate.of_thin h₀).exists_norm_value (A := B)
    exact ⟨_, (Reads.real _).smul he⟩
  choose c hc using hc
  obtain ⟨n, hn⟩ := Archimedean.arch (q-p) hr
  have hq : q < (n+1 : ℕ) * r + p := by
    rw [nsmul_eq_mul] at hn
    rw [Nat.cast_succ, add_mul, one_mul]
    exact sub_lt_iff_lt_add.mp (hn.trans_lt (lt_add_of_pos_right _ hr))
  refine ⟨fun t => ∑ i ∈ Finset.range (n+1), t^i • c i,
    .sum (fun i _ => (.smul (Arc.id.pow i) (.const _))), fun t ht => ?_⟩
  have rt := Reads.rep t
  have hseg : Ev (∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n+1 : ℕ) g (x + s • (rep t • w)) ∧
      ‖rep t ^ (n+1) • iteratedFDeriv ℝ (n+1) g (x + s • (rep t • w)) (fun _ => w)‖ ≤ stepR q) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have hs' : s ≲[thin] 1 :=
      .of_le (hs.mono fun h => h.1) (hs.mono fun h => h.2)
    have hb := hs'.mul_left (rt.price_iff.mp ht)
    obtain ⟨z, hz⟩ := (Moderate.of_thin hb).exists_value
    obtain ⟨cd, bd⟩ := (h ⟨r, hr, hz.price_iff.mpr hb⟩ hz).2 (n+1)
    simp only [← mul_smul]
    refine cd.and ?_
    obtain ⟨a, ha⟩ := (Moderate.of_thin bd).exists_norm_value (A := B)
    exact (((rt.pow (n+1)).smul ha).norm_lt_stepR
      ⟨_, hq, (ht.pow _).smul (ha.price_norm_iff.mpr bd)⟩).mono fun e => e.le
  refine ((h ⟨r, hr, ht⟩ rt).1.sub
    (.sum fun i _ => (rt.pow i).smul (hc i))).price_norm_iff.mpr ?_
  exact .of_le (.of_forall (norm_nonneg _)) (hseg.mono fun h => taylor (stepR_pos q).le h)

/-! ## Analyticity and rates -/

variable [ArcTheory] {p : ℝ}

section Disc
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f : A → B} {a : A} {r : ℝ}

omit [Reps B S] [RepsCart B S] in
theorem iter_price {U : Set A} {n : ℕ} {v : Fin n → A}
    (h : Hol f U) (hp : ∀ y ∈ U, Price p (f y))
    (hu : WideZ U) (ha : a ∈ U)
    (hv : ∀ i, ∀ y ∈ U, ∀ t ∈ delta, y + t • v i ∈ U) :
    Price p (iterZ n f a v) := by
  induction n generalizing f with
  | zero => rw [iterZ_zero]; exact hp a ha
  | succ n ih =>
    rw [iterZ_succ']
    exact ih (h.hol_difZ_const hu _)
      (fun y hy => h.price_difZ_line hp (hv _ y hy))
      (fun i => hv i.castSucc)

variable [Reps A R] [RepsCart A R] {g : Hy (R → S)}

theorem hol_disc (m : ModelsOn f g (disc r a)) (t : RateZ g (disc r a) p r) :
    Hol f (disc r a) := by
  refine hol_of_line fun y hy v hv =>
    arc_line g (rep y) (rep v) p (fun u hu s hs => ?_)
  have hz := (disc_eq hy).subset (mapsTo_line_disc y hv hu)
  have hx := (Reads.rep y).add (hs.smul (.rep v))
  refine ⟨m hz hx, fun n => ?_⟩
  have hn := t hz hx n
  exact ⟨hn.1, multilinear_rate_iff.mp hn.2 _ (fun _ => (Reads.rep v).price_norm_iff.mp hv)⟩

theorem rate_disc (m : ModelsOn f g (disc r a)) (t : TameZ g (disc r a))
    (h : Hol f (disc r a)) (hp : ∀ y ∈ disc r a, Price p (f y)) :
    RateZ g (disc r a) p r := by
  intro b hb x hx n
  have hw := WideZ.disc r a
  refine ⟨(t hb hx n).1,
    (multilinear_price_iff (fun _ _ => reads m t (hw.near hb) hx)).mpr fun v hv => ?_⟩
  exact iter_price h hp hw hb fun i y hy _ hu =>
    (disc_eq hy).subset (mapsTo_line_disc y (hv i) hu)

end Disc

theorem arc_delta {f : K → B} {g : Hy (ℝ → S)}
    (m : ModelsOn f g delta) (t : RateZ g delta p 0) : Arc f := by
  rw [delta_eq_disc] at m t
  exact hol_disc m t Arc.id (fun _ ht => delta_eq_disc.subset ht)

section Box
variable {ι : Type} [Fintype ι] {r : ι → ℝ} {a : ι → K}
  {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}

theorem hol_box (m : ModelsOn f g (box r a)) (t : BoxRateZ g (box r a) p r) :
    Hol f (box r a) := by
  refine hol_of_line_box fun y hy v hv =>
    arc_line g (rep y) (rep v) p (fun u hu s hs => ?_)
  have hz := (box_eq hy).subset (mapsTo_line_box y hv hu)
  have hx := (Reads.rep y).add (hs.smul (.rep v))
  refine ⟨m hz hx, fun n => ?_⟩
  have hn := t hz hx n
  exact ⟨hn.1, hn.2 _ (fun _ i => (Reads.rep v i).price_iff.mp (hv i))⟩

theorem rate_box (m : ModelsOn f g (box r a)) (t : TameZ g (box r a))
    (h : Hol f (box r a)) (hp : ∀ y ∈ box r a, Price p (f y)) :
    BoxRateZ g (box r a) p r := by
  intro b hb x hx n
  have hw := WideZ.box r a
  refine ⟨(t hb hx n).1, fun w hn => ?_⟩
  choose v hv using fun j i => (Moderate.of_thin (hn j i)).exists_value
  refine (reads m t (hw.near hb) hx (show Reads v w from hv)).price_norm_iff.mp ?_
  exact iter_price h hp hw hb fun j y hy _ hu =>
    (box_eq hy).subset (mapsTo_line_box y (fun i => (hv j i).price_iff.mpr (hn j i)) hu)

end Box
end TransferProof
end

public section

open TransferProof in
theorem transferTheory [ArcTheory] : TransferTheory where
  models_shadowZ_of_first := model_first
  hasDifZ_of_first := first
  reads_iterZ := reads
  price_iter_iff := price_iter
  price_iter_sub_iff := price_iter_sub
  boxRateZ_const_iff := boxRate_const
  arc_of_rate_line := arc_line
  arc_of_rate := arc_delta
  hol_of_rate := hol_disc
  hol_of_boxRate := hol_box
  rate_of_hol := rate_disc
  boxRate_of_hol := rate_box

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.transferTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
