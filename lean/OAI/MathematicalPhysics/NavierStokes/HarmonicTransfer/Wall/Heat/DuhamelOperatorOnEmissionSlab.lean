module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.KernelForEmissionSlab
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeeleyExtensionForShortSlab

/-!
# Heat Duhamel operator on the emission slab

The `Kernel` inputs from `Symbol` meet the requirements of the
generic `Duhamel` construction and its equation lemma
`pd_time_polynomial`. After Seeley extension we have the
right endpoint behavior to apply this lemma; moreover the
solution satisfies estimates with smoothing and startup.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.Heat

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

@[expose] public section

/-- Time rate for which the extension keeps this rate and is
accurate throughout (including collar). -/
def slow (r : ℝ) (f : TrigonometricField slab) : Prop :=
  ‖emissionTimescale‖⁻¹ ≤ r ∧ Time.radius < r⁻¹ ∧ TrigonometricField.Rate (1, 0) (fun _ => r) f

end

def emission : Window where
  src := fullTime
  dst := timeTile
  freq := ‖K‖
  width := ‖emissionTimescale‖
  lags := ball
  stop := Side.stop
  freq_pos := norm_pos_iff.mpr (cpowN_pos _).ne'
  width_pos := nTpos
  cap_le := Subset.rfl
  cap_width _ h := (Time.mem_cap.mp h).trans (Time.cap_le.trans Time.radius_lt.le)
  open_lags := ball_open
  sub := fun b _ hd => b.interval_ball hd
  short := Side.stop_ball
  lands := fun _ _ => trivial

namespace Kernel

variable {n : ℕ} {c t d k : 𝓡} {b : Side} (L : Kernel n c)

def duhamel : Duhamel emission where
  sym b t d := L.sym b (t - d) d
  family b := by
    apply (L.family b).comp (φ := fun p : Space => (p.1 - p.2, p.2)) (by fun_prop)
    exact fun _ h => ⟨ball_sub (ball_dom h.1) h.2, h.2⟩
  jet b t d ht hd k := by
    have hd' := b.interval_ball hd
    have hj := L.jet b (ball_sub (ball_dom ht) hd') hd' k
    apply (hj.mono (gate_le_one ..)).comp (f := fun p => (p.1 - d, p.2)) (x := (t, k))
    have h0 : 0 ∈ ball ×ˢ testBall ‖k‖ := ⟨ball_zero, norm_zero.trans_le (norm_nonneg _)⟩
    have he : (fun p : Space => (p.1 - d, p.2)) = fun p => p + (-d, 0) := by
      funext p
      rcases p with ⟨v, j⟩
      simp [sub_eq_add_neg]
    rw [he]
    exact (PositiveOrderJetBound.id h0 Subset.rfl).add_const _

lemma norm_symbol (ht : t ∈ timeTile.dom) (hd : d ∈ ball) (k) :
    JetBound (testBall ‖k‖) (L.duhamel.sym b t d) k (gate n c d k) :=
  (L.jet b (ball_sub (ball_dom ht) hd) hd k).right fun _ h => ⟨ball_zero, h⟩

lemma dsym (ht : t ∈ timeTile.dom) (hd : d ∈ b.interval) :
    L.duhamel.dsym b t d k = (c * k ^ n) • L.duhamel.sym b t d k := by
  unfold Duhamel.dsym
  apply HasDerivAt.deriv
  simp only [duhamel, sub_sub_cancel]
  apply HasDerivAt.comp_sub_const (f := fun y => L.sym b (t - d) y k)
  rw [sub_sub_cancel]
  exact L.ode (by rwa [sub_add_cancel]) hd k

def op : TrigonometricField slab →L[𝓒] TrigonometricField slab :=
  L.duhamel.op.comp (Seeley.op (b := zTile))

section

lemma star_op {c' : 𝓡} (L' : Kernel n c')
    (h : ∀ b v d k, star (L.sym b v d (-k)) = L'.sym b v d k)
    (f : TrigonometricField slab) : L.op (star f) = star (L'.op f) := by
  change L.duhamel.op (Seeley.op (b := zTile) (star f)) = _
  rw [Seeley.op_star]
  exact L.duhamel.op_star L'.duhamel (fun b _ _ _ _ => h b _ _) _

lemma commute_pd (f : TrigonometricField slab) :
    TrigonometricField.pd dzDir (L.op f) = L.op (TrigonometricField.pd dzDir f) := by
  change TrigonometricField.pd dzDir (L.duhamel.op (Seeley.op (b := zTile) f)) = _
  erw [L.duhamel.pd_space]
  exact congrArg L.duhamel.op (Seeley.pd_op f 1)

lemma commute (f : TrigonometricField slab) (j) : mom j (L.op f) = L.op (mom j f) :=
  inter_mom f _ L.commute_pd j

lemma silent_op {f : TrigonometricField slab}
    (hf : TrigonometricField.Silent f) : TrigonometricField.Silent (L.op f) := by
  rintro ⟨t, z⟩ ⟨ht, _⟩ h
  rw [Frame.t_base] at h
  let g := Seeley.op (b := zTile) f
  refine (L.duhamel.op_apply g (x := (t, z)) ⟨ht, trivial⟩).trans (Window.both_zero ?_)
  intro b d hd
  let v := t - d
  change cmul (L.sym b v d) (row g v) z = 0
  by_cases hy : row g v = 0
  · rw [hy, cmul_zero, Pi.zero_apply]
  have e : Early (v + d) := by rwa [show v + d = t from sub_add_cancel ..]
  have ne : ¬ Early v := fun he => hy (funext (fun x =>
    Seeley.op_early f (x := x) trivial
      (fun s hs h => hf (s, x) ⟨hs, trivial⟩ (by rwa [Frame.t_base])) he))
  have hv : v ≤ 21 * emissionTimescale := le_of_not_gt (fun hh => hy (funext (fun _ =>
    Seeley.op_zero_right f hh.le trivial)))
  rw [L.early hv hd e ne, zero_cmul, Pi.zero_apply]

lemma pde {r f} (hf : slow r f) :
    TrigonometricField.pd dtDir (L.op f) - c • mom n (L.op f) = f := by
  have hj : L.duhamel.Jump := fun _ _ _ hk => L.jump _ hk
  let g := Seeley.op (b := zTile) f
  apply TrigonometricField.ext
  rintro ⟨t, z⟩ ⟨ht, _⟩
  have endpt (b) : row g (t - emission.stop b) = 0 := by
    funext x
    cases b
    · exact Seeley.op_zero_left f (Side.past_endpoint ht) trivial
    · exact Seeley.op_zero_right f (Side.future_endpoint ht) trivial
  exact (L.duhamel.pd_time_polynomial (z := z) g n c hj ht endpt
      (fun _ _ hd _ => L.dsym ht hd)).trans
    (Seeley.op_agree r hf.1 hf.2.1 hf.2.2 ht trivial)

end

/-! ## Smoothing estimates -/

variable {w : ℝ}

private lemma cmul_compact {m f} (hm : Test m) (hf : Regular f)
    {A R Q : ℝ} (hR : 0 ≤ R)
    (hs : ∀ k, JetBound (testBall ‖k‖) m k A)
    (hs' : ∀ k, ‖k‖ * ‖m k‖ ≤ A * w)
    (hc : ∀ z, R * w * ‖f z‖ ≤ Q)
    (hfar : ∀ z, R < ‖z‖ → ‖f z‖ ≤ Q)
    (z : 𝓡) : ‖cmul m f z‖ ≤ A * Q := by
  classical
  have hg : Regular (fun y => f (z - y)) := hf.after ((RegularOn.const z).sub RegularOn.id)
  refine norm_whole_le_of_centers (hm.icft.whole.mul_right hg.ni) {0, z} ?_
  intro y
  simp only [Pi.mul_apply]
  have hA := (hs 0).nonneg
  rcases lt_or_ge R ‖z - y‖ with h | h
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero, norm_mul, ← mul_assoc]
    exact mul_le_mul (norm_mul_icft_le hm hs _) (hfar _ h) (norm_nonneg _) hA
  · refine ⟨z, by simp, ?_⟩
    rw [norm_mul, norm_sub_rev, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul h (norm_icft_le hm.whole hs' _) (norm_nonneg _) hR) (norm_nonneg _)).trans ?_
    rw [mul_left_comm R, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc _) hA

/-- The parabolic cutoff lets us pay up to n spatial derivatives by
charging `w` for each. The factor `d` here is crucial: in the lag integral
we'll use the width estimate centered at zero, so we can put this
factor directly on the symbol. -/
private lemma gate_pay (hw : 0 < w) (hc : 1 ≤ ‖emissionTimescale‖ * ‖c‖ * w ^ n)
    (hd : d ∈ ball) {j} (hj : j ≤ n) (k) :
    ‖d‖ * (‖k‖ ^ j * gate n c d k) ≤ ‖emissionTimescale‖ * w ^ j := by
  rw [gate]
  split
  case isFalse => rw [mul_zero, mul_zero]; positivity
  rename_i hg
  rw [mul_one]
  rcases le_total ‖k‖ w with h | h
  · exact mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) nTpos.le
  have hk : 1 ≤ ‖k‖ / w := (one_le_div hw).mpr h
  rw [← div_le_iff₀ (pow_pos hw j), mul_div_assoc, ← div_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hj) (norm_nonneg _)).trans ?_
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hw n)]
  have hp : 0 < ‖c‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h
    rw [← h, mul_zero, zero_mul] at hc
    exact one_pos.not_ge hc
  rw [← mul_le_mul_iff_right₀ hp, ← mul_assoc, mul_comm ‖c‖, ← mul_assoc ‖c‖, mul_comm ‖c‖]
  exact hg.trans hc

private def wt (j : ℕ) (b : Side) (t d : 𝓡) : 𝓡 → 𝓒 := (d : 𝓒) • weight j (L.duhamel.sym b t d)

private lemma wt_test (ht : t ∈ timeTile.dom) (hd : d ∈ ball) (j) :
    Test (L.wt j b t d) := by
  exact (weight_test (L.duhamel.test ht hd) j).smul _

private lemma wt_jet (hw : 0 < w) (hc : 1 ≤ ‖emissionTimescale‖ * ‖c‖ * w ^ n) (ht : t ∈ timeTile.dom)
    (hd : d ∈ ball) {j} (hj : j ≤ n) (k) :
    JetBound (testBall ‖k‖) (L.wt j b t d) k (‖emissionTimescale‖ * w ^ j) :=
  ((JetBound.const d).ofReal.mul (weight_jet (L.norm_symbol ht hd k) j)).mono (gate_pay hw hc hd hj k)

private lemma wt_extra (hw : 0 < w)
    (hc : 1 ≤ ‖emissionTimescale‖ * ‖c‖ * w ^ n) (ht : t ∈ timeTile.dom)
    (hd : d ∈ ball) {j} (hj : j < n) (k) :
    ‖k‖ * ‖L.wt j b t d k‖ ≤ ‖emissionTimescale‖ * w ^ j * w := by
  have e : L.wt (j + 1) b t d k = (k : 𝓒) * L.wt j b t d k := by
    simp only [wt, weight, Pi.smul_apply, smul_eq_mul]
    rw [pow_succ', mul_assoc, mul_left_comm]
  have h := (L.wt_jet (b := b) hw hc ht hd hj k).norm
  rw [e, norm_mul, pow_succ, ← mul_assoc] at h
  simpa using h

private lemma moment_bound (f : TrigonometricField slab) {j} {Q : ℝ}
    (h : ∀ b t, t ∈ timeTile.dom → ∀ d ∈ ball, ∀ z,
      ‖cmul (L.wt j b t d) (row (Seeley.op (b := zTile) f) (t - d)) z‖ ≤ Q) :
    ‖mom j (L.op f)‖ ≤ Q := by
  let g : emission.In := Seeley.op (b := zTile) f
  change ‖mom j (L.duhamel.op g)‖ ≤ Q
  rw [L.duhamel.mom_op]
  apply TrigonometricField.norm_le
  rintro ⟨t, z⟩ hx
  rw [L.duhamel.op_apply _ hx]
  apply Window.both_bound (L.duhamel.ok_lag _ hx)
  intro b d hd
  have hd' := emission.sub b hd
  rw [L.duhamel.mom_lag g j b hx.1 hd']
  have hp : ‖cmul (L.wt j b t d) (row g (t - d)) z‖ ≤ Q := h b t hx.1 d hd' z
  rw [wt, smul_cmul (weight_test (L.duhamel.test hx.1 hd') j)
    (regular_row g (emission.lands hx.1 hd')), Pi.smul_apply, norm_smul] at hp
  simpa using hp

private lemma norm_row_src (f : TrigonometricField slab)
    (v z) : ‖row (Seeley.op (b := zTile) f) v z‖ ≤ ‖f‖ :=
  (TrigonometricField.norm_apply_le _ _).trans (Seeley.norm_op_le f)

lemma gain (hw : 0 < w) (hc : 1 ≤ ‖emissionTimescale‖ * ‖c‖ * w ^ n)
    (f : TrigonometricField slab) {j} (hj : j ≤ n) :
    ‖mom j (L.op f)‖ ≤ ‖emissionTimescale‖ * w ^ j * ‖f‖ :=
  L.moment_bound f fun _ _ ht _ hd =>
    norm_cmul_le (L.wt_test ht hd j) (regular_row _ trivial)
      (L.wt_jet hw hc ht hd hj) (norm_row_src f _)

/-- Compactness gain below order `n`. See `Second.estimate` below. -/
lemma estimate {R Q : ℝ} (hw : 0 < w) (hc : 1 ≤ ‖emissionTimescale‖ * ‖c‖ * w ^ n) (hR : 0 ≤ R)
    (f : TrigonometricField slab) (hcore : R * w * ‖f‖ ≤ Q)
    (hfar : ∀ t ∈ timeTile.dom, ∀ z : 𝓡, R < ‖z‖ → ‖f (t, z)‖ ≤ Q) (j) (hj : j < n) :
    ‖mom j (L.op f)‖ ≤ ‖emissionTimescale‖ * w ^ j * Q := by
  apply L.moment_bound
  intro b t ht d hd
  refine cmul_compact (L.wt_test ht hd j)
    (regular_row (Seeley.op (b := zTile) f) (t := t - d) trivial) hR
    (L.wt_jet hw hc ht hd hj.le) (L.wt_extra hw hc ht hd hj) ?_ ?_
  · exact fun _ => (mul_le_mul_of_nonneg_left
      (norm_row_src f _ _) (mul_nonneg hR hw.le)).trans hcore
  · exact fun z hz => Seeley.bound_op f trivial (fun s hs => hfar s hs z hz) _

lemma rate_time {r f} (hf : slow r f) : slow r (L.op f) := by
  obtain ⟨A, hA⟩ := Seeley.rate_time_op r hf.1 hf.2.1 hf.2.2
  have hp := (inv_pos.mpr nTpos).trans_le hf.1
  refine ⟨hf.1, hf.2.1, ‖emissionTimescale‖ * A, ?_⟩
  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_left_iff_cjet hp hx).mpr
  have hw : r⁻¹ ≤ ‖emissionTimescale‖ := by
    simpa only [inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr nTpos)).mpr hf.1
  refine L.duhamel.jet_time hx.1 (inv_pos.mpr hp).le hw ?_ z
  intro _ d _ z
  have hm : (t - d, z) ∈ (fullTime.prod zTile).dom := ⟨trivial, trivial⟩
  exact (TrigonometricField.rateAt_left_iff_cjet hp hm).mp (hA _ hm)

lemma rate {f} (ρ : 𝓡 → ℝ) (hρ : ∀ z, 0 < ρ z)
    (stable : ∀ z y, ‖y - z‖ < (ρ z)⁻¹ → ρ y ≤ ρ z)
    (hf : TrigonometricField.Rate (0, 1) (fun x => ρ x.2) f) :
    TrigonometricField.Rate (0, 1) (fun x => ρ x.2) (L.op f) := by
  let g := Seeley.op (b := zTile) f
  obtain ⟨A, hA⟩ := Seeley.rate_op hf
  refine ⟨‖emissionTimescale‖ * max A ‖g‖, ?_⟩
  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_right_iff_cjet (hρ z) hx).mpr
  refine L.duhamel.jet_space hx.1 (inv_pos.mpr (hρ z)) (le_max_right ..) ?_
  intro b d _ _ y hy
  have hm : (t - d, y) ∈ (fullTime.prod zTile).dom := ⟨trivial, trivial⟩
  have hj := (TrigonometricField.rateAt_right_iff_cjet (hρ y) hm).mp (hA _ hm)
  exact (hj.mono (le_max_left ..)).mono_set
    (fun _ h => le_trans h ((inv_le_inv₀ (hρ z) (hρ y)).mpr (stable z y hy)))

end Kernel

/-!
## Factorized column Green function

We solve `∂t² - c² (-i∂z)^{2n}` by factoring into two first-order
operators and applying the previous Green operators in succession.
All compact-source estimates survive up to one below full order.
-/

public section

variable {n : ℕ}

namespace Second

variable (hn : 0 < n)

/-- Column Green operator. For even n, commutes with conjugation.
For odd n (the two factors are not separately real), use opposite
signs of c on a conjugate pair of modes. -/
def solve (c : 𝓡) : TrigonometricField slab →L[𝓒] TrigonometricField slab :=
  (standard hn (-c)).op.comp (standard hn c).op

lemma conj (c : 𝓡) (f : TrigonometricField slab) :
    solve hn c (star f) = star (solve hn (c * (-1) ^ n) f) := by
  have h (d g) : (standard hn d).op (star g) = star ((standard hn (d * (-1) ^ n)).op g) :=
    (standard hn d).star_op _ (star_standard hn d) g
  simp only [solve, ContinuousLinearMap.comp_apply, h]
  rw [neg_mul]

lemma early (c : 𝓡) {f : TrigonometricField slab}
    (hf : TrigonometricField.Silent f) : TrigonometricField.Silent (solve hn c f) :=
  (standard hn (-c)).silent_op ((standard hn c).silent_op hf)

lemma rate_time (c : 𝓡) {r f} (hf : slow r f) : slow r (solve hn c f) :=
  (standard hn (-c)).rate_time ((standard hn c).rate_time hf)

lemma rate (c : 𝓡) {f} (ρ : 𝓡 → ℝ) (hρ : ∀ z, 0 < ρ z)
    (stable : ∀ z y, ‖y - z‖ < (ρ z)⁻¹ → ρ y ≤ ρ z)
    (hf : TrigonometricField.Rate (0, 1) (fun x => ρ x.2) f) :
    TrigonometricField.Rate (0, 1) (fun x => ρ x.2) (solve hn c f) :=
  (standard hn (-c)).rate ρ hρ stable ((standard hn c).rate ρ hρ stable hf)

lemma pde (c : 𝓡) {r f} (hf : slow r f) :
    TrigonometricField.pd dtDir (TrigonometricField.pd dtDir (solve hn c f)) -
      (c ^ 2) • mom (2 * n) (solve hn c f) = f := by
  let u := (standard hn c).op f
  let x := solve hn c f
  have h : TrigonometricField.pd dtDir x + c • mom n x = u := by
    rw [← sub_neg_eq_add, ← neg_smul]
    exact (standard hn (-c)).pde ((standard hn c).rate_time hf)
  have e : TrigonometricField.pd dtDir u - c • mom n u = f := (standard hn c).pde hf
  rw [← h, map_add, map_add, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, pd_mom,
    smul_add, smul_smul, sub_add_eq_sub_sub, add_sub_cancel_right] at e
  rw [two_mul, mom_add, pow_two]
  exact e

/-- Compact-source estimate. `R` is the radius of the core region for the forcing;
`w` bounds the characteristic frequency `(‖T‖ * ‖c‖)^(-1/n)`.
We get the factor `R * w` for forcing from the core.
`Q` bounds the forcing with this factor included on the core. -/
lemma estimate {c : 𝓡} {w R Q : ℝ} (hw : 0 < w)
    (hc : 1 ≤ ‖emissionTimescale‖ * ‖c‖ * w ^ n) (hR : 0 ≤ R)
    (f : TrigonometricField slab) (hcore : R * w * ‖f‖ ≤ Q)
    (hfar : ∀ t ∈ timeTile.dom, ∀ z : 𝓡, R < ‖z‖ → ‖f (t, z)‖ ≤ Q)
    (j) (hj : j < 2 * n) :
    ‖mom j (solve hn c f)‖ ≤ ‖emissionTimescale‖ ^ 2 * w ^ j * Q := by
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, j = a + b ∧ a ≤ n ∧ b < n :=
    ⟨min j n, j - n, by omega⟩
  have hu := (standard hn c).estimate hw hc hR f hcore hfar b hb
  rw [solve, ContinuousLinearMap.comp_apply, mom_add, (standard hn (-c)).commute _ b]
  refine ((standard hn (-c)).gain hw (by rwa [norm_neg]) _ ha).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_mul_mul_comm, pow_add, pow_two]

end Second

end

end HarmonicTransfer.Wall.Heat

end

end OAI.MathematicalPhysics.NavierStokes
