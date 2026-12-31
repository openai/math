module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel.Separation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Schwarzschild kernel calculation

Assuming edge conditions in frame form. Radial maximum principles; penalty elimination;
static polar scalar analysis; axial and time-odd sectors; conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith TensorRing.Gen

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Radial maximum principles

We state the endpoint version needed to compare two functions with the same Cauchy data
at the photon sphere. A capacity-zero endpoint at the bolt costs at most a boundedness
condition for the scalar divergence-form operator.
-/

section

variable [game : Problem] {f : I} {s t : ℝ}

lemma ray_mono (hs : s ∈ ray game) (h : s ≤ t) : t ∈ ray game := by
  cases game
  · exact le_trans hs h
  · exact lt_of_lt_of_le hs h

lemma three : 3 ∈ ray game := by
  cases game
  · exact le_refl (3:ℝ)
  · exact (by norm_num : (2:ℝ)<3)

def rim : I →ₐ[ℝ] ℝ := ev three

lemma ray_cont (f : I) (hs : s ∈ ray game) : ContinuousOn f.lift (Set.Icc s t) :=
  fun _ hx => (f.rep.hasDerivAt (ray_mono hs hx.1)).continuousAt.continuousWithinAt

lemma secant (f : I) (hs : s ∈ ray game) (hst : s < t) :
    ∃ x ∈ Set.Ioo s t, (d f).lift x = (f.lift t - f.lift s) / (t-s) :=
  exists_hasDerivAt_eq_slope _ _ hst (ray_cont f hs)
    (fun _ hx => (d f).rep.eval (ray_mono hs hx.1.le) ▸ f.rep.hasDerivAt (ray_mono hs hx.1.le))

lemma rise (hs : s ∈ ray game) (h : 0 < ev hs (d f)) :
    ∀ᶠ x in 𝓝[>] s, f.lift s < f.lift x := by
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp (f.rep.hasDerivAt hs)).2
  filter_upwards [hslope.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with x hx hxs
  change 0 < slope f.lift s x at hx
  change s < x at hxs
  simpa only [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hxs), sub_pos] using hx

lemma right_first (hs : s ∈ ray game) (h : ∀ᶠ x in 𝓝[>] s, f.lift x ≤ f.lift s) :
    ev hs (d f) ≤ 0 := by
  by_contra! hh
  obtain ⟨x,hx,hlt⟩ := (h.and (rise hs hh)).exists
  exact hlt.not_ge hx

lemma right_second (hs : s ∈ ray game) (h : ∀ᶠ x in 𝓝[>] s, f.lift x ≤ f.lift s)
    (h' : ev hs (d f) = 0) : ev hs (d (d f)) ≤ 0 := by
  by_contra! hh
  obtain ⟨t,hst,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.and (rise hs hh))
  obtain ⟨x,hx,hslope⟩ := secant f hs hst
  apply (ht (show x ∈ Set.Ioc s t from ⟨hx.1,hx.2.le⟩)).2.not_ge
  rw [hslope, ← (d f).rep.eval hs, h']
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht ⟨hst,le_rfl⟩).1) (sub_pos.mpr hst).le

lemma right_bound {a : ℝ} (hs : s ∈ ray game)
    (h : ∀ {t} (ht : t ∈ ray game), ev ht f ≤ a) (he : ev hs f = a) :
    ∀ᶠ x in 𝓝[>] s, f.lift x ≤ f.lift s := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← f.rep.eval hs, he, ← f.rep.eval (ray_mono hs (Set.mem_Ioi.mp hx).le)]
  apply h

def Settles (l : Filter ℝ) (f : I) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ s in l, ∀ hs : s ∈ ray game, ev hs f < ε

def Nonpos (f : I) := ∀ ⦃s⦄ (hs : s ∈ ray game), ev hs f ≤ 0

def Benign (f : I) := game = .screen → 0 < rim f → 0 ≤ rim (d f)

abbrev leftEnd : Filter ℝ := 𝓝[>] 2

lemma maximum_strict
    (second : ∀ {s} (hs : s ∈ ray game), 0 < ev hs f → ev hs (d f) = 0 → 0 < ev hs (d (d f)))
    (high : Settles atTop f) (low : game = .bolt → Settles leftEnd f)
    (bc : Benign f) : Nonpos f := by
  intro s hs
  by_contra! pos
  rw [f.rep.eval] at pos
  obtain ⟨b,bsmall,hb⟩ := ((high _ pos).and_eventually (eventually_gt_atTop s)).exists
  obtain ⟨a,ha,has,asmall⟩ : ∃ a ∈ ray game, a ≤ s ∧
      (f.lift a < f.lift s ∨ (game = .screen ∧ a = 3)) := by
    cases game
    · exact ⟨3,@three .screen,hs,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨a,h,h'⟩ := ((low rfl _ pos).and_eventually (Ioc_mem_nhdsGT (ray_high hs))).exists
    exact ⟨a,h'.1,h'.2,.inl (f.rep.eval h'.1 ▸ h h'.1)⟩
  have s_mem : s ∈ Set.Icc a b := ⟨has,hb.le⟩
  obtain ⟨x,hx,max⟩ := isCompact_Icc.exists_isMaxOn ⟨s,s_mem⟩ (ray_cont f ha)
  have hb' := bsmall (ray_mono hs hb.le)
  rw [f.rep.eval] at hb'
  have xb : x < b := lt_of_le_of_ne hx.2 (ne_of_apply_ne _ (hb'.trans_le (max s_mem)).ne')
  have xr := ray_mono ha hx.1
  have xp : 0 < ev xr f := (f.rep.eval xr).symm ▸ pos.trans_le (max s_mem)

  have right : ∀ᶠ y in 𝓝[>] x, f.lift y ≤ f.lift x := by
    filter_upwards [Ioc_mem_nhdsGT xb] with y hy
    exact max ⟨hx.1.trans hy.1.le, hy.2⟩
  have critical : ev xr (d f) = 0 := by
    rcases hx.1.lt_or_eq with int|rfl
    · exact (max.isLocalMax (Icc_mem_nhds int xb)).hasDerivAt_eq_zero (f.rep.hasDerivAt xr)
    apply (right_first xr right).antisymm
    rcases asmall with small|⟨game, rfl⟩
    · exact (small.not_ge (max s_mem)).elim
    · exact bc game xp
  exact (second xr xp critical).not_ge (right_second xr right critical)

variable {g : I} {l : Filter ℝ}

lemma Settles.mono (h : Settles l f) (le : ∀ {s} (hs : s ∈ ray game), ev hs g ≤ ev hs f) :
    Settles l g :=
  fun ε hε => (h ε hε).mono (fun _ hh hs => (le hs).trans_lt (hh hs))

lemma Faint.settles [l.NeBot] (h : Faint l f) : Settles l f :=
  fun _ hε => (h _ (half_pos hε)).frequently.mono
    (fun _ hh hs => (le_trans (le_abs_self _) (hh hs)).trans_lt (half_lt_self hε))

lemma nonpos_limit (h : ∀ ε : ℝ, 0 < ε → Nonpos (f - ε • g)) : Nonpos f := by
  intro s hs
  have ht : Tendsto (fun ε => ev hs f - ε * ev hs g) (𝓝[>] 0) (𝓝 (ev hs f)) := by
    simpa using (tendsto_const_nhds (x := ev hs f)).sub
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (ev hs g))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa using h ε hε hs

lemma vanish (h : Nonpos f) (h' : Nonpos (-f)) : f = 0 := by
  apply Script.ext; intro s hs; rw [map_zero]
  exact (h hs).antisymm (by simpa using h' hs)

lemma X_pos (hs : s ∈ ray game) : 0 < ev hs X := sub_pos.mpr (ray_high hs)
lemma A_pos (hs : s ∈ ray game) : 0 < ev hs A := mul_pos (ray_pos hs) (X_pos hs)

/-- Radial drift-potential operator. Potential sign convention: positive for maximum. -/
def op (w V : I) : I →ₗ[ℝ] I where
  toFun y := d (A * d y) + w * d y - V * y
  map_add' _ _ := by simp only [map_add, mul_add]; ring
  map_smul' t _ := by
    simp only [Derivation.map_smul, mul_smul_comm, RingHom.id_apply, smul_add, smul_sub]

lemma op_apply (w V f : I) : op w V f = d (A * d f) + w * d f - V * f := rfl

lemma positive_second (w V : I) (hs : s ∈ ray game) (h : ev hs (d f) = 0)
    (hop : 0 < ev hs (op w V f) + ev hs V * ev hs f) : 0 < ev hs (d (d f)) := by
  rw [op_apply, Derivation.leibniz] at hop
  simpa [smul_eq_mul, h, mul_pos_iff_of_pos_left (A_pos hs)] using hop

/-! ### Bolt capacity -/

def lx (s : ℝ) := Real.log (s-2)

omit game in
lemma lx_deriv (hs : 2 < s) : HasDerivAt lx (1 / (s-2)) s :=
  ((hasDerivAt_id' s).sub_const _).log (sub_pos.mpr hs).ne'

omit game in
lemma lx_bot : Tendsto lx leftEnd atBot := by
  apply Real.tendsto_log_nhdsGT_zero.comp (f := fun s => s-2)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using (show Tendsto (fun y => y) leftEnd (𝓝 2) from nhdsWithin_le_nhds).sub_const 2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (Set.mem_Ioi.mp hs)

private lemma logGap : (radial game).Prints (fun s => Real.log s - lx s) := by
  apply profile
  intro s hs
  filter_upwards [lt_mem_nhds (ray_high hs)] with t ht
  change 2 < t at ht
  exact (contDiffAt_id.log (by dsimp; linarith : id t ≠ 0)).sub
    ((contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr ht).ne')

private lemma logGap_d : A * d logGap.script = -2 := by
  apply Script.ext; intro s hs
  have h := ((hasDerivAt_id' s).log (ray_pos hs).ne').sub (lx_deriv (ray_high hs))
  rw [map_mul, (logGap.rep.hasDerivAt hs).unique h]
  change s * (s-2) * (1/s - 1/(s-2)) = -2
  field_simp [(ray_pos hs).ne', (sub_pos.mpr (ray_high hs)).ne']
  ring

private def cap : I := logGap.script + c

private lemma cap_pos (hs : s ∈ ray game) : 0 < ev hs cap :=
  add_pos (sub_pos.mpr (Real.strictMonoOn_log
    (sub_pos.mpr (ray_high hs)) (ray_pos hs) (by linarith : s-2<s))) (inv_pos.mpr (ray_pos hs))

private lemma cap_d : A * d cap = c + c - (1+1+1) := by
  rw [cap, map_add, mul_add, logGap_d, d_c, A, X]
  linear_combination (-(r*c+1)+2*c) * rc

private lemma cap_rim : rim (d cap) < 0 := by
  have h := congrArg rim cap_d
  change 3*(3-2) * rim (d cap) = 3⁻¹ + 3⁻¹ - (1+1+1) at h
  linarith

private lemma cap_op (hs : s ∈ ray game) : ev hs (op 0 0 cap) < 0 := by
  simp [op_apply, cap_d, d_c, ev_c]
  have := ray_pos hs
  positivity

private lemma cap_bolt (hf : Kept leftEnd f) {ε : ℝ} (hε : 0 < ε) :
    Settles leftEnd (f - ε • cap) := by
  obtain ⟨C,hC⟩ := hf
  intro a ha
  apply Eventually.frequently
  filter_upwards [hC, lx_bot.eventually (eventually_le_atBot (-C/ε))] with s hs low
  intro sr
  have logpos := Real.log_pos (lt_trans (by norm_num : (1:ℝ)<2) (ray_high sr))
  have sp := inv_pos.mpr (ray_pos sr)
  have ub := (le_abs_self _).trans (hs sr)
  have bd : -C ≥ lx s * ε := (le_div_iff₀ hε).mp low
  rw [map_sub, map_smul, smul_eq_mul]
  change ev sr f - ε * (Real.log s - lx s + s⁻¹) < a
  linarith [mul_pos hε logpos, mul_pos hε sp]

lemma maximum_weak {w : I}
    (positive : ∀ {s} (hs : s ∈ ray game), 0 < ev hs g) (slope : rim (d g) < 0)
    (super : ∀ {s} (hs : s ∈ ray game), ev hs (op w 0 g) < 0)
    (second : ∀ {s} (hs : s ∈ ray game), 0 < ev hs f → 0 ≤ ev hs (op w 0 f))
    (high : Settles atTop f)
    (low : game = .bolt → ∀ ε : ℝ, 0 < ε → Settles leftEnd (f - ε • g))
    (bc : Benign f) : Nonpos f := by
  apply nonpos_limit (g := g)
  intro ε hε
  have le {s} (hs : s ∈ ray game) : ev hs (f - ε • g) ≤ ev hs f := by
    simpa using (mul_pos hε (positive hs)).le
  refine maximum_strict ?_ (high.mono le) (fun bolt => low bolt ε hε) ?_
  · intro s hs pos zero
    apply positive_second w 0 hs zero
    have hf := second hs (pos.trans_le (le hs))
    simpa using sub_pos.mpr ((mul_neg_of_pos_of_neg hε (super hs)).trans_le hf)
  · intro screen pos
    have nn := bc screen (pos.trans_le (le three))
    rw [map_sub, Derivation.map_smul, map_sub, map_smul, smul_eq_mul]
    exact sub_nonneg.mpr (le_trans (mul_neg_of_pos_of_neg hε slope).le nn)

lemma maximum
    (second : ∀ {s} (hs : s ∈ ray game), 0 < ev hs f → 0 ≤ ev hs (d (A * d f)))
    (high : Settles atTop f) (low : game = .bolt → Kept leftEnd f) (bc : Benign f) :
    Nonpos f := by
  refine maximum_weak cap_pos cap_rim cap_op ?_ high (fun b _ => cap_bolt (low b)) bc
  simpa only [op_apply, zero_mul, add_zero, sub_zero] using @second

/-- Dirichlet, Neumann, or a Robin condition with the good sign. -/
def Robin (f : I) := game = .screen → 0 ≤ rim f * rim (d f)

lemma robin_value (h : game = .screen → rim f = 0) : Robin f := fun scr => by simp [h scr]
lemma robin_slope (h : game = .screen → rim (d f) = 0) : Robin f := fun scr => by simp [h scr]
lemma Robin.neg (h : Robin f) : Robin (-f) := fun scr => by simpa using h scr
lemma Robin.benign (h : Robin f) : Benign f :=
  fun scr hp => (mul_nonneg_iff_of_pos_left hp).mp (h scr)

def NN (f : I) := ∀ ⦃s⦄ (hs : s ∈ ray game), 0 ≤ ev hs f
def Positive (f : I) := ∀ ⦃s⦄ (hs : s ∈ ray game), 0 < ev hs f

variable {w V : I}

lemma max_op (pot : NN V) (h : op 0 V f = 0)
    (high : Faint atTop f) (low : game = .bolt → Kept leftEnd f) (bc : Benign f) :
    Nonpos f := by
  refine maximum ?_ high.settles low bc
  intro s hs pos
  have hf : d (A * d f) = V * f := by simpa [op_apply, sub_eq_zero] using h
  rw [hf, map_mul]
  exact mul_nonneg (pot hs) pos.le

lemma zero_op (pot : NN V) (h : op 0 V f = 0)
    (high : Faint atTop f) (low : game = .bolt → Kept leftEnd f) (bc : Robin f) :
    f = 0 :=
  vanish (max_op pot h high low bc.benign)
    (max_op pot (by simp [h]) high.neg (fun bolt => (low bolt).neg) bc.neg.benign)

/-! ### Comparison for spin components -/

lemma max_drift (pot : Positive V) (h : NN (op w V f))
    (high : Settles atTop f) (low : game = .bolt → Settles leftEnd f) (bc : Benign f) :
    Nonpos f := by
  refine maximum_strict ?_ high low bc
  intro s hs pos zero
  exact positive_second w V hs zero (add_pos_of_nonneg_of_pos (h hs) (mul_pos (pot hs) pos))

lemma no_match (pot : Positive V) (h : op w V f = 0)
    (high : Settles atTop f) (low : game = .bolt → Settles leftEnd f)
    (pos : Positive g) (strict : Positive (-(op w V g)))
    (ρ : ℝ) (slope : rim (d g) = ρ * rim g) (bc : rim (d f) = ρ * rim f) :
    rim f ≤ 0 := by
  by_contra! hp
  let a := rim f / rim g
  have ha : 0 < a := div_pos hp (pos three)
  let y := f - a • g
  have yr : rim y = 0 := by
    simpa [y, a, rim, sub_eq_zero] using (div_mul_cancel₀ (rim f) (pos three).ne').symm
  have dy : rim (d y) = 0 := by
    rw [show y = f - a • g from rfl, map_sub, Derivation.map_smul, map_sub, map_smul,
      smul_eq_mul, slope, bc]
    simp only [y, map_sub, map_smul, smul_eq_mul] at yr
    linear_combination ρ * yr
  have subsol : Positive (op w V y) := by
    intro s hs
    simpa [y, h] using mul_pos ha (strict hs)
  have le {s} (hs : s ∈ ray game) : ev hs y ≤ ev hs f := by
    simpa [y] using (mul_pos ha (pos hs)).le
  have nn : Nonpos y :=
    max_drift (w := w) pot (fun {_} hs => (subsol hs).le)
      (high.mono le) (fun bolt => (low bolt).mono le) (robin_value fun _ => yr).benign
  apply (right_second three (right_bound three (fun hs => nn hs) yr) dy).not_gt
  apply positive_second w V three dy
  rw [show ev three y = 0 from yr, mul_zero, add_zero]
  exact subsol three

lemma zero_compared (pot : Positive V) (h : op w V f = 0)
    (high : Faint atTop f) (low : game = .bolt → Faint leftEnd f)
    (pos : Positive g) (strict : Positive (-(op w V g)))
    (ρ : ℝ) (slope : rim (d g) = ρ * rim g)
    (bc : game = .screen → rim (d f) = ρ * rim f) : f = 0 := by
  have h' : op w V (-f) = 0 := by simp [h]
  apply vanish
  · refine max_drift (w := w) pot (fun {_} hs => by simp [h])
      high.settles (fun b => (low b).settles) ?_
    intro scr hp
    exact (hp.not_ge (no_match pot h high.settles (fun b => (low b).settles) pos strict
      ρ slope (bc scr))).elim
  · refine max_drift (w := w) pot (fun {_} hs => by rw [h', map_zero])
      high.neg.settles (fun b => (low b).neg.settles) ?_
    intro scr hp
    exact (hp.not_ge (no_match pot h' high.neg.settles (fun b => (low b).neg.settles) pos strict
      ρ slope (by simp [bc scr]))).elim

/-! ### Radial algebra normalization -/

lemma NN_sq : N * N = 1 - 2*c := by simpa [sq] using lapse
lemma cM : c * M = algebraMap ℚ I 2⁻¹ * (M - N) := by
  linear_combination (norm := tensor_ring over ℚ)
    (algebraMap ℚ I 2⁻¹) * M * NN_sq - (algebraMap ℚ I 2⁻¹) * N * NM

lemma rM : r * M = 2*M + r*N := by
  linear_combination 2*M * rc - r*M * NN_sq + r*N * NM

lemma d_num (n : ℕ) [n.AtLeastTwo] : d (no_index (OfNat.ofNat n)) = 0 := d.map_natCast n
lemma d_rational (q : ℚ) : d (algebraMap ℚ I q) = 0 :=
  d.map_algebraMap (algebraMap ℚ ℝ q)

/-- Differentiate radial constants, then reduce against a Gröbner basis on the primitive
generators. -/
scoped macro "ray_ring" : tactic =>
  `(tactic|
    (try simp only [op_apply, A, X, κ, u, b, EE.half, d_r, d_N, d_M, d_c, Derivation.leibniz_pow,
       Derivation.leibniz, Derivation.map_natCast, d_num, Derivation.map_one_eq_zero,
       Derivation.map_algebraMap, d_rational, map_add, map_sub, map_neg, map_zero, smul_eq_mul,
       nsmul_eq_mul, Nat.reduceSubDiff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
     all_goals
       first
       | tensor_ring over ℚ [rc, NM, NN_sq, cM, rM]
       | tensor_ring! over ℚ [rc, NM, NN_sq, cM, rM]))

lemma maximum_redshift (pot : NN V) (h : op (-2) V f = 0)
    (high : Settles atTop f) (low : game = .bolt → Settles leftEnd f) (bc : Benign f) :
    Nonpos f := by
  have pos {s} (hs : s ∈ ray game) : 0 < ev hs (c-c^2) := by
    rw [map_sub, map_pow, sq, ev_c]
    exact sub_pos.mpr (mul_lt_of_lt_one_right (inv_pos.mpr (ray_pos hs))
      (inv_lt_one_of_one_lt₀ (by linarith [ray_high hs])))
  refine maximum_weak (w := -2) pos ?_ ?_ ?_ high ?_ bc
  · rw [show d (c-c^2) = -(X*c^3) by ray_ring]
    rw [rim, map_neg, map_mul, map_pow, X, map_sub, map_ofNat, ev_c, ev_r]
    norm_num
  · intro s hs
    rw [show op (-2) 0 (c-c^2) = -(2*X*c^3) by ray_ring]
    simp only [map_neg, map_mul, map_ofNat, map_pow, ev_c, neg_lt_zero]
    have := ray_pos hs; have := X_pos hs
    positivity
  · intro s hs hp
    rw [show op (-2) 0 f = V*f by simpa [op_apply, sub_eq_zero] using h, map_mul]
    exact mul_nonneg (pot hs) hp.le
  · intro bolt ε hε
    apply (low bolt).mono
    intro s hs
    simpa using (mul_pos hε (pos hs)).le

/-! ### Endpoint control without differentiating asymptotics -/

def Relents (l : Filter ℝ) (f : I) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ s in l, ∀ hs : s ∈ ray game, |ev hs f| ≤ ε

lemma Relents.settles (h : Relents l f) : Settles l f :=
  fun _ hε => (h _ (half_pos hε)).mono
    (fun _ hh hs => (le_trans (le_abs_self _) (hh hs)).trans_lt (half_lt_self hε))

lemma Relents.neg (h : Relents l f) : Relents l (-f) := by simpa [Relents]

lemma relents_sub (hf : Faint l f) (hg : Relents l g) : Relents l (f-g) := by
  intro ε hε
  have half := half_pos hε
  apply ((hg _ half).and_eventually (hf _ half)).mono
  intro s h hs
  rw [map_sub]
  exact (abs_sub ..).trans ((add_le_add (h.2 hs) (h.1 hs)).trans (add_halves ε).le)

lemma log_secant (hs : s ∈ ray game) (hst : s < t) {C ε : ℝ}
    (hl : |ev hs f| ≤ C) (hr : |ev (ray_mono hs hst.le) f| ≤ C)
    (long : C+C ≤ (lx t - lx s)*ε) :
    ∃ x ∈ Set.Ioo s t, ∀ hx : x ∈ ray game, |ev hx (X * d f)| ≤ ε := by
  obtain ⟨x,hx,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f.lift (d f).lift hst
    (ray_cont _ hs)
    (fun _ h => (d f).rep.eval (ray_mono hs h.1.le) ▸ f.rep.hasDerivAt (ray_mono hs h.1.le))

    lx (fun y => 1 / (y-2))
    (fun _ h => (lx_deriv ((ray_high hs).trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => lx_deriv ((ray_high hs).trans h.1))
  refine ⟨x,hx,?_⟩
  intro xr
  have pos : 0 < lx t - lx s := sub_pos.mpr (Real.log_lt_log
    (sub_pos.mpr (ray_high hs)) (by linarith))
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, map_mul, (d f).rep.eval,
    mul_comm (ev xr X), ← mul_assoc, eq, mul_assoc]
  have : 1/(x-2) * ev xr X = 1 := by
    rw [one_div]
    exact inv_mul_cancel₀ (X_pos xr).ne'
  rw [this, mul_one]
  rw [f.rep.eval] at hl hr
  exact (abs_sub ..).trans ((add_le_add hr hl).trans long)

lemma Kept.relents_high (hf : Kept atTop f) : Relents atTop (X * d f) := by
  obtain ⟨C,hC⟩ := hf
  intro ε hε
  rw [frequently_atTop]
  intro a
  obtain ⟨s,hs,hs3,ha⟩ := (hC.and ((eventually_ge_atTop 3).and (eventually_ge_atTop a))).exists
  have farlog : Tendsto lx atTop atTop := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right
    atTop (-2) tendsto_id)
  obtain ⟨t,ht,hst,long⟩ := (hC.and ((eventually_gt_atTop s).and
    (farlog.eventually (eventually_ge_atTop ((C+C)/ε + lx s))))).exists
  obtain ⟨x,hx,h⟩ := log_secant (ray_mono three hs3) hst (hs _) (ht _) ((div_le_iff₀ hε).mp (by linarith))

  exact ⟨x,ha.trans hx.1.le,h⟩

lemma Kept.relents_low (hf : Kept leftEnd f) (bolt : game = .bolt) :
    Relents leftEnd (X * d f) := by
  obtain ⟨C,hC⟩ := hf
  intro ε hε bad
  obtain ⟨t,ht,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hC.and bad)
  obtain ⟨s,hs,long⟩ := (Eventually.and (p := fun s => s ∈ Set.Ioo 2 t)
    (Ioo_mem_nhdsGT (Set.mem_Ioi.mp ht))
    (lx_bot.eventually (eventually_le_atBot (lx t - (C+C)/ε)))).exists
  have sr : s ∈ ray game := by rw [bolt]; exact hs.1
  obtain ⟨x,hx,h⟩ := log_secant sr hs.2 ((hu ⟨hs.1,hs.2.le⟩).1 _) ((hu ⟨ht,le_rfl⟩).1 _)
    ((div_le_iff₀ hε).mp (by linarith))
  exact (hu ⟨hs.1.trans hx.1,hx.2.le⟩).2 h

lemma redshift_zero (pot : NN V) (h : op (-2) V f = 0)
    (high : Relents atTop f) (low : game = .bolt → Relents leftEnd f) (bc : Robin f) :
    f = 0 :=
  vanish (maximum_redshift pot h high.settles (fun b => (low b).settles) bc.benign)
    (maximum_redshift pot (by simp [h]) high.neg.settles (fun b => (low b).neg.settles) bc.neg.benign)

lemma faint_scaled (hf : Faint atTop (d f)) : Faint atTop (c*f) := by
  intro ε hε
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hf _ (half_pos hε))
  let s := max a (3:ℝ)
  have hs : s ∈ ray game := ray_mono three (le_max_right ..)
  filter_upwards [eventually_gt_atTop s, eventually_ge_atTop (|f.lift s| / (ε/2))] with t hst ht
  intro tr
  obtain ⟨x,hx,sec⟩ := secant f hs hst
  have avg := ha x ((le_max_left ..).trans hx.1.le) (ray_mono hs hx.1.le)
  rw [(d f).rep.eval, sec, abs_div, abs_of_pos (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)] at avg
  rw [map_mul, ev_c, f.rep.eval, ← div_eq_inv_mul, abs_div, abs_of_pos (ray_pos tr),
    div_le_iff₀ (ray_pos tr)]
  rw [← sub_add_cancel (f.lift t) (f.lift s)]
  refine (abs_add_le ..).trans ((add_le_add avg ((div_le_iff₀ (half_pos hε)).mp ht)).trans ?_)
  linarith [mul_pos hε (ray_pos hs)]

lemma constant_zero (hf : d f = 0) (low : game = .bolt → Faint leftEnd f)
    (bc : game = .screen → rim f = 0) : f = 0 := by
  have same {s t} (hs : s ∈ ray game) (ht : t ∈ ray game) (hst : s ≤ t) :
      ev ht f = ev hs f := by
    rcases hst.lt_or_eq with lt|rfl
    · obtain ⟨x,hx,sec⟩ := secant f hs lt
      rw [← (d f).rep.eval (ray_mono hs hx.1.le), hf, map_zero] at sec
      rw [f.rep.eval, f.rep.eval]
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp sec.symm).resolve_right (sub_pos.mpr lt).ne')
    · rfl
  apply Script.ext; intro s hs; rw [map_zero]
  rcases (show game = .screen ∨ game = .bolt from by cases game <;> simp) with scr|bolt
  · have : 3 ≤ s := by rw [scr] at hs; exact hs
    exact (same three hs this).trans (bc scr)
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x,hx,hi⟩ := ((low bolt ε hε).and (Ioc_mem_nhdsGT (ray_high hs))).exists
  have xr : x ∈ ray game := by rw [bolt]; exact hi.1
  rw [same xr hs hi.2, zero_add]; exact hx xr

lemma c_kept : Kept l c := by
  refine ⟨1, Eventually.of_forall fun s hs => ?_⟩
  rw [ev_c, abs_of_pos (inv_pos.mpr (ray_pos hs))]
  exact (inv_lt_one_of_one_lt₀ (by linarith [ray_high hs])).le

lemma X_low : Faint leftEnd X := by
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT (by linarith : (2:ℝ) < 2+ε)] with s hs
  intro sr
  rw [abs_of_pos (X_pos sr)]
  change s - 2 ≤ ε
  linarith [hs.2]

lemma r_low : Kept leftEnd r := by
  rw [show r = X + 2 by unfold X; ring]
  exact X_low.kept.add (Kept.num 2)

lemma Xc_kept : Kept l (X*c) := by
  rw [show X*c = 1 - 2*c by ray_ring]
  exact Kept.one.sub ((Kept.num 2).mul c_kept)

lemma nn_nat (m : ℕ) : NN (m:I) := by intro s hs; rw [map_natCast]; positivity

lemma positive_r : Positive r := fun {_} hs => ray_pos hs

lemma positive_X : Positive X := fun {_} hs => X_pos hs

lemma positive_A : Positive A := fun {_} hs => A_pos hs

lemma Positive.cancel (hf : Positive f) (eq : f*g = 0) : g = 0 := by
  apply Script.ext
  intro s hs
  have := congrArg (ev hs) eq
  rw [map_mul, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.mp this).resolve_left (hf hs).ne'

lemma Positive.nn (hf : Positive f) : NN f := fun {_} hs => (hf hs).le

lemma rim_r : rim r = 3 := rfl
lemma rim_c : rim c = 3⁻¹ := rfl
lemma rim_X : rim X = 1 := by rw [X, map_sub, map_ofNat, rim_r]; norm_num
lemma rim_A : rim A = 3 := by rw [A, map_mul, rim_r, rim_X, mul_one]

lemma rim_lapse : rim N ^ 2 = 3⁻¹ := by
  rw [← map_pow, lapse, map_sub, map_one, map_mul, map_ofNat, rim_c]; norm_num

lemma rim_M : rim M = 3 * rim N := by
  have hm := congrArg rim NM
  rw [map_mul, map_one] at hm
  linear_combination -3 * rim M * rim_lapse + 3 * rim N * hm

lemma rim_u : rim u = rim N * 3⁻¹ := by
  rw [u, map_mul, map_pow, rim_c, rim_M]; ring

lemma rim_b : rim b = rim N * 3⁻¹ := by rw [b, map_mul, rim_c]

lemma rim_N_pos : 0 < rim N := N_pos three

lemma rim_half : rim EE.half = 2⁻¹ := by
  change (algebraMap ℚ ℝ) 2⁻¹ = _
  rw [map_inv₀, map_ofNat]

end

/-!
## Stationary gauge elimination

Screen conditions in frame form, and bolt boundedness/normal-plane isotropy. They are
taken as hypotheses in this file. We show the vector Dirichlet uniqueness and an
auxiliary screened flux test, then eliminate the Bianchi gauge in the tensor problem by
extracting the monopole and rotation equations.
-/

section

open MeasureTheory Ax

variable [game : Problem]

def rot (i j : Fin 3) (o : Spins) := pick (n i) (o j) - pick (n j) (o i)

def lip (s : S2) : F →ₐ[ℝ] ℝ := shell three s
def Blank (a : F) := ∀ s, lip s a = 0
def Dir (f : VF) := OneEnd Blank f

/-- Screen trace determined by mean time component and angular rotation moments. -/
def Probe (f : VF) :=
  rim (pick 1 (fT f)) = 0 → (∀ i j, rim (rot i j (fE f)) = 0) → Dir f

structure Dial (h : MF) : Prop where
  mean : rim (pick 1 (z h)) = 0
  spin (i j : Fin 3) : rim (rot i j (w h)) = 0

structure Photon (h : MF) : Prop extends Dial h where
  round (i j : Fin 3) : Blank (k h i j - P i j * (EE.half * sphereTr h))
  clock : ∃ a : I, Blank (2 * p h - sphereTr h - σ a)
  shift : Blank (sdiv (v h))
  locked : rim (rot 0 1 (v h)) = 0 → ∀ i, Blank (v h i)

  curvature : Blank (2 * sdiv (w h) + 3 * σ u * q h - δ R (tr h - q h))
  lapse : rim (pick 1 (δ R (p h) - σ u * q h)) = 0
  spinSlope : rim (rot 0 1 (fun i => δ R (v h i))) = 0
  post : Probe (B h)

structure Bolt (h : MF) : Prop where
  bounds : TwoEnd (Kept neck) h
  shear : Faint neck (q h - p h)
  off : Faint neck (z h)
  right (i : Fin 3) : Faint neck (w h i)

structure Even (h : MF) : Prop where
  time (i : Fin 3) : pick (n i) (p h) = 0
  radial (i : Fin 3) : pick (n i) (q h) = 0
  trace (i : Fin 3) : pick (n i) (tr h) = 0

structure Solution (h : MF) : Prop extends KernelPDE h where
  high : TwoEnd (Faint far) h
  edge : game = .screen → Photon h
  low : game = .bolt → Bolt h
  parity : Even h

lemma lip_n (s : S2) (i : Fin 3) : lip s (n i) = s.val i := shell_n ..
lemma lip_rad (s : S2) (a : I) : lip s (σ a) = rim a := shell_rad ..
lemma lip_half (s : S2) : lip s EE.half = 2⁻¹ := rim_half (game := game)

variable {a : F}

lemma Blank.moment (h : Blank a) (χ : F) : rim (pick χ a) = 0 := by
  rw [rim, ev_pick]
  unfold Blank lip at h
  simp only [h, mul_zero, integral_zero]

lemma Blank.ang (h : Blank a) (i : Fin 3) : Blank (ang i a) := ang_shell_zero three h i

/-! ### Uniqueness for vectors -/

lemma pick_avg (a : F) :
    r^2 * pick 1 (S a) = d (A * d (pick 1 a)) := by
  simpa only [Nat.cast_zero, zero_mul, sub_zero] using mode_const.pick_S a

def Harmless (a : F) := ∀ ⦃x⦄ (hx : x ∈ dom game), 0 ≤ ev hx a

lemma Harmless.avg (h : Harmless a) : NN (pick 1 a) := by
  intro s hs
  rw [pick_one, ev_area]
  exact integral_nonneg (fun _ => h _)

lemma energy_max (h : Harmless a) (sub : Harmless (S a))
    (high : Faint far a) (low : game = .bolt → Kept neck a)
    (edge : game = .screen → Blank a) : a = 0 := by
  have hp : Nonpos (pick 1 a) := by
    refine maximum ?_ (mode_const.faint high).settles (fun b => mode_const.bounded (low b))
      (robin_value (fun s => (edge s).moment 1)).benign
    intro s hs _
    rw [← pick_avg, map_mul, map_pow]
    exact mul_nonneg (sq_nonneg _) (sub.avg hs)
  apply Script.ext; intro x hx
  rw [on_ray hx, map_zero]
  apply shell_zero _ (fun _ => h _)
  rw [← pick_one]
  exact (hp _).antisymm (h.avg _)

lemma Faint.square {l} (ha : Faint l a) : Faint l (a^2) := by rw [sq]; exact ha.mul ha.kept
lemma Kept.square {l} (ha : Kept l a) : Kept l (a^2) := by rw [sq]; exact ha.mul ha

lemma scalar_zero (h : S a = 0) (high : Faint far a) (low : game = .bolt → Kept neck a)
    (edge : game = .screen → Blank a) : a = 0 := by
  have sq : a^2 = 0 := by
    refine energy_max ?_ ?_ high.square (fun b => (low b).square) ?_
    · intro x hx; rw [map_pow]; exact sq_nonneg _
    · intro x hx
      rw [S_sq, h, mul_zero, zero_add]
      simp only [map_mul, map_ofNat, map_add, map_sum, map_pow]
      positivity
    · intro scr s; rw [map_pow, edge scr s]; norm_num
  exact Script.ext fun hx => by simpa using congrArg (ev hx) sq

variable {f : VF} {h : MF}

theorem Harm.zero (hf : Harm f)
    (high : OneEnd (Faint far) f) (low : game = .bolt → OneEnd (Kept neck) f)
    (edge : game = .screen → Dir f) : f = 0 := by
  apply energy_zero
  apply energy_max (fun {_} => energy_nonneg _) (fun {_} => hf.energy_sub)
  · exact (high.time.square.add high.radial.square).add (Faint.sum fun i => (high.ang i).square)
  · intro b
    have lo := low b
    exact (lo.time.square.add lo.radial.square).add (Kept.sum fun i => (lo.ang i).square)
  · intro s y
    obtain ⟨t,r,e⟩ := edge s
    unfold Blank at *
    simp [energy,t,r,e]

/-! ### Elementary spherical projection -/

def Tangential (o : Spins) := ∑ i, n i * o i = 0

lemma tan_v : Tangential (v h) := n_bil_right T h
lemma tan_w : Tangential (w h) := n_bil_right R h

variable {o : Spins}

lemma Tangential.avg_adiv (ho : Tangential o) : pick 1 (adiv o) = 0 := by
  simpa [pick_one] using ibp o ho 1

lemma Tangential.avg_sdiv (ho : Tangential o) : pick 1 (sdiv o) = 0 := by
  rw [sdiv_adiv, pick_rad, ho.avg_adiv, mul_zero]

lemma Tangential.pick_adiv (ho : Tangential o) (i : Fin 3) :
    pick (n i) (adiv o) = -areaSum (o i) := by
  rw [pick_def, mul_comm, ibp _ ho]
  have : ∑ l, o l * ang l (n i) = o i := by
    unfold Tangential at ho
    simp only [ang_n, P]
    tensor_ring over ℚ [ho]
  rw [this]

lemma adiv_zero (h : sdiv o = 0) : adiv o = 0 := by
  rw [← one_mul (adiv o), ← map_one σ, ← rc, map_mul, mul_assoc,
    ← sdiv_adiv, h, mul_zero]

lemma Tangential.avg (ho : Tangential o) (h : sdiv o = 0) (i : Fin 3) :
    pick 1 (o i) = 0 := by
  have hh := ho.pick_adiv i
  rw [adiv_zero h, map_zero] at hh
  exact (pick_one _).trans (neg_eq_zero.mp hh.symm)

variable (i j : Fin 3)

lemma Tangential.first (ho : Tangential o) (h : sdiv o = 0) (r : rot i j o = 0) :
    pick (n i) (o j) = 0 := by
  have hh := ibp _ ho (n i * n j)
  have : ∑ l, o l * ang l (n i * n j) = n i * o j + n j * o i := by
    unfold Tangential at ho
    simp only [ang_mul, ang_n, P]
    tensor_ring over ℚ [ho]

  rw [adiv_zero h, zero_mul, map_zero, this, map_add, ← pick_def, ← pick_def] at hh
  unfold rot at r
  linear_combination (norm := ray_ring) EE.half * (hh + r)

lemma pick_grad (a : F) :
    pick (n i) (δ (E j) a) = pick (n j) (δ (E i) a) := by
  rw [δ_ang, δ_ang, pick_rad, pick_rad]
  congr 1
  rw [pick_def, pick_def, ← sub_eq_zero, ← map_sub]
  exact area_turn ..

lemma pick_normal (a : F) :
    pick (n i) (n j * a) = pick (n j) (n i * a) := by rw [pick_def, pick_def, mul_left_comm]

lemma pick_divK (hs : h.IsSymm) :
    pick (n i) (divK h j) = pick (n j) (divK h i) := by
  have tan (l) : Tangential (fun a => k h a l) := n_bil_left (E l) h
  have form (l) : divK h l = σ c * (adiv (fun a => k h a l) + n l * sphereTr h) := by
    rw [mul_add, ← sdiv_adiv, ← mul_assoc]
    rfl
  rw [form, form, pick_rad, pick_rad, map_add, map_add, (tan _).pick_adiv, (tan _).pick_adiv,
    show k h i j = k h j i from bil_symm hs .., pick_normal i j]

lemma pick_num (χ : F) (m : ℕ) [m.AtLeastTwo] (a : F) :
    pick χ ((no_index (OfNat.ofNat m)) * a) = (OfNat.ofNat m) * pick χ a := by
  rw [← map_ofNat σ m, pick_rad]

lemma rad_half : σ EE.half = EE.half := σ.commutes (algebraMap ℚ ℝ _)

lemma pick_half (χ a : F) : pick χ (EE.half * a) = EE.half * pick χ a := by
  rw [← rad_half, pick_rad]

open Lean.Parser.Tactic in
scoped macro "pick_simp" " [" more:term,* "]" loc:(location)? : tactic =>
  `(tactic| simp only [spinLap, rot, sq, mul_assoc, add_mul, sub_mul, neg_mul,
    pick_rad, pick_num, pick_half, map_zero, map_add, map_sub, map_neg,
    $[$more:term],*] $[$loc]?)

lemma rot_R (o : Spins) : rot i j (fun l => δ R (o l)) = N * d (rot i j o) := by
  pick_simp [(mode_n _).pick_R]
  ring

lemma rot_faint {l} (ho : ∀ k, Faint (comap srad l) (o k)) : Faint l (rot i j o) :=
  ((mode_n _).faint (ho _)).sub ((mode_n _).faint (ho _))

lemma rot_kept {l} (ho : ∀ k, Kept (comap srad l) (o k)) : Kept l (rot i j o) :=
  ((mode_n _).bounded (ho _)).sub ((mode_n _).bounded (ho _))

lemma rot_spin (o : Spins) :
    r^2 * rot i j (spinLap o) = op 0 1 (rot i j o) := by
  pick_simp []
  rw [pick_normal i j]
  linear_combination (norm := ray_ring)
    (mode_n i).pick_S (o j) - (mode_n j).pick_S (o i)

lemma rot_op (o : Spins) (V : I)
    (eq : rot i j (fun l => spinLap o l - σ V * o l) = 0) :
    op 0 (1+r^2*V) (rot i j o) = 0 := by
  simp only [rot, map_sub, pick_rad] at eq
  have hh := rot_spin i j o
  simp only [rot, op_apply] at hh ⊢
  linear_combination r^2 * eq - hh

lemma Harm.e_rot (hf : Harm f) :
    op 0 (1+r^2*b^2) (rot i j (fE f)) = 0 := by
  apply rot_op
  simp only [rot, map_pow, eq_neg_of_add_eq_zero_left (hf.E_eq _)]
  pick_simp []
  rw [pick_grad i j, sub_self]

lemma Harm.t_mean (hf : Harm f) :
    op 0 (r^2*u^2) (pick 1 (fT f)) = 0 := by
  rw [op_apply, ← pick_avg, sub_eq_zero.mp hf.T_eq, ← map_pow, pick_rad]
  ring

lemma KernelPDE.w_rot (he : KernelPDE h) :
    op 0 (1+r^2*(u^2+5*b^2-2*κ)) (rot i j (w h)) = 0 := by
  apply rot_op
  simp only [rot, map_add σ, map_sub σ, map_mul σ, map_pow σ, map_ofNat,
    eq_neg_of_add_eq_zero_left (he.w_eq _)]
  pick_simp []
  rw [pick_grad i j, pick_divK i j he.symm, sub_self]

lemma KernelPDE.v_rot (he : KernelPDE h) :
    op 0 (1+r^2*(u-b)^2) (rot i j (v h)) = 0 := by
  apply rot_op
  simp only [rot, map_pow, map_sub σ, eq_neg_of_add_eq_zero_left (he.v_eq _)]
  pick_simp []
  rw [pick_grad i j, sub_self]

lemma KernelPDE.z_mean (he : KernelPDE h) :
    op 0 (r^2*(4*u^2+2*b^2+4*κ)) (pick 1 (z h)) = 0 := by
  rw [op_apply, ← pick_avg]
  have hz := congrArg (pick 1) he.z_eq
  pick_simp [tan_v.avg_sdiv] at hz
  linear_combination r^2 * hz

lemma M_pos {s} (hs : s ∈ ray game) : 0 < ev hs M := inv_pos.mpr (N_pos hs)

lemma c_pos {s} (hs : s ∈ ray game) : 0 < ev hs c := inv_pos.mpr (ray_pos hs)

lemma u_pos {s} (hs : s ∈ ray game) : 0 < ev hs u :=
  mul_pos (sq_pos_of_pos (c_pos hs)) (M_pos hs)

lemma b_pos {s} (hs : s ∈ ray game) : 0 < ev hs b := mul_pos (N_pos hs) (c_pos hs)

lemma κ_pos {s} (hs : s ∈ ray game) : 0 < ev hs κ := mul_pos (u_pos hs) (b_pos hs)

namespace Solution

variable (he : Solution h)
include he

lemma z_avg : pick 1 (z h) = 0 := by
  refine zero_op ?_ he.z_mean (mode_const.faint he.high.tr)
    (fun b => mode_const.bounded (he.low b).bounds.tr)
    (robin_value (fun s => (he.edge s).mean))
  intro s hs
  have := κ_pos hs
  simp only [map_mul, map_add, map_pow, map_ofNat]
  positivity

lemma w_rot_zero : rot i j (w h) = 0 := by
  refine zero_op ?_ (he.w_rot i j) (rot_faint i j he.high.re)
    (fun b => rot_kept i j (he.low b).bounds.re)
    (robin_value (fun s => (he.edge s).spin i j))
  rw [show u^2+5*b^2-2*κ = (u-b)^2 + 4*b^2 by unfold κ; ring]
  intro s hs
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat]
  positivity

lemma avg_post : pick 1 (fT (B h)) = 0 := by
  rw [B_T he.symm]
  pick_simp [tan_v.avg_sdiv, mode_const.pick_R, he.z_avg]
  ring

lemma rot_post : rot i j (fE (B h)) = 0 := by
  have eq : pick (n i) (w h j) = pick (n j) (w h i) := sub_eq_zero.mp (he.w_rot_zero i j)
  pick_simp [B_E _ he.symm, (mode_n _).pick_R]
  rw [pick_grad i j, pick_divK i j he.symm, eq, sub_self]

lemma post_zero : B h = 0 := by
  apply he.gauge.zero he.high.gauge (fun b => (he.low b).bounds.gauge)
  intro s
  exact (he.edge s).post (by rw [he.avg_post, map_zero]) (fun _ _ => by rw [he.rot_post, map_zero])

lemma post_t : δ R (z h) + 2*(σ u + σ b)*z h + sdiv (v h) = 0 := by
  rw [← B_T he.symm, he.post_zero, fT, zero_dotProduct]

lemma post_r :
    δ R (q h) + σ u * (q h - p h) + σ b * (2*q h - sphereTr h) +
      sdiv (w h) - EE.half * δ R (tr h) = 0 := by
  rw [← B_R he.symm, he.post_zero, fR, zero_dotProduct]

lemma post_e :
    δ R (w h i) + (σ u + 3*σ b)*w h i + divK h i -
      EE.half * δ (E i) (tr h) = 0 := by
  rw [← B_E i he.symm, he.post_zero, fE, zero_dotProduct]

end Solution

/-! ### Auxiliary screen flux test -/

def strain (f : VF) : MF := grad f + (grad f).transpose

lemma strain_eq (f : VF) (s t : VF) :
    bil (strain f) s t = bil (grad f) s t + bil (grad f) t s := by
  simp only [bil, strain, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply]
  tensor_ring over ℚ

lemma strain_z (f : VF) : z (strain f) = δ R (fT f) - σ u * fT f := by
  rw [z, strain_eq, grad_eq, grad_eq, conn_TR, conn_RT, dotProduct_zero,
    dotProduct_smul, smul_eq_mul, δ_T, dotT]
  ring

lemma strain_w (f : VF) : w (strain f) i =
    δ R (fE f i) - σ b * fE f i + δ (E i) (fR f) := by
  rw [w, strain_eq, grad_eq, grad_eq, conn_RE, conn_ER, dotProduct_zero,
    dotProduct_smul, smul_eq_mul, dotE, dotR]
  ring

lemma strain_rot (f : VF) :
    rot i j (w (strain f)) = N * d (rot i j (fE f)) - b * rot i j (fE f) := by
  pick_simp [strain_w, (mode_n _).pick_R]
  rw [pick_grad i j]
  ring

lemma rim_robin (g : I) (h : rim N * rim (d g) - rim N * 3⁻¹ * rim g = 0) : Robin g := by
  have eq : rim (d g) = 3⁻¹ * rim g := by
    apply mul_left_cancel₀ rim_N_pos.ne'
    rw [← mul_assoc, sub_eq_zero.mp h]
  intro _
  rw [eq]; linarith [sq_nonneg (rim g)]

theorem Harm.flux (hf : Harm f) (scr : game = .screen)
    (high : OneEnd (Faint far) f) (probe : Probe f) (dial : Dial (strain f)) : f = 0 := by
  have nl : game ≠ .bolt := by rw [scr]; nofun
  have ht : pick 1 (fT f) = 0 := by
    refine zero_op ?_ hf.t_mean (mode_const.faint high.time) (fun b => (nl b).elim)
      (rim_robin _ ?_)
    · intro s hs; simp only [map_mul, map_pow]; positivity
    · have hz := dial.mean
      rwa [strain_z, map_sub, pick_rad, mode_const.pick_R, map_sub, map_mul, map_mul, rim_u] at hz
  have he (i j) : rot i j (fE f) = 0 := by
    refine zero_op ?_ (hf.e_rot i j) (rot_faint _ _ high.ang) (fun b => (nl b).elim)
      (rim_robin _ ?_)
    · intro s hs; simp only [map_add, map_one, map_mul, map_pow]; positivity
    · have hw := dial.spin i j
      rwa [strain_rot, map_sub, map_mul, map_mul, rim_b] at hw
  exact hf.zero high (fun b => (nl b).elim)
    (fun _ => probe (by rw [ht, map_zero]) (fun _ _ => by rw [he, map_zero]))

end

/-!
## Static polar ODE

A single spherical mode with Laplace eigenvalue `-m` (except dipoles, removed by symmetry).
The amplitudes here are
* `P` time-time with sign reversed
* `Q` radial-radial
* `H` full trace
* `W` angular divergence of the radial-angular block, scaled by `r*N`.

The invariant combination `red` solves a simple comparison equation. With this combination
zero, a weighted P solves an equation sourced by *trace only*. These decouplings permit
using Bianchi gauge throughout (no radial gauge-restoration ODE). The Gauss screen
constraint occurs here as compatibility on W'.
-/

section

namespace Polar

variable [game : Problem]

structure Low (P Q H : I) : Prop where
  p : Kept leftEnd P
  h : Kept leftEnd H
  iso : Faint leftEnd (Q-P)

structure Edge (m : ℕ) (P Q H W : I) : Prop where
  kin : (m : ℝ) * (2 * rim P - (rim H - rim P - rim Q)) = 0
  mean : 2 * rim W + 3 * rim Q = 3 * (rim (d H) - rim (d Q))
  lapse : m = 0 → 3 * rim (d P) = rim Q
  flux : 2 * (3 * rim (d W) + 2 * rim W) = -(3 * m * (rim P + rim Q))

structure Model (m : ℕ) (P Q H W : I) : Prop where
  trace : op 0 m H = 0
  time : A * op 0 m P = -2 * (Q-P + X*(2*Q-(H-P-Q)))
  radial : A * op 0 m Q =
    -2 * (P-Q + X^2*(H-P-Q-2*Q) - 2*X*W + X*(2*P-(H-P-Q)))
  gauge : 2 * (W + A*d Q + (2*X+1)*Q - P - X*(H-P-Q)) = A*d H
  mono : m = 0 → W = 0
  edge : game = .screen → Edge m P Q H W
  low : game = .bolt → Low P Q H
  farP : Faint atTop P
  farQ : Faint atTop Q
  farH : Faint atTop H
  split : m = 0 ∨ 6 ≤ m

def red (P Q : I) := P+Q - d (A*P)

namespace Model

variable {m : ℕ} {P Q H W : I} (h : Model m P Q H W)

include h

lemma red_ode : A * d (d (red P Q)) - m * red P Q = 0 := by
  apply positive_A.cancel
  unfold red
  linear_combination (norm := ray_ring)
    -A * congrArg d h.time + h.time + h.radial + 2*X*h.gauge

lemma scaled_ode : op (-2) m (c * red P Q) = 0 := by
  linear_combination (norm := ray_ring) c * h.red_ode

lemma gauge_edge :
    2 * (rim W + 3*rim (d Q) + 4*rim Q - rim H) = 3*rim (d H) := by
  have hg := congrArg rim h.gauge
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one, rim_X, rim_A] at hg
  rarith [hg]

lemma q_edge (scr : game = .screen) : 3 * rim (d Q) = 2*rim H - 5*rim Q := by
  rarith [h.gauge_edge, (h.edge scr).mean]

lemma compat (scr : game = .screen) :
    ((m : ℝ) - 1) * (rim H - rim P - rim Q) = 0 := by
  have hg := congrArg rim (congrArg d h.gauge)
  have ht := congrArg rim h.trace
  have hq := congrArg rim h.radial
  simp only [op_apply, Derivation.leibniz, d_A, d_X, d_num, Derivation.map_one_eq_zero,
    smul_eq_mul, map_mul, map_add, map_sub, map_neg, map_pow, map_zero, map_one, map_ofNat,
    map_natCast, rim_X, rim_A, rim_r] at hg ht hq
  rarith [hg,hq,ht,(h.edge scr).flux,(h.edge scr).kin,h.q_edge scr,(h.edge scr).mean]

lemma gauss (scr : game = .screen) : rim H - rim P - rim Q = 0 := by
  apply (mul_eq_zero.mp (h.compat scr)).resolve_left
  rw [sub_eq_zero]
  exact_mod_cast (show m ≠ 1 by rcases h.split with h0|hh <;> omega)

lemma mass_zero (scr : game = .screen) : m * rim P = 0 := by
  have hh := (h.edge scr).kin
  rw [h.gauss scr] at hh
  rarith [hh]

lemma red_edge (scr : game = .screen) :
    rim (d (red P Q)) = rim (red P Q) + rim P := by
  have ht := congrArg rim h.time
  unfold red
  simp only [op_apply, Derivation.leibniz, d_A, d_num, d_r, smul_eq_mul, map_mul, map_add,
    map_sub, map_neg, map_zero, map_one, map_ofNat, map_natCast, rim_X, rim_A, rim_r] at ht ⊢
  rarith [ht,h.q_edge scr,h.mass_zero scr]

lemma red_rim (scr : game = .screen) : rim P = 0 ∨ rim (red P Q) = -3*rim P := by
  rcases mul_eq_zero.mp (h.mass_zero scr) with h0|hp
  · right
    simp only [red, Derivation.leibniz, d_A, smul_eq_mul, map_mul, map_add, map_sub, map_ofNat,
      rim_A, rim_r]
    rarith [(h.edge scr).lapse (by exact_mod_cast h0)]
  · exact .inl hp

lemma scaled_robin : Robin (c * red P Q) := by
  intro scr
  simp only [Derivation.leibniz, d_c, smul_eq_mul, map_mul, map_add, map_neg, map_pow, rim_c,
    h.red_edge scr]
  rcases h.red_rim scr with hp|hr
  · rw [hp]; linarith [sq_nonneg (rim (red P Q))]
  · rw [hr]; linarith [sq_nonneg (rim P)]

lemma red_zero : red P Q = 0 := by
  have he : c * red P Q = c*(Q-P) - (X*c)*(P+P) - X*d P := by unfold red; ray_ring
  have hz : c * red P Q = 0 := by
    refine redshift_zero (nn_nat m) h.scaled_ode ?_ ?_ h.scaled_robin
    · rw [he]
      exact relents_sub
        ((Faint.mul_left c_kept (h.farQ.sub h.farP)).sub
          (Faint.mul_left Xc_kept (h.farP.add h.farP))) h.farP.kept.relents_high
    · intro b
      rw [he]
      have hb := h.low b
      exact relents_sub ((Faint.mul_left c_kept hb.iso).sub
        ((X_low.mul c_kept).mul (hb.p.add hb.p))) (hb.p.relents_low b)
  rw [← one_mul (red P Q), ← rc, mul_assoc, hz, mul_zero]

lemma log_deriv : d (A*P) = P+Q := (sub_eq_zero.mp h.red_zero).symm

lemma p_edge (scr : game = .screen) : rim P = 0 := by
  rcases h.red_rim scr with hp|hr
  · exact hp
  · rw [h.red_zero, map_zero] at hr; linarith

lemma xp_edge (scr : game = .screen) :
    rim (X*P) = 0 ∧ 3 * rim (d (X*P)) = rim H := by
  have hp := congrArg rim h.log_deriv
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, rim_A, rim_X, h.p_edge scr] at hp ⊢
  constructor <;> linarith [h.gauss scr, h.p_edge scr]

lemma xp_ode :
    op (4*X-2) (m - 6*X*c) (X*P) = 2*X*c*H := by
  linear_combination (norm := ray_ring)
    c * h.time + 2*c*(3*X+1)*h.log_deriv

lemma xp_far : Faint atTop (X*P) := by
  rw [show X*P = c*(A*P) by ray_ring]
  apply faint_scaled
  rw [h.log_deriv]; exact h.farP.add h.farQ

lemma xp_low (b : game = .bolt) : Faint leftEnd (X*P) := X_low.mul (h.low b).p

omit h in
lemma xp_pot (high : 6 ≤ m) : Positive (m - 6*X*c) := by
  rw [show (6:I)*X*c = 6 - 12*c by ray_ring]
  intro s hs
  rw [map_sub, map_sub, map_natCast, map_ofNat, map_mul, map_ofNat, ev_c]
  have : (6:ℝ) ≤ m := by exact_mod_cast high
  linarith [inv_pos.mpr (ray_pos hs)]

omit h in
lemma scale {l : Filter ℝ} {f : I} (hf : Faint l f) (a : ℝ) : Faint l (a • f) := by
  rw [Algebra.smul_def]
  exact Faint.mul_left (Kept.const a) hf

lemma xp_sign (high : 6 ≤ m) (a : ℝ) (ha : game = .screen → 0 ≤ a * rim H) :
    Nonpos (a • (X*P)) := by
  have hh : Nonpos (-(a • H)) := by
    refine max_op (nn_nat m) (by simp [h.trace]) (scale h.farH a).neg ?_ ?_
    · intro b; rw [Algebra.smul_def]
      exact ((Kept.const a).mul (h.low b).h).neg
    · intro scr bad
      simp only [map_neg, map_smul, smul_eq_mul] at bad
      linarith [ha scr]
  refine max_drift (w := 4*X-2) (xp_pot high) ?_ (scale h.xp_far a).settles
    (fun b => (scale (h.xp_low b) a).settles) (robin_value ?_).benign
  · rw [map_smul, h.xp_ode, ← mul_smul_comm]
    intro s hs
    have hx := X_pos hs; have sp := ray_pos hs
    rw [map_mul, map_mul, map_mul, map_ofNat, ev_c]
    exact mul_nonneg (by positivity) (by simpa only [map_neg, neg_nonpos] using hh hs)
  · intro scr
    rw [map_smul, (h.xp_edge scr).1, smul_zero]

lemma trace_zero : H = 0 := by
  apply zero_op (nn_nat m) h.trace h.farH (fun b => (h.low b).h)
  rcases h.split with zero|high
  · apply robin_slope
    intro scr
    have mean := (h.edge scr).mean
    rw [h.mono zero, map_zero] at mean
    linarith [h.q_edge scr, h.gauss scr, h.p_edge scr]
  · apply robin_value
    intro scr
    obtain ⟨val,slope⟩ := h.xp_edge scr
    have nonpos := h.xp_sign high (rim H) (fun _ => mul_self_nonneg _)
    have zero : rim (rim H • (X*P)) = 0 := by rw [map_smul, val, smul_zero]
    have bd : rim (d (rim H • (X*P))) ≤ 0 :=
      right_first three (right_bound three (fun hs => nonpos hs) zero)
    rw [Derivation.map_smul, map_smul, smul_eq_mul] at bd
    nlinarith

lemma high_zero (high : 6 ≤ m) : X*P = 0 := by
  have hh : rim H = 0 := by rw [h.trace_zero, map_zero]
  apply vanish
  · simpa using h.xp_sign high 1 (fun _ => by simp [hh])
  · simpa using h.xp_sign high (-1) (fun _ => by simp [hh])

lemma low_zero (zero : m = 0) : X*P = 0 := by
  have ht := h.time
  have hg := h.gauge
  rw [zero, Nat.cast_zero, h.trace_zero] at ht
  rw [h.mono zero, h.trace_zero] at hg
  have flux : d (r^3 * (X*P)) = 0 := by
    apply positive_X.cancel
    linear_combination (norm := ray_ring)
      r^2 * (ht - EE.half * hg - A * congrArg d h.log_deriv + (3*X+1)*h.log_deriv)
  have rpos : Positive (r^3) := by intro s hs; rw [map_pow]; exact pow_pos (ray_pos hs) _
  apply rpos.cancel
  apply constant_zero flux
  · intro b
    apply Faint.mul_left _ (h.xp_low b)
    rw [pow_succ, sq]
    exact (r_low.mul r_low).mul r_low
  · intro scr
    rw [map_mul, (h.xp_edge scr).1, mul_zero]

theorem zero : P = 0 ∧ Q = 0 ∧ H = 0 := by
  have hp := positive_X.cancel (h.split.elim h.low_zero h.high_zero)
  exact ⟨hp, by simpa [hp] using h.log_deriv.symm, h.trace_zero⟩

end Model

end Polar

/-! ### Extracting the scalar model -/

variable [game : Problem] {h : MF}

lemma trace_back (h : MF) : sphereTr h = tr h - p h - q h := by rw [tr_eq]; ring

lemma Photon.div_round (hh : Photon h) (i : Fin 3) :
    Blank (divK h i - EE.half * δ (E i) (sphereTr h)) := by
  have eq : divK h i - EE.half * δ (E i) (sphereTr h) =
      ∑ j, δ (E j) (k h j i - P j i * (EE.half * sphereTr h)) := by
    simp only [divK, map_sub, δ_prod, δ_E_P, EE.half, Derivation.map_algebraMap]
    tensor_ring over ℚ [P_symm, Pn, trP, Pδ i (sphereTr h)]
  intro s
  rw [eq, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [δ_ang, map_mul, (hh.round j i).ang j s, mul_zero]

namespace Solution

variable (he : Solution h)
include he

lemma w_edge (scr : game = .screen) (i : Fin 3) :
    Blank (δ R (w h i) + (σ u + 3*σ b) * w h i - EE.half * δ (E i) (p h + q h)) := by
  have eq : δ R (w h i) + (σ u + 3*σ b) * w h i - EE.half * δ (E i) (p h + q h) =
      -(divK h i - EE.half * δ (E i) (sphereTr h)) := by
    rw [trace_back, map_sub, map_sub, map_add]
    linear_combination he.post_e i
  intro s
  rw [eq, map_neg, (he.edge scr).div_round i s, neg_zero]

lemma w_div (scr : game = .screen) :
    Blank (δ R (adiv (w h)) + σ (u + 3*b) * adiv (w h)
      - EE.half * (σ c * lap (p h + q h))) := by
  let L : Spins := fun i => δ R (w h i) + σ (u + 3*b) * w h i
    - EE.half * δ (E i) (p h + q h)
  have eq : adiv L = δ R (adiv (w h)) + σ (u + 3*b) * adiv (w h)
      - EE.half * (σ c * lap (p h + q h)) := by
    rw [δ_R_adiv]
    simp only [L, adiv, δ_ang, map_add (ang _), map_sub, ang_mul, ang_rad,
      lap, EE.half, Derivation.map_algebraMap]
    tensor_ring over ℚ
  have hl (i) : Blank (L i) := by simpa only [L, map_add, map_mul, map_ofNat] using he.w_edge scr i
  intro s
  rw [← eq, adiv, map_sum]
  exact Finset.sum_eq_zero fun i _ => (hl i).ang i s

lemma model_edge (scr : game = .screen) {m χ} (hm : Mode m χ) (hc : m = 0 → χ = 1) :
    Polar.Edge m (pick χ (p h)) (pick χ (q h)) (pick χ (tr h)) (r*N*pick χ (adiv (w h))) where
  kin := by
    obtain ⟨a,ha⟩ := (he.edge scr).clock
    rw [trace_back] at ha
    have k := ha.moment χ
    simp only [map_sub, pick_num, map_mul, map_ofNat] at k
    have van := congrArg rim (hm.pick_const a)
    rw [map_mul, map_natCast, map_zero] at van
    rarith [k * (m:ℝ), van]
  mean := by
    have k := (he.edge scr).curvature.moment χ
    pick_simp [sdiv_adiv, hm.pick_R] at k
    simp only [map_mul, map_ofNat, rim_u, rim_c, rim_r] at k ⊢
    rarith [k * rim N,
      rim_lapse * (rim (pick χ (q h)) - rim (d (pick χ (tr h))) + rim (d (pick χ (q h))))]
  lapse zero := by
    rw [hc zero]
    have k := (he.edge scr).lapse
    rw [map_sub, pick_rad, mode_const.pick_R, map_sub, map_mul, map_mul, rim_u] at k
    apply mul_left_cancel₀ rim_N_pos.ne'
    rarith [k]
  flux := by
    have k := (he.w_div scr).moment χ
    pick_simp [hm.pick_R, hm.pick_lap] at k
    simp only [Derivation.leibniz, smul_eq_mul, d_r, d_N, map_add, map_neg, map_mul,
      map_one, map_ofNat, map_natCast, rim_r, rim_c, rim_u, rim_b, rim_half] at k ⊢
    rarith [k]

lemma model {m χ} (hm : Mode m χ) (split : m = 0 ∨ 6 ≤ m) (hc : m = 0 → χ = 1) :
    Polar.Model m (pick χ (p h)) (pick χ (q h)) (pick χ (tr h)) (r*N*pick χ (adiv (w h))) where
  trace := by
    rw [op_apply, zero_mul, add_zero, ← hm.pick_S, he.trace, map_zero, mul_zero]
  time := by
    rw [op_apply, zero_mul, add_zero, ← hm.pick_S]
    have k := congrArg (pick χ) he.p_eq
    pick_simp [trace_back] at k
    linear_combination (norm := ray_ring) A*r^2*k
  radial := by
    rw [op_apply, zero_mul, add_zero, ← hm.pick_S]
    have k := congrArg (pick χ) he.q_eq
    pick_simp [trace_back, sdiv_adiv] at k
    linear_combination (norm := ray_ring) A*r^2*k
  gauge := by
    have k := congrArg (pick χ) he.post_r
    pick_simp [trace_back, sdiv_adiv, hm.pick_R] at k
    linear_combination (norm := ray_ring) 2*r^2*N*k
  mono zero := by rw [hc zero, tan_w.avg_adiv, mul_zero]
  edge scr := he.model_edge scr hm hc
  low bolt := by
    have hb := he.low bolt
    refine ⟨hm.bounded hb.bounds.tt, hm.bounded ?_, ?_⟩
    · rw [tr_eq]
      exact (hb.bounds.tt.add hb.bounds.rr).add (Kept.sum fun i => hb.bounds.ang i i)
    · rw [← map_sub]; exact hm.faint hb.shear
  farP := hm.faint he.high.tt
  farQ := hm.faint he.high.rr
  farH := hm.faint (by
    rw [tr_eq]
    exact (he.high.tt.add he.high.rr).add (Faint.sum fun i => he.high.ang i i))
  split := split

theorem static [S2.Peter] : p h = 0 ∧ q h = 0 ∧ tr h = 0 := by
  obtain ⟨pa,qa,ta⟩ := (he.model mode_const (.inl rfl) (fun _ => rfl)).zero
  have hi {m χ} (h6 : 6 ≤ m) (hm : Mode m χ) :=
    (he.model hm (.inr h6) (by omega)).zero
  exact ⟨complete _ pa he.parity.time (fun _ _ h6 hm => (hi h6 hm).1),
    complete _ qa he.parity.radial (fun _ _ h6 hm => (hi h6 hm).2.1),
    complete _ ta he.parity.trace (fun _ _ h6 hm => (hi h6 hm).2.2)⟩

end Solution

end

/-!
## Conclusion of component kernel argument

The time-radial component and the remaining axial sector have bad-sign screen Robin
conditions. Positive comparison profiles are provided by the lowest harmonics. The
screen derivative of either comparison profile is -4/3 times its value; for other
modes these profiles are strict supersolutions.
-/

section

variable [game : Problem]

def zPot (m : ℕ) : I := m - 2 + 4*c + 4*(r*u)^2
def zBar : I := c^2*M^2
def wPot (m : ℕ) : I := m - 2 - 2*c + (r*u)^2
def wBar : I := c^3*M

variable {m : ℕ}

lemma zPot_positive (hm : 2 ≤ m) : Positive (zPot m) := by
  intro s hs
  have h0 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have := c_pos hs
  simp only [zPot, map_add, map_sub, map_natCast, map_ofNat, map_mul, map_pow]
  positivity

lemma wPot_positive (hm : 6 ≤ m) : Positive (wPot m) := by
  intro s hs
  have h0 : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hc : ev hs c < 1 := inv_lt_one_of_one_lt₀ (by linarith [ray_high hs] : 1<s)
  simp only [wPot, map_add, map_sub, map_natCast, map_ofNat, map_mul, map_pow]
  exact add_pos_of_pos_of_nonneg (by linarith) (sq_nonneg _)

lemma zBar_positive : Positive zBar := by
  intro s hs
  have := c_pos hs
  have := M_pos hs
  simp only [zBar, map_mul, map_pow]
  positivity

lemma wBar_positive : Positive wBar := by
  intro s hs
  have := c_pos hs
  have := M_pos hs
  simp only [wBar, map_mul, map_pow]
  positivity

lemma op_profile (w V f J l : I) (hf : A*d f = J*f)
    (hj : A*d J + (J+w)*J + (l-V)*A = 0) : -(op w V f) = l*f := by
  apply sub_eq_zero.mp
  apply positive_A.cancel
  rw [op_apply, hf, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination -(J+w)*hf - f*hj

lemma zBar_d : A*d zBar = -(2*r-2)*zBar := by unfold zBar; ray_ring
lemma wBar_d : A*d wBar = -(3*X+1)*wBar := by unfold wBar; ray_ring

lemma zBar_super (hm : 2 ≤ m) : Positive (-(op (2*X) (zPot m) zBar)) := by
  rw [show -op (2*X) (zPot m) zBar = m * zBar by
    apply op_profile _ _ _ _ _ zBar_d
    unfold zPot; ray_ring]
  intro s hs
  rw [map_mul, map_natCast]
  exact mul_pos (by exact_mod_cast (by omega : 0<m)) (zBar_positive hs)

lemma wBar_super (hm : 6 ≤ m) : Positive (-(op (2*X) (wPot m) wBar)) := by
  rw [show -op (2*X) (wPot m) wBar = (m-2) * wBar by
    apply op_profile _ _ _ _ _ wBar_d
    unfold wPot; ray_ring]
  intro s hs
  rw [map_mul, map_sub, map_natCast, map_ofNat]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 2<m))) (wBar_positive hs)

lemma zBar_edge : rim (d zBar) = -4/3 * rim zBar := by
  have h := congrArg rim zBar_d
  rw [map_mul, rim_A, map_mul, map_neg, map_sub, map_mul, map_ofNat, rim_r] at h
  linarith

lemma wBar_edge : rim (d wBar) = -4/3 * rim wBar := by
  have h := congrArg rim wBar_d
  simp only [map_mul, rim_A, map_neg, map_add, map_ofNat, rim_X, map_one] at h
  linarith

lemma complete_rest [S2.Peter] (a : F) (low : pick 1 a = 0)
    (high : ∀ {m χ}, 2 ≤ m → Mode m χ → pick χ a = 0) : a = 0 :=
  complete a low (fun i => high le_rfl (mode_n i)) (fun _ _ h => high (by omega))

namespace Solution

variable {h : MF} (he : Solution h)
include he

lemma z_zero [S2.Peter] : z h = 0 := by
  apply complete_rest _ he.z_avg
  intro m χ high hm
  have t := congrArg (pick χ) he.post_t
  pick_simp [hm.pick_R] at t
  refine zero_compared (zPot_positive high) ?_ (hm.faint he.high.tr)
    (fun b => hm.faint (he.low b).off) zBar_positive (zBar_super high) _ zBar_edge ?_
  · have zz := congrArg (pick χ) he.z_eq
    pick_simp [] at zz
    unfold zPot
    linear_combination (norm := ray_ring)
      r^2 * (zz + 2*b*t) - hm.pick_S (z h)
  · intro scr
    have hh := congrArg rim t
    simp only [map_add, map_mul, map_ofNat, map_zero, rim_u, rim_b,
      (he.edge scr).shift.moment] at hh
    apply mul_left_cancel₀ rim_N_pos.ne'
    rarith [hh]

lemma v_div [S2.Peter] : sdiv (v h) = 0 := by simpa [he.z_zero] using he.post_t

lemma v_edge (scr : game = .screen) (i : Fin 3) : Blank (v h i) := by
  have rr : rot 0 1 (v h) = 0 := by
    refine zero_op ?_ (he.v_rot 0 1) (rot_faint _ _ he.high.te)
      (fun b => rot_kept _ _ (he.low b).bounds.te) (robin_slope ?_)
    · intro s hs
      simp only [map_add, map_mul, map_pow, map_one]
      positivity
    · intro _
      have hh := (he.edge scr).spinSlope
      rw [rot_R, map_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left rim_N_pos.ne'
  exact (he.edge scr).locked (by rw [rr, map_zero]) _

variable [S2.Peter]

lemma v_zero (i : Fin 3) : v h i = 0 := by
  refine complete_rest _ (tan_v.avg he.v_div i) ?_
  intro m χ high hm
  refine zero_op (V := m-1 + (r*(u-b))^2) ?_ ?_ (hm.faint (he.high.te i))
    (fun b => hm.bounded ((he.low b).bounds.te i)) (robin_value (fun s => (he.v_edge s i).moment χ))
  · intro s hs
    have : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    simp only [map_add, map_sub, map_pow, map_natCast, map_one]
    positivity
  · have ve := congrArg (pick χ) (he.v_eq i)
    pick_simp [he.v_div, he.z_zero, mul_zero] at ve
    linear_combination (norm := ray_ring) r^2 * ve - hm.pick_S (v h i)

lemma tr_k_zero : sphereTr h = 0 := by
  obtain ⟨ph, qh, th⟩ := he.static
  rw [trace_back, ph, qh, th, sub_zero, sub_zero]

lemma w_div_zero : sdiv (w h) = 0 := by
  obtain ⟨ph, qh, th⟩ := he.static
  simpa [ph, qh, th, he.tr_k_zero] using he.post_r

lemma w_zero (i : Fin 3) : w h i = 0 := by
  obtain ⟨ph, qh, th⟩ := he.static
  refine complete _ (tan_w.avg he.w_div_zero i)
    (fun j => tan_w.first j i he.w_div_zero (he.w_rot_zero j i)) ?_
  intro m χ high hm
  refine zero_compared (wPot_positive high) ?_ (hm.faint (he.high.re i))
    (fun b => hm.faint ((he.low b).right i)) wBar_positive (wBar_super high) _ wBar_edge ?_
  · have eq := congrArg (pick χ) (he.w_eq i)
    have de := congrArg (pick χ) (he.post_e i)
    pick_simp [he.w_div_zero, qh, th, mul_zero, hm.pick_R] at eq de
    unfold wPot
    linear_combination (norm := ray_ring)
      r^2 * (eq + 2*b*de) - hm.pick_S (w h i)
  · intro scr
    have hh := (he.w_edge scr i).moment χ
    rw [ph, qh, add_zero, map_zero, mul_zero, sub_zero] at hh
    pick_simp [hm.pick_R] at hh
    simp only [map_mul, map_ofNat, rim_u, rim_b] at hh
    apply mul_left_cancel₀ rim_N_pos.ne'
    rarith [hh]

lemma k_zero (i j : Fin 3) : k h i j = 0 := by
  obtain ⟨ph, qh, th⟩ := he.static
  have hd (l) : divK h l = 0 := by simpa [th, he.w_zero] using he.post_e l
  apply scalar_zero (he.k_eq i ph qh he.w_zero he.tr_k_zero hd j) (he.high.ang i j)
    (fun b => (he.low b).bounds.ang i j)
  intro scr
  simpa [he.tr_k_zero] using (he.edge scr).round i j

theorem zero : h = 0 :=
  tensor_zero he.symm he.static.1 he.static.2.1 he.z_zero he.v_zero he.w_zero he.k_zero

end Solution

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel
