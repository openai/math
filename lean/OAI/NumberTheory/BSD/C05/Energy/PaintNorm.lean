module

public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree
public import OAI.NumberTheory.BSD.C04.Herm.Norm

/-!
# Order bounds for swatches

For arbitrary swatches `X ≤ ‖X‖ • 1`. For positive semidefinite swatches,
trace (dot with the unit) dominates norm. The norm used is max of block
Frobenius norms.

Also PD API, strict positivity on probes, coercivity, and
`Paint.Cap` for convergence up to errors of ε • 1.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.Paint

variable (P : Paint)

section
variable (i : P.I) (x : P.axis i → ℝ)

lemma norm_ink (A : Herm (P.axis i) ℝ) : ‖P.ink i A‖ = ‖A‖ := by
  classical
  simp [ink, Pi.norm_single]

lemma probe_dot_one : P.probe i x ⬝ₘ 1 = ∑ a, x a ^ 2 := by
  classical
  rw [probe_dot, Pi.one_apply, Herm.quad_eq, Herm.mat_one, Matrix.one_mulVec]
  simp [dotProduct, pow_two]

lemma norm_probe : ‖P.probe i x‖ = ∑ a, x a ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg (x a))).mp ?_
  rw [probe, norm_ink, Herm.norm_sq, pow_two (∑ _, _), Finset.sum_mul]
  simp [Finset.mul_sum, mul_pow, Matrix.vecMulVec]

lemma probe_dot_one_eq_norm : P.probe i x ⬝ₘ 1 = ‖P.probe i x‖ := by
  rw [probe_dot_one, norm_probe]

lemma abs_ink_dot_le (A : Herm (P.axis i) ℝ) (X : P.Swatch) :
    |P.ink i A ⬝ₘ X| ≤ ‖A‖ * ‖X‖ := by
  rw [ink_dot, ← Herm.inner_eq_trace]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm X i) (norm_nonneg _))

lemma abs_probe_dot_le (X : P.Swatch) :
    |P.probe i x ⬝ₘ X| ≤ ‖P.probe i x‖ * ‖X‖ := by
  rw [probe, norm_ink]
  exact P.abs_ink_dot_le ..

end

lemma le_smul_one {X : P.Swatch} {c : ℝ} (h : ‖X‖ ≤ c) : X ≤ c • 1 := by
  refine P.le_iff_probe.mpr fun i x => ?_
  rw [dot_smul_right, probe_dot_one_eq_norm, mul_comm]
  exact (le_abs_self _).trans ((P.abs_probe_dot_le ..).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

lemma le_norm_smul_one (X : P.Swatch) : X ≤ ‖X‖ • 1 := P.le_smul_one le_rfl

lemma norm_le_dot_one {X : P.Swatch} (h : 0 ≤ X) : ‖X‖ ≤ X ⬝ₘ 1 := by
  induction X, h using P.test_induction with
  | probe i x => exact (P.probe_dot_one_eq_norm i x).ge
  | add _ _ _ _ h k =>
    rw [dot_add_left]
    exact (norm_add_le ..).trans (add_le_add h k)

lemma le_dot_one_smul {X : P.Swatch} (h : 0 ≤ X) : X ≤ (X ⬝ₘ 1) • 1 :=
  P.le_smul_one (P.norm_le_dot_one h)

/-- Equality follows from order and the reverse trace inequality. -/
lemma eq_of_le_of_dot_one {X Y : P.Swatch} (h : X ≤ Y) (ht : Y ⬝ₘ 1 ≤ X ⬝ₘ 1) :
    X = Y := by
  have hk := P.norm_le_dot_one (sub_nonneg.mpr h)
  rw [dot_sub_left] at hk
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (hk.trans (sub_nonpos.mpr ht)))).symm

/-- Absolute order bound implies block-by-block norm bound. -/
lemma norm_apply_le_of_neg_le {X Y : P.Swatch} (h : X ≤ Y) (h' : -X ≤ Y) (i : P.I) :
    ‖X i‖ ≤ ‖Y i‖ := by
  have hi : 0 ≤ Y i - X i := sub_nonneg.mpr (h i)
  have hj : 0 ≤ Y + X := by simpa using sub_nonneg.mpr h'
  have hk := P.dot_nonneg (P.ink_nonneg (i := i) hi) hj
  rw [ink_dot, ← Herm.inner_eq_trace, Pi.add_apply, inner_sub_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (Y i) (X i)] at hk
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hk])

lemma norm_le_of_neg_le {X Y : P.Swatch} (h : X ≤ Y) (h' : -X ≤ Y) : ‖X‖ ≤ ‖Y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (P.norm_apply_le_of_neg_le h h' i).trans (norm_le_pi_norm Y i)

protected lemma norm_mono {X Y : P.Swatch} (hx : 0 ≤ X) (h : X ≤ Y) : ‖X‖ ≤ ‖Y‖ :=
  P.norm_le_of_neg_le h ((neg_nonpos.mpr hx).trans (hx.trans h))

lemma dist_le_of_le_add {X Y Z : P.Swatch} (h : X ≤ Y + Z) (h' : Y ≤ X + Z) :
    dist X Y ≤ ‖Z‖ := by
  rw [dist_eq_norm]
  exact P.norm_le_of_neg_le (sub_le_iff_le_add'.mpr h)
    (by rw [neg_sub]; exact sub_le_iff_le_add'.mpr h')

lemma le_add_smul_one {X Y : P.Swatch} {c : ℝ} (h : dist X Y ≤ c) : X ≤ Y + c • 1 :=
  sub_le_iff_le_add'.mp (P.le_smul_one (by rwa [← dist_eq_norm]))

lemma dist_le_dot_of_le {X Y : P.Swatch} (h : X ≤ Y) :
    dist X Y ≤ Y ⬝ₘ 1 - X ⬝ₘ 1 := by
  rw [dist_comm, dist_eq_norm, ← dot_sub_left]
  exact P.norm_le_dot_one (sub_nonneg.mpr h)

lemma abs_dot_le_card (X Y : P.Swatch) :
    |X ⬝ₘ Y| ≤ Fintype.card P.I * (‖X‖ * ‖Y‖) := by
  calc
    _ ≤ ∑ i, |inner ℝ (X i) (Y i)| := by
      simp only [Herm.inner_eq_trace]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : P.I, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun i _ =>
      (abs_real_inner_le_norm ..).trans
        (mul_le_mul (norm_le_pi_norm X i) (norm_le_pi_norm Y i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp

lemma abs_dot_le_of_nonneg {X : P.Swatch} (h : 0 ≤ X) (Y : P.Swatch) :
    |X ⬝ₘ Y| ≤ (X ⬝ₘ 1) * ‖Y‖ := by
  rw [mul_comm, ← dot_smul_right]
  exact abs_le'.mpr ⟨P.dot_mono_right h (P.le_norm_smul_one Y),
    by rw [← dot_neg_right]
       exact P.dot_mono_right h (P.le_smul_one (by simp))⟩

lemma dot_one_mono {X Y : P.Swatch} (h : X ≤ Y) : X ⬝ₘ 1 ≤ Y ⬝ₘ 1 :=
  sub_nonneg.mp ((dist_nonneg (x := X)).trans (P.dist_le_dot_of_le h))

/-- Scale a probe by any nonnegative factor, retaining a probe. -/
lemma exists_probe_smul (i : P.I) (x : P.axis i → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ y, P.probe i y = c • P.probe i x :=
  ⟨Real.sqrt c • x, by rw [probe_smul, Real.sq_sqrt hc]⟩

/-- Test order on probes of norm one (equivalently unit trace). -/
lemma le_of_unit_probe {X Y : P.Swatch}
    (h : ∀ i x, ‖P.probe i x‖ = 1 → P.probe i x ⬝ₘ X ≤ P.probe i x ⬝ₘ Y) : X ≤ Y := by
  refine P.le_iff_probe.mpr fun i x => ?_
  by_cases he : P.probe i x = 0
  · simp [he]
  have hp := inv_pos.mpr (norm_pos_iff.mpr he)
  obtain ⟨y, hy⟩ := P.exists_probe_smul i x hp.le
  have k := h i y (by rw [hy, norm_smul, Real.norm_of_nonneg hp.le,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)])
  rw [hy, dot_smul_left, dot_smul_left] at k
  exact le_of_mul_le_mul_left k hp

lemma le_add_smul_one_iff {X Y : P.Swatch} {c : ℝ} :
    X ≤ Y + c • 1 ↔
      ∀ i x, ‖P.probe i x‖ = 1 → P.probe i x ⬝ₘ X ≤ P.probe i x ⬝ₘ Y + c := by
  constructor
  · intro h i x hx
    simpa [probe_dot_one_eq_norm, hx] using P.le_iff_probe.mp h i x
  · intro h
    refine P.le_of_unit_probe fun i x hx => ?_
    simpa [probe_dot_one_eq_norm, hx] using h i x hx

lemma le_of_le_add_smul_one {X Y : P.Swatch}
    (h : ∀ ε : ℝ, 0 < ε → X ≤ Y + ε • 1) : X ≤ Y :=
  P.le_of_unit_probe fun i x hx =>
    le_of_forall_pos_le_add fun ε he => P.le_add_smul_one_iff.mp (h ε he) i x hx

lemma le_add_smul_one_trans {X Y Z : P.Swatch} {a b : ℝ}
    (h : X ≤ Y + a • 1) (g : Y ≤ Z + b • 1) : X ≤ Z + (a + b) • 1 := by
  rw [add_comm a, add_smul, ← add_assoc]
  exact h.trans (add_le_add g le_rfl)

/-! ### Convergence -/

open Filter Topology

variable {ι : Type*} {l : Filter ι} {P} {x : ι → P.Swatch} {X : P.Swatch}

lemma _root_.Filter.Tendsto.eventually_swatch_le (h : Tendsto x l (𝓝 X))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, x i ≤ X + ε • 1 := by
  filter_upwards [Metric.tendsto_nhds.mp h _ hε] with i hi using P.le_add_smul_one hi.le

lemma _root_.Filter.Tendsto.eventually_swatch_ge (h : Tendsto x l (𝓝 X))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, X ≤ x i + ε • 1 := by
  filter_upwards [Metric.tendsto_nhds.mp h _ hε] with i hi
  exact P.le_add_smul_one ((dist_comm ..).trans_le hi.le)

/-- One-sided convergence in matrix order. -/
@[expose]
def Cap (x : ι → P.Swatch) (l : Filter ι) (X : P.Swatch) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, x i ≤ X + ε • 1

lemma _root_.Filter.Tendsto.swatch_cap (h : Tendsto x l (𝓝 X)) : Cap x l X :=
  fun _ => h.eventually_swatch_le

namespace Cap

variable {y : ι → P.Swatch} {Y : P.Swatch}

lemma mono (h : Cap y l Y) (hxy : ∀ᶠ i in l, x i ≤ y i) : Cap x l Y :=
  fun ε hε => (hxy.and (h ε hε)).mono fun _ ⟨a, b⟩ => a.trans b

lemma trans (h : Cap x l X) (hle : X ≤ Y) : Cap x l Y :=
  fun ε hε => (h ε hε).mono fun _ a => a.trans (add_le_add hle le_rfl)

lemma add (hx : Cap x l X) (hy : Cap y l Y) :
    Cap (fun i => x i + y i) l (X + Y) := by
  intro ε hε
  filter_upwards [hx _ (half_pos hε), hy _ (half_pos hε)] with i a b
  simpa only [add_add_add_comm X (_ • (1 : P.Swatch)) Y, ← add_smul,
    add_halves] using add_le_add a b

lemma of_const [l.NeBot] (h : Cap (fun _ => X) l Y) : X ≤ Y :=
  P.le_of_le_add_smul_one fun ε hε => (h ε hε).exists.choose_spec

lemma limit_le [l.NeBot] (h : Cap x l X) (hy : Tendsto y l (𝓝 Y))
    (hle : ∀ᶠ i in l, y i ≤ x i) : Y ≤ X := by
  have hk : Cap (fun i => 0) l (X + -Y) :=
    (h.add hy.neg.swatch_cap).mono (hle.mono fun _ a => sub_nonneg.mpr a)
  exact sub_nonneg.mp hk.of_const

lemma tendsto (h : Cap x l X) (g : Cap (fun i => -x i) l (-X)) :
    Tendsto x l (𝓝 X) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ c * ‖(1 : P.Swatch)‖ < ε := by
    have k : (0 : ℝ) < ‖(1 : P.Swatch)‖ + 1 := by positivity
    refine ⟨_, div_pos hε k, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ k, mul_add, mul_one]
    exact lt_add_of_pos_right _ hε
  filter_upwards [h c hc, g c hc] with i a b
  have b' : X ≤ x i + c • 1 := by
    rwa [← sub_le_iff_le_add', sub_eq_add_neg, ← le_neg_add_iff_add_le]
  apply (P.dist_le_of_le_add a b').trans_lt
  rwa [norm_smul, Real.norm_of_nonneg hc.le]

/-- Squeeze a pair from upper caps and a lower bound on the sum. -/
lemma tendsto_pair {z : ι → P.Swatch}
    (h : Cap x l X) (g : Cap y l Y) (hz : Tendsto z l (𝓝 (X+Y)))
    (hle : ∀ᶠ i in l, z i ≤ x i + y i) :
    Tendsto x l (𝓝 X) ∧ Tendsto y l (𝓝 Y) := by
  constructor
  · apply h.tendsto
    apply ((hz.neg.swatch_cap.add g).trans (by rw [neg_add, neg_add_cancel_right])).mono
    filter_upwards [hle] with i hi using le_neg_add_iff_add_le.mpr (by
      rw [← sub_eq_add_neg, sub_le_iff_le_add']
      exact hi)
  · apply g.tendsto
    apply ((hz.neg.swatch_cap.add h).trans (by rw [neg_add_rev, neg_add_cancel_right])).mono
    filter_upwards [hle] with i hi using le_neg_add_iff_add_le.mpr (by
      rw [← sub_eq_add_neg, sub_le_iff_le_add]
      exact hi)

end Cap

lemma Cap.tendsto_of_trace (h : Cap x l X)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, X ⬝ₘ 1 ≤ x i ⬝ₘ 1 + ε) :
    Tendsto x l (𝓝 X) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht0, htε⟩ : ∃ t > 0, t * (1 + (1 : P.Swatch) ⬝ₘ 1 + ‖(1 : P.Swatch)‖) < ε := by
    have h0 : Tendsto (fun t : ℝ => t * (1 + (1 : P.Swatch) ⬝ₘ 1 + ‖(1 : P.Swatch)‖))
        (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (1 + (1 : P.Swatch) ⬝ₘ 1 + ‖(1 : P.Swatch)‖))
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact (hp.and (h0.eventually (gt_mem_nhds hε))).exists
  filter_upwards [h t ht0, ht t ht0] with i h1 h2
  have d := P.dist_le_dot_of_le h1
  rw [dot_add_left, dot_smul_left] at d
  apply (dist_triangle _ (X+t • 1) _).trans_lt
  rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht0.le]
  linarith only [d, h2, htε]

/-! ### Positive definiteness -/

variable (P) {Y : P.Swatch} {a b : ℝ}

protected lemma smul_nonneg (ha : 0 ≤ a) (hx : 0 ≤ X) : 0 ≤ a • X :=
  P.nonneg_iff_probe.mpr fun i v => by
    rw [dot_smul_right]
    exact mul_nonneg ha (P.nonneg_iff_probe.mp hx i v)

lemma smul_mono_left (h : a ≤ b) (hx : 0 ≤ X) : a • X ≤ b • X := by
  rw [← sub_nonneg, ← sub_smul]
  exact P.smul_nonneg (sub_nonneg.mpr h) hx

lemma smul_mono_right (ha : 0 ≤ a) (h : X ≤ Y) : a • X ≤ a • Y := by
  rw [← sub_nonneg, ← smul_sub]
  exact P.smul_nonneg ha (sub_nonneg.mpr h)

protected lemma isClosed_nonneg : IsClosed {Z : P.Swatch | 0 ≤ Z} := by
  rw [isClosed_iff_forall_filter]
  intro Z F _ hu hf
  have t : Tendsto (fun w => w) F (𝓝 Z) := tendsto_id'.mpr hf
  exact t.swatch_cap.limit_le tendsto_const_nhds (le_principal_iff.mp hu)

lemma pd_iff_probe : P.PD X ↔ ∀ i v, v ≠ 0 → 0 < P.probe i v ⬝ₘ X := by
  simp only [probe_dot, PD, Herm.pd_iff_quad]

lemma pd_one : P.PD 1 := fun i => Herm.pd_iff.mpr (by
  classical
  rw [Pi.one_apply, Herm.mat_one]
  exact Matrix.PosDef.one)

lemma one_nonneg : 0 ≤ (1 : P.Swatch) := P.pd_one.nonneg

lemma smul_one_nonneg (ha : 0 ≤ a) : 0 ≤ a • (1 : P.Swatch) :=
  P.smul_nonneg ha P.one_nonneg

namespace PD
variable {P}

lemma mono (h : P.PD X) (hxy : X ≤ Y) : P.PD Y :=
  P.pd_iff_probe.mpr fun i v hv =>
    (P.pd_iff_probe.mp h i v hv).trans_le (P.le_iff_probe.mp hxy i v)

lemma add_nonneg (h : P.PD X) (g : 0 ≤ Y) : P.PD (X+Y) :=
  h.mono (le_add_of_nonneg_right g)

lemma nonneg_add (g : P.PD Y) (h : 0 ≤ X) : P.PD (X+Y) :=
  g.mono (le_add_of_nonneg_left h)

lemma add (h : P.PD X) (g : P.PD Y) : P.PD (X+Y) :=
  h.add_nonneg g.nonneg

lemma smul (h : P.PD X) (ha : 0 < a) : P.PD (a • X) :=
  P.pd_iff_probe.mpr fun i v hv => by
    rw [dot_smul_right]
    exact mul_pos ha (P.pd_iff_probe.mp h i v hv)

lemma dot_pos (h : P.PD X) (hy : 0 ≤ Y) (hne : Y ≠ 0) : 0 < X ⬝ₘ Y := by
  rw [dot_comm]
  induction Y, hy using P.test_induction with
  | probe i v => exact P.pd_iff_probe.mp h i v (fun e => hne (by simp [e]))
  | add V W _ hw ih jh =>
    by_cases hv : V = 0
    · rw [hv, zero_add] at hne ⊢
      exact jh hne
    rw [dot_add_left]
    exact add_pos_of_pos_of_nonneg (ih hv) (P.dot_nonneg hw h.nonneg)

/-- A positive multiple of the identity lies below X. -/
lemma exists_le (h : P.PD X) : ∃ c : ℝ, 0 < c ∧ c • 1 ≤ X := by
  let s := Metric.sphere (0 : P.Swatch) 1 ∩ {Y : P.Swatch | 0 ≤ Y}
  have hs : IsCompact s := (isCompact_sphere ..).inter_right P.isClosed_nonneg
  have pos Y (hy : Y ∈ s) := h.dot_pos hy.2 (by
    rintro rfl
    simpa using hy.1)
  have ct : Continuous (fun Y => X ⬝ₘ Y) :=
    (P.dotB X).continuous_of_finiteDimensional
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ s, c ≤ X ⬝ₘ Y := by
    rcases Set.eq_empty_or_nonempty s with e | ne
    · exact ⟨1, zero_lt_one, by simp [e]⟩
    obtain ⟨Y, hy, m⟩ := hs.exists_isMinOn ne ct.continuousOn
    exact ⟨_, pos Y hy, fun _ hz => m hz⟩
  refine ⟨c, hc, P.le_of_unit_probe fun i v hv => ?_⟩
  rw [dot_smul_right, probe_dot_one_eq_norm, hv, mul_one, dot_comm]
  exact hc' _ ⟨by simpa using hv, P.probe_nonneg i v⟩

lemma one_le_smul (h : P.PD X) : ∃ c : ℝ, 0 < c ∧ 1 ≤ c • X := by
  obtain ⟨c, hc, hle⟩ := h.exists_le
  refine ⟨_, inv_pos.mpr hc, ?_⟩
  simpa [inv_smul_smul₀ hc.ne'] using P.smul_mono_right (inv_pos.mpr hc).le hle

/-- Order unit property. -/
lemma le_smul (h : P.PD X) (Y : P.Swatch) : ∃ c : ℝ, 0 < c ∧ Y ≤ c • X := by
  obtain ⟨c, hc, hle⟩ := h.one_le_smul
  have hp : 0 < ‖Y‖ + 1 := by positivity
  refine ⟨_, mul_pos hp hc, ?_⟩
  rw [mul_smul]
  exact (P.le_smul_one (le_add_of_nonneg_right zero_le_one)).trans (P.smul_mono_right hp.le hle)

lemma coercive (h : P.PD X) : ∃ c : ℝ, 0 < c ∧ ∀ Y : P.Swatch, 0 ≤ Y → ‖Y‖ ≤ c * (X ⬝ₘ Y) := by
  obtain ⟨c, hc, k⟩ := h.one_le_smul
  refine ⟨c, hc, fun Y hY => ?_⟩
  rw [dot_comm, ← dot_smul_right]
  exact (P.norm_le_dot_one hY).trans (P.dot_mono_right hY k)

lemma exists_locally_le (h : P.PD X) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y in 𝓝 X, c • 1 ≤ Y := by
  obtain ⟨c, hc, k⟩ := h.exists_le
  refine ⟨_, half_pos hc, ?_⟩
  filter_upwards [(tendsto_id (x := 𝓝 X)).eventually_swatch_ge (half_pos hc)] with Y hY
  apply le_of_add_le_add_right (a := (c/2) • (1 : P.Swatch))
  rw [← add_smul, add_halves]
  exact k.trans hY

lemma eventually (h : P.PD X) : ∀ᶠ Y in 𝓝 X, P.PD Y := by
  obtain ⟨c, hc, k⟩ := h.exists_locally_le
  exact k.mono fun _ => (P.pd_one.smul hc).mono

end PD

lemma isOpen_pd : IsOpen {X | P.PD X} :=
  isOpen_iff_mem_nhds.mpr fun _ h => PD.eventually h

lemma pd_add_smul_one (hx : 0 ≤ X) (ha : 0 < a) : P.PD (X + a • 1) :=
  (P.pd_one.smul ha).nonneg_add hx

lemma pd_iff_smul_le : P.PD X ↔ ∃ c : ℝ, 0 < c ∧ c • 1 ≤ X :=
  ⟨PD.exists_le, by rintro ⟨_, hc, hk⟩; exact (P.pd_one.smul hc).mono hk⟩

end OAI.NumberTheory.BSD.Paints.Paint
