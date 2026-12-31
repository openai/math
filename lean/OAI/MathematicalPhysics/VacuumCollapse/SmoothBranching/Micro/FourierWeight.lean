module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray

/-!
# Weighted sequence spaces

Energy, convergence, duality, splitting. Besides the strong topology we
often use the coefficientwise topology. On bounded sets this gives the
weak topology of the weighted Hilbert space; in this topology closed balls
are compact, and pairing with any dual vector is continuous. Another
useful form: if `CompactWt w z`, the inclusion into weight `z` is continuous
on `w`-bounded sets from the weak to the strong topology.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

variable {I J K L : Type} {w v : Wt I} {z : Wt J}
  {x y : Arr I} {r s c : ℝ} {ι : Type*} {l : Filter ι}

/-! ## Energy -/

theorem Ball.of_energy {a : ℝ}
    (hs : HasSum (fun i => (w i * ‖x i‖) ^ 2) a)
    (hr : 0 ≤ r) (ha : a ≤ r ^ 2) : Ball w x r :=
  ⟨hr, fun _ => (sum_le_hasSum _ (fun _ _ => sq_nonneg _) hs).trans ha⟩

theorem Ball.sqrt_energy {a : ℝ}
    (hs : HasSum (fun i => (w i * ‖x i‖) ^ 2) a) :
    Ball w x (√a) :=
  .of_energy hs (Real.sqrt_nonneg _) ((Real.sqrt_le_iff).mp le_rfl).2

theorem Fits.summable_sq (hx : Fits w x) : Summable fun i => (w i * ‖x i‖) ^ 2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) hx.self.bound

theorem fits_iff : Fits w x ↔ Summable (fun i => (w i * ‖x i‖) ^ 2) :=
  ⟨Fits.summable_sq, fun h => (Ball.sqrt_energy h.hasSum).fits⟩

theorem ball_iff_energy {a : ℝ}
    (hs : HasSum (fun i => (w i * ‖x i‖) ^ 2) a) :
    Ball w x r ↔ 0 ≤ r ∧ a ≤ r ^ 2 :=
  ⟨fun h => ⟨h.nonneg, le_of_tendsto' hs h.bound⟩, fun h => .of_energy hs h.1 h.2⟩

theorem Fits.energy (hx : Fits w x) :
    HasSum (fun i => (w i * ‖x i‖) ^ 2) (wnorm w x ^ 2) := by
  obtain ⟨a, ha⟩ := hx.summable_sq
  have ha0 : 0 ≤ a := ge_of_tendsto' ha fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : wnorm w x ^ 2 = a :=
    le_antisymm ((Real.le_sqrt (wnorm_nonneg ..) ha0).mp (Ball.sqrt_energy ha).wnorm_le)
      ((ball_iff_energy ha).mp hx.self).2
  rwa [he]

theorem fin_energy {s : Finset I} (hx : ∀ i ∉ s, x i = 0) (w : Wt I) :
    HasSum (fun i => (w i * ‖x i‖) ^ 2) (∑ i ∈ s, (w i * ‖x i‖) ^ 2) :=
  hasSum_sum_of_ne_finset_zero fun i hi => by simp [hx i hi]

theorem FinSupp.fits (hx : FinSupp x) (w : Wt I) : Fits w x :=
  fits_iff.mpr (fin_energy hx.zero_off w).summable

theorem ball_unit (w : Wt I) (i) : Ball w (unit i) (w i) :=
  .of_energy (fin_energy (s := {i})
    (fun _ h => unit_of_ne (mt Finset.mem_singleton.mpr h)) w) (w.nonneg i) (by simp)

@[simp] theorem wnorm_unit (w : Wt I) (i) : wnorm w (unit i) = w i :=
  le_antisymm (ball_unit w i).wnorm_le (by simpa using (ball_unit w i).fits.self.coord i)

theorem Ball.proj (hx : Ball w x r) (s : Set I) : Ball w (projOp s x) r :=
  hx.of_le fun i => by
    classical
    rw [projOp_apply]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

theorem Fits.proj (hx : Fits w x) (s : Set I) : Fits w (projOp s x) :=
  (hx.self.proj s).fits

theorem bd_projOp (w : Wt I) (s : Set I) : Bd w w (projOp s) 1 :=
  .of_unit_ball fun _ hx => hx.proj s

theorem proj_energy (s : Finset I) (x : Arr I) (w : Wt I) :
    HasSum (fun i => (w i * ‖projOp s x i‖) ^ 2) (∑ i ∈ s, (w i * ‖x i‖) ^ 2) := by
  convert fin_energy (s := s) (fun _ => projOp_notMem x) w using 1
  exact Finset.sum_congr rfl fun i hi => by rw [projOp_mem x (show i ∈ (s : Set I) from hi)]

theorem wnorm_proj_sq (w : Wt I) (s : Finset I) (x : Arr I) :
    wnorm w (projOp s x) ^ 2 = ∑ i ∈ s, (w i * ‖x i‖) ^ 2 :=
  ((FinSupp.proj_finset s x).fits w).energy.unique (proj_energy s x w)

theorem ball_iff_proj :
    Ball w x r ↔ ∀ s : Finset I, Ball w (projOp s x) r :=
  ⟨fun h _ => h.proj _, fun h =>
    ⟨(h ∅).nonneg, fun s => ((ball_iff_energy (proj_energy s x w)).mp (h s)).2⟩⟩

theorem Ball.star (hx : Ball w x r) : Ball w (star x) r :=
  hx.of_le fun _ => by simp

theorem Fits.star (hx : Fits w x) : Fits w (star x) :=
  hx.self.star.fits

theorem Bd.mat_le {T : Op I J}
    (h : Bd w z T c) (j : J) (i : I) : z j * ‖mat T j i‖ ≤ c * w i :=
  (h.ap (ball_unit w i)).coord j

theorem bd_diagOp {d : Arr I} (hc : 0 ≤ c)
    (h : ∀ i, v i * ‖d i‖ ≤ c * w i) : Bd w v (diagOp d) c :=
  ⟨hc, fun hx => hx.dom_mul hc fun i => by
    rw [diagOp_apply, norm_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)⟩

theorem bd_diagOp_iff {d : Arr I} :
    Bd w v (diagOp d) c ↔ 0 ≤ c ∧ ∀ i, v i * ‖d i‖ ≤ c * w i :=
  ⟨fun h => ⟨h.nonneg, fun i => by simpa [mat_diagOp] using h.mat_le i i⟩,
   fun h => bd_diagOp h.1 h.2⟩

theorem FinSupp.weight (hx : FinSupp x) (w : Wt I) : FinSupp (weightOp w x) :=
  hx.diagOp _

theorem weightOp_apply (w : Wt I) (x : Arr I) (i) :
    weightOp w x i = ↑(w i) * x i := rfl

@[simp] theorem norm_weightOp (w : Wt I) (x : Arr I) (i) :
    ‖weightOp w x i‖ = w i * ‖x i‖ := by simp [weightOp_apply, abs_of_pos (w.pos i)]

@[simp] theorem weightOp_one : weightOp 1 = (LinearMap.id : Op I I) := by
  ext x i; simp [weightOp_apply]

theorem weightOp_mul (w v : Wt I) : weightOp (w * v) = weightOp w ∘ₗ weightOp v := by
  ext x i; simp [weightOp_apply, mul_assoc]

@[simp] theorem weightOp_inv_cancel_left (w : Wt I) (x : Arr I) :
    weightOp (w⁻¹) (weightOp w x) = x := by
  rw [← LinearMap.comp_apply, ← weightOp_mul]
  simp

@[simp] theorem weightOp_cancel_inv_left (w : Wt I) (x : Arr I) :
    weightOp w (weightOp (w⁻¹) x) = x := by
  rw [← LinearMap.comp_apply, ← weightOp_mul]
  simp

theorem ball_weightOp_iff : Ball v (weightOp w x) r ↔ Ball (v * w) x r := by
  constructor <;> intro h <;> apply h.dom <;> simp [mul_assoc]

theorem fits_weightOp_iff : Fits v (weightOp w x) ↔ Fits (v * w) x :=
  exists_congr fun _ => ball_weightOp_iff

theorem bd_weightOp (w v : Wt I) : Bd (v * w) v (weightOp w) 1 :=
  .of_unit_ball fun _ => ball_weightOp_iff.mpr

theorem Ball.shift (hx : Ball w x r) (v : Wt I) :
    Ball v (weightOp (w / v) x) r := by
  rw [ball_weightOp_iff, mul_div_cancel]
  exact hx

theorem Ball.weight (hx : Ball w x r) : Ball 1 (weightOp w x) r :=
  ball_weightOp_iff.mpr (by rwa [one_mul])

theorem Fits.weight (hx : Fits w x) : Fits 1 (weightOp w x) :=
  hx.self.weight.fits

theorem pair_weightOp (w : Wt I) (x y : Arr I) :
    pair x (weightOp w y) = pair (weightOp w x) y := by
  rw [pair_def, pair_def]
  congr 1
  funext i
  simp only [weightOp_apply, map_mul, Complex.conj_ofReal]
  ring

theorem pair_weightOp_cancel (w : Wt I) (x y : Arr I) :
    pair (weightOp w x) (weightOp (w⁻¹) y) = pair x y := by
  rw [pair_weightOp, weightOp_inv_cancel_left]

theorem wpair_eq (w : Wt I) (x y : Arr I) :
    wpair w x y = pair (weightOp (w * w) x) y := by
  rw [wpair, pair_weightOp, weightOp_mul]
  rfl

@[simp] theorem wpair_one (x y : Arr I) : wpair 1 x y = pair x y := by simp [wpair]

@[simp] theorem conj_wpair (w : Wt I) (x y : Arr I) :
    conj (wpair w x y) = wpair w y x := conj_pair ..

/-! ## Pairing estimates and duality -/

theorem Ball.sqrt_le (hx : Ball w x r) (t : Finset I) :
    √(∑ i ∈ t, (w i * ‖x i‖) ^ 2) ≤ r :=
  Real.sqrt_le_iff.mpr ⟨hx.nonneg, hx.bound t⟩

theorem Ball.sum_mul_le (hx : Ball w⁻¹ x r) (hy : Ball w y s) (t : Finset I) :
    ∑ i ∈ t, ‖x i‖ * ‖y i‖ ≤ r * s := by
  calc
    _ = ∑ i ∈ t, (w⁻¹ i * ‖x i‖) * (w i * ‖y i‖) :=
      Finset.sum_congr rfl fun i _ => by
        rw [mul_mul_mul_comm, Wt.inv_apply, inv_mul_cancel₀ (w.ne_zero i), one_mul]
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt t _ _).trans
      (mul_le_mul (hx.sqrt_le t) (hy.sqrt_le t) (Real.sqrt_nonneg _) hx.nonneg)

theorem Fits.summable_mul (hx : Fits w⁻¹ x) (hy : Fits w y) :
    Summable (fun i => ‖x i‖ * ‖y i‖) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hx.self.sum_mul_le hy.self)

theorem Ball.tsum_mul_le (hx : Ball w⁻¹ x r) (hy : Ball w y s) :
    ∑' i, ‖x i‖ * ‖y i‖ ≤ r * s :=
  le_of_tendsto' (hx.fits.summable_mul hy.fits).hasSum (hx.sum_mul_le hy)

theorem Fits.hasSum_pair (hx : Fits w⁻¹ x) (hy : Fits w y) :
    HasSum (fun i => conj (x i) * y i) (pair x y) :=
  Micro.hasSum_pair ((hx.summable_mul hy).of_norm_bounded fun _ => by simp)

theorem Ball.pair_le (hx : Ball w⁻¹ x r) (hy : Ball w y s) :
    ‖pair x y‖ ≤ r * s := by
  apply le_of_tendsto' (Tendsto.norm (hx.fits.hasSum_pair hy.fits))
  intro t
  exact (norm_sum_le ..).trans (by simpa only [norm_mul, Complex.norm_conj] using hx.sum_mul_le hy t)

theorem Ball.pair_le' (hx : Ball w x r) (hy : Ball w⁻¹ y s) :
    ‖pair x y‖ ≤ r * s := by
  rw [← conj_pair, Complex.norm_conj, mul_comm]
  exact hy.pair_le hx

theorem Ball.pair_le_one (hx : Ball 1 x r) (hy : Ball 1 y s) :
    ‖pair x y‖ ≤ r * s :=
  Ball.pair_le (by rwa [inv_one]) hy

theorem Fits.hasSum_pair_one (hx : Fits 1 x) (hy : Fits 1 y) :
    HasSum (fun i => conj (x i) * y i) (pair x y) :=
  Fits.hasSum_pair (by rwa [inv_one]) hy

theorem Ball.wpair_le (hx : Ball w x r) (hy : Ball w y s) :
    ‖wpair w x y‖ ≤ r * s :=
  hx.weight.pair_le_one hy.weight

theorem Fits.wpair_self (hx : Fits w x) :
    wpair w x x = ↑(wnorm w x ^ 2 : ℝ) := by
  apply (hx.weight.hasSum_pair_one hx.weight).unique
  simpa only [Complex.conj_mul', norm_weightOp, Complex.ofReal_pow] using
    Complex.hasSum_ofReal.mpr hx.energy

theorem Fits.pair_self (hx : Fits 1 x) :
    pair x x = ↑(wnorm 1 x ^ 2 : ℝ) := by simpa only [wpair_one] using hx.wpair_self

theorem Fits.ball_iff_wpair (hx : Fits w x) :
    Ball w x r ↔ 0 ≤ r ∧ (wpair w x x).re ≤ r ^ 2 := by
  rw [hx.wpair_self, Complex.ofReal_re]
  exact ball_iff_energy hx.energy

theorem Ball.dualWeight (hx : Ball w x r) :
    Ball w⁻¹ (weightOp (w * w) x) r :=
  ball_weightOp_iff.mpr (by rwa [inv_mul_cancel_left])

theorem pair_rsmul_left (a : ℝ) (x y : Arr I) :
    pair (a • x) y = a * pair x y := by
  rw [← Complex.coe_smul, pair_smul_left, Complex.conj_ofReal]

theorem pair_rsmul_right (a : ℝ) (x y : Arr I) :
    pair x (a • y) = a * pair x y := by rw [← Complex.coe_smul, pair_smul_right]

theorem FinSupp.rsmul (hx : FinSupp x) (a : ℝ) : FinSupp (a • x) := by
  rw [← Complex.coe_smul]
  exact hx.smul _

theorem Ball.normalize (hx : Ball w x r) : Ball w (r⁻¹ • x) 1 := by
  refine (hx.rsmul _).mono ?_
  rw [abs_of_nonneg (inv_nonneg.mpr hx.nonneg)]
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  · exact (inv_mul_cancel₀ h).le

theorem Ball.denormalize (hx : Ball w x r) : r • (r⁻¹ • x) = x := by
  rcases eq_or_ne r 0 with h | h
  · subst r; simp [hx.eq_zero]
  · exact smul_inv_smul₀ h x

theorem Fits.dual (hx : Fits w x) :
    ∃ y, Ball w⁻¹ y 1 ∧ pair y x = ↑(wnorm w x) := by
  refine ⟨_, hx.self.dualWeight.normalize, ?_⟩
  rw [pair_rsmul_left, ← wpair_eq, hx.wpair_self, ← Complex.ofReal_mul, sq]
  by_cases h : wnorm w x = 0
  · simp [h]
  · rw [inv_mul_cancel_left₀ h]

theorem Ball.of_dual_re
    (h : ∀ y, FinSupp y → Ball w⁻¹ y 1 → (pair y x).re ≤ r) :
    Ball w x r := by
  rw [ball_iff_proj]
  intro t
  have hf := (FinSupp.proj_finset t x).fits w
  obtain ⟨y, hy, he⟩ := hf.dual
  exact hf.self.mono (by
    simpa only [pair_projOp, he, Complex.ofReal_re] using
      h _ (FinSupp.proj_finset t y) (hy.proj _))

theorem Ball.of_dual
    (h : ∀ y, FinSupp y → Ball w⁻¹ y 1 → ‖pair y x‖ ≤ r) :
    Ball w x r :=
  .of_dual_re fun y hfin hy => (Complex.re_le_norm _).trans (h y hfin hy)

theorem Ball.of_dual'
    (h : ∀ y, FinSupp y → Ball w⁻¹ y 1 → ‖pair x y‖ ≤ r) :
    Ball w x r :=
  .of_dual fun y hfin hy => by rw [← conj_pair, Complex.norm_conj]; exact h y hfin hy

theorem ball_iff_dual :
    Ball w x r ↔ ∀ y, FinSupp y → Ball w⁻¹ y 1 → ‖pair y x‖ ≤ r :=
  ⟨fun hx _ _ hy => (one_mul r) ▸ hy.pair_le hx, Ball.of_dual⟩

theorem Ball.of_dual_inv
    (h : ∀ y, FinSupp y → Ball w y 1 → ‖pair x y‖ ≤ r) :
    Ball w⁻¹ x r :=
  .of_dual' (by rwa [inv_inv])

/-! ## Weak and strong convergence -/

section
variable {f : ι → Arr I}

theorem Ball.of_tendsto₂ [l.NeBot] {ρ : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hr : Tendsto ρ l (𝓝 r))
    (hb : ∀ᶠ a in l, Ball w (f a) (ρ a)) :
    Ball w x r := by
  refine ⟨ge_of_tendsto hr (hb.mono fun _ h => h.nonneg), fun t => ?_⟩
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum t fun i _ =>
      (((tendsto_pi_nhds.mp hf i).norm).const_mul _).pow _)
    (hr.pow _)
    (hb.mono fun _ h => h.bound t)

theorem Ball.of_tendsto [l.NeBot] (hf : Tendsto f l (𝓝 x))
    (hb : ∀ᶠ a in l, Ball w (f a) r) :
    Ball w x r :=
  .of_tendsto₂ hf tendsto_const_nhds hb

theorem isClosed_ball (w : Wt I) (r : ℝ) : IsClosed {x | Ball w x r} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hb hx =>
    Ball.of_tendsto (tendsto_id'.mpr hx) (le_principal_iff.mp hb)

theorem isCompact_ball (w : Wt I) (r : ℝ) : IsCompact {x | Ball w x r} :=
  (isCompact_pi_infinite fun i => isCompact_closedBall (0 : ℂ) (r / w i)).of_isClosed_subset
    (isClosed_ball w r)
    (fun _ (hx : Ball w _ r) i => by simpa using hx.coord_le i)

theorem wg_complete (w : Wt I) : (wg w).Complete :=
  (wg_valid w).complete_of_compact (isCompact_ball w)

/-- Strong convergence (difference tends to zero in norm). Like
`(wg w).Tendsto`, this does *not* require `Fits w x` for the limit. -/
def WTendsto (w : Wt I) (f : ι → Arr I) (l : Filter ι) (x : Arr I) : Prop :=
  ∀ ε > 0, ∀ᶠ a in l, Ball w (f a - x) ε

theorem wtendsto_iff : WTendsto w f l x ↔ (wg w).Tendsto f l x := .rfl

theorem WTendsto.tendsto (h : WTendsto w f l x) : Tendsto f l (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => by
    filter_upwards [h ((ε/2) * w i) (mul_pos (half_pos hε) (w.pos i))] with a ha
    simpa only [dist_eq_norm_sub, Pi.sub_apply] using
      (ha.coord_le i).trans_lt (by rw [mul_div_cancel_right₀ _ (w.ne_zero i)]; exact half_lt_self hε)

theorem WTendsto.of_ball {ρ : ι → ℝ}
    (hρ : Tendsto ρ l (𝓝 0))
    (hb : ∀ᶠ a in l, Ball w (f a - x) (ρ a)) :
    WTendsto w f l x :=
  fun _ hε => (hb.and (hρ.eventually (ge_mem_nhds hε))).mono fun _ h => h.1.mono h.2

theorem WTendsto.const : WTendsto w (fun _ => x) l x :=
  fun _ hε => Eventually.of_forall fun _ => by
    rw [sub_self]
    exact .zero_of_nonneg hε.le

theorem WTendsto.add (hf : WTendsto w f l x) {g : ι → Arr I}
    (hg : WTendsto w g l y) :
    WTendsto w (fun a => f a + g a) l (x + y) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with a hf hg
  rw [add_sub_add_comm]
  simpa only [add_halves] using hf.add hg

theorem WTendsto.neg (hf : WTendsto w f l x) :
    WTendsto w (fun a => -f a) l (-x) :=
  fun _ hε => (hf _ hε).mono fun _ h => by rw [← neg_sub']; exact h.neg

theorem WTendsto.sub (hf : WTendsto w f l x) {g : ι → Arr I}
    (hg : WTendsto w g l y) :
    WTendsto w (fun a => f a - g a) l (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem WTendsto.bound (hf : WTendsto w f l x) (hx : Fits w x) :
    ∃ r, ∀ᶠ a in l, Ball w (f a) r :=
  ⟨1 + wnorm w x, (hf _ one_pos).mono fun _ h => by
    simpa only [sub_add_cancel] using h.add hx.self⟩

private theorem exists_small_mul (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ c * δ < ε := by
  have h : Tendsto (c * ·) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, id] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id (x := 𝓝 0))).const_mul c
  have h' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h'.and (h.eventually (gt_mem_nhds hε))).exists

theorem WTendsto.map (hf : WTendsto w f l x) {T : Op I J}
    (hT : Maps w z T) :
    WTendsto z (fun a => T (f a)) l (T x) := by
  obtain ⟨c, hc⟩ := hT
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := exists_small_mul c hε
  filter_upwards [hf _ hδ] with a ha
  rw [← map_sub]
  exact (hc.ap ha).mono he.le

theorem WTendsto.proj_of_tendsto (w : Wt I)
    (t : Finset I) (hf : Tendsto f l (𝓝 x)) :
    WTendsto w (fun a => projOp t (f a)) l (projOp t x) := by
  have h : Tendsto (fun a => ∑ i ∈ t, (w i * ‖(f a - x) i‖) ^ 2) l (𝓝 0) := by
    simpa using (tendsto_finsetSum t fun i _ =>
      (((tendsto_pi_nhds.mp (hf.sub_const x) i).norm).const_mul (w i)).pow 2)
  intro ε hε
  filter_upwards [h.eventually (ge_mem_nhds (sq_pos_of_pos hε))] with a ha
  rw [← map_sub]
  exact .of_energy (proj_energy ..) hε.le ha

end

theorem projOp_projOp (s t : Set I) (x : Arr I) :
    projOp s (projOp t x) = projOp (s ∩ t) x := by
  classical
  funext i
  by_cases hi : i ∈ s <;> simp [projOp_apply, hi]

@[simp] theorem projOp_idem (s : Set I) (x : Arr I) :
    projOp s (projOp s x) = projOp s x := by simp [projOp_projOp]

theorem proj_weight (w : Wt I) (t : Set I) (x : Arr I) :
    projOp t (weightOp w x) = weightOp w (projOp t x) := by
  classical
  funext i
  by_cases hi : i ∈ t <;> simp [projOp_apply, hi, weightOp_apply]

theorem wpair_proj (w : Wt I) (t : Set I) (x y : Arr I) :
    wpair w (projOp t x) y = wpair w x (projOp t y) := by
  rw [wpair, wpair, ← proj_weight, ← proj_weight, pair_projOp]

theorem Fits.proj_energy_add (hx : Fits w x) (t : Set I) :
    wnorm w (projOp t x) ^ 2 + wnorm w (projOp tᶜ x) ^ 2 =
      wnorm w x ^ 2 := by
  classical
  apply ((hx.proj t).energy.add (hx.proj tᶜ).energy).unique
  convert hx.energy using 1
  funext i
  by_cases hi : i ∈ t <;> simp [projOp_apply, hi]

theorem Fits.tendsto_proj (hx : Fits w x) :
    WTendsto w (fun t : Finset I => projOp t x) atTop x := by
  intro ε hε
  have he := hx.energy
  filter_upwards [Tendsto.eventually he (le_mem_nhds
    (sub_lt_self _ (sq_pos_of_pos hε)))] with t ht
  rw [← neg_sub, sub_projOp]
  apply Ball.neg
  apply (hx.proj _).self.mono
  apply le_of_sq_le_sq _ hε.le
  rwa [← wnorm_proj_sq, ← hx.proj_energy_add t, sub_le_iff_le_add,
    add_le_add_iff_left] at ht

theorem tendsto_proj (x : Arr I) :
    Tendsto (fun t : Finset I => projOp t x) atTop (𝓝 x) := by
  classical
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset I)] with t ht
  exact (projOp_mem _ (ht (Finset.mem_singleton_self i))).symm

theorem Fits.tail (hx : Fits w x) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset I, Ball w (projOp (t : Set I)ᶜ x) ε :=
  (hx.tendsto_proj _ hε).exists.imp fun t ht => by
    rw [← sub_projOp, ← neg_sub]; exact ht.neg

section
variable {f g : ι → Arr I}

theorem FinSupp.tendsto_pair (hx : FinSupp x) (h : Tendsto f l (𝓝 y)) :
    Tendsto (fun a => pair x (f a)) l (𝓝 (pair x y)) := by
  simp_rw [hx.pair_eq_sum_left]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp h i).const_mul _

theorem Fits.tendsto_pair (hx : Fits w⁻¹ x)
    (hf : Tendsto f l (𝓝 y)) (hb : ∀ᶠ a in l, Ball w (f a) r) :
    Tendsto (fun a => pair x (f a)) l (𝓝 (pair x y)) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := exists_small_mul (r+r) (half_pos hε)
  obtain ⟨t, ht⟩ := hx.tail hδ
  filter_upwards [hb, Metric.tendsto_nhds.mp
    ((FinSupp.proj_finset t x).tendsto_pair hf) _ (half_pos hε)] with a ha hl
  rw [dist_eq_norm_sub, ← pair_sub_right] at hl ⊢
  rw [← projOp_add_compl t x, pair_add_left]
  refine (norm_add_le ..).trans_lt ?_
  have h := ht.pair_le (ha.sub (Ball.of_tendsto hf hb))
  rw [mul_comm] at h
  exact (add_lt_add hl (h.trans_lt he)).trans_eq (add_halves ε)

theorem Fits.tendsto_pair' (hx : Fits w⁻¹ x)
    (hf : Tendsto f l (𝓝 y)) (hb : ∀ᶠ a in l, Ball w (f a) r) :
    Tendsto (fun a => pair (f a) x) l (𝓝 (pair y x)) := by
  simpa using (hx.tendsto_pair hf hb).star

theorem WTendsto.pair_weak (hg : WTendsto w⁻¹ g l x) (hx : Fits w⁻¹ x)
    (hf : Tendsto f l (𝓝 y)) (hb : ∀ᶠ a in l, Ball w (f a) r) :
    Tendsto (fun a => pair (g a) (f a)) l (𝓝 (pair x y)) := by
  have h : Tendsto (fun a => pair (g a - x) (f a)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, he⟩ := exists_small_mul r hε
    filter_upwards [hg _ hδ, hb] with a ha hb
    rw [dist_zero_right]
    exact (ha.pair_le hb).trans_lt (by rwa [mul_comm])
  simpa only [← pair_add_left, sub_add_cancel, zero_add] using h.add (hx.tendsto_pair hf hb)

theorem Fits.tendsto_wpair (hx : Fits w x)
    (hf : Tendsto f l (𝓝 y)) (hb : ∀ᶠ a in l, Ball w (f a) r) :
    Tendsto (fun a => wpair w x (f a)) l (𝓝 (wpair w x y)) := by
  simp_rw [wpair_eq]
  exact hx.self.dualWeight.fits.tendsto_pair hf hb

theorem WTendsto.wpair_weak (hg : WTendsto w g l x) (hx : Fits w x)
    (hf : Tendsto f l (𝓝 y)) (hb : ∀ᶠ a in l, Ball w (f a) r) :
    Tendsto (fun a => wpair w (g a) (f a)) l (𝓝 (wpair w x y)) := by
  have h : Maps w w⁻¹ (weightOp (w * w)) := by
    simpa only [inv_mul_cancel_left] using (bd_weightOp (w*w) w⁻¹).maps
  simp_rw [wpair_eq]
  exact (hg.map h).pair_weak (h.ap hx) hf hb

theorem Fits.wnorm_sub_sq (hx : Fits w x) (hy : Fits w y) :
    wnorm w (x - y) ^ 2 = wnorm w x ^ 2 + wnorm w y ^ 2 - 2 * (wpair w y x).re := by
  have h : wpair w (x-y) (x-y) =
      wpair w x x - wpair w x y - (wpair w y x - wpair w y y) := by
    unfold wpair
    rw [map_sub, pair_sub_left, pair_sub_right, pair_sub_right]
  rw [← conj_wpair w y x, (hx.sub hy).wpair_self, hx.wpair_self, hy.wpair_self] at h
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_re] at hr
  rw [hr]
  ring

/-- Weak limit and upper energy control imply strong convergence. -/
theorem WTendsto.of_energy (hx : Fits w x) (hf : Tendsto f l (𝓝 x))
    (hb : ∀ ε > 0, ∀ᶠ a in l, Ball w (f a) (wnorm w x + ε)) :
    WTendsto w f l x := by
  have hp : Tendsto (fun a => (wpair w x (f a)).re) l (𝓝 (wpair w x x).re) :=
    (Complex.continuous_re.tendsto _).comp (hx.tendsto_wpair hf (hb _ one_pos))
  rw [hx.wpair_self, Complex.ofReal_re] at hp
  intro ε hε
  let r := wnorm w x
  have he : 0 < ε ^ 2 := sq_pos_of_pos hε
  have ht : Tendsto (fun δ => (r+δ)^2) (𝓝[>] 0) (𝓝 (r^2)) := by
    simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).const_add r).pow 2
  have h' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hu⟩ := (h'.and (ht.eventually (ge_mem_nhds
    (lt_add_of_pos_right (r^2) (half_pos he))))).exists
  filter_upwards [hb _ hδ, hp.eventually (le_mem_nhds
    (sub_lt_self (r^2) (half_pos (half_pos he))))] with a ha hp
  apply (ha.fits.sub hx).self.mono
  refine le_of_sq_le_sq ?_ hε.le
  have hbound := (pow_le_pow_left₀ (wnorm_nonneg ..) ha.wnorm_le 2).trans hu
  rw [ha.fits.wnorm_sub_sq hx]
  linarith only [hp, hbound]
end

/-! ## Compact weighted embedding -/

namespace CompactWt

theorem limit (h : CompactWt w v) : Tendsto (fun i => v i / w i) cofinite (𝓝 0) := h

theorem pull (h : CompactWt w v) {f : J → I} (hf : Tendsto f cofinite cofinite) :
    CompactWt (w.pull f) (v.pull f) :=
  h.limit.comp hf

theorem fiber [Finite J] (h : CompactWt w v) :
    CompactWt (w.fiber : Wt (I × J)) v.fiber :=
  h.pull fun s hs =>
    ((show sᶜ.Finite from hs).prod Set.finite_univ).subset fun _ hp => ⟨hp, trivial⟩

theorem bound (h : CompactWt w v) : ∃ c : ℝ, 0 < c ∧ ∀ i, v i ≤ c * w i := by
  obtain ⟨c, hc⟩ := h.limit.bddAbove_range_of_cofinite
  exact ⟨max c 1, lt_of_lt_of_le one_pos (le_max_right ..), fun i =>
    (div_le_iff₀ (w.pos i)).mp ((hc ⟨i, rfl⟩).trans (le_max_left ..))⟩

theorem maps (h : CompactWt w v) : Maps w v LinearMap.id := by
  obtain ⟨_, h₀, hc⟩ := h.bound
  exact ⟨_, h₀.le, fun hx => hx.wmono_mul h₀.le hc⟩

theorem tail (h : CompactWt w v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset I, ∀ i ∉ t, v i ≤ δ * w i := by
  have hs : {i | v i / w i ≤ δ}ᶜ.Finite := h.limit.eventually (ge_mem_nhds hδ)
  refine ⟨hs.toFinset, fun i hi => (div_le_iff₀ (w.pos i)).mp ?_⟩
  simpa using hi

theorem bd_tail (h : CompactWt w v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset I, Bd w v (projOp (t : Set I)ᶜ) δ := by
  obtain ⟨t, ht⟩ := h.tail hδ
  refine ⟨t, bd_diagOp hδ.le (fun i => ?_)⟩
  by_cases hi : i ∈ t
  · simpa [hi] using (mul_nonneg hδ.le (w.nonneg i))
  · simpa [hi] using ht i hi

theorem tendsto (h : CompactWt w v) {f : ι → Arr I}
    (hf : Tendsto f l (𝓝 x)) (hb : ∀ᶠ a in l, Ball w (f a) r) :
    WTendsto v f l x := by
  intro ε hε
  obtain rfl | hl := l.eq_or_neBot
  · exact eventually_bot
  have hx := Ball.of_tendsto hf hb
  obtain ⟨δ, hδ, he⟩ := exists_small_mul (r+r) (half_pos hε)
  obtain ⟨t, ht⟩ := h.bd_tail hδ
  filter_upwards [WTendsto.proj_of_tendsto v t hf _ (half_pos hε), hb] with a ha hb
  rw [← map_sub] at ha
  rw [← projOp_add_compl t (f a - x)]
  refine (ha.add (ht.ap (hb.sub hx))).mono ?_
  rw [mul_comm]
  exact (add_le_add le_rfl he.le).trans_eq (add_halves ε)

end CompactWt

/-! ## Partition into blocks -/

theorem hasSum_fiber_iff {p : I → J} {f : I → ℝ} {g : J → ℝ} {a : ℝ}
    (hf : 0 ≤ f) (hg : ∀ j, HasSum ({i | p i = j}.indicator f) (g j)) :
    HasSum f a ↔ HasSum g a := by
  let f' := f ∘ Equiv.sigmaFiberEquiv p
  have h (j) : HasSum (fun i => f' ⟨j,i⟩) (g j) :=
    hasSum_subtype_iff_indicator.mpr (hg j)
  rw [← (Equiv.sigmaFiberEquiv p).hasSum_iff]
  refine ⟨fun hx => hx.sigma h, fun hx => ?_⟩
  have hsum : Summable f' :=
    (summable_sigma_of_nonneg (fun _ => hf _)).mpr
      ⟨fun j => (h j).summable, hx.summable.congr fun j => (h j).tsum_eq.symm⟩
  rw [hx.unique (hsum.hasSum.sigma h)]
  exact hsum.hasSum

/-- Projection onto one block of an arbitrary partition. -/
def partOp (p : I → J) (j : J) : Op I I :=
  projOp {i | p i = j}

theorem Ball.part (hx : Ball w x r) (p : I → J) (j) : Ball w (partOp p j x) r :=
  hx.proj _

theorem Fits.part (hx : Fits w x) (p : I → J) (j) : Fits w (partOp p j x) :=
  hx.proj _

theorem FinSupp.part (hx : FinSupp x) (p : I → J) (j) : FinSupp (partOp p j x) :=
  hx.proj _

theorem energy_parts_iff {p : I → J} (hx : ∀ j, Fits w (partOp p j x)) {a : ℝ} :
    HasSum (fun i => (w i * ‖x i‖) ^ 2) a ↔
    HasSum (fun j => wnorm w (partOp p j x) ^ 2) a := by
  classical
  refine hasSum_fiber_iff (p := p) (fun _ => sq_nonneg _) fun j => ?_
  convert (hx j).energy using 1
  funext i
  by_cases hi : p i = j <;> simp [partOp, projOp_apply, hi]

theorem Fits.energy_parts (hx : Fits w x) (p : I → J) :
    HasSum (fun j => wnorm w (partOp p j x) ^ 2) (wnorm w x ^ 2) :=
  (energy_parts_iff (hx.part p)).mp hx.energy

theorem Ball.parts (hx : Ball w x r) (p : I → J) :
    Ball 1 (fun j => ↑(wnorm w (partOp p j x))) r := by
  apply Ball.of_energy (a := wnorm w x ^ 2) _ hx.nonneg
    (pow_le_pow_left₀ (wnorm_nonneg ..) hx.wnorm_le _)
  simpa using hx.fits.energy_parts p

theorem Ball.of_parts {p : I → J} {a : J → ℝ}
    (hx : ∀ j, Ball w (partOp p j x) (a j))
    (ha : Ball 1 (fun j => ↑(a j)) r) :
    Ball w x r := by
  have h : Ball 1 (fun j => ↑(wnorm w (partOp p j x))) r :=
    ha.of_le fun j => by
      simpa [abs_of_nonneg (wnorm_nonneg ..), abs_of_nonneg (hx j).nonneg] using (hx j).wnorm_le
  apply Ball.of_energy _ ha.nonneg (pow_le_pow_left₀ (wnorm_nonneg ..) h.wnorm_le _)
  apply (energy_parts_iff (fun j => (hx j).fits)).mpr
  simpa using h.fits.energy

theorem sum_part (p : I → J) (s : Finset J) (x : Arr I) :
    ∑ j ∈ s, partOp p j x = projOp (p ⁻¹' ↑s) x := by
  classical
  funext i
  simp [Finset.sum_apply, partOp, projOp_apply]

/-- Only finitely many blocks are nonzero. -/
theorem FinSupp.finite_parts (hx : FinSupp x) (p : I → J) :
    {j | partOp p j x ≠ 0}.Finite := by
  classical
  apply (hx.finite.image p).subset
  intro j hj
  by_contra h
  apply hj
  funext i
  by_cases hi : x i = 0
  · simp [partOp, projOp_apply, hi]
  · exact projOp_notMem _ (show p i ≠ j from fun he => h ⟨i, hi, he⟩)

theorem FinSupp.parts (hx : FinSupp x) (w : Wt I) (p : I → J) :
    FinSupp (fun j => ↑(wnorm w (partOp p j x))) :=
  (hx.finite_parts p).subset fun j hj he => hj (by simp [he])

theorem FinSupp.sum_part (hx : FinSupp x) (p : I → J) :
    ∑ j ∈ (hx.finite_parts p).toFinset, partOp p j x = x := by
  rw [Micro.sum_part]
  refine projOp_eq _ (fun i hi => ?_)
  have h : partOp p (p i) x = 0 :=
    not_ne_iff.mp fun h => hi ((hx.finite_parts p).mem_toFinset.mpr h)
  exact (projOp_mem (s := {k | p k = p i}) x (show i ∈ _ from rfl)).symm.trans (congrFun h i)

theorem Fits.tendsto_parts (hx : Fits w x) (p : I → J) :
    WTendsto w (fun s => ∑ j ∈ s, partOp p j x) atTop x := by
  classical
  intro ε hε
  obtain ⟨t, ht⟩ := hx.tail hε
  filter_upwards [eventually_ge_atTop (t.image p)] with s hs
  rw [Micro.sum_part, ← neg_sub, sub_projOp]
  apply Ball.neg
  refine ht.of_le fun i => ?_
  by_cases hi : p i ∈ s
  · simpa only [projOp_notMem _ (show i ∉ (p ⁻¹' ↑s)ᶜ from not_not.mpr hi), norm_zero]
      using norm_nonneg (projOp (t : Set I)ᶜ x i)
  · have hi' : i ∉ t := fun h => hi (hs (Finset.mem_image_of_mem p h))
    simp [projOp_apply, hi, hi']

theorem pair_part (p : I → J) (j) (x y : Arr I) :
    pair (partOp p j x) (partOp p j y) = pair x (partOp p j y) := by
  rw [partOp, pair_projOp, projOp_idem]

theorem Fits.hasSum_pair_parts (hx : Fits w⁻¹ x) (hy : Fits w y) (p : I → J) :
    HasSum (fun j => pair (partOp p j x) (partOp p j y)) (pair x y) := by
  simp_rw [pair_part, HasSum, ← pair_sum_right]
  obtain ⟨_, hb⟩ := (hy.tendsto_parts p).bound hy
  exact hx.tendsto_pair (hy.tendsto_parts p).tendsto hb

/-! ## Reindexing and blocks -/

section
variable {f : J → I}

theorem Ball.reindex (hx : Ball w x r) (hf : Function.Injective f) :
    Ball (w.pull f) (reindexOp f x) r := by
  classical
  refine ⟨hx.nonneg, fun t => ?_⟩
  have h := hx.bound (t.image f)
  rw [Finset.sum_image hf.injOn] at h
  exact h

theorem bd_reindex (w : Wt I) (hf : Function.Injective f) :
    Bd w (w.pull f) (reindexOp f) 1 :=
  .of_unit_ball fun _ hx => hx.reindex hf

theorem Fits.reindex (hx : Fits w x) (hf : Function.Injective f) :
    Fits (w.pull f) (reindexOp f x) :=
  (hx.self.reindex hf).fits

theorem Ball.of_reindex (hf : Function.Injective f) (hx : Ball (w.pull f) (reindexOp f x) r)
    (hs : ∀ i ∉ Set.range f, x i = 0) :
    Ball w x r :=
  .of_energy
    ((hf.hasSum_iff (f := fun i => (w i * ‖x i‖) ^ 2) (fun i hi => by simp [hs i hi])).mp
      hx.fits.energy)
    hx.nonneg (pow_le_pow_left₀ (wnorm_nonneg ..) hx.wnorm_le _)

theorem ball_reindex_equiv (e : J ≃ I) :
    Ball (w.pull e) (reindexOp e x) r ↔ Ball w x r :=
  ⟨fun hx => .of_reindex e.injective hx fun i hi => (hi (e.surjective i)).elim,
    fun hx => hx.reindex e.injective⟩

theorem adj_reindex_apply (hf : Function.Injective f) (y : Arr J) (j) :
    adj (reindexOp f) y (f j) = y j := by
  classical
  have h : reindexOp f (unit (f j)) = unit j := by
    funext k
    simp [reindexOp_apply, unit_apply, hf.eq_iff]
  rw [adj_apply, h, pair_unit_left]

theorem adj_reindex_off (y : Arr J) (i) (hi : i ∉ Set.range f) :
    adj (reindexOp f) y i = 0 := by
  have h : reindexOp f (unit i) = 0 := funext fun j => unit_of_ne (fun he => hi ⟨j, he⟩)
  rw [adj_apply, h, pair_zero_left]

theorem bd_adj_reindex (w : Wt I) (hf : Function.Injective f) :
    Bd (w.pull f) w (adj (reindexOp f)) 1 := by
  refine .of_unit_ball fun x hx => .of_reindex hf ?_ (adj_reindex_off _)
  have h : reindexOp f (adj (reindexOp f) x) = x := funext (adj_reindex_apply hf x)
  rwa [h]

@[simp] theorem adj_reindex_unit (f : J → I) (j) :
    adj (reindexOp f) (unit j) = unit (f j) := by
  funext i
  rw [adj_apply, pair_unit_right, reindexOp_apply, conj_unit, unit_comm]

@[simp] theorem adj_adj_reindex (f : J → I) :
    adj (adj (reindexOp f)) = reindexOp f := by
  ext x j
  rw [adj_apply, adj_reindex_unit, pair_unit_left]
  rfl

end

@[simp] theorem adj_pr (j : J) : adj (pr j) = (inj j : Op I (I × J)) := by
  apply LinearMap.ext
  intro x
  funext ⟨i, j'⟩
  rw [adj_apply, pr_unit, pair_smul_left, pair_unit_left, conj_unit, unit_comm]
  rfl

@[simp] theorem adj_inj (j : J) : adj (inj j) = (pr j : Op (I × J) I) := by
  rw [← adj_pr, pr, adj_adj_reindex]

theorem inj_pr (j : J) (x : Arr (I × J)) :
    inj j (Micro.pr j x) = partOp Prod.snd j x := by
  classical
  funext ⟨i, j'⟩
  by_cases h : j' = j <;> simp [inj_apply, pr_apply, h, partOp, projOp_apply]

theorem bd_pr_pull (w : Wt (I × J)) (j : J) :
    Bd w (w.pull fun i => (i,j)) (pr j) 1 :=
  bd_reindex w (fun _ _ h => congrArg Prod.fst h)

theorem bd_inj_pull (w : Wt (I × J)) (j : J) :
    Bd (w.pull fun i => (i,j)) w (inj j) 1 := by
  rw [← adj_pr]
  exact bd_adj_reindex w (fun _ _ h => congrArg Prod.fst h)

theorem bd_pr (w : Wt I) (j : J) : Bd w.fiber w (pr j) 1 :=
  bd_pr_pull w.fiber j

theorem bd_inj (w : Wt I) (j : J) : Bd w w.fiber (inj j) 1 :=
  bd_inj_pull w.fiber j

theorem Bd.ap_same {T : Op I J} (hT : Bd w z T 1) (hx : Ball w x r) :
    Ball z (T x) r := by simpa only [one_mul] using hT.ap hx

theorem Ball.inj (hx : Ball w x r) (j : J) : Ball w.fiber (inj j x) r :=
  (bd_inj w j).ap_same hx

theorem Fits.inj (hx : Fits w x) (j : J) : Fits w.fiber (inj j x) :=
  (hx.self.inj j).fits

theorem Ball.pr {x : Arr (I × J)} (hx : Ball w.fiber x r) (j : J) :
    Ball w (Micro.pr j x) r :=
  (bd_pr w j).ap_same hx

theorem Fits.pr {x : Arr (I × J)} (hx : Fits w.fiber x) (j : J) :
    Fits w (Micro.pr j x) :=
  (hx.self.pr j).fits

@[simp] theorem ball_inj_iff (j : J) :
    Ball w.fiber (inj j x) r ↔ Ball w x r :=
  ⟨fun hx => by simpa only [pr_inj_self] using hx.pr j, fun hx => hx.inj j⟩

theorem wnorm_eq {y : Arr J} (h : ∀ r, Ball w x r ↔ Ball z y r) :
    wnorm w x = wnorm z y :=
  congrArg sInf (Set.ext h)

@[simp] theorem wnorm_inj (w : Wt I) (j : J) (x : Arr I) :
    wnorm w.fiber (inj j x) = wnorm w x :=
  wnorm_eq fun _ => ball_inj_iff _

section
variable {x : Arr (I × J)}

theorem Fits.energy_pr (hx : Fits w.fiber x) :
    HasSum (fun j => wnorm w (Micro.pr j x) ^ 2) (wnorm w.fiber x ^ 2) := by
  simpa only [← inj_pr, wnorm_inj] using hx.energy_parts Prod.snd

theorem Ball.pr_norms (hx : Ball w.fiber x r) :
    Ball 1 (fun j => ↑(wnorm w (Micro.pr j x))) r := by
  simpa only [← inj_pr, wnorm_inj] using hx.parts Prod.snd

theorem Ball.of_pr_norms {a : J → ℝ} (hx : ∀ j, Ball w (Micro.pr j x) (a j))
    (ha : Ball 1 (fun j => ↑(a j)) r) :
    Ball w.fiber x r :=
  .of_parts (p := Prod.snd) (fun j => by rw [← inj_pr]; exact (hx j).inj j) ha

theorem Ball.of_pr [Fintype J] {a : J → ℝ} (hx : ∀ j, Ball w (Micro.pr j x) (a j)) :
    Ball w.fiber x (∑ j, a j) := by
  rw [← sum_inj_pr x]
  exact .sum fun j _ => (hx j).inj j

theorem Ball.of_pr' [Fintype J] (hx : ∀ j, Ball w (Micro.pr j x) r) :
    Ball w.fiber x (Fintype.card J * r) := by
  simpa using Ball.of_pr hx

theorem fits_fiber_iff [Finite J] :
    Fits w.fiber x ↔ ∀ j, Fits w (Micro.pr j x) := by
  let := Fintype.ofFinite J
  exact ⟨fun hx => hx.pr, fun hx => (Ball.of_pr fun j => (hx j).self).fits⟩

end

theorem Fits.pair_pr {x y : Arr (I × J)} (hx : Fits (w.fiber)⁻¹ x)
    (hy : Fits w.fiber y) :
    HasSum (fun j => pair (Micro.pr j x) (Micro.pr j y)) (pair x y) := by
  change Fits (w⁻¹).fiber x at hx
  have h := (Equiv.prodComm J I).hasSum_iff.mpr
    (Fits.hasSum_pair (w := w.fiber) hx hy)
  exact h.prod_fiberwise fun j => (hx.pr j).hasSum_pair (hy.pr j)

theorem Fits.pair_sum_pr [Fintype J] {x y : Arr (I × J)} (hx : Fits (w.fiber)⁻¹ x)
    (hy : Fits w.fiber y) :
    pair x y = ∑ j, pair (Micro.pr j x) (Micro.pr j y) :=
  (hx.pair_pr hy).unique (hasSum_fintype _)

section
variable {T : Op (I × K) (J × L)}

theorem Bd.entry (h : Bd w.fiber z.fiber T c) (l k) :
    Bd w z (entry T l k) c :=
  .of_unit_ball fun _ hx => (h.ap_one (hx.inj k)).pr l

theorem Maps.entry (h : Maps w.fiber z.fiber T) (l k) :
    Maps w z (entry T l k) :=
  (h.self.entry l k).maps

variable [Fintype K] [Fintype L]

theorem Bd.of_entry {a : L → K → ℝ}
    (h : ∀ l k, Bd w z (Micro.entry T l k) (a l k)) :
    Bd w.fiber z.fiber T (∑ l, ∑ k, a l k) :=
  .of_unit_ball fun _ hx => .of_pr fun l => by
    rw [pr_eq_sum_entry]
    exact .sum fun k _ => (h l k).ap_one (hx.pr k)

theorem Bd.of_entry' (h : ∀ l k, Bd w z (Micro.entry T l k) c) :
    Bd w.fiber z.fiber T (Fintype.card L * Fintype.card K * c) := by
  simpa [mul_assoc] using Bd.of_entry h

theorem bd_block {B : L → K → Op I J} {a : L → K → ℝ}
    (h : ∀ l k, Bd w z (B l k) (a l k)) :
    Bd w.fiber z.fiber (block B) (∑ l, ∑ k, a l k) :=
  .of_entry (by rwa [entry_block])

theorem maps_iff_entry : Maps w.fiber z.fiber T ↔ ∀ l k, Maps w z (entry T l k) :=
  ⟨fun h => h.entry, fun h => (Bd.of_entry fun l k => (h l k).self).maps⟩

theorem maps_block_iff (B : L → K → Op I J) :
    Maps w.fiber z.fiber (block B) ↔ ∀ l k, Maps w z (B l k) := by
  rw [maps_iff_entry, entry_block]

theorem bd_mmulOp {M : I → Matrix L K ℂ} (hc : 0 ≤ c)
    (h : ∀ i l k, v i * ‖M i l k‖ ≤ c * w i) :
    Bd w.fiber v.fiber (mmulOp M) (Fintype.card L * Fintype.card K * c) :=
  .of_entry' fun l k => by rw [entry_mmulOp]; exact bd_diagOp hc fun i => h i l k

end

/-! ### Secondary block index -/

variable {A B : Type}

theorem bd_bpack (w : Wt I) : Bd w.fiber w.fiber.fiber
    (bpack : Op (I × K × A) ((I × A) × K)) 1 :=
  bd_reindex _ bperm.symm.injective

theorem bd_bunpack (w : Wt I) : Bd w.fiber.fiber w.fiber
    (bunpack : Op ((I × A) × K) (I × K × A)) 1 :=
  bd_reindex _ bperm.injective

theorem bd_bpr (w : Wt I) (k : K) :
    Bd w.fiber w.fiber (bpr k : Op (I × K × A) (I × A)) 1 :=
  .of_unit_ball fun _ hx => ((bd_bpack w).ap_one hx).pr k

theorem bd_binj (w : Wt I) (k : K) :
    Bd w.fiber w.fiber (binj k : Op (I × A) (I × K × A)) 1 :=
  .of_unit_ball fun _ hx => (bd_bunpack w).ap_one (hx.inj k)

theorem Ball.bpr {x : Arr (I × K × A)} (hx : Ball w.fiber x r) (k : K) :
    Ball w.fiber (bpr k x) r :=
  (bd_bpr w k).ap_same hx

theorem Ball.binj {x : Arr (I × A)} (hx : Ball w.fiber x r) (k : K) :
    Ball w.fiber (binj k x) r :=
  (bd_binj w k).ap_same hx

theorem Ball.of_bpr [Fintype K] {x : Arr (I × K × A)} {a : K → ℝ}
    (hx : ∀ k, Ball w.fiber (Micro.bpr k x) (a k)) :
    Ball w.fiber x (∑ k, a k) := by
  rw [← sum_binj_bpr x]
  exact .sum fun k _ => (hx k).binj k

section
variable {T : Op (I × K × A) (J × L × B)}

theorem Bd.bentry (h : Bd w.fiber z.fiber T c) (l k) :
    Bd w.fiber z.fiber (bentry T l k) c :=
  .of_unit_ball fun _ hx => (h.ap_one (hx.binj k)).bpr l

variable [Fintype K] [Fintype L]

theorem Bd.of_bentry {a : L → K → ℝ}
    (h : ∀ l k, Bd w.fiber z.fiber (Micro.bentry T l k) (a l k)) :
    Bd w.fiber z.fiber T (∑ l, ∑ k, a l k) :=
  .of_unit_ball fun _ hx => .of_bpr fun l => by
    rw [bpr_eq_sum_bentry]
    exact .sum fun k _ => (h l k).ap_one (hx.bpr k)

theorem Bd.of_bentry' (h : ∀ l k, Bd w.fiber z.fiber (Micro.bentry T l k) c) :
    Bd w.fiber z.fiber T (Fintype.card L * Fintype.card K * c) := by
  simpa [mul_assoc] using Bd.of_bentry h

theorem bd_bblock {U : L → K → Op (I × A) (J × B)} {a : L → K → ℝ}
    (h : ∀ l k, Bd w.fiber z.fiber (U l k) (a l k)) :
    Bd w.fiber z.fiber (bblock U) (∑ l, ∑ k, a l k) :=
  .of_bentry (by rwa [bentry_bblock])

theorem maps_iff_bentry :
    Maps w.fiber z.fiber T ↔ ∀ l k, Maps w.fiber z.fiber (bentry T l k) :=
  ⟨fun h l k => (h.self.bentry l k).maps,
    fun h => (Bd.of_bentry fun l k => (h l k).self).maps⟩

end

/-! ## Meets, joins, sums and intersections of weighted spaces -/

namespace Wt

instance : Lattice (Wt I) where
  inf w v := ⟨fun i => min (w i) (v i), fun i => lt_min (w.pos i) (v.pos i)⟩
  sup w v := ⟨fun i => max (w i) (v i),
    fun i => lt_of_lt_of_le (w.pos i) (le_max_left ..)⟩
  le_inf _ _ _ h g i := le_min (h i) (g i)
  inf_le_left _ _ _ := min_le_left ..
  inf_le_right _ _ _ := min_le_right ..
  sup_le _ _ _ h g i := max_le (h i) (g i)
  le_sup_left _ _ _ := le_max_left ..
  le_sup_right _ _ _ := le_max_right ..

@[simp] theorem inf_apply (w v : Wt I) (i) : (w ⊓ v) i = min (w i) (v i) := rfl
@[simp] theorem sup_apply (w v : Wt I) (i) : (w ⊔ v) i = max (w i) (v i) := rfl

end Wt

theorem Ball.proj_wmono (hx : Ball w x r) {t : Set I} (h : ∀ i ∈ t, v i ≤ w i) :
    Ball v (projOp t x) r :=
  (hx.proj t).dom fun i => by
    by_cases hi : i ∈ t
    · exact mul_le_mul_of_nonneg_right (h i hi) (norm_nonneg _)
    · rw [projOp_notMem _ hi, norm_zero, mul_zero, mul_zero]

theorem Ball.sup (h : Ball w x r) (g : Ball v x s) :
    Ball (w ⊔ v) x (r+s) := by
  rw [← projOp_add_compl {i | v i ≤ w i} x]
  exact Ball.add (h.proj_wmono fun _ hi => max_le le_rfl hi)
    (g.proj_wmono fun _ hi => max_le (le_of_not_ge hi) le_rfl)

theorem fits_sup_iff : Fits (w ⊔ v) x ↔ Fits w x ∧ Fits v x :=
  ⟨fun h => ⟨h.wmono le_sup_left, h.wmono le_sup_right⟩,
    fun h => (h.1.self.sup h.2.self).fits⟩

theorem Ball.split (h : Ball (w ⊓ v) x r) :
    ∃ y z, Ball w y r ∧ Ball v z r ∧ x = y + z :=
  ⟨_, _, h.proj_wmono (fun _ hi => le_min le_rfl hi),
    h.proj_wmono (fun _ hi => le_min (le_of_not_ge hi) le_rfl),
    (projOp_add_compl {i | w i ≤ v i} x).symm⟩

theorem fits_inf_iff :
    Fits (w ⊓ v) x ↔ ∃ y z, Fits w y ∧ Fits v z ∧ x = y + z := by
  constructor
  · intro hx
    obtain ⟨_, _, hy, hz, rfl⟩ := hx.self.split
    exact ⟨_, _, hy.fits, hz.fits, rfl⟩
  · rintro ⟨_, _, hy, hz, rfl⟩
    exact (hy.wmono inf_le_left).add (hz.wmono inf_le_right)

section
variable {T : Op I J} {z' : Wt J} {d : ℝ}

theorem Bd.sup (h : Bd w z T c) (g : Bd v z' T d) :
    Bd (w ⊔ v) (z ⊔ z') T (c+d) :=
  .of_unit_ball fun _ hx =>
    (h.ap_one (hx.wmono le_sup_left)).sup (g.ap_one (hx.wmono le_sup_right))

theorem Bd.inf (h : Bd w z T c) (g : Bd v z' T d) :
    Bd (w ⊓ v) (z ⊓ z') T (c+d) :=
  .of_unit_ball fun _ hx => by
    obtain ⟨_, _, hy, hz, rfl⟩ := hx.split
    rw [map_add]
    exact ((h.ap_one hy).wmono inf_le_left).add ((g.ap_one hz).wmono inf_le_right)

theorem Maps.sup (h : Maps w z T) (g : Maps v z' T) :
    Maps (w ⊔ v) (z ⊔ z') T :=
  (h.self.sup g.self).maps

theorem Maps.inf (h : Maps w z T) (g : Maps v z' T) :
    Maps (w ⊓ v) (z ⊓ z') T :=
  (h.self.inf g.self).maps

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
