module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WideNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Box

/-!
# Wide embedding

We apply the local box estimate to rescaled fields on fixed domains, using
the overlap of the chosen zones to give room for those boxes. This controls
unweighted point values uniformly across physical space; also, finite norms
with positive weight imply decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise Topology

section
namespace WideNorm
open Extensions

lemma box_subset {n : ℕ} {y : V 3} (hy : rad y ≤ 3/2) (hy' : n ≠ 0 → 3/4 ≤ rad y) :
    Icc y (fun i => y i + 1/16) ⊆ zone n := by
  intro z hz
  have h : ‖z - y‖ ≤ 1/16 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    have h0 := hz.1 i
    have h1 : z i ≤ y i + 1/16 := hz.2 i
    rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr h0)]
    linarith
  have hrad : rad (z-y) ≤ 2 * (1/16) :=
    (rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) h (norm_nonneg _) (by norm_num))
  obtain ⟨h0,h1⟩ := abs_le.mp ((abs_rad_sub_rad_le z y).trans hrad)
  have hz2 : rad z < 2 := by linarith
  cases n with
  | zero => exact hz2
  | succ n => exact ⟨by linarith [hy' (by simp)], hz2⟩

lemma cover (x : V 3) :
    ∃ n y, scale n • y = x ∧ rad y ≤ 3/2 ∧ (n ≠ 0 → 3/4 ≤ rad y) := by
  rcases le_or_gt (rad x) (3/2) with hx | hx
  · exact ⟨0, x, one_smul ℝ _, hx, by simp⟩
  have h : 1 ≤ 4 * rad x / 3 := by linarith
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h (show (1 : ℝ) < 2 by norm_num)
  rw [pow_succ] at hn'
  let y := ((2 : ℝ)^n)⁻¹ • x
  have hp : (0 : ℝ) < 2^n := by positivity
  have he : (2 : ℝ)^n • y = x := smul_inv_smul₀ hp.ne' x
  have hr := rad_smul ((2 : ℝ)^n) y
  rw [he, abs_of_pos hp] at hr
  refine ⟨n + 1, y, he, ?_, fun _ => ?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hr, hn']
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hr, hn]

@[expose] public def embedConst : ℝ≥0∞ :=
  (2 * (1 + (ENNReal.ofReal (1/16))⁻¹)) ^ 3

public lemma embed_finite : embedConst < ⊤ := by
  have h : ENNReal.ofReal (1/16) ≠ 0 := by norm_num
  unfold embedConst
  finiteness

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : V 3 → F} {i j : ℕ}

@[expose] public def part (j w : ℕ) (f : V 3 → F) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (scale n) ^ w * ∫⁻ z in zone n, energy j (scaled n f) z

lemma part_le (w j : ℕ) (f : V 3 → F) (n : ℕ) :
    part j w f n ≤ wtSq j w f :=
  ENNReal.le_tsum n

public lemma local_eval (hf : ContDiff ℝ j f) (hi : i + 3 ≤ j) (w : ℕ) (x : V 3) :
    ∃ n, rad x / 2 ≤ scale n ∧ scale n ≤ 2 * (1 + rad x) ∧
    ENNReal.ofReal (max 1 (rad x / 2)) ^ (w + i * 2) * ‖iteratedFDeriv ℝ i f x‖ₑ ^ 2 ≤
      embedConst * part j w f n := by
  obtain ⟨n,y,rfl,hy,hy'⟩ := cover x
  have hs := scale_pos n
  have hscale : max 1 (rad (scale n • y) / 2) ≤ scale n := by
    rw [rad_smul, abs_of_pos hs]
    refine max_le (scale_one_le _) ?_
    linarith only [mul_le_mul_of_nonneg_left hy hs.le, hs]
  refine ⟨n,(le_max_right _ _).trans hscale, scale_le ?_, ?_⟩
  · have hy2 := lt_of_le_of_lt hy (show (3/2 : ℝ) < 2 by norm_num)
    cases n with
    | zero => exact hy2
    | succ => exact ⟨lt_of_lt_of_le (by norm_num) (hy' (by simp)), hy2⟩
  have hcd : ContDiff ℝ i f := hf.of_le (by exact_mod_cast show i ≤ j by omega)
  have hD : ‖iteratedFDeriv ℝ i (scaled n f) y‖ₑ =
      ENNReal.ofReal (scale n) ^ i * ‖iteratedFDeriv ℝ i f (scale n • y)‖ₑ := by
    have h := congrArg ENNReal.ofReal (scaled_norm hcd n y)
    rw [ENNReal.ofReal_mul (pow_nonneg hs.le _), ENNReal.ofReal_pow hs.le,
        ofReal_norm, ofReal_norm] at h
    exact h
  let b : V 3 := fun k => y k + 1/16
  have hyb : y ≤ b := fun _ => le_add_of_nonneg_right (by norm_num)
  have hbox : ‖iteratedFDeriv ℝ i (scaled n f) y‖ₑ ^ 2 ≤ embedConst *
      ∫⁻ z in zone n, energy j (scaled n f) z := by
    refine (Box.bound (show (0:ℝ) < 1/16 by norm_num) (by intro k; dsimp [b]; linarith only)
      (fun _ _ => (scaled_cd hf n).contDiffAt) (left_mem_Icc.mpr hyb) hi).trans ?_
    exact mul_le_mul_right (lintegral_mono_set (box_subset hy hy')) _
  apply le_trans (mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hscale) _) _)
  rw [pow_add, pow_mul, mul_assoc, ← mul_pow, ← hD]
  apply le_trans (mul_le_mul_right hbox _)
  rw [mul_left_comm]
  exact le_rfl

public lemma weighted_eval (hf : ContDiff ℝ j f) (hi : i + 3 ≤ j) (w : ℕ) (x : V 3) :
    ENNReal.ofReal (max 1 (rad x / 2)) ^ (w + i * 2) * ‖iteratedFDeriv ℝ i f x‖ₑ ^ 2 ≤
      embedConst * wtSq j w f := by
  obtain ⟨n, -, -, h⟩ := local_eval hf hi w x
  exact h.trans (mul_le_mul_right (part_le ..) _)

public lemma unweighted_eval (hf : ContDiff ℝ j f) (hi : i + 3 ≤ j) (w : ℕ) (x : V 3) :
    ‖iteratedFDeriv ℝ i f x‖ₑ ^ 2 ≤ embedConst * wtSq j w f := by
  apply le_trans _ (weighted_eval hf hi w x)
  apply le_mul_of_one_le_left' (one_le_pow₀ _)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

public lemma pair_norm {d : Data} (hd : ContDiff ℝ i d) (x : V 3) :
    ‖iteratedFDeriv ℝ i d x‖ =
      max ‖iteratedFDeriv ℝ i d.h x‖ ‖iteratedFDeriv ℝ i d.k x‖ := by
  have h : iteratedFDeriv ℝ i d x =
      (iteratedFDeriv ℝ i d.h x).prod (iteratedFDeriv ℝ i d.k x) :=
    iteratedFDeriv_prodMk hd.fst.contDiffAt hd.snd.contDiffAt le_rfl
  rw [h]
  exact ContinuousMultilinearMap.opNorm_prod _ _

lemma of_enorm_sq_lt {G : Type} [NormedAddCommGroup G] {x : G} {ε : ℝ}
    (h : ‖x‖ₑ ^ 2 < ENNReal.ofReal ε ^ 2) : ‖x‖ < ε := by
  by_contra! he
  exact h.not_ge (pow_le_pow_left'
    ((ENNReal.ofReal_le_ofReal he).trans_eq (ofReal_norm _)) _)

public lemma close (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Data, ContDiff ℝ (↑(k+4 : ℕ)) d → wideSq (k+4) d < δ →
      ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i d x‖ < ε := by
  have h : Tendsto (fun x : ℝ≥0∞ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h' := ENNReal.Tendsto.const_mul h (.inr embed_finite.ne)
  rw [mul_zero] at h'
  have hε' : 0 < ENNReal.ofReal ε ^ 2 := by positivity
  have hp : ∀ᶠ x : ℝ≥0∞ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hsmall⟩ := (hp.and (h'.eventually (gt_mem_nhds hε'))).exists
  refine ⟨δ, hδ, fun d hd hw i hi x => ?_⟩
  rw [pair_norm (hd.of_le (by exact_mod_cast show i ≤ k+4 by omega))]
  refine max_lt_iff.mpr ⟨?_, ?_⟩
  · apply of_enorm_sq_lt
    apply lt_of_le_of_lt (unweighted_eval hd.fst (by omega) 1 x)
    exact lt_of_le_of_lt (mul_le_mul_right (le_trans le_self_add hw.le) _) hsmall
  · have hj : k+4-1 ≤ k+4 := Nat.sub_le _ _
    apply of_enorm_sq_lt
    apply lt_of_le_of_lt (unweighted_eval (hd.snd.of_le (Nat.cast_le.mpr hj)) (by omega) 3 x)
    exact lt_of_le_of_lt (mul_le_mul_right (le_trans le_add_self hw.le) _) hsmall

public lemma decay (hj : 3 ≤ j) (hf : ContDiff ℝ j f) (hw : wtSq j 1 f < ⊤) :
    Tendsto f (cocompact (V 3)) (𝓝 0) := by
  let A := embedConst * wtSq j 1 f
  have hA : A < ⊤ := ENNReal.mul_lt_top embed_finite hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := (A.toReal + 1) / ε^2
  have hR : 0 < R := by dsimp [R]; positivity
  have he : A < ENNReal.ofReal R * ENNReal.ofReal ε ^ 2 := by
    rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul hR.le]
    dsimp [R]
    rw [div_mul_cancel₀ _ (by positivity), ENNReal.lt_ofReal_iff_toReal_lt hA.ne]
    simp
  have hlarge := (isCompact_rad_le (n := 3) (2*R)).compl_mem_cocompact
  filter_upwards [hlarge] with x hx
  rw [dist_zero_right]
  have hr : 2*R < rad x := lt_of_not_ge hx
  have hr' := ENNReal.ofReal_le_ofReal (show R ≤ max 1 (rad x/2) from le_max_of_le_right (by linarith))
  have heval : ENNReal.ofReal (max 1 (rad x/2)) * ‖f x‖ₑ ^ 2 ≤ A := by
    have h0 : ‖iteratedFDeriv ℝ 0 f x‖ₑ = ‖f x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
    simpa only [zero_mul, add_zero, pow_one, h0] using weighted_eval (i := 0) hf (by simpa) 1 x
  apply of_enorm_sq_lt
  by_contra! h
  exact he.not_ge ((mul_le_mul' hr' h).trans heval)

public lemma metric_uniform {h : V 3 → Mat 3 3} (hh : Continuous h)
    (hp : ∀ x, (h x).PosDef) (ht : Tendsto h (cocompact (V 3)) (𝓝 1)) :
    ∃ δ > 0, ∀ x v, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (h x) *ᵥ v := by
  let S := insert (1 : Mat 3 3) (range h) ×ˢ {v : V 3 | rad v = 1}
  have hc : IsCompact S :=
    (ht.isCompact_insert_range_of_cocompact hh).prod (isCompact_rad_eq 1)
  have hf : Continuous (fun z : Mat 3 3 × V 3 => z.2 ⬝ᵥ z.1 *ᵥ z.2) := by fun_prop
  have hpos : ∀ z ∈ S, 0 < z.2 ⬝ᵥ z.1 *ᵥ z.2 := by
    rintro ⟨m,v⟩ ⟨hm,hv⟩
    have hm' : m.PosDef := by
      rcases hm with hm | ⟨x, hx⟩
      · rw [show m = 1 from hm]; exact Matrix.PosDef.one
      · rw [← show h x = m from hx]; exact hp x
    have hv' : v ≠ 0 := rad_pos_iff.mp (zero_lt_one.trans_eq (show rad v = 1 from hv).symm)
    simpa using hm'.dotProduct_mulVec_pos hv'
  obtain ⟨δ,hδ,hl⟩ := hc.exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,hδ,fun x v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hb := hl (h x, dir v) ⟨.inr ⟨x,rfl⟩, rad_dir hv⟩
  rw [← rad_sq, mul_comm]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg (rad v))).trans_eq ?_
  have he : (rad v • dir v) ⬝ᵥ (h x) *ᵥ (rad v • dir v) = v ⬝ᵥ (h x) *ᵥ v := by rw [rad_smul_dir]
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq] at he
  exact he

public lemma uniform (hj : 4 ≤ j) {d : Data} (hd : ContDiff ℝ j d)
    (hp : ∀ x, d.ValidAt x) (hw : wideSq j (d - Data.euclidean) < ⊤) :
    ∃ δ > 0, ∀ x v, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ d.h x *ᵥ v := by
  apply metric_uniform hd.fst.continuous (fun x => (hp x).pos)
  have hf : ContDiff ℝ j (d - Data.euclidean).h := (hd.sub contDiff_const).fst
  have ht := decay (by omega) hf (le_self_add.trans_lt hw)
  change Tendsto (fun x => d.h x - 1) _ _ at ht
  simpa using! ht.add_const 1

variable {ι : Type} {l : Filter ι} {c d : ι → Data} {e : Data}

lemma tube {K : Set (V 3)} (hk : IsCompact K) {p : ι → V 3 → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, p i x := by
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z.1 z.2 := hk.mem_prod_nhdsSet_of_forall h
  exact h'.curry.mono fun _ hi => hi.self_of_nhdsSet

lemma compact_bound {R δ : ℝ} (p : ℕ)
    (hd : ∀ x, TendsCAt j l d 0 x)
    (ht : ∀ᶠ i in l, ∀ x, R ≤ rad x → d i x = 0) (hδ : 0 < δ) :
    ∀ᶠ i in l, ContDiff ℝ j (d i) ∧
      ∀ k ≤ j, ∀ x, (1 + rad x) ^ (k+p) * ‖iteratedFDeriv ℝ k (d i) x‖ ≤ δ := by
  let K : Set (V 3) := {x | rad x ≤ R}
  have hk : IsCompact K := isCompact_rad_le R
  have hcd : ∀ᶠ i in l, ∀ x ∈ K, ContDiffAt ℝ j (d i) x :=
    tube hk (fun x _ => (hd x).eventually_contDiffAt le_rfl (by simp))
  have hb : ∀ᶠ i in l, ∀ k : Fin (j+1), ∀ x ∈ K,
      (1 + rad x) ^ (k.val+p) * ‖iteratedFDeriv ℝ k.val (d i) x‖ ≤ δ := by
    refine eventually_all.mpr fun k => tube hk fun x _ => ?_
    have h1 : Tendsto (fun z => 1 + rad z.2) (l ×ˢ 𝓝 x) (𝓝 (1 + rad x)) :=
      tendsto_const_nhds.add ((continuous_rad.tendsto x).comp tendsto_snd)
    have h2 := (hd x).tendsto_jet k.val (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
    rw [iteratedFDeriv_zero, Pi.zero_apply] at h2
    have h := (h1.pow (k.val+p)).mul h2.norm
    rw [norm_zero, mul_zero] at h
    exact h.eventually (ge_mem_nhds hδ)
  filter_upwards [ht,hcd,hb] with i hi hci hbi
  have htail (x : V 3) (hx : R < rad x) : d i =ᶠ[𝓝 x] 0 :=
    ((continuous_rad.tendsto x).eventually (le_mem_nhds hx)).mono (fun y hy => hi y hy)
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases le_or_gt (rad x) R with hx|hx
    · exact hci x hx
    · exact contDiffAt_const.congr_of_eventuallyEq (htail x hx)
  · intro k hk x
    rcases le_or_gt (rad x) R with hx|hx
    · exact hbi ⟨k,Nat.lt_succ_iff.mpr hk⟩ x hx
    · rw [((htail x hx).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
          norm_zero, mul_zero]
      exact hδ.le

lemma equal_tail {R : ℝ} (hd : ∀ x, TendsCAt j l d e x)
    (ht : ∀ᶠ i in l, ∀ x, R ≤ rad x → d i x = e x) :
    Tendsto (fun i => wideSq j (d i - e)) l (𝓝 0) := by
  have h : ∀ x, TendsCAt j l (fun i => d i - e) 0 x := by
    intro x
    have h1 := ((hd x).prodMk (hd x).contDiffAt.tendsCAt).andThen
      (contDiffAt_fst.sub contDiffAt_snd).tendsCAt
    change TendsCAt j l (fun i => d i - e) (e - e) x at h1
    rwa [sub_self] at h1
  have ht' : ∀ᶠ i in l, ∀ x, R ≤ rad x → (d i - e) x = 0 :=
    ht.mono (fun i hi x hx => sub_eq_zero.mpr (hi x hx))
  refine tendsto_order.2 ⟨fun a ha => False.elim (not_lt_bot ha), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := decays_small j hε
  filter_upwards [compact_bound 1 h ht' hδ, compact_bound 2 h ht' hδ] with i hi hi'
  refine hw _ hi.1 ⟨fun k hk x => ?_, fun k hk x => ?_⟩
  · apply le_trans _ (hi.2 k hk x)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (add_nonneg zero_le_one (rad_nonneg _)) _)
    rw [pair_norm (hi.1.of_le (by exact_mod_cast hk))]
    exact le_max_left _ _
  · apply le_trans _ (hi'.2 k hk x)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (add_nonneg zero_le_one (rad_nonneg _)) _)
    rw [pair_norm (hi.1.of_le (by exact_mod_cast hk))]
    exact le_max_right _ _

lemma tends {k : ℕ} (hc : ∀ x, TendsCAt k l c e x)
    (hd : ∀ᶠ i in l, ContDiff ℝ (↑(k+4 : ℕ)) (d i - c i))
    (h : Tendsto (fun i => wideSq (k+4) (d i - c i)) l (𝓝 0)) (x : V 3) :
    TendsCAt k l d e x := by
  have h1 : TendsCAt k l (fun i => d i - c i) 0 x := by
    refine ⟨contDiffAt_const, fun {m} hm _ => ?_, fun i hi => ?_⟩
    · have hk : (k : ℕ∞ω) ≤ ↑(k+4 : ℕ) := by exact_mod_cast Nat.le_add_right k 4
      filter_upwards [tendsto_fst.eventually hd] with z hz
      exact (hz.of_le (hm.trans hk)).contDiffAt
    · rw [iteratedFDeriv_zero, Pi.zero_apply]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ,hδ,hclose⟩ := close k hε
      filter_upwards [tendsto_fst.eventually (hd.and (h.eventually (gt_mem_nhds hδ)))] with z hz
      rw [dist_zero_right]
      exact hclose _ hz.1 hz.2 i (by exact_mod_cast hi) z.2
  have h2 := (h1.prodMk (hc x)).andThen (contDiffAt_fst.add contDiffAt_snd).tendsCAt
  change TendsCAt k l (fun i => d i - c i + c i) (0 + e) x at h2
  simpa only [sub_add_cancel, zero_add] using h2

end WideNorm
end

/-! ### Zoom in the spatial exterior -/

section

namespace WideNorm
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} {l : Filter ι} {k j : ℕ}

lemma zoom_bound {i : ℕ} (w : ℕ) (hi : i + 3 ≤ j)
    {f : V 3 → F} (hf : ContDiff ℝ j f) {R : ℝ} (hR : 0 ≤ R)
    (x : V 3) :
    ∃ n, rad (R • x) / 2 ≤ scale n ∧
    ENNReal.ofReal (rad x / 2) ^ (w + i * 2) *
      ‖iteratedFDeriv ℝ i (fun y => √R ^ w • f (R • y)) x‖ₑ ^ 2 ≤
      embedConst * part j w f n := by
  obtain ⟨n, hn, -, h⟩ := local_eval hf hi w (R • x)
  refine ⟨n, hn, ?_⟩
  have fd := hf.of_le (Nat.cast_le.mpr (show i ≤ j by omega))
  have fs : ContDiff ℝ i (fun y => f (R • y)) := fd.comp (by fun_prop)
  rw [iteratedFDeriv_const_smul_apply' fs.contDiffAt,
      iteratedFDeriv_comp_const_smul R fd, smul_smul, enorm_smul,
      mul_pow, ← enorm_pow, mul_pow, pow_right_comm _ w 2, Real.sq_sqrt hR,
      ← pow_mul, ← pow_add, enorm_pow, ← mul_assoc, ← mul_pow, ← ofReal_norm,
      Real.norm_of_nonneg hR, mul_comm _ (ENNReal.ofReal R), ← ENNReal.ofReal_mul hR]
  refine le_trans ?_ h
  apply mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal _) _)
  rw [rad_smul, abs_of_nonneg hR, mul_div_assoc]
  exact le_max_right _ _

lemma tends_zoom_of_parts {w : ℕ} (hk : k + 3 ≤ j) {f : ι → V 3 → F}
    (hf : ∀ᶠ i in l, ContDiff ℝ j (f i))
    (h : Tendsto (fun z : ι × ℕ => part j w (f z.1) z.2) (l ×ˢ atTop) (𝓝 0)) {x : V 3} (hx : x ≠ 0) :
    TendsCAt k (l ×ˢ atTop) (fun p y => √p.2 ^ w • f p.1 (p.2 • y)) 0 x := by
  refine ⟨contDiffAt_const, fun hm _ => ?_, fun i hi => ?_⟩
  · filter_upwards [tendsto_fst.eventually (tendsto_fst.eventually hf)] with z hz
    have fd := hz.of_le (hm.trans (Nat.cast_le.mpr (by omega)))
    exact (contDiff_const.smul (fd.comp (by fun_prop))).contDiffAt
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  have ht := ENNReal.Tendsto.const_mul h (.inr embed_finite.ne)
  rw [mul_zero] at ht
  have hx' : 0 < rad x / 2 := half_pos (rad_pos_iff.mpr hx)
  obtain ⟨a,ha,hax⟩ := exists_between hx'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ENNReal.ofReal a ^ (w + i * 2) * ENNReal.ofReal ε ^ 2 := by positivity
  have ha' := ((continuous_rad.tendsto x).div_const 2).eventually (le_mem_nhds hax)
  obtain ⟨_, hI, _, hN, hb⟩ := eventually_prod_iff.mp (ht.eventually (gt_mem_nhds he))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  obtain ⟨r, hr⟩ := ((finite_Iio N).image scale).bddAbove
  have ez : ∀ᶠ R : ℝ in atTop, 0 ≤ R ∧ r < R * a :=
    (eventually_ge_atTop 0).and
      ((tendsto_id.atTop_mul_pos ha tendsto_const_nhds).eventually (eventually_gt_atTop r))
  filter_upwards [tendsto_fst.eventually ((hf.and hI).prod_mk ez),
    tendsto_snd.eventually ha'] with z hz hy
  rw [dist_zero_right]
  have hi' : i + 3 ≤ j := le_trans (Nat.add_le_add_right (Nat.cast_le.mp hi) _) hk
  obtain ⟨n, hn, bound⟩ := zoom_bound w hi' hz.1.1 hz.2.1 z.2
  rw [rad_smul, abs_of_nonneg hz.2.1, mul_div_assoc] at hn
  have hlarge : N ≤ n := by
    by_contra! h
    exact hz.2.2.not_ge
      (((mul_le_mul_of_nonneg_left hy hz.2.1).trans hn).trans (hr ⟨_, h, rfl⟩))
  have hb := bound.trans_lt (hb hz.1.2 (hN n hlarge))
  by_contra! hbad
  exact hb.not_ge (mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hy) _)
    (pow_le_pow_left' ((ENNReal.ofReal_le_ofReal hbad).trans_eq (ofReal_norm _)) 2))

public lemma tends_zoom {w : ℕ} (hk : k + 3 ≤ j) {f : ι → V 3 → F}
    (hf : ∀ᶠ i in l, ContDiff ℝ j (f i))
    (h : Tendsto (fun i => wtSq j w (f i)) l (𝓝 0)) {x : V 3} (hx : x ≠ 0) :
    TendsCAt k (l ×ˢ atTop) (fun p y => √p.2 ^ w • f p.1 (p.2 • y)) 0 x := by
  refine tends_zoom_of_parts hk hf ?_ hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp tendsto_fst)
    (fun _ => bot_le) (fun _ => part_le ..)

/-- At finite norm, decay at the exact weight, by summability of zone costs. -/
public lemma tends_zoom_single {w : ℕ} {f : V 3 → F}
    (hk : k + 3 ≤ j) (hf : ContDiff ℝ j f) (h : wtSq j w f < ⊤)
    {x : V 3} (hx : x ≠ 0) :
    TendsCAt k atTop (fun R y => √R ^ w • f (R • y)) 0 x := by
  have ht : Tendsto (part j w f) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne
  exact (tends_zoom_of_parts (l := (atTop : Filter ℝ)) (f := fun _ => f) hk
    (.of_forall fun _ => hf) (ht.comp tendsto_snd) hx).reindex (tendsto_id.prodMk tendsto_id)

end WideNorm

namespace Data

open WideNorm

/-- Applied to differences of data; `w=1` is Wide, other low weights for the
stronger convergence variant. Uniform over divergent zooms. -/
public lemma tendsCOn_zoom {ι : Type} {l : Filter ι}
    (k w : ℕ) (d : ι → Data) {j : ℕ} (hk : k + 4 ≤ j)
    (hd : ∀ᶠ i in l, ContDiff ℝ j (d i))
    (ht : Tendsto (fun i => wtSq j w (d i).h + wtSq (j-1) (w+2) (d i).k) l (𝓝 0)) :
    TendsCOn k (l ×ˢ atTop)
      (fun p x => √p.2 ^ w • ((d p.1).h (p.2 • x), p.2 • (d p.1).k (p.2 • x)))
      0 {x | x ≠ 0} := by
  have hh : Tendsto (fun i => wtSq j w (d i).h) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun _ => le_self_add)
  have hk' : Tendsto (fun i => wtSq (j-1) (w+2) (d i).k) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun _ => le_add_self)
  intro x hx
  have h1 := tends_zoom (k := k) (by omega) (hd.mono (fun _ h => h.fst)) hh hx
  have h2 := tends_zoom (k := k) (by omega)
    (hd.mono fun _ h => h.snd.of_le (Nat.cast_le.mpr (by omega))) hk' hx
  refine (h1.prodMk h2).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually (tendsto_snd.eventually (eventually_ge_atTop (0:ℝ)))]
    with p hp
  rw [pow_add, Real.sq_sqrt hp, mul_smul]
  rfl

end Data
end

/-- Discharge the analytic API without assumptions. -/
public theorem makeWideAPI : WideAPI where
  zero := WideNorm.wideSq_zero
  mono := WideNorm.wideSq_mono
  add_le := WideNorm.wideSq_add
  static_finite := WideNorm.static_finite
  decays_small := WideNorm.decays_small
  equal_tail := WideNorm.equal_tail
  close := WideNorm.close
  tends := WideNorm.tends
  complete := fun {_} hj {_} hd =>
    WideNorm.uniform hj (hd.contDiff _) (fun x => (hd.vac x).toValidAt) hd.finite

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeWideAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
