module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.LocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted and flat sector fields

Consequences for *unscaled* fields; flatness and improving weights;
composition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace Wedge
open Ultra.Extensions
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed
variable {B : Budget} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Hy Sector} {b : Hy ℝ} {A : Hy (ℝ → ℝ)} {f : Hy (V 4 → E)}

/-! ## Unscaled fields -/

lemma WBand.jet (hf : WBand B S A b f) (hs : WValid S) (k : ℕ)
    (x : Hy (V 4)) (hx : Ev (x ∈ S.band)) :
    JetAt B k (A (x 0) * S.ρ (sp x) ^ (b - k)) f x := by
  have hj := hf x hx k
  refine JetAt.of_bound ((hj.bound.mul (.refl ((S.ρ (sp x))⁻¹ ^ k))).trans
    (.of_abs_le ?_)) ?_
  · filter_upwards [hs.valid, hx] with _ h hx
    rw [Real.rpow_sub (h.ρ_pos hx), Real.rpow_natCast, div_eq_mul_inv, mul_assoc, inv_pow]
  · filter_upwards [hs.valid, hx, hf.cd hs k x hx, hj.cd] with _ h hx hd hj
    refine ⟨hd, ?_⟩
    let L := S.r.scaleL (S.ρ (sp x))⁻¹
    have hc := jnorm_comp_clm L (y := 0) (f := f ∘ S.zoom x) (by rw [map_zero]; exact hj)
    simp only [L, Function.comp_apply, Sector.zoom_def,
      S.r.scaleL_scaleL_inv (h.ρ_pos hx), map_zero, jnorm_comp_add_left, add_zero] at hc
    apply hc.trans
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) ?_ k)
      (jnorm_nonneg ..)
    have hi := (one_le_inv₀ (h.ρ_pos hx)).mpr (h.ρ_lt_one_band hx).le
    exact max_le hi ((h.weights.norm_scaleL (inv_pos.mpr (h.ρ_pos hx))).trans
      (max_le le_rfl hi))

lemma WPure.jet (hf : WPure B S A b f) (hs : WValid S) (k : ℕ) (hb : Ev (↑k ≤ b))
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    JetAt B k (A (x 0)) f x := by
  rcases domain_cases hx with h | h
  · exact .congr .zero (hf.lower_germ hs h)
  · simpa only [sub_self, Real.rpow_zero, mul_one] using
      (hf.band.mono_b hs hb).jet hs k x h

lemma WField.jet (hf : WField B S A b f) (hs : WValid S) (k : ℕ) (hb : Ev (↑k ≤ b))
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    JetAt B k (A (x 0)) f x := by
  obtain ⟨g, hg, hp⟩ := hf
  simpa only [Pi.sub_apply, sub_add_cancel] using (hp.jet hs k hb x hx).add (hg x hx k)

lemma WSmooth.of_all (hs : WValid S) (hf : ∀ k : ℕ, WField B S A k f) :
    WSmooth B S.domain A f :=
  fun x hx k => (hf k).jet hs k (.of_forall le_rfl) x hx

/-! ## Flatness

To go from unscaled bounds to arbitrary weight when the jets vanish on the edge,
walk from a point of the negative longitudinal axis (arbitrarily close to zero)
to the band in two steps: first angularly, then longitudinally.
Both steps have length at most twice the spatial distance to the edge.
Iterate mean value estimates.
-/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates.Weights.rho_smul {r : Frame.Rates} (h : r.Weights)
    {c : ℝ} (hc : c ∈ Icc 0 1) (θ : V 2) :
    r.rho (c • θ) ≤ r.rho θ := by
  by_cases hθ : θ = 0
  · simp [hθ]
  rw [h.rho_le_iff (h.rho_pos hθ), ← h.ell_rho hθ]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc.1 hc.2)

namespace Sector.Valid
variable {S : Sector} {t d : ℝ}

private def slice (S : Sector) (t d : ℝ) : Set (V 4) :=
  {x | x 0 = t ∧ sp x ∈ S.space ∧ ‖sp x‖ ≤ d}

private lemma slice_path (h : S.Valid) {x : V 4} (hx : x ∈ slice S t d) {v : ℝ}
    (hv : v ∈ Ioo S.bot 0) (hd : ‖v‖ ≤ d) :
    ∃ y, segment ℝ (tx t (tx v 0)) y ⊆ slice S t d ∧ segment ℝ y x ⊆ slice S t d := by
  obtain ⟨u, θ, rfl⟩ : ∃ u θ, x = tx t (tx u θ) :=
    ⟨sp x 0, sp (sp x), by rw [← hx.1]; simp⟩
  obtain ⟨_, hsp, hn⟩ := hx
  rw [sp_tx] at hsp hn
  rw [norm_tx, max_le_iff] at hn
  refine ⟨tx t (tx v θ), ?_, ?_⟩
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hb' : b ≤ 1 := (le_add_of_nonneg_left ha).trans hab.le
    simp only [← tx_smul, ← tx_add, smul_zero, zero_add, ← add_mul, hab, one_mul]
    refine ⟨rfl, ?_⟩
    rw [sp_tx, norm_tx]
    have hr : S.ρ (tx v (b • θ)) < S.R := (h.weights.rho_smul ⟨hb, hb'⟩ _).trans_lt hsp.1
    rw [norm_smul, Real.norm_of_nonneg hb]
    exact ⟨⟨hr, hv.1, hv.2.trans_le (h.barrier_nonneg hr.le)⟩,
      max_le hd ((mul_le_of_le_one_left (norm_nonneg θ) hb').trans hn.2)⟩
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [← tx_smul, ← tx_add, ← add_smul, ← add_mul, hab, one_mul, one_smul]
    refine ⟨rfl, ?_⟩
    rw [sp_tx, norm_tx]
    refine ⟨⟨hsp.1, ?_⟩, max_le ?_ hn.2⟩
    · exact convex_Ioo S.bot _ ⟨hv.1, hv.2.trans_le (h.barrier_nonneg hsp.1.le)⟩
        (show u ∈ Ioo S.bot _ from hsp.2) ha hb hab
    · exact abs_le.mpr (convex_Icc (-d) d (abs_le.mp hd) (abs_le.mp hn.1) ha hb hab)

private lemma slice_norm {x : V 4} (hx : x ∈ slice S t d) : ‖x - tx t 0‖ ≤ d := by
  have : x - tx t 0 = tx 0 (sp x) :=
    sub_eq_iff_eq_add.mpr (by rw [← tx_add, zero_add, add_zero, ← hx.1, tx_sp])
  rw [this, norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
  exact hx.2.2

private lemma slice_flat (h : S.Valid) (hd : 0 < d)
    {f : V 4 → E} {N : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x ∈ slice S t d, ContDiffAt ℝ N f x ∧ jnorm N f x ≤ C)
    (hl : Tendsto (fun v => jnorm N f (tx t (tx v 0))) (𝓝[<] 0) (𝓝 0))
    (n k : ℕ) (hn : k + n ≤ N) (x) (hx : x ∈ slice S t d) :
    jnorm k f x ≤ C * (4 * d)^n := by
  induction n generalizing k x with
  | zero =>
    rw [pow_zero, mul_one]
    exact (jnorm_mono hn).trans (hf _ hx).2
  | succ n ih =>
    let M := C * (4 * d)^n
    have hm {z w : V 4} (hs : segment ℝ z w ⊆ slice S t d) :
        jnorm k f w ≤ M * (d + d) + jnorm k f z := by
      refine jnorm_le_iff.mpr fun i hi => (norm_le_norm_sub_add _ _).trans
        (add_le_add ?_ (iteratedFDeriv_le_jnorm hi))
      have hL := left_mem_segment ℝ z w
      have hR := right_mem_segment ℝ z w
      refine le_trans ?_
        (mul_le_mul_of_nonneg_left (b := ‖w - z‖) ?_ (by unfold M; positivity))
      · refine (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hL hR
        · exact fun _ ha => (hf _ (hs ha)).1.differentiableAt_iteratedFDeriv
            (by exact_mod_cast show i < N by omega)
        · intro a ha
          rw [norm_fderiv_iteratedFDeriv]
          exact (iteratedFDeriv_le_jnorm le_rfl).trans (ih (i+1) (by omega) _ (hs ha))
      · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (slice_norm (hs hR)) ?_)
        rw [norm_sub_rev]; exact slice_norm (hs hL)
    rw [pow_succ, ← mul_assoc]
    have he : M * (4 * d) = M * (d + d) + (M * (d + d) + 0) := by ring
    rw [he]
    apply ge_of_tendsto ((hl.const_add _).const_add _)
    filter_upwards [Ioo_mem_nhdsLT h.bot_neg, Ioo_mem_nhdsLT (neg_neg_of_pos hd)]
      with v hv hv'
    obtain ⟨y, hy, hy'⟩ := h.slice_path hx hv
      (abs_le.mpr ⟨hv'.1.le, hv'.2.le.trans hd.le⟩)
    exact (hm hy').trans (add_le_add le_rfl
      ((hm hy).trans (add_le_add le_rfl (jnorm_mono (by omega)))))

end Sector.Valid

lemma WValid.exists_pow (hs : WValid S) (hb : b ≲ 1)
    {x : Hy (V 4)} (hx : Ev (x ∈ S.band)) :
    ∃ n : ℕ, (4 * ‖sp x‖)^n ≲ S.ρ (sp x) ^ b := by
  have hm : Ev (∃ i, ∀ j, ‖sp x j‖ ≤ ‖sp x i‖) :=
    .of_forall (Finite.exists_max fun i => ‖sp x i‖)
  obtain ⟨i, hi⟩ := frequently_exists.mp (Ultrafilter.frequently_iff_eventually.mpr hm)
  have hd : ‖sp x‖ ≲ S.r.scale (S.ρ (sp x)) i := by
    refine Bound.trans (.of_abs_le ?_) (hs.coord hx i)
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp hi] with _ hi
    rw [abs_norm]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hi
  have hw (j : Fin 3) : 1 ≲ S.r.weight j :=
    Fin.cases .rfl (fun k => (hs.α k).2) j
  obtain ⟨C, _, hC⟩ := hb.trans (hw i)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, (((Bound.const 4).mul hd).pow n).trans (.of_abs_le ?_)⟩
  filter_upwards [hs.valid, hx, hC] with _ hs hx hb
  have hp := hs.ρ_pos hx
  have hw := (hs.weights.weight i).1
  rw [abs_of_pos hw, mul_comm] at hb
  rw [one_mul, Frame.Rates.scale_apply, ← Real.rpow_mul_natCast hp.le,
    abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact (Real.rpow_le_rpow_of_exponent_ge hp (hs.ρ_lt_one_band hx).le
    (((le_abs_self _).trans hb).trans (mul_le_mul_of_nonneg_left hn.le hw.le))).trans
    (le_abs_self _)

lemma WSmooth.rapid (hf : WSmooth B S.domain A f)
    (hs : WValid S)
    (hl : ∀ k : ℕ, Ev (∀ t ∈ S.time,
      Tendsto (fun v => jnorm k f (tx t (tx v 0))) (𝓝[<] 0) (𝓝 0))) :
    ∀ (n : ℕ) (x : Hy (V 4)), Ev (x ∈ S.domain) →
      AllJetAt B (A (x 0) * (4 * ‖sp x‖)^n) f x := by
  intro n x hx k
  obtain ⟨C, hC, hp, hm⟩ := hf.uniform (k+n)
  refine .of_bound (B := C * |A (x 0)| * (4 * ‖sp x‖)^n) ?_ ?_
  · apply Budget.Bound.mul _ .rfl
    simpa only [one_mul] using hC.mul (.abs (.refl (A (x 0))))
  filter_upwards [hf.cd_on k, hx, hs.valid, hp, hm, hl (k+n)] with _ hc hx hs hp hm hl
  have hx0 := hx.1
  have hd : 0 < ‖sp x‖ := by
    rw [norm_pos_iff]
    intro h
    have hr := hx.2.2.2
    simp [Sector.ρ, h] at hr
  refine ⟨hc x hx, hs.slice_flat hd (by positivity) ?_ (hl _ hx0)
    n k le_rfl x ⟨rfl, hx.2, le_rfl⟩⟩
  intro y hy
  rw [← hy.1]
  exact hm y ⟨hy.1.symm ▸ hx0, hy.2.1⟩

lemma WSmooth.band_flat (hf : WSmooth B S.domain A f)
    (hs : WValid S) (hb : b ≲ 1)
    (hl : ∀ k : ℕ, Ev (∀ t ∈ S.time,
      Tendsto (fun v => jnorm k f (tx t (tx v 0))) (𝓝[<] 0) (𝓝 0))) :
    WBand B S A b f := by
  intro x hx
  apply hs.jet_zoom hx
  obtain ⟨n, hn⟩ := hs.exists_pow hb hx
  exact (hf.rapid hs hl n x (hx.mono fun h => h.1)).mono (.mul .rfl (B.of_bound hn))

lemma Sector.Valid.axis {S : Sector} (h : S.Valid) {t : ℝ} (ht : t ∈ S.time) :
    ∀ᶠ v in 𝓝[<] (0 : ℝ), tx t (tx v 0) ∈ S.lower := by
  filter_upwards [Ioo_mem_nhdsLT h.bot_neg] with v hv
  simpa [Sector.lower, Sector.lowerSpace, Sector.ρ_tx, ht, h.R_pos] using hv

lemma WSmooth.pure (hf : WSmooth B S.domain A f)
    (hs : WValid S) (hb : b ≲ 1) (hl : Ev (EqOn f 0 S.lower)) :
    WPure B S A b f := by
  refine ⟨hf.band_flat hs hb (fun k => ?_), hl⟩
  filter_upwards [hs.valid, hl] with _ hs hl t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs.axis ht] with v hv
  rw [jnorm_congr (hl.eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hv)), jnorm_zero_fun]

lemma WField.pure (hf : WField B S A b f)
    (hs : WValid S) (hb : b ≲ 1) (hl : Ev (EqOn f 0 S.lower)) :
    WPure B S A b f := by
  obtain ⟨g, hg, hp⟩ := hf
  have hg0 : Ev (EqOn g 0 S.lower) := by
    filter_upwards [hl, hp.lower] with _ hl hp x hx
    exact (sub_eq_zero.mp (hp hx)).symm.trans (hl hx)
  simpa only [sub_add_cancel] using hp.add (hg.pure hs hb hg0)

lemma WField.pure_sub_extend [FiniteDimensional ℝ E] [LowerAPI]
    (hf : WField B S A b f)
    (hs : WValid S) (hb : b ≲ 1) (hA : Ev (ContinuousOn A S.time)) :
    WPure B S A b (f - S.extend f) :=
  (hf.sub ((hf.lower hs).extend_domain hs hA).field).pure hs hb
    (.of_forall fun h => sub_eq_zero.mpr (S.extend_eq f h.2).symm)

/-! ## Smooth postcomposition -/

variable {H : Hy (E → F)}

lemma WSmooth.comp {D : Hy (Set (V 4))} (hf : WSmooth B D 1 f)
    (hH : ∀ x : Hy (V 4), Ev (x ∈ D) → AllJetAt B (A (x 0)) H (f x)) :
    WSmooth B D A (H ∘ f) :=
  fun x hx => (hf x hx).comp_left (hH x hx)

private lemma WBand.jet_one (hf : WBand B S 1 0 f) {x : Hy (V 4)}
    (hx : Ev (x ∈ S.band)) :
    AllJetAt B 1 (f ∘ S.zoom x) 0 := by
  simpa only [Real.rpow_zero, mul_one] using! hf x hx

lemma WBand.comp (hf : WBand B S 1 0 f)
    (hH : ∀ x : Hy (V 4), Ev (x ∈ S.band) →
      AllJetAt B (A (x 0) * S.ρ (sp x)^b) H (f x)) :
    WBand B S A b (H ∘ f) :=
  fun x hx => (hf.jet_one hx).comp_left (by
    simpa only [Function.comp_apply, Sector.zoom_zero] using hH x hx)

variable [CompleteSpace F] {g : Hy (V 4 → E)} {A' : Hy (ℝ → ℝ)}

lemma WPure.comp_sub (hp : WPure B S A b (f - g))
    (hf : WBand B S 1 0 f) (hg : WBand B S 1 0 g)
    (hH : ∀ x : Hy (V 4), Ev (x ∈ S.band) →
      ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → AllJetAt B (A' (x 0)) H z) :
    WPure B S (A' * A) b (H ∘ f - H ∘ g) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [Pi.mul_apply, mul_assoc]
    refine AllJetAt.comp_sub (hp.band x hx) (hf.jet_one hx) (hg.jet_one hx)
      (h := H) fun z hz => hH x hx z ?_
    simpa only [Function.comp_apply, Sector.zoom_zero] using hz
  · filter_upwards [hp.lower] with _ h x hx
    exact sub_eq_zero.mpr (congrArg H (sub_eq_zero.mp (h hx)))

lemma WField.of_comp (hs : WValid S) (hb : Ev (0 ≤ b))
    (hg : WSmooth B S.domain 1 g) (hp : WPure B S 1 b (f - g))
    (hH : ∀ x : Hy (V 4), Ev (x ∈ S.domain) →
      ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → AllJetAt B (A (x 0)) H z) :
    WField B S A b (H ∘ f) := by
  have hf : WField B S 1 b f := ⟨g, hg, hp⟩
  refine ⟨H ∘ g, hg.comp fun x hx => hH x hx _ (.of_forall (right_mem_segment ..)), ?_⟩
  simpa only [mul_one] using hp.comp_sub (A' := A) (hf.band hs hb) (hg.band hs)
    fun x hx => hH x (hx.mono fun h => h.1)

lemma WField.comp (hf : WField B S 1 b f) (hs : WValid S) (hb : Ev (0 ≤ b))
    (hH : ∀ z : Hy E, ‖z‖ ≲[B] 1 → AllJetAt B 1 H z) :
    WField B S 1 b (H ∘ f) := by
  have hv := hf.val hs hb
  obtain ⟨g, hg, hp⟩ := hf
  refine .of_comp hs hb hg hp fun x hx z hz => hH z ?_
  refine .trans (.of_abs_le ?_) ((hv x hx).add (hg.val x hx))
  filter_upwards [hz] with _ hz
  rw [abs_norm]
  apply le_trans _ (le_abs_self _)
  let D := ‖f x‖ + ‖g x‖
  rw [← mem_closedBall_zero_iff]
  refine (convex_closedBall 0 D).segment_subset ?_ ?_ hz
  · exact mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right (norm_nonneg _))
  · exact mem_closedBall_zero_iff.mpr (le_add_of_nonneg_left (norm_nonneg _))

/-! ## The angular radius -/

lemma WBand.rho (hs : WValid S) :
    WBand B S 1 1 (fun x => S.ρ (sp x)) := by
  obtain ⟨T, hT⟩ := hs.exists_ref
  have hw := hT.valid.weights
  have hK : IsCompact {θ | T.r.rho θ = 1} :=
    (hw.isCompact_rho_le 1).of_isClosed_subset (isClosed_eq hw.continuous_rho continuous_const)
      (fun _ h => le_of_eq h)
  intro x hx
  simp only [Pi.one_apply, Real.rpow_one, one_mul]
  let d : Hy ℝ := S.ρ (sp x)
  let z : Hy (V 3) := S.r.scale d⁻¹ * sp x
  have hz : Ev (T.r.rho (sp z) = 1) := by
    filter_upwards [hs.valid, hx] with _ h hx
    rw [hw.rho_one_iff, ← h.weights.rho_one_iff]
    change S.ρ (S.r.scale d⁻¹ * sp x) = 1
    rw [h.ρ_scale (inv_pos.mpr (h.ρ_pos hx)), inv_mul_cancel₀ (h.ρ_pos hx).ne']
  obtain ⟨θ, hθ, hnear⟩ := hK.exists_near (x := sp z) hz
  have hj := AllJetAt.of_near (b := B)
    (hw.contDiffAt_rho (hw.rho_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)))
    (hT.r.tendsto.prodMk_nhds hnear.tendsto)
  have hcomp : AllJetAt B 1 (fun y => S.r.rho (sp z + sp (sp y))) 0 := by
    refine AllJetAt.comp_centered (g := fun p : Frame.Rates × V 2 => p.1.rho p.2)
      (f := fun y => (S.r, sp z + sp (sp y))) (by simpa using hj) ?_
    simp only [sp_zero, add_zero, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
    exact AllJetAt.zero.prodMk
      ((AllJetAt.id (by simp; exact .zero)).map ((spCLM 2).comp (spCLM 3)))
  have hi := hcomp.const_smul (c := d) .rfl
  simp only [mul_one, smul_eq_mul] at hi
  apply hi.congr
  filter_upwards [hs.valid, hx] with _ h hx
  refine Eventually.of_forall fun y => ?_
  change S.ρ (sp x + S.r.scale d * sp y) = d * S.ρ (z + sp y)
  have hd := h.ρ_pos hx
  rw [← h.ρ_scale hd, mul_add]
  simp only [z, d, ← mul_assoc, ← S.r.scale_mul hd.le (inv_nonneg.mpr hd.le),
    mul_inv_cancel₀ hd.ne', S.r.scale_one, one_mul]

lemma WBand.of_rho (hs : WValid S) {φ : Hy (ℝ → E)}
    (hφ : ∀ d : Hy ℝ, Ev (d ∈ Ioo 0 1) → AllJetAt B (d ^ b) (fun z => φ (d*z)) 1) :
    WBand B S 1 b (fun x => φ (S.ρ (sp x))) := by
  intro x hx
  let d : Hy ℝ := S.ρ (sp x)
  have hd : Ev (d ∈ Ioo 0 1) := by
    filter_upwards [hs.valid, hx] with _ h hx using
      ⟨h.ρ_pos hx, h.ρ_lt_one_band hx⟩
  have hj := (rho (B := B) hs x hx).const_smul (c := d⁻¹) .rfl
  simp only [Real.rpow_one, smul_eq_mul, Function.comp_def, Pi.one_apply, one_mul] at hj
  simp only [Pi.one_apply, one_mul]
  refine ((hj.mono (.of_ev_eq (hd.mono fun h => inv_mul_cancel₀ h.1.ne'))).comp_left
    ((hφ d hd).congr_point ?_)).congr ?_
  · filter_upwards [hd] with _ h
    rw [Sector.zoom_zero, inv_mul_cancel₀ h.1.ne']
  · filter_upwards [hd] with _ h
    refine Eventually.of_forall fun y => ?_
    simp only [Function.comp_apply, mul_inv_cancel_left₀ h.1.ne']

lemma WBand.rho_rpow (hs : WValid S) (hb : b ≲ 1) :
    WBand B S 1 b (fun x => S.ρ (sp x) ^ b) := by
  have hj : AllJetAt B 1 (fun z : ℝ => z ^ b) 1 := by
    refine ((AllJetAt.id (.const ‖(1 : ℝ)‖)).prodMk
      (.const (B.of_bound hb.abs))).comp_left (g := fun p : ℝ × ℝ => p.1 ^ p.2) ?_
    obtain ⟨C, _, hb⟩ := hb
    refine .of_compact ((isCompact_singleton (x := (1 : ℝ))).prod
      (isCompact_Icc (a := -C) (b := C))) ?_ ?_
    · exact fun _ h => contDiffAt_fst.rpow contDiffAt_snd ((mem_singleton_iff.mp h.1).symm ▸
        one_ne_zero)
    · filter_upwards [hb] with _ hb using ⟨rfl, abs_le.mp (by simpa using hb)⟩
  refine of_rho (φ := fun d => d ^ b) hs fun d hd => ?_
  have hi := hj.const_smul (c := d ^ b) .rfl
  simp only [mul_one, smul_eq_mul] at hi
  apply hi.congr
  filter_upwards [hd] with _ hd
  filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with _ hz using Real.mul_rpow hd.1.le hz.le

lemma WBand.rho_cut (hs : WValid S) {φ : ℝ → E}
    (hc : ContDiff ℝ ∞ φ) {C : ℝ} (hφ : ∀ z, C < z → φ z = 0)
    {N : Hy ℝ} (hN : Ev (0 ≤ N)) :
    WBand B S 1 0 (fun x => φ (N*S.ρ (sp x))) := by
  refine of_rho hs (φ := fun d => φ (N*d)) fun d hd => ?_
  simp only [Real.rpow_zero, ← mul_assoc]
  by_cases h : Ev (C < N*d)
  · refine .congr .zero ?_
    filter_upwards [h] with _ h
    have ht : Tendsto (fun z => N*d*z) (𝓝 1) (𝓝 (N*d)) := by
      simpa only [mul_one] using
        (show Tendsto (fun z : ℝ => z) (𝓝 1) (𝓝 1) from tendsto_id).const_mul (N*d)
    filter_upwards [ht.eventually (lt_mem_nhds h)] with _ hz using hφ _ hz
  have hm : Ev (N*d ∈ Icc 0 C) := by
    filter_upwards [ev_not.mpr h, hN, hd] with _ h hn hd using ⟨mul_nonneg hn hd.1.le, not_lt.mp h⟩
  have hb : N*d ≲[B] 1 :=
    .trans (.of_le (hm.mono fun h => h.1) (hm.mono fun h => h.2)) (.const C)
  have hj := (AllJetAt.id (.const ‖(1 : ℝ)‖)).const_smul hb
  simp only [mul_one, smul_eq_mul] at hj
  exact hj.comp_left (.of_compact isCompact_Icc (fun _ _ => hc.contDiffAt) (by simpa using hm))

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
