module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.BridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Advancing operators on the cylinder

Here we prove `Cap.HighAPI`. For the divergence solver we apply the advancing
torus kernel to each spot, in physical normalization. It is important that
the output is **not** put through ordinary spot synthesis, which would cost
a commutator at divergence. We instead synthesize with a mask equal to one
on the propagation (in the working cube). Thus the error in divergence is
purely smoothing.

For the low-frequency split, apply a displacement step at each spot.
On cap inputs the synthesis places the output **strictly** inside the cap.
Thus in the approximate, finite-rank-per-cell version, we can put the finite
rank truncation *after* the displacement and install geometry with an
adjusted synthesis mask.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace Render.Cap
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Micro Set Filter EAlg WJ
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "M" => Mat 4 4
local notation "G" => Ten ℝ

variable {α : ℝ} {x : T} {η ζ : T → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation:max "H " s:max => torGauge (n := 4) (sob s)
local notation:max "ℋ " s:max => loc (n := 4) (sob s)

def install (η ζ : T → ℝ) (L : (T → E) →ₗ[ℝ] T → F) :
    (T → E) →ₗ[ℝ] T → F :=
  patchSum ζ ∘ₗ LinearMap.pi fun j => L ∘ₗ look j η

theorem install_apply (L : (T → E) →ₗ[ℝ] T → F) (f : T → E) :
    install η ζ L f = patchSum ζ (fun j => L (look j η f)) := rfl

theorem install_scroll (hz : Mask ζ) (L : (T → E) →ₗ[ℝ] T → F) (i) (f) :
    install η ζ L (scroll i f) = scroll i (install η ζ L f) := by
  simp only [install_apply, scroll_field, recenter_patchSum hz.annular, look_recenter]

theorem install_bound [DilationAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (he : Mask η) (hz : Mask ζ) (s t : ℝ) :
    ∃ C > 0, ∀ (L : (T → E) →ₗ[ℝ] T → F) ⦃b⦄, (H s).op (H t) L b →
      (ℋ s).op (ℋ t) (install η ζ L) (C * b) := by
  obtain ⟨A, ha, hA⟩ := look_loc_bound (E := E) he s
  obtain ⟨B, hb, hB⟩ := patchSum_loc_bound (E := F) hz t
  refine ⟨B*A, by positivity, fun L b h => ⟨mul_nonneg (by positivity) h.1, fun f r hf => ?_⟩⟩
  rw [show B*A*b*r = B*(b*(A*r)) by ring]
  exact hB (fun j => h.2 (hA hf j))

theorem patchSum_cap (v : ℤ → T → E)
    (h : ∀ j y, η y ≠ 0 → v j y ≠ 0 → y ∉ region α) :
    Cap α (patchSum η v) := by
  intro y hy
  rw [patchSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [patch_apply]
  by_contra hn
  obtain ⟨a, b⟩ := smul_ne_zero_iff.mp hn
  exact h _ _ a b ((dy_mem_region _).mpr hy)

def velocities (α ρ d : ℝ) : Set T :=
  {v | ‖v‖ < ρ ∧ d < margin α v}

theorem velocities_exists (ha : α < 1) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ d > 0, IsOpen (velocities α ρ d) ∧ (velocities α ρ d).Nonempty := by
  let v : T := (ρ/2) • Pi.single 0 1
  have hv : 0 < margin α v := by
    rw [margin_smul (by positivity)]
    exact mul_pos (by positivity) (by simpa [margin, rad, sub_pos])
  refine ⟨_, half_pos hv, (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_margin _)), v, ?_, half_lt_self hv⟩
  simpa [v, norm_smul, abs_of_pos hp, Pi.norm_single] using half_lt_self hp

variable {ρ d t : ℝ} {v : T} {j : ℤ} {f : T → E}

theorem behind (hp : ρ ≤ 1/4) (hv : v ∈ velocities α ρ d) (ht : t ∈ Icc 0 1)
    (hx : ‖x‖ ≤ 1/4) (hne : look j η f (x - t • v) ≠ 0) :
    (x - t • v ∈ tsupport η ∧ ‖t • v‖ < ρ) ∧ recenter j f (x - t • v) ≠ 0 := by
  have h : ‖t • v‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv.1
  rw [look_eq _ _ _ ((norm_sub_le ..).trans_lt (by linarith))] at hne
  obtain ⟨a, b⟩ := smul_ne_zero_iff.mp hne
  exact ⟨⟨subset_closure a, h⟩, b⟩

theorem advance (ha : 0 ≤ α) (hf : Cap α f) (hp : ρ ≤ 1/4)
    (hv : v ∈ velocities α ρ d) (ht : t ∈ Icc 0 1)
    (hx : ‖x‖ ≤ 1/4) (hne : look j η f (x - t • v) ≠ 0) :
    t * d ≤ margin α x := by
  have h := cap_iff_margin.mp (hf.scroll j) _ (subset_closure (behind hp hv ht hx hne).2)
  have h' := margin_add ha (x - t • v) (t • v)
  rw [sub_add_cancel, margin_smul ht.1] at h'
  exact (mul_le_mul_of_nonneg_left hv.2.le ht.1).trans ((le_add_of_nonneg_left h).trans h')

/-! ## Divergence through synthesis -/

def weighted (η : T → ℝ) (k : ℕ) : T → ℝ :=
  η * rad ^ k

theorem mask_weighted (h : Mask η) (k) : Mask (weighted η k) :=
  h.mul_off (fun _ hx => (contDiffAt_rad hx).pow k)

theorem divert_masked (he : Mask η) {A : T → M} (hs : ∀ x, (A x).IsSymm)
    (hc : ContDiff ℝ 1 A)
    (hz : ∀ x ∈ tsupport η, A x ≠ 0 → η =ᶠ[𝓝 x] 1) :
    divert 0 (weighted η 2 • (fun x => dualTen (A x))) =
      weighted η 3 • fun x i => ∑ j, pd j A x i j := by
  funext x
  by_cases h : x = 0
  · simp [h, weighted]
  let B := fun x => dualTen (A x)
  have hd := hc.contDiffAt (x := x) |>.differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ B x := dualTen.differentiableAt.comp x hd
  have hdη := he.smooth.differentiable (by simp) x
  have hb' : (fun x => dualMat (B x)) = A :=
    funext fun x => dualMat_dualTen_of_isSymm (hs x)
  have hpd (j) : pd j (η • B) x = η x • pd j B x := by
    rw [pd_smul hdη hb, add_eq_right]
    by_cases hz' : A x = 0
    · simp [B, hz']
    have : ∃ c, η =ᶠ[𝓝 x] fun _ => c := by
      by_cases hm : x ∈ tsupport η
      · exact ⟨1, hz _ hm hz'⟩
      · exact ⟨0, notMem_tsupport_iff_eventuallyEq.mp hm⟩
    obtain ⟨c, heq⟩ := this
    simp [pd, heq.fderiv_eq]
  have hchr : chr (j1 (0 : Tensor) x) = 0 := by
    convert chr_scale 0 0 using 1
    · congr 1
      simp [j1, scaleJet1]
      funext i
      simp [grad, pd]
    · rw [zero_smul]
  change divert 0 (weighted η 2 • B) x = _
  have eq : weighted η 2 • B = fun x => rad x ^ 2 • (η • B) x := by
    funext x
    simp only [Pi.smul_apply', weighted, Pi.mul_apply, Pi.pow_apply, smul_smul, mul_comm]
  rw [eq, divert_physical h _ (hdη.smul hb), dvg, hchr, Matrix.zero_mulVec, zero_add]
  funext i
  simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul, weighted, Pi.mul_apply, Pi.pow_apply,
    j1, grad, Finset.sum_apply, q_mulVec, hpd, map_smul, Matrix.smul_apply]
  have hs' (j) : dualMat (pd j B x) j i = pd j A x i j := by
    rw [(isSymm_dualMat _).apply, ← pd_clm_comp dualMat hb, hb']
  simp_rw [hs', ← Finset.mul_sum]
  ring

theorem divert_patchSum (he : Mask η) (hz : Mask ζ) {v : ℤ → Tensor} {w : ℤ → VField}
    (hc : ∀ j, ContDiff ℝ 1 (v j))
    (h : ∀ j, divert 0 (η • v j) = ζ • w j) :
    divert 0 (patchSum η v) = patchSum ζ w := by
  have hj (j) : IsCd 1 (patch j η (v j)) :=
    isCd_patch (he.isCd.of_le (by simp)) _ (hc j)
  have hs (s : Finset ℤ) :
      divert 0 (∑ j ∈ s, patch j η (v j)) = ∑ j ∈ s, patch j ζ (w j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [(divert_linear 0).zero]
    | @insert j s hj' ih =>
      rw [Finset.sum_insert hj', Finset.sum_insert hj',
        (divert_linear 0).add (hj _) (.sum fun i _ => hj i), ih]
      congr 1
      rw [patch_eq, patch_eq, ← h]
      simpa only [map_zero] using!
        divert_dilate (show 0 < (2:ℝ)^(-j) by positivity) 0 (η • v j)
  funext x
  by_cases hx : x = 0
  · rw [hx, divert_at_zero, patchSum_at_zero hz.annular]
  obtain ⟨K, hn, hK, h0⟩ := tile_nhds hx
  obtain ⟨s, hs'⟩ := he.annular.overlaps hK h0
  obtain ⟨t, ht'⟩ := hz.annular.overlaps hK h0
  have eq : patchSum η v =ᶠ[𝓝 x] ∑ j ∈ s ∪ t, patch j η (v j) := by
    filter_upwards [hn] with y hy
    rw [Finset.sum_apply]
    exact patchSum_eq he.annular v fun j hne => Finset.mem_union_left t (hs' _ _ hy hne)
  rw [divert_congr .rfl eq, hs, Finset.sum_apply]
  exact (patchSum_eq hz.annular w fun j hne =>
    Finset.mem_union_right s (ht' _ _ (mem_of_mem_nhds hn) hne)).symm

def source : T → ℝ :=
  (spotOut * spotIn) * (rad ^ 3)⁻¹

theorem mask_source : Mask source :=
  (mask_spotOut.mul_off (fun _ _ => mask_spotIn.smooth.contDiffAt)).mul_off fun _ hx =>
    ((contDiffAt_rad hx).pow 3).inv (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')

theorem strip (he : Mask η) (hi : ∀ x ∈ tsupport source, η x = 1) (hf : f 0 = 0) :
    patchSum (weighted η 3) (fun j => look j source f) = f := by
  funext x
  nth_rw 2 [← putSpots_spot hf]
  rw [patchSum_finsum (mask_weighted he _).annular, putSpots_finsum]
  apply finsum_congr
  intro j
  rw [patch_look (mask_weighted he _).short, putSpot_spot]
  congr 1
  generalize dy (-j) x = y
  have hm : η y * source y = source y := by
    by_cases h : source y = 0
    · rw [h, mul_zero]
    rw [hi _ (subset_closure h), one_mul]
  rw [weighted, Pi.mul_apply, mul_comm (η y), mul_assoc, hm]
  simp only [source, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, spotOut_mul_spotIn]
  by_cases hy : y = 0
  · simp [hy, mask_spotMask.at_zero]
  have := (rad_pos_iff.mpr hy).ne'
  field_simp

section

def code (P : VField →ₗ[ℝ] T → M) : VField →ₗ[ℝ] Tensor where
  toFun v x := dualTen (P v x)
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp

variable {K : Set T} {P : ℝ → VField →ₗ[ℝ] T → M} {B : ℝ → VField →ₗ[ℝ] VField}

theorem sup_pipe [DilationAPI] (he : Mask η) (hz : Mask ζ) (hp : Tube.Pipe K P B) :
    ∃ C > 0, ∀ ⦃δ⦄, 0 < δ → δ ≤ 1 → ∀ ⦃f : VField⦄ ⦃a b⦄,
      CdBall 0 f a → LocBall (sob 0) f b →
        CdBall 0 (install η ζ (code (P 1)) f) (C * (δ * a + (δ ^ 2)⁻¹ * b)) := by
  obtain ⟨A, ha, hA⟩ := look_cd_bound (E := T) he 0
  obtain ⟨L, hl, hL⟩ := look_loc_bound (E := T) he 0
  obtain ⟨U, hu, hU⟩ := patchSum_cd_bound (E := G) (l := 0) hz.annular
    (hz.isCd.of_le (by simp))
  obtain ⟨S, hs, hS⟩ := hp.sup
  obtain ⟨O, ho, hO⟩ := hp.outside
  let J := jetEmbedC 4 0 3
  have hj : 0 < J := jetEmbedC_pos ..
  refine ⟨max 1 (U * ‖dualTen‖ * max (S*A) (J*O*L)), by positivity, ?_⟩
  intro δ hd hd' f a b ha' hb'
  have h1 (j) := hS δ ⟨hd, hd'⟩ (r := A * a)
    (tPer_look j η f) (hL hb' j).continuous
    (fun x => by rw [← jnorm_zero]; exact hA j f a ha' x)
  have h2 (j) := (hO δ ⟨hd, hd'⟩).2 (hL hb' j)
  let r := S * δ * (A * a) + J * (O * (δ^2)⁻¹ * (L * b))
  refine CdBall.mono (hU _ (‖dualTen‖ * r) ?_ ?_) ?_
  · intro j
    simp only [Nat.cast_zero, contDiff_zero]
    exact dualTen.continuous.comp
      (((hp.small 0).choose_spec.2 _ ⟨one_pos, le_rfl⟩).2 (hL hb' j)).continuous
  · intro j x
    rw [jnorm_zero]
    apply dualTen.le_opNorm_of_le
    have := TorBall.jnorm_le (k := 0) (h2 j) (by norm_num) x
    rw [jnorm_zero] at this
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ((h1 j).2 x) ?_)
    rw [norm_sub_rev]
    exact this
  · have := ha'.nonneg
    have := hb'.nonneg
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    rw [mul_assoc (U * ‖dualTen‖)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add]
    convert add_le_add (mul_le_mul_of_nonneg_right (le_max_left (S*A) (J*O*L))
      (show 0 ≤ δ * a by positivity)) (mul_le_mul_of_nonneg_right (le_max_right ..)
      (show 0 ≤ (δ^2)⁻¹ * b by positivity)) using 1
    dsimp only [r]; ring

theorem pipe [Tube.API] [DilationAPI] (ha : α ∈ Ioo 0 1) : ∃ Q, Pipe α Q := by
  obtain ⟨η, he, hn⟩ := mask_source.enlarge
  have hc : IsCompact (tsupport source) := mask_source.annular.compact
  obtain ⟨r, hr, hr'⟩ := (hc.nhdsSet_basis_uniformity Metric.uniformity_basis_dist).mem_iff.mp hn
  let ρ := min r (1/4)
  have hp : ρ ≤ 1/4 := min_le_right ..
  obtain ⟨d, hd, ho, hv⟩ := velocities_exists ha.2 (show 0 < ρ by unfold ρ; positivity)
  obtain ⟨K, -, hK, P, B, h⟩ := Tube.API.pipe (by decide) ho hv
  have h1 : (1:ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hz := mask_weighted he 2
  have hw := mask_weighted he 3
  refine ⟨install source (weighted η 2) (code (P 1)), install_scroll hz _, ?_, ?_, ?_,
    sup_pipe mask_source hz h⟩
  · intro f hf hf'
    refine patchSum_cap _ fun j y hy hne hn => ?_
    have hne' : P 1 (look j source f) y ≠ 0 := fun hz => hne (by
      change dualTen (P 1 (look j source f) y) = 0
      rw [hz, map_zero])
    obtain ⟨v, hv, t, ht, ht'⟩ := h.prop_P h1 (tPer_look j source f)
      (contDiff_look mask_source (by simp) _ hf).continuous hne'
    exact (margin_neg_iff.mpr hn).not_ge ((mul_nonneg ht.1 hd.le).trans
      (advance ha.1.le hf' hp (hK hv) ht (hz.short hy) ht'))
  · intro s
    obtain ⟨C, -, hC⟩ := install_bound (E := T) (F := G) mask_source hz s (s+1)
    obtain ⟨R, hR, hR'⟩ := h.gain s
    refine ⟨C * (‖dualTen‖ * R), hC _ ⟨by positivity, fun f a hf => ?_⟩⟩
    rw [mul_assoc]
    exact TorBall.clm ((hR' 1 h1).2 hf) dualTen
  · intro s t
    obtain ⟨C, -, hC⟩ := install_bound (E := T) (F := T) mask_source hw s t
    obtain ⟨R, hR⟩ := h.smoothing s t h1
    refine ⟨max 1 (C * R), by positivity, ?_⟩
    rintro f ⟨_, hf⟩ a ha'
    suffices divert 0 (install source (weighted η 2) (code (P 1)) f) =
        f - install source (weighted η 3) (B 1) f by
      rw [this, sub_right_comm, sub_self, zero_sub]
      exact LocBall.mono (LocBall.neg ((hC _ hR).2 ha')) (mul_le_mul_of_nonneg_right
        (le_max_right ..) (LocBall.nonneg ha'))
    obtain ⟨_, -, hlook⟩ := look_loc_bound (E := T) mask_source 4
    let u (j) := look j source f
    have hj (j) : ContDiff ℝ 1 (P 1 (u j)) :=
      TorBall.contDiff (k := 1) (((h.gain 4).choose_spec.2 1 h1).2 (hlook hf j)) (by norm_num)
    rw [install_apply, install_apply]
    nth_rw 2 [← strip he (fun _ hy => subset_of_mem_nhdsSet hn hy) (LocBall.at_zero hf)]
    rw [← map_sub]
    refine divert_patchSum hz hw (fun j => dualTen.contDiff.comp (hj j)) fun j => ?_
    have hu : ContDiff ℝ 1 (u j) :=
      (hlook hf j).contDiff (k := 1) (by norm_num)
    have hut : TPer (u j) := (hlook hf j).per
    refine (divert_masked he (h.symm 1 _) (hj j) ?_).trans (congrArg (_ • ·)
      (funext fun x => funext fun i => h.identity h1 hut hu x i))
    intro y hy hne
    obtain ⟨v, hv, t, ht, ht'⟩ := h.prop_P h1 hut hu.continuous hne
    obtain ⟨⟨hs, ht⟩, -⟩ := behind hp (hK hv) ht (he.region hy).2.le ht'
    have hd : dist (y - t • v) y < r := by
      rw [dist_comm, dist_eq_norm, sub_sub_cancel]
      exact ht.trans_le (min_le_left ..)
    filter_upwards [((continuous_const.dist continuous_id).continuousAt.eventually
      (gt_mem_nhds hd))] with x hx
    exact hr' (mem_iUnion₂_of_mem hs hx)

end

/-! ## Strict displacement, buffer -/

structure Shot (α : ℝ) (S : ℝ → (T → E) →ₗ[ℝ] T → E) : Prop where
  buffer : Buffer α (fun R => install spotIn spotOut (S R))
  smooth (s t R : ℝ) : ((H s).op (H t)).mem (S R)
  mask (R : ℝ) : ∃ η, Mask η ∧ Cap α η ∧ ∀ ⦃f⦄, IsCd 0 f → Cap α f →
    install spotIn η (S R) f = install spotIn spotOut (S R) f

theorem shot_mask (ha : α = -1 ∨ α ∈ Ioo 0 1) {K : Set T} (hd : 0 < d)
    (hK : K ⊆ velocities α (1/4) d) {S : ℝ → (T → E) →ₗ[ℝ] T → E} (h : Tube.Step K S)
    {R : ℝ} (hr : 1 ≤ R) :
    ∃ η, Mask η ∧ Cap α η ∧ ∀ ⦃f⦄, IsCd 0 f → Cap α f →
      install spotIn η (S R) f = install spotIn spotOut (S R) f := by
  rcases ha with rfl | ha
  · refine ⟨_, mask_spotOut, fun x hx => False.elim ?_, fun _ _ _ => rfl⟩
    have hn : |x 0| ≤ rad x := (norm_le_pi_norm x _).trans (norm_le_rad x)
    have hm := margin_neg_iff.mpr hx
    rw [margin] at hm
    linarith [(abs_le.mp hn).1]
  have hr' : 0 < R := by positivity
  let c := R⁻¹ * d
  have hc : 0 < c := by unfold c; positivity
  let θ := fun x => Real.smoothTransition (margin α x / c)
  have hm : Mask (spotOut * θ) :=
    mask_spotOut.mul_off fun _ hx =>
      Real.smoothTransition.contDiff.contDiffAt.comp _ (((contDiff_apply ℝ ℝ _).contDiffAt.sub
        (contDiffAt_const.mul (contDiffAt_rad hx))).div_const _)
  refine ⟨_, hm, fun x hx => ?_, fun f hf hf' => ?_⟩
  · have hz := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (margin_neg_iff.mpr hx).le hc.le)
    rw [Pi.mul_apply, show θ x = 0 from hz, mul_zero]
  funext x
  rw [install_apply, install_apply, patchSum_finsum hm.annular,
    patchSum_finsum mask_spotOut.annular]
  apply finsum_congr
  intro j
  rw [patch_apply, patch_apply, Pi.mul_apply]
  generalize dy (-j) x = y
  by_cases hy : spotOut y = 0
  · rw [hy, zero_mul]
  by_cases hz : S R (look j spotIn f) y = 0
  · rw [hz, smul_zero, smul_zero]
  obtain ⟨v, hv, hv'⟩ := h.prop hr (tPer_look j _ _)
    (contDiff_look mask_spotIn (by simp) j hf).continuous hz
  have ht : θ y = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hc).mpr
      (advance ha.1.le hf' le_rfl (hK hv) ⟨by positivity, inv_le_one_of_one_le₀ hr⟩
        (mask_spotOut.short hy) hv'))
  rw [ht, mul_one]

theorem shot [Tube.API] [DilationAPI] [FiniteDimensional ℝ E]
    (ha : α = -1 ∨ α ∈ Ioo 0 1) : ∃ S, Shot (E := E) α S := by
  obtain ⟨d, hd, ho, hn⟩ := velocities_exists (ha.elim (by rintro rfl; norm_num) And.right)
    (show 0 < (1:ℝ)/4 by norm_num)
  obtain ⟨K, -, hK, S, h⟩ := Tube.API.step (by decide) E ho hn
  have hm (R) := shot_mask ha hd hK h (le_max_left 1 R)
  have hi := install_bound (E := E) (F := E) mask_spotIn mask_spotOut
  refine ⟨fun R => S (max 1 R),
    ⟨fun _ => install_scroll mask_spotOut _, ?_, ?_, ?_⟩, ?_, hm⟩
  · intro R f hf hf'
    obtain ⟨η, -, hη, hη'⟩ := hm R
    rw [← hη' hf hf']
    exact patchSum_cap _ fun _ x hx _ hn => hx (hη x hn)
  · intro s t hst
    obtain ⟨A, ha, hA⟩ := hi s t
    obtain ⟨B, hb, hB⟩ := h.bound s t hst
    refine ⟨A*B, by positivity, fun R hr => ?_⟩
    rw [max_eq_right hr, mul_assoc]
    exact hA _ (hB _ hr)
  · intro s t hts hst
    obtain ⟨A, ha, hA⟩ := hi s t
    obtain ⟨B, hb, hB⟩ := h.err s t hts hst
    refine ⟨A*B, by positivity, fun R hr => ?_⟩
    rw [max_eq_right hr, mul_assoc]
    have hi' := hA (LinearMap.id - S R) (hB _ hr)
    refine ⟨hi'.1, fun f r hf => ?_⟩
    beta_reduce
    rw [install_apply]
    nth_rw 1 [← putSpots_spot (LocBall.at_zero hf)]
    rw [putSpots, ← map_sub]
    exact hi'.2 hf
  · intro s t R
    have hit := (h.bound _ _ (le_max_left s t)).choose_spec.2 _ (le_max_left 1 R)
    exact ⟨_, hit.1, fun _ _ hf => TorBall.wmono (hit.2 hf) (sob_mono (le_max_right ..))⟩

/-! ## Torus truncation through finite columns -/

variable [FiniteDimensional ℝ E]

def beam (f : T → E) (k : Λ 4) : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj k) ∘ₗ (analyze.restrictScalars ℝ) ∘ₗ LinearMap.pi fun x =>
      (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (f x))).toLinearMap)

theorem beam_apply (f : T → E) (k) (L) :
    beam f k L = rayAnalyze L f k := rfl

theorem beam_bound {r : ℝ} (hf : TorBall (sob 0) f r) (k : Λ 4) : ‖beam f k‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hf.nonneg
  intro L
  rw [beam_apply, mul_comm]
  have := (hf.ray L).sqrt_le {k}
  simpa [sob_zero] using this

def trim (b : ℝ) : (T → E) →ₗ[ℝ] T → E :=
  Physical.lift (projOp (freqBall 4 b))

omit [FiniteDimensional ℝ E] in
theorem through [FiniteDimensional ℝ F] (B : (T → E) →ₗ[ℝ] F)
    (hb : ∀ ⦃f r⦄, H 0 f r → ‖B f‖ ≤ r) :
    ∃ (m : ℕ) (u : (T → E) →ₗ[ℝ] Fin m → ℝ) (l : (Fin m → ℝ) →ₗ[ℝ] T → E),
      ((H 0).op Gauge.ofNorm).mem u ∧ ∀ f, B (l (u f)) = B f := by
  let e := (Module.finBasis ℝ F).equivFun
  let L := e.toLinearMap.toContinuousLinearMap
  let u := e.toLinearMap ∘ₗ B
  obtain ⟨g, hg⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨l, hl⟩ := g.exists_extend
  refine ⟨_, u, l, ⟨‖L‖, norm_nonneg _, fun _ _ hf => L.le_opNorm_of_le (hb hf)⟩, fun f => ?_⟩
  apply e.injective
  have := DFunLike.congr_fun hg (u.rangeRestrict f)
  rw [← hl] at this
  exact congrArg Subtype.val this

theorem trim_factor (b : ℝ) :
    ∃ (m : ℕ) (u : (T → E) →ₗ[ℝ] Fin m → ℝ) (v : (Fin m → ℝ) →ₗ[ℝ] T → E),
      (∀ f, v (u f) = trim b f) ∧ ((H 0).op Gauge.ofNorm).mem u ∧
      (∀ a, TPer (v a)) ∧ (∀ a, ContDiff ℝ ∞ (v a)) := by
  let A := (freqBall 4 b) → (E →L[ℝ] ℝ) →L[ℝ] ℂ
  let B : (T → E) →ₗ[ℝ] A :=
    LinearMap.pi fun k => {
      toFun := fun f => beam f k
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [beam_apply]
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [beam_apply] }
  obtain ⟨m, u, l, hu, hl⟩ := through (F := A) B (fun _ _ hf => by
    refine (pi_norm_le_iff_of_nonneg (TorBall.nonneg hf)).mpr (fun k => ?_)
    exact beam_bound hf k)
  refine ⟨m, u, trim b ∘ₗ l, ?_, hu, fun a => (sends_freqBall (l a) b).per,
    fun a => smooth_trunc_freq (l a) _⟩
  intro f
  rw [LinearMap.comp_apply, trim]
  have h₁ := sends_freqBall (l (u f)) b
  have h₂ := sends_freqBall f b
  refine eq_of_ray h₁.per h₁.continuous h₂.per h₂.continuous (fun L => ?_)
  rw [h₁.ray, h₂.ray]
  classical
  funext k
  rw [projOp_apply, projOp_apply]
  split
  · rename_i hk
    exact DFunLike.congr_fun (congrFun (hl f) ⟨_, hk⟩) L
  · rfl

theorem trim_error {s b r : ℝ} (hb : 0 < b) (hf : TorBall (sob (s+1)) f r) :
    TorBall (sob s) (f - trim b f) (b⁻¹ * r) := by
  let U : Set (Λ 4) := freqBall 4 b
  apply ((Physical.sends_id hf.per hf.continuous).sub (sends_freqBall f b)).torBall hf
  have eq : LinearMap.id - projOp U = projOp Uᶜ := LinearMap.ext fun _ =>
    sub_eq_iff_eq_add'.mpr (projOp_add_compl _ _).symm
  rw [eq]
  refine bd_diagOp (by positivity) fun i => ?_
  rw [← div_eq_inv_mul, le_div_iff₀ hb, sob_add, Wt.mul_apply, sob_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((sob _).nonneg _)
  by_cases hi : i ∈ Uᶜ
  · rw [indicator_of_mem hi, norm_one, one_mul]
    exact (not_le.mp (mt mem_freqBall.mpr hi)).le.trans (norm_le_brk _)
  · rw [indicator_of_notMem hi, norm_zero, zero_mul]
    exact brk_nonneg _

/-! ## Screen -/

omit [FiniteDimensional ℝ E] in
theorem finite_synthesis {m : ℕ} {v : (Fin m → ℝ) →ₗ[ℝ] T → E}
    (hp : ∀ a, TPer (v a)) (hc : ∀ a, ContDiff ℝ ∞ (v a)) (s : ℝ) :
    (Gauge.ofNorm.op (H s)).mem v := by
  choose C hC using fun i => tor_mem_smooth (hp (Pi.single i 1)) (hc _) s
  have hn (i) := TorBall.nonneg (hC i)
  refine ⟨_, Finset.sum_nonneg (s := .univ) (fun i _ => hn i), fun a r ha => ?_⟩
  rw [← Finset.univ_sum_single a, map_sum, Finset.sum_mul]
  refine TorBall.sum fun i _ => ?_
  have hu := TorBall.smul (hC i) (a i)
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, mul_comm] at hu
  exact hu.mono (mul_le_mul_of_nonneg_left ((norm_le_pi_norm a i).trans ha) (hn i))

theorem patch_local (h : Mask η) : ∃ N : ℤ, ∀ i x, x ∈ band (shift i) (shift (i+1)) →
    ∀ j ∈ patchAt η x, j ∈ Icc (i-N) (i+N) := by
  obtain ⟨a, b, hb⟩ := h.annular.band
  obtain ⟨N, hN⟩ := ((finite_shift_band (-b) (shift 1 - a)).image abs).bddAbove
  refine ⟨N, fun i x hx j hj => ?_⟩
  have hs := tile_shift_bound hx (hb (subset_closure ((mem_patchAt h.annular).mp hj)))
  have : |j-i| ≤ N := hN (mem_image_of_mem _ (by
    rw [shift_add] at hs
    simp only [mem_ofPred, sub_eq_add_neg, shift_add, shift_neg]
    constructor <;> linarith [hs.1, hs.2]))
  rw [abs_le] at this
  exact ⟨by omega, by omega⟩

variable [DilationAPI]

theorem screen_of_mask {L : (T → E) →ₗ[ℝ] T → E} (hL : ∀ s, ((H s).op (H 0)).mem L)
    (he : Mask η) (hc : Cap α η) (b : ℝ) :
    ∃ d : Screen E, d.Good α ∧ d.filter = install spotIn η (trim b ∘ₗ L) := by
  obtain ⟨m, u, v, hv, ⟨A, hA⟩, hp, hsm⟩ := trim_factor (E := E) b
  refine ⟨{
    m := m
    read := LinearMap.pi (fun j => u ∘ₗ L ∘ₗ spot j)
    write := patchSum η ∘ₗ LinearMap.pi (fun j => v ∘ₗ LinearMap.proj j)
  }, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i f => funext fun j => congrArg (fun x => u (L x)) (spot_recenter _ _ _)
    · exact fun i a => (recenter_patchSum he.annular i (fun j => v (a j))).symm
    · intro s
      obtain ⟨B, hB⟩ := hL s
      have hab := mul_nonneg hA.1 hB.1
      refine ⟨_, hab, fun f r hf => ⟨mul_nonneg hab (LocBall.nonneg hf), fun j => ?_⟩⟩
      rw [mul_assoc]
      exact hA.2 (hB.2 (LocBall.bound hf j))
    · intro k
      obtain ⟨B, hB⟩ := finite_synthesis hp hsm (k+3)
      obtain ⟨C, hc, hC⟩ := patchSum_loc_bound (E := E) he (k+3)
      obtain ⟨D, hd, hD⟩ := loc_cd_bound (E := E) (n := 4) (k := k) (s := k+3)
        (by gcongr; norm_num)
      refine ⟨_, mul_nonneg (mul_nonneg hd.le hc.le) hB.1, fun a r ha => ?_⟩
      rw [mul_assoc, mul_assoc]
      exact hD (hC (fun j => hB.2 (ha.2 j)))
    · exact fun a => isCd_patchSum he.annular he.isCd (fun j => hsm (a j))
    · exact fun a => patchSum_cap _ (fun _ y hy _ hn => hy (hc y hn))
    · obtain ⟨N, hN⟩ := patch_local he
      refine ⟨N, fun i a a' heq x hx => ?_⟩
      change patchSum η (fun j => v (a j)) x = patchSum η (fun j => v (a' j)) x
      rw [patchSum_apply, patchSum_apply]
      exact Finset.sum_congr rfl fun j hj => by rw [heq (hN _ _ hx _ hj)]
    · intro f j hz
      change u (L (spot j f)) = 0
      rw [hz, map_zero, map_zero]
  · exact LinearMap.ext fun _ => congrArg (patchSum η) (funext fun _ => hv _)

theorem screen [Tube.API] (ha : α = -1 ∨ α ∈ Ioo 0 1) (levels : Finset ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ d : Screen E, d.Good α ∧
      ∀ s ∈ levels, ∀ ⦃f : T → E⦄ ⦃r⦄, Cap α f → ℋ s f r →
        ℋ s (d.filter f) (C * r) ∧ ℋ (s-1) (f - d.filter f) (ε * r) := by
  obtain ⟨S, h⟩ := shot (E := E) ha
  let L R := install spotIn spotOut (S R)
  choose A hA hbound using fun s => h.buffer.bound s s le_rfl
  simp only [sub_self, Real.rpow_zero, mul_one] at hbound
  obtain ⟨C, hC⟩ := (levels.finite_toSet.image A).bddAbove
  refine ⟨max C 1 + 1, by positivity, fun ε hε => ?_⟩
  have hR : ∀ᶠ R in atTop, ∀ s ∈ levels,
      (ℋ s).op (ℋ (s-1)) (fun f => f - L R f) (ε/2) := by
    refine (eventually_all_finset levels).mpr fun s _ => ?_
    obtain ⟨D, -, hD⟩ := h.buffer.err s (s-1) (by linarith) (by linarith)
    simp only [show s-1-s = -1 by ring, Real.rpow_neg_one] at hD
    filter_upwards [eventually_ge_atTop 1, (tendsto_inv_atTop_zero.const_mul D).eventually
      (ge_mem_nhds (show D * 0 < ε/2 by rw [mul_zero]; positivity))] with R hr hd
    exact ((loc_valid _).op (loc_valid _)).mono (hD R hr) hd
  obtain ⟨R, hR, hr⟩ := (hR.and (eventually_ge_atTop 1)).exists
  obtain ⟨η, he, hc, heq⟩ := h.mask R
  let δ := min (ε/2) 1
  have hb : ∀ᶠ b in atTop, ∀ s ∈ levels,
      (ℋ s).op (ℋ s) (install spotIn η (S R - trim b ∘ₗ S R)) δ := by
    refine (eventually_all_finset levels).mpr fun s _ => ?_
    obtain ⟨D, hD⟩ := h.smooth s (s+1) R
    obtain ⟨J, -, hJ⟩ := install_bound (E := E) (F := E) mask_spotIn he s s
    filter_upwards [eventually_gt_atTop 0,
      ((tendsto_inv_atTop_zero.mul_const D).const_mul J).eventually
        (ge_mem_nhds (show J * (0 * D) < δ by rw [zero_mul, mul_zero]; unfold δ; positivity))]
      with b hb hsmall
    refine ((loc_valid _).op (loc_valid _)).mono (hJ _ ⟨?_, ?_⟩) hsmall
    · exact mul_nonneg (by positivity) hD.1
    · intro v r hv
      rw [mul_assoc]
      exact trim_error hb (hD.2 hv)
  obtain ⟨b, hb⟩ := hb.exists
  obtain ⟨d, hd, eq⟩ := screen_of_mask (fun s => h.smooth s 0 R) he hc b
  refine ⟨d, hd, fun s hs f r hf' hf => ?_⟩
  have ht : LocBall (sob s) (L R f - d.filter f) (δ * r) := by
    unfold L
    rw [eq, ← heq (LocBall.isCd hf) hf', install_apply, install_apply, ← map_sub]
    exact (hb s hs).2 hf
  have hr' := LocBall.nonneg hf
  constructor
  · have hL : LocBall (sob s) (L R f) (A s * r) := (hbound s R hr).2 hf
    have := hL.sub ht
    rw [sub_sub_cancel, ← add_mul] at this
    exact this.mono (mul_le_mul_of_nonneg_right (add_le_add
      ((hC (mem_image_of_mem A hs)).trans (le_max_left ..)) (min_le_right ..)) hr')
  · have hL : LocBall (sob (s-1)) (f - L R f) (ε/2 * r) := (hR s hs).2 hf
    have := hL.add (ht.of_le (by linarith))
    rw [sub_add_sub_cancel, ← add_mul] at this
    exact this.mono (mul_le_mul_of_nonneg_right
      (by linarith [show δ ≤ ε/2 from min_le_left ..]) hr')

end Render.Cap
end

public section

namespace Assembly.Main

open SmoothBranching SmoothBranching.Render

scoped instance [Cyl.DilationAPI] [Tube.API] : Cap.HighAPI where
  pipe := Cap.pipe
  buffer E _ _ _ _ ha := by
    obtain ⟨_, h⟩ := Cap.shot (E := E) (.inr ha)
    exact ⟨_, h.buffer⟩
  screen _ _ _ _ := Cap.screen

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
