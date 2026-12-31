module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Centering the fill

For a `Backdrop` satisfying the model hypotheses we change the compact
fill to normal coordinates near zero; away from there we cut the change
smoothly to identity. We verify here:

* `N` is a small gauge with additional control on its linear part.
* The new fill is `Lined`: it satisfies the centered and one-background
  conditions for alignment (also on reversing).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow

open Canvas Launch Ultra _root_.Set _root_.Filter
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

/-! ## Centered metrics -/

theorem continuous_time : Continuous (fun p : V 4 => p 0) :=
  continuous_apply _

@[simp] theorem chi_zero : χ 0 = 0 := by simp [χ]

theorem near_box {p : V 4} {r : ℝ} (hc : χ p < r) (ht : |p 0| < r) :
    ∀ᶠ q in 𝓝 p, q ∈ box r := by
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hc),
    continuous_time.abs.continuousAt.eventually (gt_mem_nhds ht)]
    with _ c t using ⟨c.le, t.le⟩

theorem deriv_smul_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → ℝ} {v : E → F} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hu' : fderiv ℝ u x = 0) (hv' : fderiv ℝ v x = 0) :
    fderiv ℝ (fun z => u z • v z) x = 0 := by
  rw [fderiv_fun_smul hu hv, hu', hv', smul_zero, zero_add]
  ext
  simp

section
variable [Request] [Design] [Moment]

theorem central_zero : ∀ᶠ q in 𝓝 (0 : V 4), q ∈ central := by
  have hr := r0_pos
  have hs : 0 < 10^6 * r0 := by positivity
  filter_upwards [near_box (r := 10^6 * r0) (by simpa using hs) (by simpa using hs)]
    with _ h using ⟨h.2,h.1⟩

variable [NormalAPI] [Canvas.API] {g : V 4 → Mat 4 4} {b : V 4 → ℝ}

/-- To check centering, it is enough to give the radial identity
and properties of the scalar, without computing the metric jet at zero. -/
theorem centered_intro (hg : Basic 1 ∞ g 0) (hb : b 0 = 1) (hd : fderiv ℝ b 0 = 0)
    (hall : ∀ p ∈ central, 0 < b p ∧ ContDiffAt ℝ ∞ b p ∧
      phys 1 g p *ᵥ p = b p • (eta 4 *ᵥ p)) :
    Centered (phys 1 g) b := by
  obtain ⟨hpos,hc,_⟩ := hall 0 central_zero.self_of_nhds
  have hp : χ 0 < π / 2 := by rw [chi_zero]; exact zero_lt_one.trans one_lt_wall
  have hg' := (Canvas.API.phys_regular hg ((one_mul _).trans_lt hp)).1
  let u (p : V 4) := (b p)⁻¹ • phys 1 g p
  have hu : ContDiffAt ℝ ∞ u 0 := (hc.inv hpos.ne').smul hg'
  have hs : ∀ᶠ p in 𝓝 (0 : V 4), (u p).IsSymm := by
    filter_upwards [hg.near_sliced] with _ hp using (hp.isSymm.smul _).smul _
  have hrad : ∀ᶠ p in 𝓝 (0 : V 4), u p *ᵥ p = eta 4 *ᵥ p := by
    filter_upwards [central_zero] with p hp
    obtain ⟨h,_,he⟩ := hall _ hp
    dsimp only [u]
    rw [Matrix.smul_mulVec, he, inv_smul_smul₀ h.ne']
  have dhu := hu.differentiableAt (by simp)
  obtain ⟨hu0,hdu⟩ := NormalAPI.gauss_center dhu hs hrad
  have he : phys 1 g =ᶠ[𝓝 0] fun p => b p • u p := by
    filter_upwards [central_zero] with _ hp using (smul_inv_smul₀ (hall _ hp).1.ne' _).symm
  refine ⟨?_, ?_, fun p h => (hall p h).1, fun p h => (hall p h).2.1,
    hb, hd, fun p h => (hall p h).2.2⟩
  · simp only [he.self_of_nhds, hb, one_smul, hu0]
  · rw [he.fderiv_eq]
    exact deriv_smul_zero (hc.differentiableAt (by simp)) dhu hd hdu

end

theorem deriv_comp_zero {v : V 4 → ℝ} {u : V 4 → V 4}
    (hv : ContDiffAt ℝ ∞ v 0) (hd : fderiv ℝ v 0 = 0)
    (hu : ContDiffAt ℝ ∞ u 0) (h0 : u 0 = 0) :
    fderiv ℝ (v ∘ u) 0 = 0 := by
  have hv' : DifferentiableAt ℝ v (u 0) := by rw [h0]; exact hv.differentiableAt (by simp)
  rw [fderiv_comp 0 hv' (hu.differentiableAt (by simp)), h0, hd]
  exact ContinuousLinearMap.zero_comp _

@[simp] theorem skin_zero : skin 0 = 1 := by simp [skin, factor]

theorem skin_deriv_zero : fderiv ℝ skin 0 = 0 := by
  have e : (fun p => skin (-p)) = skin := by funext p; simp [skin, factor, sp_neg]
  have h : fderiv ℝ skin 0 = -(fderiv ℝ skin 0) := by
    calc
      _ = fderiv ℝ (fun p => skin (-p)) 0 := by rw [e]
      _ = _ := by simpa using (fderiv_comp_smul (f := skin) (-1 : ℝ) (x := 0))
  ext x
  have hx : fderiv ℝ skin 0 x = -(fderiv ℝ skin 0 x) := DFunLike.congr_fun h x
  exact self_eq_neg.mp hx

/-! ## Field properties under gauge change -/

def defect (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  Coord.ricci (phys 1 g) p + (3 : ℝ) • phys 1 g p

theorem near_basic {g : V 4 → Mat 4 4} {p : V 4}
    (hg : Basic 1 ∞ g p) (h : χ p < π / 2) :
    ∀ᶠ q in 𝓝 p, Basic 1 ∞ g q := by
  filter_upwards [hg.near_cd.eventually_nhds, hg.near_sliced.eventually_nhds,
    continuous_chi.continuousAt.eventually (gt_mem_nhds h)] with q hc hs hq
  exact ⟨hg.pos, hg.low, hg.high, (one_mul _).trans_le hq.le, hc, hs⟩

theorem defect_act [Gauge.API] {e : Gauge} {g : V 4 → Mat 4 4} {p : V 4}
    (he : ∀ᶠ q in 𝓝 p, e.Good q) (hp : χ p < π / 2)
    (hg : Basic 1 ∞ g (e.map p)) :
    defect (e.act g) =ᶠ[𝓝 p] Coord.pullback e.map (defect g) := by
  have h := he.self_of_nhds
  filter_upwards [he.eventually_nhds, continuous_chi.continuousAt.eventually (gt_mem_nhds hp),
    h.cd_map.continuousAt.eventually (near_basic hg (h.interior_iff.mp hp))]
    with q he hq hg
  rw [defect, Gauge.API.ricci_act he hq hg, Gauge.API.phys_act he.self_of_nhds]
  simp only [Coord.pullback, defect, add_pull, smul_pull]

theorem basic_act_of_close [Gauge.API] [EmptyAPI] {e : Hy Gauge} {g : Hy (V 4 → Mat 4 4)}
    {x : Hy (V 4)} {A : Hy ℝ} (he : Ev (e.Good x))
    (hg : Ev (Basic 1 ∞ g (e.map x)))
    (hc : AllJetAt .base A (e.act g - emptyMetric) x) (ha : A ≺ 1) :
    Ev (Basic 1 ∞ (e.act g) x) := by
  have hd := (Patch.of_jet hc (.refl _)).faint ha
  have hs : Ev (Sliced (e.act g x)) :=
    sliced_close (he.mono fun h => h.source) hd.val
      (hg.mono fun h => (h.sliced.isSymm.pull _).smul _)
  exact filter_all _ => Gauge.API.basic_act ¡he ¡hg ¡hs

/-! ## Fill specifications -/

section
variable [Request] [Design] [Scene]

structure Lined (f : Hy (V 4 → Mat 4 4)) (b : Hy (V 4 → ℝ)) : Prop where
  basic {x : Hy (V 4)} : Ev (x ∈ Canvas.tube 0.2) → Ev (Basic 1 ∞ f x)
  close {x : Hy (V 4)} : Ev (x ∈ Canvas.tube 0.2) →
    AllJetAt .base (M ^ (0.4 : ℝ)) (f - emptyMetric) x
  centered : Ev (Centered (phys 1 f) b)
  cost {x : Hy (V 4)} : Ev (x ∈ central) → AllJetAt .base 1 b x
  residual {x : Hy (V 4)} : Ev (x ∈ central) → AllJetAt bh m (defect f) x

variable {x : Hy (V 4)} {a : ℝ}

theorem central_radius (hx : Ev (x ∈ central)) (ha : 0 < a := by norm_num) :
    Ev (χ x ≤ a) := by
  have h : Ev (χ x ≤ 10^6 * r0) := hx.mono fun h => h.2
  ugrow [ha, h, r0_tiny]

theorem central_short (hx : Ev (x ∈ central)) : Ev (x ∈ short) := by
  have h : Ev (χ x ≤ 1) := central_radius hx
  exact ev_and.mpr ⟨hx.mono (fun h => h.1), wall_of h⟩

theorem short_time (hx : Ev (x ∈ short)) (ha : 0 < a := by norm_num) :
    Ev (|x 0| ≤ a) := by
  have h : Ev (|x 0| ≤ 10^6 * r0) := hx.mono fun h => h.1
  ugrow [ha, h, r0_tiny]

theorem short_tube (hx : Ev (x ∈ short)) (ha : 0 < a := by norm_num) :
    Ev (x ∈ Canvas.tube a) :=
  tube_bounds.mpr ⟨hx.mono (fun h => h.2), short_time hx ha⟩

theorem central_time (hx : Ev (x ∈ central)) (ha : 0 < a := by norm_num) :
    Ev (|x 0| ≤ a) := short_time (central_short hx) ha

theorem central_tube (hx : Ev (x ∈ central)) (ha : 0 < a := by norm_num) :
    Ev (x ∈ Canvas.tube a) := short_tube (central_short hx) ha

theorem central_interior (hx : Ev (x ∈ central)) : Ev (χ x < π / 2) :=
  looser (central_radius (a := 1) hx) one_lt_wall

theorem central_origin : Ev ((0 : V 4) ∈ central) :=
  .of_forall central_zero.self_of_nhds

theorem rate_small : M ^ (0.4 : ℝ) ≺ 1 := by ugrow [M_tiny, ev_M_pos]

namespace Lined

variable [EmptyAPI] {f : Hy (V 4 → Mat 4 4)} {b : Hy (V 4 → ℝ)}

theorem patch (h : Lined f b) (hx : Ev (x ∈ Canvas.tube 0.2))
    {L : Hy ℝ} (hL : L ≲ 1) : Patch .base x L 1 f := by
  have hd := Patch.of_jet (h.close hx) (Budget.base.of_bound hL)
  have he := patch_empty (chi_bound_of_le (tube_bounds.mp hx).1) hL
  exact (hd.mono (B := 1) (by ugrow [rate_small])).of_sub he

theorem eta_bound [Canvas.API] (h : Lined f b)
    (hx : Ev (χ x ≤ 1)) (ht : Ev (|x 0| ≤ 0.2)) (hcone : ‖x‖ ≲ χ x) :
    Patch bh x (χ x) (χ x) (phys 1 f - fun _ => eta 4) := by
  refine phys_eta 0 hx (.of_forall rfl) ?_ ?_ ?_
  · simpa only [sub_zero] using bh.of_bound hcone
  · have e : Ev (‖f 0 - eta 4‖ = 0) := h.centered.mono fun h => by
      rw [← phys_axis (p := 0) rfl f, h.base, sub_self, norm_zero]
    ugrow [e]
  · intro z hz
    exact (h.patch (tube_chord hz ((wall_of hx).and ht)
      (central_tube central_origin)) (.refl _)).weaken bh

end Lined
end

/-! ## Time reversal -/

def reversal : Gauge := ⟨timeFlip, fun _ => 1⟩

theorem reversal_act [Canvas.API] (g : V 4 → Mat 4 4) :
    reversal.act g = rev g := by
  funext p
  simp only [Gauge.act, reversal, Coord.pullback, Canvas.API.jacmat_timeFlip, rev, one_pow, one_smul]

theorem eta_squared : eta 4 * eta 4 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  exact timeFlip_timeFlip _

theorem reversal_good [Canvas.API] {p : V 4} (hp : χ p ≤ π / 2) : reversal.Good p := by
  refine ⟨hp, ?_, .of_forall fun _ => Canvas.API.smooth_timeFlip.contDiffAt,
    .of_forall fun _ => contDiffAt_const, ?_, zero_lt_one, ?_⟩
  · simpa only [reversal, sp_timeFlip]
  · simp only [reversal, Canvas.API.jacmat_timeFlip]
    have h := congrArg Matrix.det eta_squared
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  · simp only [reversal, factor, sp_timeFlip, one_mul]

theorem defect_rev [Canvas.API] [Gauge.API] {p : V 4} {f : V 4 → Mat 4 4}
    (hp : χ p < π / 2) (hf : Basic 1 ∞ f (timeFlip p)) :
    defect (rev f) =ᶠ[𝓝 p] rev (defect f) := by
  rw [← reversal_act]
  refine (defect_act (e := reversal) ?_ hp hf).trans (.of_forall fun q => ?_)
  · filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hp)]
      with _ h using reversal_good h.le
  · simp only [reversal, Coord.pullback, Canvas.API.jacmat_timeFlip, rev]

theorem tube_flip {x : Hy (V 4)} {a : ℝ} (hx : Ev (x ∈ Canvas.tube a)) :
    Ev (timeFlip x ∈ Canvas.tube a) := by
  rw [tube_bounds] at *
  simpa only [chi_flip, timeFlip_coord, abs_neg]

section
variable [Request] [Design]

theorem central_flip_mem [Moment] {p : V 4} (hp : p ∈ central) : timeFlip p ∈ central := by
  simpa only [central, mem_ofPred, sp_timeFlip, timeFlip_coord, abs_neg] using hp

theorem centered_flip [NormalAPI] [Canvas.API] [Moment]
    {f : V 4 → Mat 4 4} {b : V 4 → ℝ} (h : Centered (phys 1 f) b)
    (hg : Basic 1 ∞ (rev f) 0) :
    Centered (phys 1 (rev f)) (b ∘ timeFlip) := by
  refine centered_intro hg ?_ (deriv_comp_zero (h.smooth 0 central_zero.self_of_nhds)
    h.deriv_b Canvas.API.smooth_timeFlip.contDiffAt timeFlip_zero) ?_
  · rw [Function.comp_apply, timeFlip_zero, h.base_b]
  · intro p hp
    have h' := central_flip_mem hp
    refine ⟨h.positive _ h', (h.smooth _ h').comp _ Canvas.API.smooth_timeFlip.contDiffAt, ?_⟩
    rw [phys_rev, rev, pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (eta 4)ᵀ *ᵥ (phys 1 f (timeFlip p) *ᵥ timeFlip p) = _
    rw [h.normal _ h', (isSymm_eta 4).eq, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, eta_squared, Matrix.one_mulVec]
    rfl

variable [Scene]

theorem central_flip {x : Hy (V 4)} (hx : Ev (x ∈ central)) : Ev (timeFlip x ∈ central) :=
  hx.mono fun h => central_flip_mem h

theorem short_flip {x : Hy (V 4)} (hx : Ev (x ∈ short)) : Ev (timeFlip x ∈ short) := by
  simpa only [short, mem_ofPred, sp_timeFlip, timeFlip_coord, abs_neg] using hx

protected theorem Lined.rev [NormalAPI] [Canvas.API] [EmptyAPI] [Gauge.API]
    {f : Hy (V 4 → Mat 4 4)} {b : Hy (V 4 → ℝ)} (h : Lined f b) :
    Lined (rev f) (b ∘ timeFlip) := by
  have hc (x : Hy (V 4)) (hx : Ev (x ∈ Canvas.tube 0.2)) :
      AllJetAt .base (M ^ (0.4 : ℝ)) (rev f - emptyMetric) x := by
    simpa only [rev_sub, EmptyAPI.rev_emptyMetric] using jet_rev (h.close (tube_flip hx))
  have hb (x : Hy (V 4)) (hx : Ev (x ∈ Canvas.tube 0.2)) : Ev (Basic 1 ∞ (rev f) x) := by
    simp only [← reversal_act]
    refine basic_act_of_close (hx.mono fun h => reversal_good h.1)
      (h.basic (tube_flip hx)) ?_ rate_small
    simpa only [reversal_act] using hc x hx
  refine ⟨hb _, hc _, ?_, fun hx => ?_, fun hx => ?_⟩
  · exact filter_all _ => centered_flip ¡(h.centered) ¡(hb 0 (central_tube central_origin))
  · exact (Patch.of_jet (h.cost (central_flip hx)) (.refl _)).flip.one_jet
  · refine (jet_rev (h.residual (central_flip hx))).congr ?_
    exact filter_all _ => defect_rev ¡(central_interior hx)
      ¡(h.basic (tube_flip (central_tube hx)))

end

/-! ## Compact cutoff of the normal map -/

section

def nswitch (p : V 4) : ℝ := 400 * (p 0 ^ 2 + χ p ^ 2)

theorem smooth_nswitch : ContDiff ℝ ∞ nswitch :=
  contDiff_const.mul (((show ContDiff ℝ ∞ (fun p : V 4 => p 0) from by fun_prop).pow 2).add
    (contDiff_sq_rad.comp contDiff_sp))

variable [BlendAPI] {p : V 4}

theorem smooth_nbump : ContDiff ℝ ∞ nbump :=
  contDiff_const.sub (BlendAPI.switch.smooth.comp smooth_nswitch)

theorem nmap_normal (d : Backdrop) (hc : χ p ≤ 0.01) (ht : |p 0| ≤ 0.01) :
    nmap d =ᶠ[𝓝 p] normal d.fill := by
  have h : nswitch p < 1/10 := by
    unfold nswitch
    linarith only [pow_le_pow_left₀ (rad_nonneg _) hc 2,
      sq_le_sq.mpr (ht.trans (le_abs_self _))]
  filter_upwards [smooth_nswitch.continuous.continuousAt.eventually (gt_mem_nhds h)]
    with q hq
  have he : nbump q = 1 := by
    change 1 - switchFn (nswitch q) = 1
    rw [BlendAPI.switch.low _ hq.le, sub_zero]
  rw [nmap, he, one_smul, add_sub_cancel]

theorem nmap_zero (d : Backdrop) :
    nmap d =ᶠ[𝓝 0] normal d.fill :=
  nmap_normal d (by norm_num) (by norm_num)

theorem nmap_far (d : Backdrop) (hp : 0.04 ≤ χ p ∨ 0.04 ≤ |p 0|) :
    nmap d =ᶠ[𝓝 p] id := by
  have h : 4/10 < nswitch p := by
    unfold nswitch
    have h0 : 0 ≤ (0.04 : ℝ) := by norm_num
    rcases hp with h | h
    · linarith only [pow_le_pow_left₀ h0 h 2, sq_nonneg (p 0)]
    · have ht := pow_le_pow_left₀ h0 h 2
      rw [sq_abs] at ht
      linarith only [ht, sq_nonneg (χ p)]
  filter_upwards [smooth_nswitch.continuous.continuousAt.eventually (lt_mem_nhds h)]
    with q hq
  have he : nbump q = 0 := sub_eq_zero.mpr (BlendAPI.switch.high _ hq.le).symm
  rw [nmap, he, zero_smul, add_zero, id_eq]

theorem nmap_far_box (d : Backdrop) (hp : p ∉ box 0.1) :
    nmap d =ᶠ[𝓝 p] id := by
  apply nmap_far
  contrapose! hp
  exact ⟨hp.1.le.trans (by norm_num), hp.2.le.trans (by norm_num)⟩

theorem smooth_nmap {d : Backdrop} (hn : NormalSpec 0.2 0.1 d.fill) :
    ContDiff ℝ ∞ (nmap d) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ box 0.1
  · exact contDiffAt_id.add (smooth_nbump.contDiffAt.smul ((hn.smooth _ hp).sub contDiffAt_id))
  · exact contDiffAt_id.congr_of_eventuallyEq (nmap_far_box d hp)

end

/-- New fill in the `N` gauge. -/
abbrev filled (d : Backdrop) : V 4 → Mat 4 4 :=
  (inside (nmap d)).act d.fill

abbrev shape (d : Backdrop) : V 4 → ℝ := skin ∘ nmap d

theorem smooth_dist {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : E} {x : Hy E}
    (hf : ContDiffAt ℝ ∞ f p) (hx : Near (𝓝 p) x) :
    ‖f x - f p‖ ≲ ‖x - p‖ := by
  obtain ⟨K,s,hs,h⟩ := ContDiffAt.exists_lipschitzOnWith (hf.of_le (by simp))
  have hl : Ev (‖f x - f p‖ ≤ K * ‖x - p‖) := by
    filter_upwards [hx.ev hs] with i hi
    simpa only [dist_eq_norm] using h.dist_le_mul _ hi _ (mem_of_mem_nhds hs)
  ugrow [hl]

variable [Request] [Design]

/-- Cost of the normal gauge change, through all derivatives. -/
abbrev feeN [Moment] : ℝ := M ^ (0.41 : ℝ)

variable [Scene] {x : Hy (V 4)}

theorem feeN_tiny : feeN ≺ 1 := by unfold feeN; ugrow [M_tiny, ev_M_pos]

theorem feeN_tiny_base : feeN ≺[.base] 1 := by ugrow [feeN_tiny]

theorem feeN_upper : feeN ≲ M ^ (0.4 : ℝ) := by unfold feeN; ugrow [M_tiny, ev_M_pos]

abbrev Model (δ : ℝ) (d : Hy Backdrop) := Backdrop.IsModel δ 0.42 d

namespace Model

variable {δ : ℝ} {d : Hy Backdrop} (H : Model δ d)
include H

theorem mass_bdd : d.mass ≲ 1 := by ugrow [H.mass]

theorem orig_close (hx : Ev (x ∈ Canvas.tube 0.5)) :
    AllJetAt .base feeN (d.fill - emptyMetric) x :=
  (H.fill_close hx).mono (by unfold feeN; ugrow [M_tiny, ev_M_pos])

theorem orig_basic (hx : Ev (x ∈ Canvas.tube 0.5)) :
    Ev (Basic 1 ∞ d.fill x) :=
  filter_all _ => (¡(H.fill_basic)) _ ¡hx

theorem orig_patch [EmptyAPI] (hx : Ev (x ∈ Canvas.tube 0.5)) {L : Hy ℝ}
    (hL : L ≲ 1) : Patch .base x L 1 d.fill := by
  have hd := Patch.of_jet (H.orig_close hx) (Budget.base.of_bound hL)
  have he := patch_empty (chi_bound_of_le (tube_bounds.mp hx).1) hL
  exact (hd.mono (B := 1) (by ugrow [feeN_tiny])).of_sub he

theorem input : NormalInput 0.2 .base feeN d.fill := by
  have ht (p : Hy (V 4)) (hp : Ev (p ∈ box 0.2)) : Ev (p ∈ Canvas.tube 0.5) :=
    (wall_of (a := 0.2) (hp.mono fun h => h.1)).and
      (weaker (a := 0.2) (hp.mono fun h => h.2))
  refine ⟨by norm_num, by norm_num, ?_, feeN_tiny_base, fun p hp => H.orig_close (ht p hp)⟩
  exact ev_forall.mpr fun p => ev_imp.mpr fun hp =>
    (H.orig_basic (ht p hp)).mono fun h => ⟨h.cd, h.sliced.isSymm⟩

variable [NormalAPI]

theorem spec : Ev (NormalSpec 0.2 0.1 d.fill) :=
  NormalAPI.exact_spec H.input (by norm_num)

variable [BlendAPI]

theorem n_zero : Ev (nmap d 0 = 0) :=
  H.spec.mono fun h => (nmap_zero d).self_of_nhds.trans h.center

theorem n_smooth : Ev (ContDiff ℝ ∞ (nmap d)) := H.spec.mono fun h => smooth_nmap h

theorem n_patch (x : Hy (V 4)) : Patch .base x 1 feeN (nmap d - id) := by
  by_cases hx : Ev (x ∈ box 0.1)
  · have hb : ‖x‖ ≲ 1 := by
      have hc : Ev (χ x ≤ 0.1) := hx.mono fun h => h.1
      have ht : Ev (|x 0| ≤ 0.1) := hx.mono fun h => h.2
      exact point_bound₀ (chi_bound_of_le hc) (by ugrow [ht])
    obtain ⟨_,hx'⟩ := exists_near hb
    have hbump : Patch .base x 1 1 nbump :=
      .of_jet (.of_near smooth_nbump.contDiffAt hx') (.refl _)
    have hn := Patch.of_jet (NormalAPI.small H.input (by norm_num) hx) (.refl _)
    refine ((hbump.smul hn).mono (B := feeN) (by ugrow [])).eq (.of_forall fun _ => ?_)
    simp only [Pi.sub_apply, nmap, id_eq, add_sub_cancel_left]
  · refine Patch.zero.congr ?_
    filter_upwards [ev_not.mpr hx] with i hi
    filter_upwards [nmap_far_box d hi] with q hq
    rw [Pi.sub_apply, hq, sub_self]

theorem n_reg (x : Hy (V 4)) : PatchMap x 1 (nmap d) :=
  .of_shift (.of_forall one_ne_zero) (.refl _) ((H.n_patch x).mono (by ugrow [feeN_tiny]))

theorem n_tiny (x : Hy (V 4)) : ‖nmap d x - x‖ ≺ 1 :=
  ((H.n_patch x).faint feeN_tiny).val

/-- The linear part is especially small. -/
theorem n_linear : ‖fderiv ℝ (nmap d - id) 0‖ ≲[bh] m := by
  have hx : Near (𝓝 (eta 4)) (d.fill 0) := by
    have hd := H.orig_close (central_tube central_origin)
    have hp := (Patch.of_jet hd (.refl _)).faint feeN_tiny
    exact hp.near (by rw [emptyMetric_zero]; exact .const _)
  let v := matCL 4 4 ∘ frame
  have hv : ContDiffAt ℝ ∞ v (eta 4) :=
    (matCL 4 4).contDiff.contDiffAt.comp _ NormalAPI.frame_ok.smooth.self_of_nhds
  have hb := (bh.of_bound (smooth_dist hv hx)).trans H.fill_center
  have he : Ev (‖fderiv ℝ (nmap d - id) 0‖ = ‖v (d.fill 0) - v (eta 4)‖) := by
    filter_upwards [H.spec, H.n_smooth] with i hs hn
    simp only [v, Function.comp_apply, ← hs.jac_center, NormalAPI.frame_ok.center]
    rw [fderiv_sub (hn.contDiffAt.differentiableAt (by simp)) differentiableAt_id,
      (nmap_zero d).fderiv_eq, matCL_jacmat, matCL_one, fderiv_id]
  ugrow [he, hb]

theorem n_shift_zero : Ev ((nmap d - id : V 4 → V 4) 0 = 0) :=
  H.n_zero.mono fun h => by rw [Pi.sub_apply, h, id_eq, sub_self]

theorem n_radial (hc : χ x ≲ 1) (hx : ‖x‖ ≲ χ x) :
    Patch .base x (χ x) (feeN * χ x) (nmap d - id) := by
  refine (Patch.centered_at 0 (fun z _ => (H.n_patch z).one_jet)
    (Budget.base.of_bound hc) ?_).eq ?_
  · simpa only [sub_zero] using Budget.base.of_bound hx
  · exact H.n_shift_zero.mono fun h _ => by rw [h, sub_zero]

theorem n_second {B : Hy ℝ} (hc : χ x ≲ 1) (hx : ‖x‖ ≲ χ x)
    (ha : feeN * χ x ≲[bh] B) (hm : m ≲[bh] B) :
    Patch bh x (χ x) (B * χ x) (nmap d - id) :=
  Patch.second (fun z => ((H.n_patch z).weaken bh).one_jet)
    H.n_shift_zero (H.n_linear.trans hm) ha (bh.of_bound hx) (bh.of_bound hc)

/-! ### The small gauge -/

theorem n_radius {a b : ℝ} (hx : Ev (χ x ≤ a)) (h : a < b := by norm_num) :
    Ev (χ (nmap d x) ≤ b) :=
  closed (Nearby.widen (by ugrow [H.n_tiny x, chi_diff (nmap d x) x]) hx h)

theorem n_time {a b : ℝ} (hx : Ev (|x 0| ≤ a)) (h : a < b := by norm_num) :
    Ev (|nmap d x 0| ≤ b) := by
  have hd : nmap d x 0 - x 0 ≺ 1 := by ugrow [H.n_tiny x, time_diff (nmap d x) x]
  have h' : Ev (|nmap d x 0 - x 0| ≤ b - a) := by ugrow [hd, sub_pos.mpr h]
  filter_upwards [hx, h'] with _ hx h'
  apply (sub_le_sub_iff_right a).mp
  exact ((sub_le_sub_left hx _).trans (abs_sub_abs_le_abs_sub ..)).trans h'

omit H [Request] [Design] [Scene] [NormalAPI] in
theorem n_far (d : Hy Backdrop) (hx : ¬ Ev (χ x ≤ 0.5)) :
    Ev ((inside (nmap d)).Agree Gauge.ident x) :=
  (ev_not.mpr hx).mono fun h =>
    inside_ident (nmap_far d (.inl ((by norm_num : (0.04 : ℝ) ≤ 0.5).trans
      (le_of_not_ge h))))

variable [Canvas.API]

theorem n_scale (x : Hy (V 4)) :
    Patch .base x 1 feeN (fun q => (inside (nmap d)).scale q - 1) := by
  by_cases hx : Ev (χ x ≤ 0.5)
  · have hx' : Ev (χ x < 1) := looser hx
    have hy : Ev (χ (nmap d x) ≤ 1) := H.n_radius hx
    have hinv := (H.n_reg x).transport (patch_factor_inv hy (.refl _))
    have hd : Patch .base x 1 (1 * feeN)
        ((factor 1 ∘ nmap d) - (factor 1 ∘ id)) := by
      refine (H.n_patch x).post_sub (H.n_reg x).centered .offset ?_
      intro z hz
      have h : Ev (χ z ≤ 1) := filter_all _ => segment_chi ¡hz ¡hy (¡hx').le
      exact (patch_factor (chi_bound_of_le h) (.refl _)).one_jet
    refine ((hd.swap.mul hinv).mono (B := feeN) (by ugrow [])).congr ?_
    filter_upwards [hx', hy, H.n_smooth] with i hx hy hn
    filter_upwards [inside_scale (f := nmap d) hx,
      (continuous_chi.comp hn.continuous).continuousAt.eventually
        (gt_mem_nhds (hy.trans_lt one_lt_wall))] with q he hq
    have hp : factor 1 (nmap d q) ≠ 0 := (factor_pos_one hq).ne'
    simp only [he, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq,
      sub_mul, mul_inv_cancel₀ hp]
  · refine Patch.zero.congr ?_
    filter_upwards [n_far d hx] with _ he
    filter_upwards [he.2] with q hq
    rw [hq]
    exact sub_self _

theorem n_scale_regular :
    Ev (∀ p : V 4, ContDiffAt ℝ ∞ (inside (nmap d)).scale p ∧
      factor 1 p = (inside (nmap d)).scale p * factor 1 (nmap d p)) := by
  apply ev_forall.mpr
  intro x
  by_cases hx : Ev (χ x ≤ 0.5)
  · have hx' : Ev (χ x < 1) := looser hx
    have hy : Ev (χ (nmap d x) ≤ 1) := H.n_radius hx
    filter_upwards [hx', hy, H.n_smooth] with i hx hy hn
    have hy' := hy.trans_lt one_lt_wall
    refine ⟨inside_smooth_scale hx hy' hn.contDiffAt, ?_⟩
    simp only [(inside_scale hx).self_of_nhds, div_mul_cancel₀ _ (factor_pos_one hy').ne']
  · filter_upwards [n_far d hx] with i he
    have hm : nmap d x = x := he.1.self_of_nhds
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he.2, ?_⟩
    rw [hm, he.2.self_of_nhds]
    exact (one_mul _).symm

variable [Gauge.API]

theorem n_small :
    Gauge.Small .base feeN (inside (nmap d)) {p | χ p ≤ π / 2} := by
  refine Gauge.API.small_intro feeN_tiny_base ?_ (fun x _ => (H.n_patch x).one_jet)
    (fun x _ => (H.n_scale x).one_jet)
  exact filter_all _ => fun p hp =>
    ⟨hp, Eventually.of_forall fun q =>
      ⟨(¡(H.n_smooth)).contDiffAt, ((¡(H.n_scale_regular)) q).1⟩,
      ((¡(H.n_scale_regular)) p).2⟩

theorem N_small :
    Gauge.Small .base (M ^ (0.41 : ℝ)) (N d) (Canvas.tube 0.2) := by
  simp only [N_def]
  exact H.n_small.subset (.of_forall fun h => h.1)

theorem n_good (hx : Ev (χ x ≤ π / 2)) : Ev ((inside (nmap d)).Good x) :=
  filter_all _ => (¡(H.n_small.good)) x ¡hx

theorem n_good_near (hx : Ev (χ x < π / 2)) :
    Ev (∀ᶠ q in 𝓝 x, (inside (nmap d)).Good q) := by
  filter_upwards [H.n_small.good, hx] with _ hg h
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds h)] with q hq
  exact hg q hq.le

theorem n_maps (hx : Ev (x ∈ Canvas.tube 0.2)) : Ev (nmap d x ∈ Canvas.tube 0.5) := by
  obtain ⟨hw,ht⟩ := tube_bounds.mp hx
  exact tube_bounds.mpr ⟨(H.n_good hw).mono fun h => h.target, H.n_time ht⟩

/-! ### New fill -/

theorem filled_close [EmptyAPI] (hx : Ev (x ∈ Canvas.tube 0.2)) :
    AllJetAt .base (M ^ (0.4 : ℝ)) (filled d - emptyMetric) x := by
  have hd : AllJetAt .base feeN (filled d - d.fill) x := by
    refine Gauge.API.jet_act_sub (by ugrow [feeN_tiny]) (H.n_patch x).one_jet
      (H.n_scale x).one_jet ?_
    intro z hz
    exact (H.orig_patch (tube_chord hz (tube_mono hx) (H.n_maps hx)) (.refl _)).one_jet
  have he := hd.add (H.orig_close (tube_mono hx))
  simp only [Pi.sub_apply, sub_add_sub_cancel] at he
  exact he.mono (Budget.base.of_bound feeN_upper)

theorem filled_basic [EmptyAPI] (hx : Ev (x ∈ Canvas.tube 0.2)) :
    Ev (Basic 1 ∞ (filled d) x) :=
  basic_act_of_close (H.n_good (tube_bounds.mp hx).1) (H.orig_basic (H.n_maps hx))
    (H.filled_close hx) rate_small

theorem filled_residual (hx : Ev (x ∈ central)) : AllJetAt bh m (defect (filled d)) x := by
  have ht := H.n_time (b := 0.2) (central_time (a := 0.1) hx)
  have hc := H.n_radius (b := 0.2) (central_radius (a := 0.1) hx)
  have hr : AllJetAt bh m (defect d.fill) (nmap d x) := H.residual (ht.and hc)
  have hd := (H.n_reg x).pullback (Patch.of_jet hr (.refl _))
  refine hd.one_jet.congr ?_
  have hi := central_interior hx
  have hb := H.orig_basic (H.n_maps (central_tube hx))
  exact filter_all _ => defect_act ¡(H.n_good_near hi) ¡hi ¡hb

omit [Gauge.API] in
theorem shape_cost (hx : Ev (x ∈ central)) : AllJetAt .base 1 (shape d) x :=
  ((H.n_reg x).transport (patch_skin (H.n_radius (central_radius (a := 0.1) hx)) (.refl _))).one_jet

theorem radial (hx : Ev (x ∈ central)) :
    Ev (0 < shape d x ∧ ContDiffAt ℝ ∞ (shape d) x ∧
      phys 1 (filled d) x *ᵥ x = shape d x • (eta 4 *ᵥ x)) := by
  have hc := central_radius (a := 0.01) hx
  have ht := central_time (a := 0.01) hx
  have hg := H.n_good (wall_of hc)
  filter_upwards [hc, ht, hg, H.spec, central_interior hx] with i hc ht hg hs hi
  have hy : χ (nmap d x) < π / 2 := hg.interior_iff.mp hi
  refine ⟨inv_pos.mpr (pow_pos (factor_pos_one hy) _),
    (skin_smooth hy).comp _ hg.cd_map, ?_⟩
  have e : phys 1 (filled d) x =
      shape d x • Coord.pullback (nmap d) d.fill x := by
    rw [filled, Gauge.API.phys_act hg, Coord.pullback, phys, smul_pull]
    rfl
  have he : Coord.pullback (nmap d) d.fill x = Coord.pullback (normal d.fill) d.fill x := by
    have he := nmap_normal d hc ht
    rw [Coord.pullback, he.self_of_nhds, he.jacmat_eq]; rfl
  have hb : x ∈ box 0.1 := ⟨hc.trans (by norm_num), ht.trans (by norm_num)⟩
  rw [e, Matrix.smul_mulVec, he, hs.gauss x hb]

theorem filled_centered [EmptyAPI] : Ev (Centered (phys 1 (filled d)) (shape d)) := by
  have hr : Ev (∀ p ∈ central, 0 < shape d p ∧ ContDiffAt ℝ ∞ (shape d) p ∧
      phys 1 (filled d) p *ᵥ p = shape d p • (eta 4 *ᵥ p)) :=
    ev_forall.mpr fun _ => ev_imp.mpr H.radial
  filter_upwards [hr, H.filled_basic (central_tube central_origin), H.n_zero, H.n_smooth]
    with i hr hg h0 hn
  refine centered_intro hg ?_ ?_ hr
  · simp only [shape, Function.comp_apply, h0, skin_zero]
  · have hp : χ 0 < π / 2 := by rw [chi_zero]; exact zero_lt_one.trans one_lt_wall
    exact deriv_comp_zero (skin_smooth hp) skin_deriv_zero hn.contDiffAt h0

theorem lined [EmptyAPI] : Lined (filled d) (shape d) :=
  ⟨H.filled_basic, H.filled_close, H.filled_centered, H.shape_cost, H.filled_residual⟩

end Model

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map
