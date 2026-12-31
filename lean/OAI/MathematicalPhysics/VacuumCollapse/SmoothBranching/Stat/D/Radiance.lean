module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Canonical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay

/-!
# Spectrum regularity and stability

Use the launch symbol from `D.Start`, and the flow of the homogeneous
Hamiltonian on each long propagation chart. Flow jets and frequency growth
from `Chart.Pilot` are only controlled for segments going outward from
reachable events. The support always comes from such segments.
For stability, compare spectra on characteristics rather than comparing
the characteristic flows directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Render
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Chart Set Filter
open scoped Topology ContDiff

section Start
variable {b : Budget} {F : Hy Launch} {A : Hy ℝ}

theorem LightCost.profile_start (hF : LightCost b F A) :
    Ev (∀ x, Gas.Profile 1 (F x)) := by
  obtain ⟨_, hm, -⟩ := hF 0
  exact hm.mono fun h => h.isPhase.profile

variable [Freq] {c : Hy Chart} {j : Hy ℤ}

private theorem oneB (h : Valid c) : Ev (1 ≤ c.B) :=
  h.bLarge.mono fun hi => le_trans (by norm_num) hi

theorem LightCost.jet_start (hF : LightCost b F A) (h : Valid c)
    (hb : sharp ≤ b) (j : Hy ℤ) (z : Hy (PS 3)) :
    AllJetAt b A (start c j F) z :=
  D.jet_start (oneB h) (h.bBound.mono hb) (fun k => by
    obtain ⟨r, hm, hr⟩ := hF k
    exact ⟨r, hr, hm⟩) j z

theorem LightCost.supp_start (hF : LightCost b F A) (h : Valid c)
    {z : Hy (PS 3)} (hm : Ev (z ∈ tsupport (start c j F))) :
    Reach c 0 z.1 ∧ Ev (rad z.2 ∈ Icc (3/4) (5/4)) := by
  have hu : Ev (c.B * rad (Cyl.wrap z.1) ∈ Icc (1/128) (1/2) ∧
      rad z.2 ∈ Icc (3/4) (5/4)) := by
    filter_upwards [hm, oneB h, hF.profile_start] with _ hm hb hf
    obtain ⟨hu, hz⟩ := support_start hb hf hm
    rw [rad_smul, abs_of_nonneg (zero_le_one.trans hb)] at hu
    exact ⟨⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩, hz⟩
  have hr : Reach c 0 (Cyl.wrap z.1) :=
    .launch h (hu.mono fun h => h.1.1) (hu.mono fun h => h.1.2)
  refine ⟨hr.congr (.of_forall rfl) (.of_forall ?_), hu.mono fun h => h.2⟩
  intro i
  obtain ⟨k, hk⟩ := Cyl.exists_wrap_grid z.1
  calc _ = Cyl.wrap (z.1 + grid k) := congrArg _ hk.symm
       _ = _ := Cyl.wrap_grid _ _

private theorem start_tame_aux (hF : LightCost b F A) (h : Valid c)
    {z : Hy (PS 3)} (hm : Ev (z ∈ tsupport (start c j F))) :
    panel (c.B • Cyl.wrap z.1) z.2 ≲ 1 := by
  let u : Hy (V 3) := c.B • Cyl.wrap z.1
  have hu : Ev (1/64 ≤ rad u ∧ 3/4 ≤ rad z.2) := by
    filter_upwards [hm, oneB h, hF.profile_start] with _ hm hb hf
    exact ⟨(support_start hb hf hm).1.1, (support_start hb hf hm).2.1⟩
  have hs : Cyl.spotMask u ≲ 1 := by
    have hm' : Ev (u ∈ Cyl.spotBand) := by
      filter_upwards [hm, oneB h, hF.profile_start] with _ hm hb hf
      exact Cyl.mem_spotBand.mpr (support_start hb hf hm).1
    have hx := (AllJetAt.of_compact (b := .base) Cyl.isCompact_spotBand
      (fun _ _ => Cyl.mask_spotMask.smooth.contDiffAt) hm').val
    ugrow [hx]
  change Cyl.spotMask u / rad u / (rad z.2)^2 ≲ 1
  ugrow [hu, hs]

theorem start_fuzz [Later] {F' : Hy Launch}
    (h : Valid c) (hF : LightCost b F A) (hF' : LightCost b F' A)
    (hn : Function.uncurry F ≋ Function.uncurry F')
    (j : Hy ℤ) :
    start c j F ≋ start c j F' := by
  intro z
  let u : Hy (V 3) := c.B • Cyl.wrap z.1
  have he : Ev (dist (start c j F z) (start c j F' z) = ‖start c j (F - F') z‖) :=
    .of_forall (by intro; rw [map_sub, dist_eq_norm]; rfl)
  by_cases hm : Ev (start c j (F - F') z = 0)
  · fgrow [he, hm]
  have hp := start_tame_aux (hF.sub hF') h ((ev_not.mpr hm).mono fun hm => subset_tsupport _ hm)
  have hf : Tiny (dist (F (Cyl.dy j u) z.2) (F' (Cyl.dy j u) z.2)) :=
    hn (Cyl.dy j u, z.2)
  have he' : Ev (start c j (F - F') z =
      Real.sqrt ((2 * Real.pi)^3 * c.B / Gas.mass) * panel u z.2 *
        (F (Cyl.dy j u) z.2 - F' (Cyl.dy j u) z.2)) :=
    .of_forall (start_apply ..)
  simp only [Real.dist_eq] at hf
  fgrow [he', he, hp, hf, h.bBound, sharp_le, subpow_le_poly]

end Start

private theorem global_ham {h : ℝ → PS 3 → ℝ} (hh : HPath univ 4 1 h) :
    Hamilton univ 3 h :=
  ⟨isOpen_univ, isPreconnected_univ, by decide, hh⟩

section

private theorem hTime_hamApply_vanish {n : ℕ} {a : ℝ → PS n → ℝ} {h : PS n → ℝ}
    {t : ℝ} {z : PS n} (hz : (t, z) ∉ tsupport (Function.uncurry a)) :
    hTime a t z + hamApply h (a t) z = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hz
  have ht : (fun s => a s z) =ᶠ[𝓝 t] 0 :=
    he.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hs : a t =ᶠ[𝓝 z] 0 :=
    he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  simp [hTime, hamApply, ht.deriv_eq, hs.fderiv_eq]

variable (c : Chart) (j : ℤ) (F : Launch) (g : Tensor)

private def page (z : PS 3) : ℝ := start c j F z ^ 2

private theorem per_page : XPer (page c j F) :=
  fun ξ x k => congrArg (· ^ 2) (per_start c j F ξ x k)

private theorem supp_page : tsupport (page c j F) ⊆ tsupport (start c j F) := by
  apply closure_mono
  intro z h he
  exact h (by simp [page, he])

private theorem spectrum_advect :
    spectrum c g F j = Stat.advect (c.ham g j) 0 (page c j F) := by
  funext t z
  rw [spectrum_apply, Stat.advect]
  split_ifs <;> rfl

end

section

variable [Freq] {c : Hy Chart} {g : Hy Tensor} {F : Hy Launch}

private theorem jet_page (h : Valid c) (hF : LightCost sharp F 1)
    (j : Hy ℤ) (z : Hy (PS 3)) : AllJetAt sharp 1 (page c j F) z := by
  have hj := hF.jet_start h le_rfl j z
  unfold page
  simpa [pow_two] using (hj.mul hj)

private theorem good_page (h : Valid c) (hF : LightCost sharp F 1)
    {b : Budget} (hb : sharp ≤ b) (j : Hy ℤ) (z : Hy (PS 3)) :
    GoodAt b 1 1 1 (page c j F) z.1 z.2 := by
  have he := AllJetAt.comp_add_left z (jet_page h hF j (z + 0))
  refine (he.mono_budget hb).congr (.of_forall (.of_forall fun y => ?_))
  simp [Prod.add_def]

variable [TransportAPI] (hg : Pilot c g) (hF : LightCost sharp F 1)
  (j : Hy ℤ) {t : Hy ℝ} {z : Hy (PS 3)}

include hg hF

private theorem back_supp (hm : Ev ((t, z) ∈ tsupport
    (Function.uncurry (spectrum c g F j)))) :
    Ev (z.2 ≠ 0 ∧ ray (c.ham g j) t z 0 ∈ tsupport (start c j F)) := by
  filter_upwards [hm, hg.smooth j 4, hF.profile_start, oneB hg.valid] with _ hm hh hf hb
  rw [spectrum_advect] at hm
  have hv x (hx : (x, 0) ∈ tsupport (page c j F)) : False := by
    have hr := (support_start hb hf (supp_page _ _ _ hx)).2.1
    norm_num at hr
  exact (advect_support hh (per_page c j F) hv hm).imp_right (fun h => supp_page _ _ _ h)

private theorem trace_supp (ht : Ev (t ∈ interval)) (hm : Ev ((t, z) ∈ tsupport
    (Function.uncurry (spectrum c g F j)))) :
    (Reach c t z.1 ∧ rad z.2 ≐[age c t] 1) ∧
      FlowJet (age c t) c.D 1 (c.ham g j) t z 0 := by
  let w : Hy (PS 3) := ray (c.ham g j) t z 0
  have hb := back_supp hg hF j hm
  obtain ⟨hr, hu⟩ := hF.supp_start hg.valid (hb.mono fun h => h.2)
  have hl : Ev (3/4 ≤ rad w.2 ∧ rad w.2 ≤ 5/4) := hu
  have hw : ‖w.2‖ ≐[age c t] 1 :=
    by ugrow [Pay.rad_same (b := age c t) w.2, hl]
  have hn : Ev (w.2 ≠ 0) := hl.mono fun h =>
    rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)
  have h0 : Ev (0 ∈ uIcc 0 t) := .of_forall left_mem_uIcc
  have h1 : Ev (t ∈ uIcc 0 t) := .of_forall right_mem_uIcc
  have ht' := hg.trip j (z := w) h0 ht hr hn
  have he : Ev (ray (c.ham g j) 0 w t = z) := by
    filter_upwards [hg.smooth j 4, hb] with _ hh hb
    exact (global_ham hh).ray_back trivial hb.1 trivial
  refine ⟨⟨(ht'.reach h1).congr (.of_forall rfl) (he.mono fun he => by rw [he]), ?_⟩, ?_⟩
  · have hc : Ev (‖(ray (c.ham g j) 0 w t).2‖ = ‖z.2‖) := he.mono fun he => by rw [he]
    ugrow [hc, ht'.freq h1, hw, Pay.rad_same (b := age c t) z.2]
  · exact AllJetAt.congr (ht'.flow le_rfl (.of_forall zero_lt_one) hw h1 h0)
      (he.mono fun he => by dsimp only; rw [he])

private theorem trace_transport (z : Hy (PS 3)) :
    Ev (hTime (spectrum c g F j) t z +
      hamApply (c.ham g j t) (spectrum c g F j t) z = 0) := by
  by_cases hm : Ev ((t, z) ∈ tsupport (Function.uncurry (spectrum c g F j)))
  · filter_upwards [hg.smooth j 4, back_supp hg hF j hm,
      (jet_page hg.valid hF j (ray (c.ham g j) t z 0) 1).cd] with _ hh hb ha
    rw [spectrum_advect]
    exact advect_eq hh hb.1 (by simpa using ha)
  · exact (ev_not.mpr hm).mono fun h => hTime_hamApply_vanish h

private theorem trace_good (ht : Ev (t ∈ interval)) (z : Hy (PS 3)) :
    TGoodAt (age c t) c.D 1 1 1 (spectrum c g F j) t z.1 z.2 := by
  by_cases hm : Ev ((t, z) ∈ tsupport (Function.uncurry (spectrum c g F j)))
  · simp only [spectrum_advect]
    exact advect_good (.of_forall one_ne_zero) ((back_supp hg hF j hm).mono fun h => h.1)
      (trace_supp hg hF j ht hm).2 (good_page hg.valid hF (sharp_le_age ..) j _)
  · unfold TGoodAt
    refine AllJetAt.zero.congr ((ev_not.mpr hm).mono fun h => ?_)
    let m : ℝ × PS 3 → ℝ × PS 3 := fun w =>
      (t + c.D⁻¹ * w.1, (z.1 + (1:ℝ)⁻¹ • w.2.1, z.2 + (1:ℝ) • w.2.2))
    have hm : Tendsto m (𝓝 0) (𝓝 (t,z)) := by
      rw [show (t,z) = m 0 by simp [m]]
      exact (show Continuous m by unfold m; fun_prop).continuousAt
    exact (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hm

theorem goodSpectrum : GoodSpectrum c g F where
  per := ev_forall.mpr fun j => (hg.smooth j 4).mono fun hh => by
    rw [spectrum_advect]
    intro t
    exact advect_per hh (per_page _ _ _) 0 t
  transport := ev_forall.mpr fun j => ev_forall.mpr fun _ => ev_imp.mpr fun _ =>
    ev_forall.mpr (trace_transport hg hF j)
  supp j _ _ ht hm := (trace_supp hg hF j ht hm).1
  good j _ ht x ξ := trace_good hg hF j ht (x, ξ)

end

/-- Joint formula for the Hamiltonian transport operator. -/
theorem transport_joint {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → PS n → E} (h : PS n → ℝ)
    {u : ℝ} {y : PS n} (ha : DifferentiableAt ℝ (Function.uncurry a) (u, y)) :
    hTime a u y + hamApply h (a u) y =
     fderiv ℝ (Function.uncurry a) (u, y) (1, hamVF h y) :=
  (fderiv_hTime ha _).symm

private theorem mean_exists {f f' : ℝ → ℝ} {s t : ℝ}
    (h : ∀ u ∈ uIcc s t, HasDerivAt f (f' u) u) :
    ∃ u ∈ uIcc s t, f t - f s = f' u * (t - s) := by
  have aux (s t : ℝ) (hst : s < t) (h : ∀ u ∈ Icc s t, HasDerivAt f (f' u) u) :
      ∃ u ∈ Icc s t, f t - f s = f' u * (t - s) := by
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f f' hst
      (fun u hu => (h u hu).continuousAt.continuousWithinAt)
      (fun u hu => h u (Ioo_subset_Icc_self hu))
    exact ⟨u, Ioo_subset_Icc_self hu, ((eq_div_iff (sub_pos.mpr hst).ne').mp he).symm⟩
  rcases lt_trichotomy s t with hst|rfl|hts
  · rw [uIcc_of_le hst.le] at *
    exact aux s t hst h
  · exact ⟨s, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge hts.le] at *
    obtain ⟨u, hu, he⟩ := aux t s hts h
    exact ⟨u, hu, by linarith⟩

private theorem tiny_mean [Freq] {f f' : Hy (ℝ → ℝ)} {s t : Hy ℝ}
    (h : Ev (∀ u ∈ uIcc s t, HasDerivAt f (f' u) u))
    (h' : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → Tiny (f' u))
    (hst : t - s ≲[poly] 1) : Tiny (f t - f s) := by
  obtain ⟨u, h⟩ := ev_exists.mp (h.mono fun h => mean_exists h)
  have h1 := h' u (h.mono fun h => h.1)
  have he : Ev (f t - f s = f' u * (t - s)) := h.mono fun h => h.2
  fgrow [h1, he, hst]

section

variable [Freq] [Later] {c : Hy Chart} {g g' : Hy Tensor} {F F' : Hy Launch}
  (hg : Pilot c g) (hg' : Pilot c g') (hq : GoodSpectrum c g' F')
  (hn : g ≋ g')

include hg hg' hq hn

private theorem drift (j : Hy ℤ) {t : Hy ℝ} (ht : Ev (t ∈ interval)) (z : Hy (PS 3)) :
    Tiny (fderiv ℝ (Function.uncurry (spectrum c g' F' j)) (t, z)
      (1, hamVF (c.ham g j t) z)) := by
  let a : Hy (ℝ × PS 3 → ℝ) := Function.uncurry (spectrum c g' F' j)
  let L : Hy (ℝ × PS 3 →L[ℝ] ℝ) := fderiv ℝ a (t, z)
  let v : Hy (ℝ × PS 3) := (1, hamVF (c.ham g j t) z)
  change Tiny (L v)
  by_cases hm : Ev ((t, z) ∈ tsupport a)
  · let v' : Hy (ℝ × PS 3) := (1, hamVF (c.ham g' j t) z)
    have hz : Tame ‖z.2‖ := by
      have hb := hg.valid.age_subpow (in_interval_small ht)
      fgrow [(hq.supp j ht hm).2, Pay.rad_same (b := poly) z.2, hb.trans subpow_le_poly]
    have hv : Tiny ‖v - v'‖ := by
      simpa [v, v', Prod.norm_def, dist_eq_norm] using hg.fuzz_vf hg'.nice hn j t hz
    have hj := hq.jet hg.valid j ht z
    have he : Ev (‖L v‖ ≤ ‖L‖ * ‖v - v'‖) := by
      filter_upwards [ht, hq.transport, (hj 1).cd] with _ ht ht' hc
      have h0 : L v' = 0 := by
        have h := ht' j t ht z
        rw [transport_joint _ (hc.differentiableAt (by simp))] at h
        exact h
      exact (by simpa [h0] using L.le_opNorm (v - v'))
    have hL : ‖L‖ ≲ₛ 1 := hj.fderiv.val
    fgrow [he, hL, subpow_le_poly, hv]
  · have he : Ev (L v = 0) := by
      filter_upwards [ev_not.mpr hm] with _ h
      simp [L, (notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
    fgrow [he]

private theorem across (j : Hy ℤ) {t : Hy ℝ} (ht : Ev (t ∈ interval))
    {z : Hy (PS 3)} (hz : Ev (z.2 ≠ 0)) :
    Tiny (spectrum c g' F' j t z - spectrum c g' F' j 0 (ray (c.ham g j) t z 0)) := by
  let a : Hy (ℝ × PS 3 → ℝ) := Function.uncurry (spectrum c g' F' j)
  let z' : Hy (ℝ → PS 3) := ray (c.ham g j) t z
  let f : Hy (ℝ → ℝ) := fun u => a (u, z' u)
  let f' : Hy (ℝ → ℝ) := fun u =>
    fderiv ℝ a (u, z' u) (1, hamVF (c.ham g j u) (z' u))
  have sub {u : Hy ℝ} (hu : Ev (u ∈ uIcc 0 t)) : Ev (u ∈ interval) := by
    filter_upwards [ht, hu] with _ ht hu
    exact ordConnected_Icc.uIcc_subset (by constructor <;> norm_num) ht hu
  have hf : Tiny (f t - f 0) := by
    refine tiny_mean (f' := f') (ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_)
      (fun u hu => drift hg hg' hq hn j (sub hu) (z' u)) (by fgrow [in_interval_small ht])
    filter_upwards [(hq.jet hg.valid j (sub hu) (z' u) 1).cd, hg.smooth j 4, hz] with _ hc hh hz
    exact (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, z' s)) u
      ((hasDerivAt_id' u).prodMk ((global_ham hh).ray_deriv trivial hz trivial))
  simpa only [f, z', ray_self, a, Function.uncurry_apply_pair] using hf

omit hq

theorem spectrum_fuzz [TransportAPI] (hF : LightCost sharp F 1) (hF' : LightCost sharp F' 1)
    (hf : Function.uncurry F ≋ Function.uncurry F') (j : Hy ℤ)
    {t : Hy ℝ} (ht : Ev (t ∈ interval)) :
    spectrum c g F j t ≋ spectrum c g' F' j t := by
  intro z
  by_cases hz : Ev (z.2 = 0)
  · have he : Ev (dist (spectrum c g F j t z) (spectrum c g' F' j t z) = 0) :=
      hz.mono fun h => by simp [spectrum_apply, h]
    fgrow [he]
  let w : Hy (PS 3) := ray (c.ham g j) t z 0
  have he : Ev (spectrum c g F j t z - spectrum c g' F' j t z =
      (start c j F w - start c j F' w) * (start c j F w + start c j F' w) -
        (spectrum c g' F' j t z - spectrum c g' F' j 0 w)) := by
    filter_upwards [ev_not.mpr hz] with _ hz
    rw [spectrum_apply, ite_eq_right hz, spectrum_zero]
    unfold w
    ring
  have ha := across hg hg' (goodSpectrum hg' hF') hn j ht (ev_not.mpr hz)
  have hd := start_fuzz hg.valid hF hF' hf j w
  simp only [Real.dist_eq] at hd ⊢
  fgrow [ha, hd, he, (hF.jet_start hg.valid le_rfl j w).val,
    (hF'.jet_start hg.valid le_rfl j w).val, sharp_le.trans subpow_le_poly]

end

/-! ## Scaling to working frequency -/

/-- Launching amplitude at working frequency `p`. -/
@[expose] def strike (c : Chart) (p : ℝ) (j : ℤ) : Launch →ₗ[ℝ] (PS 3 → ℝ) :=
  LinearMap.pi fun z => LinearMap.proj (dilPhase p⁻¹ z) ∘ₗ start c j

/-- Scalar spectrum at working frequency `p`. -/
@[expose] def song (c : Chart) (p : ℝ) (g : Tensor) (F : Launch) (j : ℤ)
    (t : ℝ) (z : PS 3) : ℝ :=
  spectrum c g F j t (dilPhase p⁻¹ z)

section

variable (c : Chart) (p : ℝ) (g : Tensor) (F : Launch) (j : ℤ)

theorem strike_apply (z : PS 3) : strike c p j F z = start c j F (dilPhase p⁻¹ z) :=
  rfl

attribute [irreducible] strike

theorem song_zero (z : PS 3) : song c p g F j 0 z = strike c p j F z ^ 2 := by
  rw [song, spectrum_zero, strike_apply]

theorem strike_scroll (k : ℤ) :
    strike c p j (scroll k F) = strike c p (j+k) F := by
  funext z
  simp only [strike_apply, start_scroll]

theorem per_strike : XPer (strike c p j F) := by
  intro ξ x k
  simp only [strike_apply]
  exact per_start ..

private theorem strike_supp {z : PS 3} (h : z ∈ tsupport (strike c p j F)) :
    dilPhase p⁻¹ z ∈ tsupport (start c j F) := by
  by_contra hn
  have hc : Continuous (dilPhase p⁻¹ : PS 3 → PS 3) :=
    continuous_fst.prodMk (continuous_snd.const_smul p⁻¹)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
  filter_upwards [hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with w hw
  rw [strike_apply]
  exact hw

private theorem song_advect (hh : HPath univ 4 1 (c.ham g j)) (hp : 0 < p) :
    song c p g F j = Stat.advect (c.ham g j) 0 (page c j F ∘ dilPhase p⁻¹) := by
  funext t z
  rw [song, spectrum_advect, Stat.advect, Stat.advect]
  have he : (dilPhase p⁻¹ z).2 = 0 ↔ z.2 = 0 := by simp [dilPhase, hp.ne']
  by_cases hz : z.2 = 0
  · rw [ite_eq_left (he.mpr hz), ite_eq_left hz]
  · rw [ite_eq_right (mt he.mp hz), ite_eq_right hz, (global_ham hh).ray_dil trivial hz trivial (inv_pos.mpr hp)]
    rfl

end

section

variable [Freq] {c : Hy Chart} {p : Hy ℝ} {F : Hy Launch} {j : Hy ℤ}

theorem LightCost.good_strike {b : Budget} {A : Hy ℝ}
    (hF : LightCost b F A) (h : Valid c) (hb : sharp ≤ b) (hp : Ev (0 < p))
    (j : Hy ℤ) (x ξ : Hy (V 3)) :
    GoodAt b p 1 A (strike c p j F) x ξ := by
  let z : Hy (PS 3) := (x, p⁻¹ • ξ)
  refine (AllJetAt.comp_add_left z (hF.jet_start h hb j (z + 0))).congr ?_
  filter_upwards [hp] with _ hp
  exact .of_forall fun y => by
    simp [strike_apply, dilPhase, smul_add, inv_smul_smul₀ hp.ne', z, Prod.add_def]

private theorem LightCost.supp_start_scale {b : Budget} {A : Hy ℝ} (hF : LightCost b F A)
    (h : Valid c) (hp : Ev (0 < p)) {z : Hy (PS 3)}
    (hs : Ev (dilPhase p⁻¹ z ∈ tsupport (start c j F))) :
    Reach c 0 z.1 ∧ ‖z.2‖ ≐[sharp] p := by
  obtain ⟨hr, hu⟩ := hF.supp_start h hs
  have he : Ev (3/4 ≤ p⁻¹ * rad z.2 ∧ p⁻¹ * rad z.2 ≤ 5/4) := by
    filter_upwards [hp, hu] with _ hp hu
    change rad (p⁻¹ • z.2) ∈ _ at hu
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp)] at hu
    exact hu
  exact ⟨hr, by ugrow [hp, he, Pay.rad_same (b := sharp) z.2]⟩

theorem LightCost.supp_strike {b : Budget} {A : Hy ℝ} (hF : LightCost b F A)
    (h : Valid c) (hp : Ev (0 < p)) {z : Hy (PS 3)}
    (hs : Ev (z ∈ tsupport (strike c p j F))) :
    Reach c 0 z.1 ∧ ‖z.2‖ ≐[sharp] p :=
  hF.supp_start_scale h hp (hs.mono fun hm => strike_supp _ _ _ _ hm)

theorem LightCost.compact_strike [Later] {A : Hy ℝ} (hF : LightCost subpow F A)
    (h : Valid c) (hp : Ev (0 < p)) (j : Hy ℤ) :
    CompactBand p 1 A (strike c p j F) where
  per := .of_forall (per_strike _ _ _ _)
  good := hF.good_strike h sharp_le hp j
  supp _ _ hs := by
    have hu := (hF.supp_strike h hp (hs.mono fun hh => subset_tsupport _ hh)).2
    exact ⟨hu.1.mono sharp_le, hu.2.mono sharp_le⟩

variable {g : Hy Tensor}

structure Singer (c : Hy Chart) (p : Hy ℝ) (g : Hy Tensor) (F : Hy Launch) : Prop where
  pilot : Pilot c g
  pos : Ev (0 < p)
  cost : LightCost sharp F 1

omit [Freq] in
private theorem supp_song {t : Hy ℝ} {z : Hy (PS 3)}
    (hs : Ev ((t,z) ∈ tsupport (Function.uncurry (song c p g F j)))) :
    Ev ((t, dilPhase p⁻¹ z) ∈ tsupport (Function.uncurry (spectrum c g F j))) := by
  filter_upwards [hs] with _ hs
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hs
  have hc : Continuous (fun w : ℝ × PS 3 => (w.1, dilPhase p⁻¹ w.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.const_smul p⁻¹))
  exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (hc.continuousAt (x := (t,z)))

namespace Singer

variable [TransportAPI] {t : Hy ℝ} (h : Singer c p g F)
include h

theorem spectrum_good : GoodSpectrum c g F := goodSpectrum h.pilot h.cost

theorem per (j : Hy ℤ) : Ev (∀ u, XPer (song c p g F j u)) :=
  h.spectrum_good.per.mono fun he u ξ x k => he j u (p⁻¹ • ξ) x k

theorem supp {z : Hy (PS 3)} (ht : Ev (t ∈ interval))
    (hs : Ev ((t,z) ∈ tsupport (Function.uncurry (song c p g F j)))) :
    Reach c t z.1 ∧ ‖z.2‖ ≐[age c t] p := by
  obtain ⟨hr, hu⟩ := h.spectrum_good.supp j ht (supp_song hs)
  change rad (p⁻¹ • z.2) ≐[age c t] 1 at hu
  simp only [rad_smul] at hu
  exact ⟨hr, by ugrow [hu, Pay.rad_same (b := age c t) z.2, h.pos]⟩

theorem good (j : Hy ℤ) (ht : Ev (t ∈ interval)) (x ξ : Hy (V 3)) :
    TGoodAt (age c t) c.D p 1 1 (song c p g F j) t x ξ := by
  refine AllJetAt.congr (h.spectrum_good.good j ht x (p⁻¹ • ξ)) ?_
  exact h.pos.mono fun hp => .of_forall fun _ => by
    simp [song, dilPhase, smul_add, inv_smul_smul₀ hp.ne']

/-- Every supported point originates a controlled ray from launch. -/
theorem origin {z : Hy (PS 3)} (hs : Ev ((t,z) ∈ tsupport
    (Function.uncurry (song c p g F j)))) :
    Ev (z.2 ≠ 0) ∧
      Reach c 0 (ray (c.ham g j) t z 0).1 ∧
      ‖(ray (c.ham g j) t z 0).2‖ ≐[sharp] p := by
  have hb := back_supp h.pilot h.cost j (supp_song hs)
  have hz : Ev (z.2 ≠ 0) := hb.mono fun hb he => hb.1 (by simp [dilPhase, he])
  refine ⟨hz, h.cost.supp_start_scale h.pilot.valid (j := j) h.pos ?_⟩
  filter_upwards [hz, hb, h.pos, h.pilot.smooth j 4] with _ hz hb hp hh
  rw [(global_ham hh).ray_dil trivial hz trivial (inv_pos.mpr hp)] at hb
  exact hb.2

theorem transport (j : Hy ℤ) :
    Ev (∀ t z, hTime (song c p g F j) t z +
      hamApply (c.ham g j t) (song c p g F j t) z = 0) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun z => ?_
  by_cases hs : Ev ((t,z) ∈ tsupport (Function.uncurry (song c p g F j)))
  · filter_upwards [(h.origin hs).1, h.pilot.smooth j 4, h.pos, (jet_page h.pilot.valid
      h.cost j (dilPhase p⁻¹ (ray (c.ham g j) t z 0)) 1).cd] with _ hz hh hp hc
    rw [song_advect _ _ _ _ _ hh hp]
    refine advect_eq hh hz ((show ContDiffAt ℝ 1 _ _ by simpa using hc).comp _ ?_)
    exact contDiffAt_fst.prodMk (contDiffAt_snd.const_smul p⁻¹)
  · exact (ev_not.mpr hs).mono fun h => hTime_hamApply_vanish h

theorem compact [Later] (j : Hy ℤ) (ht : Ev (t ∈ interval)) :
    TCompactBand p 1 1 (song c p g F j) t := by
  have hsub := h.pilot.valid.age_subpow (in_interval_small ht)
  refine ⟨h.per j, fun x ξ => ?_, fun _ _ hs => ?_⟩
  · let f : Hy (ℝ × PS 3 → ℝ × PS 3) := fun w => (c.D * w.1, w.2)
    have he : Ev (0 = f 0) := .of_forall (by intro; simp [f]; rfl)
    have hi : AllJetAt subpow 1 (fun w : ℝ × PS 3 => w) 0 := .id (by ugrow [])
    have hf : AllJetAt subpow 1 f 0 :=
      ((hi.fst.const_smul h.pilot.valid.dSub.1).mono (by ugrow [])).prodMk hi.snd
    refine (hf.comp_left ((AllJetAt.mono_budget (h.good j ht x ξ)
      hsub).congr_point he)).congr ?_
    exact h.pilot.valid.dPos.mono fun hp => .of_forall fun _ => by
      simp [f, inv_mul_cancel_left₀ hp.ne']
  · have hu := (h.supp ht hs).2
    exact ⟨hu.1.mono hsub, hu.2.mono hsub⟩

end Singer
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
