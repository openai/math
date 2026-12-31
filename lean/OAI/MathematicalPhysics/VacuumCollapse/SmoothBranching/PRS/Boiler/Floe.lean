module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Cooling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorDefs

/-!
# From ray segments to the trapped-ray test

* Frequency control through conformal identification
* Gear cooling by frequency and half-transport rates
* Sharp rate on a smaller disk suffices: upgrade Heat through an annulus
  of inward rims. No loss at all: only a bounded prefix is lost.
* Robust fixed-duration test and stability through steep perturbations
  (`Frost.storm`)
* Ray tests for the adjoint problem (`Reversal`)

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar WJ _root_.Set _root_.Filter Storm
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Damping (Freq coreI)

section

open Gear

/-! ## Frequency and cooling -/

section Conformal

variable {g g' : Met} {ν : ℝ} {U : Set (V 4)}

lemma freq_change (hf : Freq ν g coreI)
    (ho : IsOpen U) (hs : sp ⁻¹' coreI ⊆ U)
    (hr : ∀ z ∈ U, Regular g z)
    (hc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ g z = r • g' z) :
    Freq ν g' coreI := by
  obtain ⟨b, hb, C, h⟩ := hf
  refine ⟨b, hb, C, fun s e t ht => ?_⟩
  obtain ⟨hu, he⟩ := (ht.mono hs).conformal ho hr hc
  rw [mult, ← he]
  refine h ⟨hu.lives, fun u hmem => ?_⟩
  rw [(((ht.sub hmem).mono hs).conformal ho hr hc).2]
  exact ht.mem u hmem

lemma freq_change_iff (ho : IsOpen U) (hs : sp ⁻¹' coreI ⊆ U)
    (hr : ∀ z ∈ U, Regular g z)
    (hr' : ∀ z ∈ U, Regular g' z)
    (hc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ g z = r • g' z) :
    Freq ν g coreI ↔ Freq ν g' coreI := by
  refine ⟨fun h => freq_change h ho hs hr hc, fun h => freq_change h ho hs hr' ?_⟩
  intro z hz
  obtain ⟨r, hr, he⟩ := hc z hz
  exact ⟨r⁻¹, inv_pos.mpr hr, by rw [he, inv_smul_smul₀ hr.ne']⟩

end Conformal

variable {I : Type} [Fintype I] {P : ℝ} {L : Ground (LC I ℝ)}

abbrev met (L : Ground (LC I ℝ)) : Met := LC.met L.uncurry

section

variable (h : Sea P L)
include h

lemma cd_two (z : V 4) : ContDiffAt ℝ 2 L.uncurry z := by
  rw [← tx_sp z]
  exact (h.smooth _ (mem_univ _) _).of_le (by exact_mod_cast (show 2 ≤ base by decide))

lemma b_cont (z : V 4) : ContinuousAt (fun x => (L.uncurry x).b) z :=
  (cd_two h z).continuousAt.snd.fst

lemma good_at (z : V 4) : GoodA (L.uncurry z).a :=
  h.good _ _

lemma inv_at (z : V 4) : (met L z)⁻¹ = (L.uncurry z).a :=
  mat_inv_inv (good_at h z).1.det_ne

lemma slice_at (z : V 4) : Sliced (met L z) :=
  ⟨(good_at h z).1.inv, by rw [inv_at h z, (good_at h z).2]; norm_num⟩

lemma regular (z : V 4) : Regular (met L) z :=
  ⟨(cd_two h z).fst.matrix_inv (good_at h z).1.det_ne, Eventually.of_forall (slice_at h)⟩

lemma symbol_at (z : V 4) : (L.uncurry z).a = symbol (met L z) := by
  rw [symbol, inv_at h z, (good_at h z).2, neg_neg, inv_one, one_smul]

lemma period : Function.Periodic L.uncurry (tx P 0) := by
  intro z
  simp [Ground.uncurry, sp_add, h.time (z 0)]

lemma met_period : Function.Periodic (met L) (tx P 0) :=
  fun z => congrArg (fun l : LC I ℝ => l.a⁻¹) (period h z)

end

def disk (r : ℝ) : Set (V 3) := {x | rad x ≤ r}

variable {r ν : ℝ} {back : Bool}

lemma disk_sub (hr : r ≤ 0.138) : disk r ⊆ coreI :=
  fun _ h => le_trans h hr

lemma zephyr_disk {g : Met}
    (hP : 1 ≤ P) (hf : Freq ν g coreI) (hr : r ∈ Ioc 0 0.138)
    (ht : Function.Periodic g (tx P 0)) (hg : ∀ z, Regular g z)
    (hs : Face g r) :
    Zephyr P ν g (disk r) := by
  refine ⟨hP, ?_, ht, fun z _ => hg z, mild_iff.mpr ?_⟩
  · exact ⟨0, r, le_rfl, hr.1, hr.2.trans_lt (by norm_num), shell_zero_left.symm, by simp, hs⟩
  · obtain ⟨_, hb, C, hf⟩ := hf.subset (disk_sub hr.2)
    exact ⟨C, fun _ _ _ h => (hf.mono hb.2.le le_rfl) h⟩

lemma face_of_flux {g : Met} (h : Ha.Efflux g (if back then 1 else -1) {r}) :
    Face g r := by
  cases back
  · right
    exact fun z hz => by simpa using h.temporal z (mem_singleton_iff.mpr hz)
  · left
    exact fun z hz => by simpa using h.temporal z (mem_singleton_iff.mpr hz)

lemma ice_of_heat [TurnAPI] [DecidableEq I]
    (h : Coast back r P L)
    (hw : Micro.WC.Region univ 200000 (mach L .off).w)
    (hr : r ≤ 0.138) {C v j α : ℝ}
    (hf : Freq ν (met L) coreI)
    (hh : Heat L.uncurry v C)
    (hj : v + ν * |j - 1 / 2| < α) :
    Icicle back r P L j α := by
  have hz : Zephyr P ν (met L) (disk r) :=
    zephyr_disk h.period hf ⟨radius_pos h.radius, hr⟩ (met_period h.toSea)
      (regular h.toSea) (face_of_flux h.flux)
  have hrated : Rated P (disk r) (met L) L v := by
    refine ⟨fun z _ => symbol_at h.toSea z, h.time, C, fun s t e hst ht => hh s t e hst ?_⟩
    exact ht.mono (preimage_mono <| interior_subset.trans (disk_sub hr))
  rw [Icicle, Ha.Machine.Cold, shop_active h.radius]
  refine hz.cold hrated ⟨⟨hw, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩ hj
  exact fun t => congrArg (fun l x => (l x : LC I ℝ).toComplex) (h.time t)

/-! ## The annulus -/

lemma grad_on_rim {z : V 4} (hz : sp z ≠ 0) :
    grad (fun x => rad (sp x)) z = tx 0 (dir (sp z)) := by
  have h := ((differentiableAt_rad hz).hasFDerivAt.comp z (spCLM 3).hasFDerivAt).fderiv
  funext i
  change fderiv ℝ (rad ∘ sp) z _ = _
  rw [h, ContinuousLinearMap.comp_apply, fderiv_rad hz]
  change _ ⬝ᵥ sp (Pi.single i (1 : ℝ)) = _
  rw [← dotProduct_single_one (tx 0 (dir (sp z))) i]
  rw [dotProduct_comm (tx 0 (dir (sp z))), dot_tx, mul_zero, zero_add, dotProduct_comm]

lemma stamp {E : Type} {f : ℝ → E} (hp : 0 < P)
    (hf : Function.Periodic f P) (t : ℝ) :
    ∃ s ∈ Icc 0 P, f s = f t := by
  have h : f t ∈ range f := mem_range_self _
  rw [← hf.image_Icc hp 0, zero_add] at h
  exact h

private def rimSpeed (g : Met) (q : ℝ × Phase) : ℝ :=
  -(tx 0 (dir q.2.1)) ⬝ᵥ tang (g (tx q.1 q.2.1)) q.2.2

private def slab (P : ℝ) (K : Set (V 3)) : Set (ℝ × Phase) :=
  Icc 0 P ×ˢ (K ×ˢ {p | rad p = 1})

private lemma compact_slab {K : Set (V 3)} (hK : IsCompact K) :
    IsCompact (slab P K) :=
  isCompact_Icc.prod (hK.prod (isCompact_rad_eq 1))

private lemma ne_of_unit {p : V 3} (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

private lemma post {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {f : X → Y} {g : Y → Z}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun x => g (f x)) x :=
  hg.comp hf

private lemma speed_cont {g : Met} (hg : ∀ z, Regular g z) {q : ℝ × Phase}
    (hx : q.2.1 ≠ 0) (hp : q.2.2 ≠ 0) : ContinuousAt (rimSpeed g) q := by
  have h : ContinuousAt (fun q : ℝ × Phase => dir q.2.1) q :=
    post continuousAt_snd.fst (differentiableAt_dir hx).continuousAt
  have hj : ContinuousAt (fun q : ℝ × Phase => g (tx q.1 q.2.1)) q :=
    post (continuousAt_fst.tx continuousAt_snd.fst) (hg _).cd.continuousAt
  have ht := post (hj.prodMk continuousAt_snd.snd)
    (cd_tang (n := 1) (hg _).sliced hp).continuousAt
  exact (continuousAt_const.tx h).neg.dotProduct ht

private lemma speed_pos {g : Met} {J : Set ℝ}
    (h : Ha.Efflux g (-1) J) {q : ℝ × Phase}
    (hx : q.2.1 ≠ 0) (hp : q.2.2 ≠ 0) (hm : rad q.2.1 ∈ J) :
    0 < rimSpeed g q := by
  let z := tx q.1 q.2.1
  have e : sp z = q.2.1 := sp_tx ..
  have hz : rad (sp z) ∈ J := e.symm ▸ hm
  have ht := h.temporal z hz
  rw [neg_one_smul, grad_on_rim (e.symm ▸ hx), e] at ht
  exact ht _ (tang_causal (h.sliced z hz) hp)
    fun he => by simpa using congrFun he 0

private lemma uniform_speed {g : Met} {lo hi : ℝ} (hp : 0 < P)
    (ht : Function.Periodic g (tx P 0)) (hg : ∀ z, Regular g z)
    (hlo : 0 < lo) (h : Ha.Efflux g (-1) (Icc lo hi)) :
    ∃ δ > 0, ∀ t e, rad e.1 ∈ Icc lo hi → e.2 ≠ 0 → δ ≤ rimSpeed g (t, e) := by
  have hx {x : V 3} (hx : x ∈ shell lo hi) : x ≠ 0 :=
    rad_pos_iff.mp (hlo.trans_le hx.1)
  obtain ⟨δ, hδ, hle⟩ :=
    (compact_slab (P := P) (compact_shell (a := lo) (b := hi))).exists_forall_le'
      (fun _ hq => (speed_cont hg (hx hq.2.1) (ne_of_unit hq.2.2)).continuousWithinAt)
      (fun _ hq => speed_pos h (hx hq.2.1) (ne_of_unit hq.2.2) hq.2.1)
  refine ⟨δ, hδ, fun t e he hn => ?_⟩
  have ht' : Function.Periodic (fun t => g (tx t e.1)) P := by
    intro t
    simpa [← tx_add] using ht (tx t e.1)
  obtain ⟨s, hs, heq⟩ := stamp hp ht' t
  have hu := hle (s, e.1, dir e.2) ⟨hs, he, rad_dir hn⟩
  have he' : rimSpeed g (s, e.1, dir e.2) = rimSpeed g (t, e) := by
    simp only [rimSpeed, heq, dir]
    rw [tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hn))]
  exact hu.trans_eq he'

private lemma drop {s t lo δ : ℝ} {f : ℝ → ℝ}
    (hst : s ≤ t) (hp : 0 < δ)
    (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Icc s t, lo ≤ f u → ∃ v ≤ -δ, HasDerivAt f v u)
    (ha : f s - lo < δ / 2 * (t - s)) :
    f t < lo := by
  let F := fun x => f x + δ / 2 * x
  by_contra! h
  have hF : ContinuousOn F (Icc s t) := hc.add (continuousOn_const.mul continuousOn_id)
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hF
  have he : f t + δ / 2 * t ≤ f u + δ / 2 * u := hm (right_mem_Icc.mpr hst)
  have hsu : s < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith)
  have hlo : lo ≤ f u := by
    linarith [mul_le_mul_of_nonneg_left hu.2 hp.le]
  obtain ⟨v, hv, hv'⟩ := hd u hu hlo
  have hvF : HasDerivAt F (v + δ / 2 * 1) u :=
    hv'.add ((hasDerivAt_id' u).const_mul _)
  have hslope : 0 ≤ v + δ / 2 * 1 := by
    refine ge_of_tendsto (hvF.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)) ?_
    filter_upwards [Ioo_mem_nhdsLT hsu] with x hx
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ⟨hx.1.le, hx.2.le.trans hu.2⟩))
      (sub_nonpos.mpr hx.2.le)
  linarith

lemma residence {g : Met} {lo : ℝ} (hp : 0 < P)
    (ht : Function.Periodic g (tx P 0)) (hg : ∀ z, Regular g z)
    (hlo : 0 < lo) (h : Ha.Efflux g (-1) (Icc lo 0.138)) :
    ∃ T ≥ 0, ∀ s t e, s + T ≤ t → Through g (sp ⁻¹' coreI) s e t →
      rad (ray g s e t).1 < lo := by
  obtain ⟨δ, hδ, hd⟩ := uniform_speed hp ht hg hlo h
  have hp' : 0 < δ / 2 := by positivity
  refine ⟨1 / (δ / 2), by positivity, fun s t e hT h => ?_⟩
  have hst : s ≤ t := (le_add_of_nonneg_right (by positivity)).trans hT
  have hv {u} (hu : u ∈ Icc s t) := h.sub (show u ∈ uIcc s t by rwa [uIcc_of_le hst])
  have hb {u} (hu : u ∈ Icc s t) : rad (ray g s e u).1 ≤ 0.138 := by
    have hz : sp (tx u (ray g s e u).1) ∈ coreI := (hv hu).finish
    rw [sp_tx] at hz; exact hz
  refine drop (f := fun u => rad (ray g s e u).1) hst hδ ?_ ?_ ?_
  · exact fun u hu => (post (hv hu).lives.deriv.continuousAt.fst
      continuous_rad.continuousAt).continuousWithinAt
  · intro u hu ha
    refine ⟨-rimSpeed g (u, ray g s e u), neg_le_neg
      (hd _ _ ⟨ha, hb hu⟩ (hv hu).lives.finish.2), ?_⟩
    have hp := hlo.trans_le ha
    have hder := radial_deriv (c := fun x => (ray g s e x).1) hp
      ((hasDerivAt_id' u).tx (hv hu).lives.deriv.fst)
    unfold Gear.radius at hder
    rw [grad_on_rim (by rw [sp_tx]; exact rad_pos_iff.mp hp), sp_tx] at hder
    rw [rimSpeed, neg_dotProduct, neg_neg]
    exact hder
  · refine lt_of_lt_of_le (b := 1) ?_ ?_
    · linarith [hb (left_mem_Icc.mpr hst)]
    · rw [mul_comm]
      exact (div_le_iff₀ hp').mp (by linarith)

/-! ## Short ray bounds -/

lemma matrix_cost (A B : Matrix I I ℝ) :
    ‖A * B‖ ≤ Fintype.card I * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply, mul_assoc]
  refine (norm_sum_le ..).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun k _ => show ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ by
      rw [norm_mul]
      exact mul_le_mul A.norm_entry_le_entrywise_sup_norm B.norm_entry_le_entrywise_sup_norm
        (norm_nonneg _) (norm_nonneg _))

variable {s t : ℝ} {e : Phase}

lemma along (h : Sea P L) (hl : Lives (met L) s e t) : LC.Along L.uncurry s e t :=
  ⟨hl, fun _ _ => b_cont h _⟩

variable [DecidableEq I]

lemma transport_deriv (h : Sea P L) (hl : Lives (met L) s e t) :
    HasDerivAt (LC.transportHalf L.uncurry s e)
      (LC.fiberRate L.uncurry t (ray (met L) s e t) * LC.transportHalf L.uncurry s e t) t := by
  have ht : Tendsto (fun u => (s, e, u)) (𝓝 t) (𝓝 (s, e, t)) :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  exact LC.Along.deriv ((ht.eventually hl.eventually).mono fun _ => along h)

private lemma rate_bound (h : Sea P L) :
    ∃ C ≥ 0, ∀ t e, e.2 ≠ 0 → e.1 ∈ coreI → ‖LC.fiberRate L.uncurry t e‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (compact_slab (P := P) Damping.isCompact_coreI).exists_bound_of_continuousOn
      (f := fun q => LC.fiberRate L.uncurry q.1 q.2)
      (fun q hq => (LC.fiberRate_cont
        (show q ∈ domain (met L) from ⟨regular h _, ne_of_unit hq.2.2⟩)
        (b_cont h _)).continuousWithinAt)
  refine ⟨max 0 C, le_max_left .., fun t e hn hx => ?_⟩
  have ht : Function.Periodic (fun t => LC.fiberRate L.uncurry t e) P := by
    intro t
    have he : Bichar.shift P L.uncurry = L.uncurry := funext (period h)
    dsimp only
    rw [← LC.fiberRate_shift, he]
  obtain ⟨s, hs, hst⟩ := stamp (one_pos.trans_le h.period) ht t
  rw [← hst, ← LC.fiberRate_rescale (inv_pos.mpr (rad_pos_iff.mpr hn))]
  exact (hC (s, e.1, dir e.2) ⟨hs, hx, rad_dir hn⟩).trans (le_max_right ..)

lemma heat_some_rate (h : Sea P L) : ∃ v, Heat L.uncurry v 1 := by
  obtain ⟨C, hp, hC⟩ := rate_bound h
  let v := Fintype.card I * C + 1
  refine ⟨v, fun s t e hst ht => ?_⟩
  have hd {u} (hu : u ∈ Icc s t) :=
    transport_deriv h (ht.sub (by rwa [uIcc_of_le hst])).lives (t := u)
  rw [one_mul]
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (B := fun u => Real.exp (v * (u - s))) (B' := fun u => v * Real.exp (v * (u - s)))
    (fun _ hu => (hd hu).continuousAt.continuousWithinAt)
    (fun _ hu => (hd (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    ?_ ?_ ?_ (right_mem_Icc.mpr hst)
  · rw [LC.transportHalf_self, sub_self, mul_zero, Real.exp_zero]
    exact (Matrix.norm_le_iff zero_le_one).mpr fun i j => by
      simp only [Matrix.one_apply]
      split <;> simp
  · intro u
    rw [mul_comm v (Real.exp _)]
    simpa using (((hasDerivAt_id' u).sub_const s).const_mul v).exp
  · intro u hu he
    have hu' := ht.sub (show u ∈ uIcc s t by rw [uIcc_of_le hst]; exact Ico_subset_Icc_self hu)
    have hx : sp _ ∈ coreI := hu'.finish
    rw [sp_tx] at hx
    refine (matrix_cost ..).trans_lt ?_
    rw [he]
    have hle := mul_le_mul_of_nonneg_left (hC u _ hu'.lives.finish.2 hx)
      (Nat.cast_nonneg' (Fintype.card I))
    exact mul_lt_mul_of_pos_right (hle.trans_lt (lt_add_one _)) (Real.exp_pos _)

lemma heat_of_thermal {lo v : ℝ} (h : Sea P L) (hlo : 0 < lo) (hr : lo ≤ r)
    (hf : Ha.Efflux (met L) (-1) (Icc lo 0.138)) (hv : Thermal (disk r) L v) :
    ∃ C, Heat L.uncurry v C := by
  obtain ⟨T, hT, hres⟩ := residence (one_pos.trans_le h.period) (met_period h)
    (regular h) hlo hf
  obtain ⟨w, hw⟩ := heat_some_rate h
  obtain ⟨c, hc⟩ := hv
  let D := Real.exp (|w - v| * T)
  let E := Fintype.card I * c * D
  refine ⟨max D E, fun s t e hst ht => ?_⟩
  have short {u : ℝ} (hu : u ∈ Icc s t) (hu' : u ≤ s + T) :
      ‖LC.transportHalf L.uncurry s e u‖ ≤ D * Real.exp (v * (u - s)) := by
    refine (hw s u e hu.1 (ht.sub (by rwa [uIcc_of_le hst]))).trans ?_
    rw [one_mul, show D = Real.exp _ from rfl, ← Real.exp_add, Real.exp_le_exp]
    rw [← sub_le_iff_le_add, ← sub_mul]
    exact mul_le_mul (le_abs_self _) (by linarith) (sub_nonneg.mpr hu.1) (abs_nonneg _)
  let u := s + T
  rcases le_total t u with htu | hut
  · exact (short (right_mem_Icc.mpr hst) htu).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _))
  have hsu : s ≤ u := le_add_of_nonneg_right hT
  have sub {x} (hx : x ∈ Icc s t) := ht.sub (show x ∈ uIcc s t by rwa [uIcc_of_le hst])
  have hu := sub ⟨hsu, hut⟩
  have hray : Through (LC.met L.uncurry) (sp ⁻¹' interior (disk r)) u
      (ray (LC.met L.uncurry) s e u) t := by
    refine ⟨(hu.changeStart ht).lives, fun x hx => ?_⟩
    rw [uIcc_of_le hut] at hx
    have hx' := sub ⟨hsu.trans hx.1, hx.2⟩
    rw [mem_preimage, hu.lives.comp hx'.lives, sp_tx]
    exact mem_interior_iff_mem_nhds.mpr
      (continuous_rad.continuousAt (Iic_mem_nhds ((hres s x e hx.1 hx').trans_le hr)))
  rw [← (along h hu.lives).cocycle (along h ht.lives)]
  refine (matrix_cost ..).trans ((mul_le_mul_of_nonneg_left
    (short ⟨hsu, hut⟩ le_rfl) (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hc _ _ _ hut hray) (by positivity)) (by unfold D; positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_nonneg _))
  rw [show v * (t - s) = v * (t - u) + v * (u - s) by ring, Real.exp_add]
  unfold E
  ring

/-! ## The fixed-duration test

We control Heat and Freq together. Use transport norm with a dimension
factor so that it is submultiplicative.
-/

def size (I : Type) [Fintype I] : ℝ := Fintype.card I + 1

omit [DecidableEq I] in
lemma one_le_size : 1 ≤ size I :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

omit [DecidableEq I] in
lemma size_mul (A B : Matrix I I ℝ) :
    size I * ‖A * B‖ ≤ (size I * ‖A‖) * (size I * ‖B‖) := by
  rw [mul_assoc, mul_left_comm ‖A‖, ← mul_assoc (size I) ‖A‖]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans one_le_size)
  refine (matrix_cost ..).trans ?_
  gcongr
  exact le_add_of_nonneg_right zero_le_one

def Test (L : Ground (LC I ℝ)) (v b D s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  size I * ‖LC.transportHalf L.uncurry s e t‖ ≤ Real.exp (D + v * (t - s)) ∧
  |Real.log (mult (met L) s e t)| ≤ D + b * (t - s)

abbrev Cross (L : Ground (LC I ℝ)) :=
  Through (met L) (sp ⁻¹' coreI)

def FullTest (L : Ground (LC I ℝ)) (v b D : ℝ) : Prop :=
  ∀ s e t, s ≤ t → Cross L s e t → Test L v b D s e t

def Block (P : ℝ) (L : Ground (LC I ℝ)) (v b D T : ℝ) : Prop :=
  ∀ s ∈ Icc 0 P, ∀ e : Phase, rad e.2 = 1 →
    ∀ t, s ≤ t → t - s ≤ T → Cross L s e t → Test L v b D s e t

variable {u v b D E T : ℝ}

lemma Test.trans (h : Sea P L) (ht : Cross L s e t) (hu : Cross L s e u)
    (ht' : Test L v b D s e t) (hu' : Test L v b E t (ray (met L) s e t) u) :
    Test L v b (D + E) s e u := by
  have x (w : ℝ) : D + E + w * (u - s) = D + w * (t - s) + (E + w * (u - t)) := by ring
  constructor
  · rw [← (along h ht.lives).cocycle (along h hu.lives), x, Real.exp_add, mul_comm (Real.exp _)]
    exact (size_mul ..).trans <| mul_le_mul hu'.1 ht'.1
      (mul_nonneg (zero_le_one.trans one_le_size) (norm_nonneg _)) (Real.exp_nonneg _)
  · rw [x, ← ht.lives.mult_comp hu.lives,
      Real.log_mul ht.lives.mult_pos.ne' (ht.changeStart hu).lives.mult_pos.ne']
    exact (abs_add_le ..).trans (add_le_add ht'.2 hu'.2)

lemma Test.promote (h : Test L v b D s e t) {δ : ℝ}
    (he : D ≤ E + δ * (t - s)) :
    Test L (v + δ) (b + δ) E s e t := by
  exact ⟨h.1.trans (Real.exp_le_exp.mpr (by linarith)), h.2.trans (by linarith)⟩

lemma Block.test (h : Sea P L) (hb : Block P L v b D T)
    (hst : s ≤ t) (hT : t - s ≤ T) (ht : Cross L s e t) :
    Test L v b D s e t := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (zero_lt_one.trans_le h.period) s 0
  rw [zero_add] at hn
  let a := n • P
  have hL : Bichar.shift a L.uncurry = L.uncurry := by
    funext z
    simp [Bichar.shift, Ground.uncurry, sp_add, h.time.int_mul n (z 0), a]
  have hm : Bichar.shift a (met L) = met L :=
    congrArg LC.met hL
  have ht' : Cross L (s + a) e (t + a) := by
    rw [Cross, ← through_shift (U := sp ⁻¹' coreI) a (by simp [sp_add]), hm]
    exact ht
  have hs := hb (s + a) (Ico_subset_Icc_self hn) (normed e) (rad_normed ht.lives.start.2)
    (t + a) (by gcongr) (by rwa [add_sub_add_right_eq_sub])
    (through_normed.mpr ht')
  rw [Test, mult_normed, LC.transportHalf_normed,
    ← mult_shift, ← LC.transportHalf_shift a (along h ht'.lives),
    hm, hL, add_sub_add_right_eq_sub] at hs
  exact hs

lemma Block.full (h : Sea P L) (hb : Block P L v b D T) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : D ≤ δ * T) :
    FullTest L (v + δ) (b + δ) D := by
  intro s e t hst ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / T)
  rw [div_lt_iff₀ hT] at hn
  induction n generalizing t with
  | zero => rw [Nat.cast_zero, zero_mul] at hn; linarith
  | succ n ih =>
    rcases le_total (t - s) T with hd | hd
    · exact (hb.test h hst hd ht).promote (le_add_of_nonneg_right
        (mul_nonneg hδ (sub_nonneg.mpr hst)))
    · have hu : t - T ∈ Icc s t := ⟨by linarith, by linarith⟩
      have hu' := ht.sub (show t - T ∈ uIcc s t by rwa [uIcc_of_le hst])
      rw [Nat.cast_succ, add_mul] at hn
      rw [← add_zero D]
      exact Test.trans h hu' ht (ih (t - T) hu.1 hu' (by linarith))
        ((hb.test h hu.2 (by linarith) (hu'.changeStart ht)).promote (by linarith))

lemma FullTest.of_rates {C : ℝ} (hh : Heat L.uncurry v C) (hf : Freq ν (met L) coreI) :
    ∃ b ∈ Ioo 0 ν, ∃ D ≥ 0, FullTest L v b D := by
  obtain ⟨b, hb, E, hf⟩ := hf
  let D := max (max E 0) (size I * C)
  refine ⟨b, hb, D, le_max_of_le_left (le_max_right ..), fun s e t hst ht => ⟨?_, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_left (hh _ _ _ hst ht)
      (zero_le_one.trans one_le_size)).trans ?_
    rw [Real.exp_add, ← mul_assoc]
    have hD : size I * C ≤ D := le_max_right ..
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp D]) (Real.exp_nonneg _)
  · have he : E ≤ D := le_max_of_le_left (le_max_left ..)
    simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using (hf.mono le_rfl he ht)

lemma FullTest.heat (h : FullTest L v b D) {w : ℝ} (hle : v ≤ w) :
    Heat L.uncurry w (Real.exp D) := by
  intro s t e hst ht
  refine (le_mul_of_one_le_left (norm_nonneg _) one_le_size).trans
    (((h _ _ _ hst ht).1).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hst))

lemma FullTest.freq (h : FullTest L v b D) (hb : b ∈ Ioo 0 ν) :
    Freq ν (met L) coreI := by
  refine ⟨b, hb, D, fun s e t ht => ?_⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (h _ _ _ hst ht).2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    have hu := (h _ _ _ hts ht.rev).2
    rwa [ht.lives.mult_rev, Real.log_inv, abs_neg] at hu

end

/-!
## Stability along rays

Under the steep chamber perturbations the full ray (position and momentum)
and associated half transport continue uniformly through each prescribed
short block, in particular preserving growth tests with slack.

Key: on a short patch near a focusing axis a ray crosses axis levels
strictly monotonically. Thus the inverse-radius loss integrates to a
logarithm, even though it appears at derivative level before we estimate any
ray quantities. The analysis below uses an ar-sinh primitive.

See PRS III.G1 for the auxiliary wave estimates, III.J for ray
convergence (we treat only the zeroth-order convergence here).
-/

section
open scoped Ultra.Grow

open Ultra

namespace Frost
open Ultra.Extensions

section

variable {E : Type} [NormedAddCommGroup E] {x y : Hy E} {c : E}

lemma halo : Near (𝓝 c) x ↔ ‖x - c‖ ≺ 1 := by simp [near_nhds_iff, dist_eq_norm]

lemma next (hx : Near (𝓝 c) x) (hd : ‖y - x‖ ≺ 1) : Near (𝓝 c) y := by
  have he : Ev (y - c = y - x + (x - c)) := .of_forall (by intro; abel)
  exact halo.mpr (by vgrow [hd, halo.mp hx, he])

lemma bounded (hx : Near (𝓝 c) x) : ‖x‖ ≲ 1 := by vgrow! [halo.mp hx]

lemma limit [ProperSpace E] (hx : ‖x‖ ≲ 1) : ∃ c : E, Near (𝓝 c) x := by
  obtain ⟨C, -, hC⟩ := hx
  simp only [abs_norm, abs_one, mul_one] at hC
  exact exists_near_of_norm_le hC

end

/-! ### Tracking by a barrier -/

section Barrier

variable {E : Type} [NormedAddCommGroup E]

private lemma contact {g : ℝ → ℝ} (hc : Continuous g) {s t : ℝ} (hst : s ≤ t)
    (hs : g s ≤ 0) (ht : 0 ≤ g t) :
    ∃ b ∈ Icc s t, g b = 0 ∧ ∀ u ∈ Icc s b, g u ≤ 0 := by
  obtain ⟨b, ⟨hb, hb'⟩, hlo⟩ :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const hc)).exists_isLeast
      ⟨t, right_mem_Icc.mpr hst, ht⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hb.1 hc.continuousOn ⟨hs, hb'⟩
  obtain rfl := le_antisymm hu.2 (hlo ⟨⟨hu.1, hu.2.trans hb.2⟩, he.ge⟩)
  refine ⟨_, hb, he, fun v hv => ?_⟩
  by_contra! h
  obtain rfl := le_antisymm hv.2 (hlo ⟨⟨hv.1, hv.2.trans hb.2⟩, h.le⟩)
  exact h.ne' he

private structure Double (f : ℝ → E) (s t H ε a b : ℝ) : Prop where
  left : s ≤ a
  le : a ≤ b
  right : b ≤ t
  pos : 0 < ‖f b‖
  range : ∀ u ∈ Icc a b, ‖f u‖ ≤ ‖f b‖
  short : H * (b - a) ≤ 1
  twice : ‖f a‖ ≤ ‖f b‖ / 2
  low : H * ε ≤ ‖f b‖
  high : H * ‖f b‖ ≤ 1

private lemma double {f : ℝ → E} {s t H ε δ : ℝ}
    (hc : Continuous f) (hst : s ≤ t) (hH : 0 < H) (hp : 0 < δ)
    (hl : H * ε ≤ δ) (hs : ‖f s‖ ≤ δ / 2)
    (ht : δ * Real.exp (H * (t - s)) ≤ ‖f t‖)
    (hb : H * (δ * Real.exp (H * (t - s))) ≤ 1) :
    ∃ a b, Double f s t H ε a b := by
  let g := fun u => δ * Real.exp (H * (u - s))
  have hg : Monotone g := fun u v h => by unfold g; gcongr
  have hs' : g s = δ := by simp [g]
  obtain ⟨b, hm, he, hw⟩ := contact (g := fun u => ‖f u‖ - g u)
    (by unfold g; fun_prop) hst (by rw [hs']; linarith) (sub_nonneg.mpr ht)
  rw [sub_eq_zero] at he
  have lb : δ ≤ ‖f b‖ := hs'.symm.trans_le ((hg hm.1).trans_eq he.symm)
  let a := max s (b - 1 / H)
  have ha : s ≤ a := le_max_left ..
  have hab : a ≤ b := max_le hm.1 (sub_le_self _ (by positivity))
  refine ⟨a, b, ha, hab, hm.2, hp.trans_le lb, ?_, ?_, ?_, hl.trans lb, ?_⟩
  · exact fun u hu => (sub_nonpos.mp <| hw u ⟨ha.trans hu.1, hu.2⟩).trans
      ((hg hu.2).trans_eq he.symm)
  · rw [mul_comm, ← le_div_iff₀ hH, sub_le_comm]
    exact le_max_right ..
  · rcases max_choice s (b - 1 / H) with h | h
    · rw [show a = s from h]; linarith
    refine (sub_nonpos.mp <| hw a ⟨ha, hab⟩).trans ?_
    have hd : H * (b - s) = H * (a - s) + 1 := by rw [show a = _ from h]; field_simp; ring
    rw [le_div_iff₀ (by norm_num), he]
    unfold g
    rw [hd, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
  · rw [he]
    exact (mul_le_mul_of_nonneg_left (hg hm.2) hH.le).trans hb

variable [NormedSpace ℝ E]

private lemma mean {f : ℝ → E} {w : ℝ → ℝ} {a b C M ε : ℝ} (hab : a ≤ b)
    (hf : Differentiable ℝ f)
    (hw : ∀ u ∈ Icc a b, DifferentiableAt ℝ w u)
    (hd : ∀ u ∈ Icc a b, ‖deriv f u‖ ≤ C * (M + ε * deriv w u)) :
    ‖f b‖ ≤ ‖f a‖ + C * (M * (b - a) + ε * (w b - w a)) := by
  let B := fun u => ‖f a‖ + C * (M * (u - a) + ε * (w u - w a))
  have hB (u) (hu : u ∈ Icc a b) : HasDerivAt B (C * (M + ε * deriv w u)) u := by
    simpa only [mul_one] using! (((((hasDerivAt_id' u).sub_const a).const_mul M).add
      (((hw u hu).hasDerivAt.sub_const (w a)).const_mul ε)).const_mul C).const_add ‖f a‖
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (B := B)
    (B' := fun u => C * (M + ε * deriv w u)) hf.continuous.continuousOn
    (fun u _ => (hf u).hasDerivAt.hasDerivWithinAt)
    (by simp [B])
    (fun u hu => (hB u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hB u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => hd u (Ico_subset_Icc_self hu))
    (right_mem_Icc.mpr hab)

/-- Infinitesimal tracking test. `f` is a discrepancy; assume it's
infinitesimal at the start. Its derivative need only be controlled when
the discrepancy is infinitesimal, allowing loss of an infinitesimal
times a nonnegative function with bounded primitive on each halo of
time.

If the test fails, first contact of the norm with a sufficiently slowly
growing exponential would yield a doubling over an infinitesimal
interval at a still infinitesimal height; impossible by mean value.
-/
lemma barrier {f : Hy (ℝ → E)} {s t ε : Hy ℝ} {s₀ t₀ : ℝ}
    (hf : Ev (Differentiable ℝ f)) (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hst : Ev (s ≤ t)) (hi : ‖f s‖ ≺ 1) (hp : Ev (0 < ε)) (he : ε ≺ 1)
    (hw : ∀ c : ℝ, ∃ w : Hy (ℝ → ℝ), ∀ u : Hy ℝ,
      Near (𝓝 c) u → ‖f u‖ ≺ 1 →
      Ev (DifferentiableAt ℝ w u ∧ 0 ≤ deriv w u) ∧
      w u ≲ 1 ∧
      ‖deriv f u‖ ≲ ‖f u‖ + ε * (1 + deriv w u)) :
    ‖f t‖ ≺ 1 := by
  by_contra hn
  have step (H : ℝ) (hH : 0 < H) : Ev (∃ a b, Double f s t H ε a b) := by
    let δ : Hy ℝ := H * ε + ‖f s‖ * 2
    have hx : Real.exp (H * (t - s)) ≲ 1 := by
      have h := bounded (((Near.const H).mul (ht.sub hs)).map_nhds Real.continuous_exp.continuousAt)
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using h
    have hx' : δ * Real.exp (H * (t - s)) ≺ 1 := by unfold δ; ugrow [hi, he, hx]
    have ht' : Ev (δ * Real.exp (H * (t - s)) ≤ ‖f t‖) := by ugrow [hx', hn]
    have hb : Ev (H * (δ * Real.exp (H * (t - s))) ≤ 1) := by ugrow [hx']
    filter_upwards [hf, hst, hp, ht', hb] with i hf hst hp ht hb
    refine double hf.continuous hst hH (by unfold δ; positivity) ?_ ?_ ht hb
    · exact le_add_of_nonneg_right (by positivity)
    · rw [le_div_iff₀ (by norm_num)]
      exact le_add_of_nonneg_left (by positivity)
  obtain ⟨n, hn, hd⟩ := overspill
    (fun n => ∃ a b, Double f s t ((n : ℝ) + 1) ε a b)
    (fun n => step _ (by positivity))
  obtain ⟨a, hd⟩ := ev_exists.mp hd
  obtain ⟨b, hd⟩ := ev_exists.mp hd
  have hi : (n : ℝ)⁻¹ ≺ 1 :=
    near_zero_iff.mp <| hn.map (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hp' : Ev (0 < (n : ℝ)) :=
    (hn.ev (eventually_gt_atTop 0)).mono fun h => Nat.cast_pos.mpr h
  have hh : 1 ≺ (n : ℝ) + 1 := by ugrow [hp', hi]
  have hab := hd.mono fun h => h.le
  have hsmall : ‖f b‖ ≺ 1 := by ugrow [hp', hh, hd.mono fun h => h.high]
  have hlow : ε ≺ ‖f b‖ := by ugrow [hp', hh, hp, hd.mono fun h => h.low]
  have hshort : b - a ≺ 1 := by ugrow [hp', hh, hab, hd.mono fun h => h.short]
  obtain ⟨c, hc⟩ := limit (x := a) (by
    vgrow [hd.mono fun h => h.left, hd.mono fun h => h.le.trans h.right, bounded hs, bounded ht])
  obtain ⟨w, hw⟩ := hw c
  have key (u : Hy ℝ) (hu : Ev (u ∈ Icc a b)) :
      Ev (DifferentiableAt ℝ w u ∧ 0 ≤ deriv w u) ∧
      w u ≲ 1 ∧
      ‖deriv f u‖ ≲ ‖f b‖ + ε * deriv w u := by
    have hx : Ev (‖f u‖ ≤ ‖f b‖ ∧ 0 ≤ u - a ∧ u - a ≤ b - a) := by
      filter_upwards [hd, hu] with i hd hu
      exact ⟨hd.range _ hu, sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 _⟩
    obtain ⟨h1, h2, h3⟩ := hw u (next hc (by vgrow [hx, hshort])) (by ugrow [hx, hsmall])
    exact ⟨h1, h2, by ugrow [hp, hx, hlow, h1.mono fun h => h.2, h3]⟩
  have h1 : Ev (∀ u ∈ Icc a b, DifferentiableAt ℝ w u ∧ 0 ≤ deriv w u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (key u hu).1
  obtain ⟨C, -, hC⟩ := uniformizeBound (fun u => u ∈ Icc a b) (fun u => ‖deriv f u‖)
    (fun u => ‖f b‖ + ε * deriv w u) (fun u hu => (key u hu).2.2)
  have hle : Ev (‖f b‖ / 2 ≤ C * (‖f b‖ * (b - a) + ε * (w b - w a))) := by
    filter_upwards [hf, hd, hp, h1, hC] with i hf hd hp h1 hC
    have hm : ‖f b‖ ≤ ‖f a‖ + C * (‖f b‖ * (b - a) + ε * (w b - w a)) := by
      apply mean hd.le hf (fun u hu => (h1 u hu).1)
      intro u hu
      have pos := (h1 u hu).2
      specialize hC u hu
      rwa [abs_norm, abs_of_nonneg (by positivity)] at hC
    linarith only [hm, hd.twice]
  change False
  ugrow [hle, hlow, hshort, (key a (hab.mono fun h => left_mem_Icc.mpr h)).2.1,
    (key b (hab.mono fun h => right_mem_Icc.mpr h)).2.1]

end Barrier

section

variable {X D E : Type}
  [NormedAddCommGroup X] [NormedAddCommGroup D] [NormedAddCommGroup E]
  [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E]
  {x y : Hy X} {x₀ : X}

lemma lip (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y)
    {f : X → E} (hc : ContDiffAt ℝ 1 f x₀) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  obtain ⟨K, s, hs, h⟩ := hc.exists_lipschitzOnWith
  have hi : Ev (‖f x - f y‖ ≤ K * ‖x - y‖) := by
    filter_upwards [hx.mem hs, hy.mem hs] with i hx hy using h.norm_sub_le hx hy
  ugrow [hi]

/-- Lipschitz estimate comparing a bounded state to one with arbitrarily
large second component, for sensitivity linear in that component's size. -/
lemma tall [ProperSpace D] (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y)
    {f : X × D → E} (hc : ∀ d, ContDiffAt ℝ 1 f (x₀, d))
    (hs : ∀ x (r : ℝ) d, f (x, r • d) = r • f (x, d))
    {d e : Hy D} {d₀ : D} (hd : Near (𝓝 d₀) d)
    {S : Hy ℝ} (hxy : ‖y - x‖ ≲ S) (hde : ‖e - d‖ ≲ S) :
    ‖f (y, e) - f (x, d)‖ ≲ S := by
  by_cases h : S ≺ 1
  · have he := next hd (y := e) (by ugrow [hde, h])
    apply (lip (hy.prodMk he) (hx.prodMk hd) (hc d₀)).trans
    change ‖(y - x, e - d)‖ ≲ S
    vgrow [hxy, hde]
  · obtain ⟨e₀, he⟩ := limit (x := S⁻¹ • e) (by vgrow! [h, hde, bounded hd])
    have hy' := bounded ((hy.prodMk he).map_nhds (hc e₀).continuousAt)
    have hx' := bounded ((hx.prodMk hd).map_nhds (hc d₀).continuousAt)
    simp only [hs, norm_smul] at hy'
    vgrow [h, hy', hx']

lemma post {g : D → X} {d : D} {f : X → E} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g d) (hf : ContDiffAt ℝ n f (g d)) :
    ContDiffAt ℝ n (fun d => f (g d)) d := hf.comp d hg

end

/-! ### Derivative of ray and transport in terms of local variables

The right hand side is affine in the potentially tall entries (divergence,
first-order coefficient); we homogenize using one extra scalar coordinate.
-/

def hh (p : Mat 4 4 × V 3) := ham p.1⁻¹ p.2
def speed (p : Mat 4 4 × V 3) := Bichar.vel p.1⁻¹ p.2

lemma sliced_inv {A : Mat 4 4} (h : GoodA A) : Sliced A⁻¹ :=
  ⟨h.1.inv, by rw [mat_inv_inv h.1.det_ne, h.2]; norm_num⟩

lemma hh_cd {A : Mat 4 4} (h : GoodA A) {p : V 3} (hp : p ≠ 0) :
    ContDiffAt ℝ 2 hh (A, p) :=
  post (f := fun d : Mat 4 4 × V 3 => ham d.1 d.2)
    (g := fun d : Mat 4 4 × V 3 => (d.1⁻¹, d.2))
    ((contDiffAt_fst.matrix_inv h.1.det_ne).prodMk contDiffAt_snd)
    (cd_ham (sliced_inv h) hp)

lemma speed_cd {A : Mat 4 4} (h : GoodA A) {p : V 3} (hp : p ≠ 0) :
    ContDiffAt ℝ 1 speed (A, p) :=
  post (f := fun d : Mat 4 4 × V 3 => Bichar.vel d.1 d.2)
    (g := fun d : Mat 4 4 × V 3 => (d.1⁻¹, d.2))
    ((contDiffAt_fst.matrix_inv h.1.det_ne).prodMk contDiffAt_snd)
    (cd_vel (sliced_inv h) hp)

abbrev State (I : Type) := Phase × Matrix I I ℝ
abbrev Rough (I : Type) := ℝ × (Fin 4 → Mat 4 4) × (Fin 4 → Matrix I I ℝ)
abbrev Fine (I : Type) := State I × Mat 4 4

def trace (d : Fin 4 → Mat 4 4) (j : Fin 4) : ℝ := ∑ i, d i i j

variable {I : Type} [Fintype I] [DecidableEq I]

def fieldR (v : Fine I × Rough I) : State I :=
  let y := v.1.1
  let a := v.1.2
  let p := y.1.2
  let d := v.2.2.1
  ((v.2.1 • speed (a, p),
     fun i => -fderiv ℝ hh (a, p) (d i.succ, 0)),
    LC.rate a (trace d) v.2.2.2 (wav a⁻¹ p) * y.2)

lemma field_scale (x : Fine I) (r : ℝ) (d : Rough I) :
    fieldR (x, r • d) = r • fieldR (x, d) := by
  simp only [fieldR, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd]
  refine Prod.ext (Prod.ext (mul_smul ..) ?_) ?_
  · dsimp only
    ext i
    rw [Pi.smul_apply, Pi.smul_apply, smul_neg, ← map_smul, Prod.smul_mk, smul_zero]
  dsimp only
  rw [← Matrix.smul_mul]
  have he : trace (r • d.2.1) = r • trace d.2.1 := by
    ext
    simp [trace, Finset.mul_sum]
  rw [he, LC.rate, LC.rate, smul_dotProduct, smul_comm r (_⁻¹), smul_sub r,
    Finset.smul_sum]
  simp only [Pi.smul_apply, smul_comm r, smul_eq_mul, mul_smul]

open scoped _root_.Matrix

lemma field_cd {x : Fine I} (h : GoodA x.2) (hp : x.1.1.2 ≠ 0) (d : Rough I) :
    ContDiffAt ℝ 1 fieldR (x, d) := by
  have ha : ContDiffAt ℝ 1 (fun v => v.1.2) (x, d) := contDiffAt_fst.snd
  have hp' : ContDiffAt ℝ 1 (fun v => v.1.1.1.2) (x, d) := contDiffAt_fst.fst.fst.snd
  have hd : ContDiffAt ℝ 1 (fun v => v.2.2.1) (x, d) := contDiffAt_snd.snd.fst
  have hv := post (ha.prodMk hp') (speed_cd h hp)
  unfold fieldR
  dsimp only
  refine ((contDiffAt_snd.fst.smul hv).prodMk (contDiffAt_pi.mpr fun i => ?_)).prodMk ?_
  · have hD := post (ha.prodMk hp') ((hh_cd h hp).fderiv_right (by norm_num))
    exact (hD.clm_apply ((contDiffAt_pi.mp hd i.succ).prodMk contDiffAt_const)).neg
  have hk := post ((ha.matrix_inv h.1.det_ne).prodMk hp') (cd_wav (sliced_inv h) hp)
  have ht : ContDiffAt ℝ 1 (fun v => trace v.2.2.1) (x, d) := by
    refine contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ => ?_
    exact contDiffAt_matrix.mp (contDiffAt_pi.mp hd i) i j
  have hb : ContDiffAt ℝ 1 (fun v => v.2.2.2) (x, d) := contDiffAt_snd.snd.snd
  have hq := aff_neg (sliced_inv h) hp
  rw [aff, mat_inv_inv h.1.det_ne] at hq
  have hr := post (ha.prodMk (ht.prodMk (hb.prodMk hk))) (LC.rate_cd hq.ne)
  exact hr.matrix_mul contDiffAt_fst.fst.snd

abbrev Medium (I : Type) := Ground (LC I ℝ)

def basept (q : ℝ × State I) := tx q.1 q.2.1.1

def fine (L : Medium I) (q : ℝ × State I) : Fine I :=
  (q.2, canyonA L (basept q))

def rough (L : Medium I) (z : V 4) : Rough I :=
  (1, grad (canyonA L) z, canyonB L z)

def rhs (L : Medium I) (q : ℝ × State I) :=
  fieldR (fine L q, rough L (basept q))

variable {P : ℝ}

omit [DecidableEq I] in
lemma cd_basept (q : ℝ × State I) : ContDiffAt ℝ 1 basept q :=
  contDiffAt_fst.tx contDiffAt_snd.fst.fst

section

variable {L : Medium I} (h : Sea P L)
include h

omit [DecidableEq I] in
lemma top_cd (z : V 4) : ContDiffAt ℝ 2 (canyonA L) z :=
  (cd_two h z).fst

omit [DecidableEq I] in
lemma fine_cd (q : ℝ × State I) : ContDiffAt ℝ 1 (fine L) q := by
  have hd := post (cd_basept q) ((top_cd h _).of_le (by norm_num))
  exact contDiffAt_snd.prodMk hd

omit [DecidableEq I] in
lemma rough_cd (z : V 4) : ContDiffAt ℝ 1 (rough L) z :=
  contDiffAt_const.prodMk
    ((contDiffAt_pi.mpr fun i => (top_cd h z).pd i (by norm_num)).prodMk
      ((cd_two h z).snd.fst.of_le (by norm_num)))

lemma rhs_cd {q : ℝ × State I} (hp : q.2.1.2 ≠ 0) :
    ContDiffAt ℝ 1 (rhs L) q := by
  have h1 := (fine_cd h q).prodMk (post (cd_basept q) (rough_cd h _))
  have h2 := post h1 (field_cd (good_at h _) hp _)
  exact h2

lemma rhs_eq {q : ℝ × State I} (hp : q.2.1.2 ≠ 0) :
    rhs L q = (field (met L) (q.1, q.2.1),
      LC.fiberRate L.uncurry q.1 q.2.1 * q.2.2) := by
  simp only [rhs, fieldR, fine, rough, field, one_smul]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  let p := q.2.1.2
  let z := basept q
  have ha := (top_cd h z).differentiableAt (by norm_num)
  funext i
  change _ = -pd i.succ (hh ∘ fun y => (canyonA L y, p)) z
  rw [pd_comp _ (ha.prodMk (differentiableAt_const p)),
    pd_prodMk ha (differentiableAt_const p), pd_const]
  · rfl
  · exact (hh_cd (good_at h z) hp).differentiableAt (by norm_num)

end

def loss (K r : ℝ) := 1 / (r * Real.log K)

/-- Ordinary, pointwise size bounds for one packet comparison. -/
structure Packet (L₀ : Medium I) (B ε K : ℝ) (R : V 4 → ℝ)
    (A : V 4 → Mat 4 4) (δ : ℝ) (L : Medium I) : Prop where
  high : Real.exp 1 ≤ K
  reach : Reach K R A B δ
  tiny : |δ| ≤ ε
  frame (x) : ‖A x - canyonA L₀ x‖ ≤ ε
  fine (x) : ‖canyonA L x - canyonA L₀ x‖ ≤ ε
  rough (x) : ‖rough L x - rough L₀ x‖ ≤ ε * (1 + loss K (R x))

lemma positive_K {K : ℝ} (h : Real.exp 1 ≤ K) : 0 < K :=
  (Real.exp_pos _).trans_le h

lemma log_ge {K : ℝ} (h : Real.exp 1 ≤ K) : 1 ≤ Real.log K := by
  rwa [← Real.exp_le_exp, Real.exp_log (positive_K h)]

variable {L₀ : Medium I} {B : ℝ} {ε K δ : Hy ℝ} {R : Hy (V 4 → ℝ)}
  {A : Hy (V 4 → Mat 4 4)} {L : Hy (Medium I)}

structure Pair (P : ℝ) (L₀ : Medium I) (B : ℝ) (ε K : Hy ℝ)
    (R : Hy (V 4 → ℝ)) (A : Hy (V 4 → Mat 4 4)) (δ : Hy ℝ) (L : Hy (Medium I)) : Prop where
  ref : Sea P L₀
  packet : Ev (Packet L₀ B ε K R A δ L)
  small : ε ≺ 1
  pos : Ev (0 < ε)

namespace Pair

variable (h : Pair P L₀ B ε K R A δ L)
include h

section
omit [DecidableEq I]

lemma fine_gap (q : Hy (ℝ × State I)) : ‖fine L q - fine L₀ q‖ ≲ ε := by
  have he : Ev (‖fine L q - fine L₀ q‖ ≤ ε) := by
    filter_upwards [h.packet, h.pos] with i hi hp
    simpa [fine, Prod.norm_def, hp.le] using hi.fine (basept q)
  ugrow [he]

lemma fine_near {q : Hy (ℝ × State I)} {x : ℝ × State I} (hq : Near (𝓝 x) q) :
    Near (𝓝 (fine L₀ x)) (fine L q) :=
  next (hq.map_nhds (fine_cd h.ref x).continuousAt) (by ugrow [h.fine_gap q, h.small])

lemma rpos (x : Hy (V 4)) : Ev (0 < R x) := h.packet.mono fun hi => hi.reach.pos x
lemma high : Ev (Real.exp 1 ≤ K) := h.packet.mono fun hi => hi.high
lemma kpos : Ev (0 < K) := h.high.mono positive_K
lemma high' : Ev (1 ≤ Real.log K) := h.high.mono log_ge

lemma loss_pos (x : Hy (V 4)) : Ev (0 < loss K (R x)) := by
  unfold loss
  ugrow [h.rpos x, h.high']

end

lemma delta {q : Hy (ℝ × State I)} {x : ℝ × State I}
    (hp : x.2.1.2 ≠ 0) (hq : Near (𝓝 x) q) :
    ‖rhs L q - rhs L₀ q‖ ≲ ε * (1 + loss K (R (basept q))) := by
  have hr := (hq.map_nhds (cd_basept x).continuousAt).map_nhds
    (rough_cd h.ref _).continuousAt
  apply tall (hq.map_nhds (fine_cd h.ref x).continuousAt) (h.fine_near hq)
    (field_cd (good_at h.ref _) hp) field_scale hr
  · ugrow [h.fine_gap q, h.loss_pos (basept q)]
  · have he := h.packet.mono fun hi => hi.rough (basept q)
    ugrow [he]

end Pair

/-! ### Primitive along a crossing -/

def normal (a : Mat 4 4) (i : Fin 3) := a 0 i.succ

lemma normal_cont : Continuous normal := by
  exact continuous_pi fun i => continuous_id.matrix_elem 0 i.succ

lemma crossing_sign {a : Mat 4 4} (h : GoodA a) {p : V 3} (hp : p ≠ 0) :
    0 < -(p ⬝ᵥ (speed (a, p) - -normal a)) := by
  have hs := sliced_inv h
  have hv := aff_neg hs hp
  rw [aff, mat_inv_inv h.1.det_ne] at hv
  change a 0 ⬝ᵥ tx _ _ < 0 at hv
  rw [dot_tx, h.2, neg_mul_neg, one_mul] at hv
  rw [neg_pos, sub_neg_eq_add, dotProduct_add, speed, dot_vel hs hp,
    dotProduct_comm p]
  exact hv

def weave (K : ℝ) (g : ℝ → ℝ) (t : ℝ) := Real.arsinh (K * g t) / Real.log K

lemma weave_bound {K : ℝ} {g : ℝ → ℝ} {t : ℝ} (h : Real.exp 1 ≤ K) (hg : |g t| ≤ 1 / 4) :
    |weave K g t| ≤ 1 := by
  have hp := positive_K h
  have hh := lt_of_lt_of_le zero_lt_one (log_ge h)
  have h2 : 2 ≤ K := le_trans (by linarith [Real.add_one_le_exp 1]) h
  have he : |K * g t| ≤ Real.sinh (Real.log K) := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp, abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left hg hp.le).trans ?_
    have hi : K⁻¹ ≤ 1 := by rw [inv_le_one₀ hp]; linarith
    linarith
  rw [weave, abs_div, abs_of_pos hh, div_le_one hh, abs_le]
  rwa [← Real.sinh_le_sinh, Real.sinh_neg, Real.sinh_arsinh,
    ← Real.sinh_le_sinh (x := Real.arsinh _), Real.sinh_arsinh, ← abs_le]

structure Helps (K r : Hy ℝ) (w : Hy (ℝ → ℝ)) (u : Hy ℝ) : Prop where
  diff : Ev (DifferentiableAt ℝ w u ∧ 0 ≤ deriv w u)
  bound : w u ≲ 1
  saves : loss K r ≲ 1 + deriv w u

lemma helps_flat (u : Hy ℝ) {r : Hy ℝ} (hr : 1 ≲ r) (high : Ev (Real.exp 1 ≤ K)) :
    Helps K r (fun _ => 0) u := by
  refine ⟨.of_forall (by intro; simp), by ugrow [], ?_⟩
  simp only [loss, deriv_const, add_zero]
  ugrow [hr, high.mono log_ge]

lemma helps_weave {u r : Hy ℝ} {g : Hy (ℝ → ℝ)} {d : Hy ℝ} {d₀ : ℝ}
    (high : Ev (Real.exp 1 ≤ K)) (hk : K⁻¹ ≲ r)
    (hg : g u ≲ r) (ht : g u ≺ 1)
    (hd : Ev (HasDerivAt g d u)) (h₀ : Near (𝓝 d₀) d) (hp : 0 < d₀) :
    Helps K r (weave K g) u := by
  have hk' := high.mono positive_K
  have hw : Ev (HasDerivAt (weave K g)
      ((Real.sqrt (1 + (K * g u) ^ 2))⁻¹ * (K * d) / Real.log K) u) := by
    filter_upwards [hd] with i hd
    exact ((Real.hasDerivAt_arsinh _).comp _ (hd.const_mul K)).div_const _
  have hp' : Ev (d₀ / 2 < d) := h₀.mem (Ioi_mem_nhds (by linarith))
  have hlog := high.mono log_ge
  have hw' : Ev (0 ≤ deriv (weave K g) u) := by
    filter_upwards [hp', hw, hlog, hk'] with i hp' hw hlog hk'
    have : 0 < d := by linarith
    rw [hw.deriv]
    positivity
  refine ⟨ev_and.mpr ⟨hw.mono fun hi => hi.differentiableAt, hw'⟩, ?_, ?_⟩
  · have ht' : Ev (|g u| ≤ 1 / 4) := by ugrow [ht]
    have hb : Ev (|weave K g u| ≤ 1) := by
      filter_upwards [high, ht'] with i h ht using weave_bound h ht
    ugrow [hb]
  · unfold loss
    ugrow [hk', hk, hg, hp, hp', hlog, hw', hw.mono fun hi => hi.deriv]

lemma steady {z : Hy (ℝ → V 3)} {c : ℝ}
    (h : ∀ u : Hy ℝ, Near (𝓝 c) u → Ev (DifferentiableAt ℝ z u) ∧ ‖deriv z u‖ ≲ 1)
    {u : Hy ℝ} (hu : Near (𝓝 c) u) :
    ‖z u - z c‖ ≺ 1 := by
  have ht : u - c ≺ 1 := by vgrow [halo.mp hu]
  have hn (t : Hy ℝ) (hw : Ev (t ∈ uIcc c u)) : Near (𝓝 c) t := by
    have hd : Ev (|t - c| ≤ |u - c|) :=
      hw.mono fun hi => abs_sub_left_of_mem_uIcc hi
    exact halo.mpr (by vgrow [hd, ht])
  obtain ⟨C, -, hc⟩ := uniformizeBound (fun x => x ∈ uIcc c u)
    (fun x => ‖deriv z x‖) (fun _ => 1) (fun t hw => (h _ (hn t hw)).2)
  have hd : Ev (∀ t ∈ uIcc c u, DifferentiableAt ℝ z t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun hw => (h _ (hn t hw)).1
  have he : Ev (‖z u - z c‖ ≤ C * ‖u - c‖) := by
    simp only [abs_norm, abs_one, mul_one] at hc
    filter_upwards [hd, hc] with i hd hc
    exact (convex_uIcc c u).norm_image_sub_le_of_norm_deriv_le hd hc
      left_mem_uIcc right_mem_uIcc
  vgrow [he, ht]

lemma near_tx {u : Hy ℝ} {c : ℝ} (hu : Near (𝓝 c) u)
    {x : Hy (V 3)} {x₀ : V 3} (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (tx c x₀)) (tx u x) :=
  (hu.prodMk hx).map_nhds (txCLE 3).continuous.continuousAt

namespace Pair

variable (h : Pair P L₀ B ε K R A δ L)
include h

section
omit [DecidableEq I]

lemma frame_near {x : Hy (V 4)} {x₀ : V 4} (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (canyonA L₀ x₀)) (A x) := by
  refine next (hx.map_nhds (top_cd h.ref _).continuousAt) ?_
  ugrow [h.small, h.packet.mono fun hi => hi.frame x]

lemma clip (X : Hy (ℝ → V 3)) (c : ℝ) (x₀ v p : V 3)
    (hp : 0 < -(p ⬝ᵥ (v - -normal (canyonA L₀ (tx c x₀))))) :
    ∃ w : Hy (ℝ → ℝ), ∀ u : Hy ℝ, Near (𝓝 c) u → Near (𝓝 x₀) (X u) →
      Ev (DifferentiableAt ℝ X u) → Near (𝓝 v) (deriv X u) →
      Helps K (R (tx u (X u))) w u := by
  let x := tx c x₀
  have hB : 0 < B :=
    lt_of_lt_of_le zero_lt_one <| ev_const.mp (h.packet.mono fun hi => hi.reach.one)
  have hs {y : Hy (V 4)} (hy : Near (𝓝 x) y) : Ev (‖y - x‖ < B⁻¹) := by
    ugrow [halo.mp hy, hB]
  have ha := h.packet.mono fun hi => hi.reach.patches x
  rcases ev_or.mp ha with ha | ha
  · refine ⟨fun _ => 0, fun u hu hx _ _ => helps_flat _ ?_ h.high⟩
    have hr : Ev (B⁻¹ ≤ R (tx u (X u))) := by
      filter_upwards [ha, hs (near_tx hu hx)] with i ha h using ha _ h
    ugrow [hr, hB]
  obtain ⟨z, hz⟩ := ev_exists.mp ha
  have lower {u : Hy ℝ} {y : Hy (V 3)}
      (hu : Near (𝓝 c) u) (hy : Near (𝓝 x₀) y) :
      Ev (K⁻¹ + ‖y - z u‖ ≤ B * R (tx u y) ∧ R (tx u y) ≤ B) := by
    filter_upwards [hz, hs (near_tx hu hy), h.packet] with i hz h hi
    exact ⟨by simpa using hz.2 _ h, hi.reach.bound _⟩
  have existsZ {u : Hy ℝ} (hu : Near (𝓝 c) u) : ∃ a : V 3, Near (𝓝 a) (z u) := by
    apply limit
    vgrow! [lower hu (Near.const x₀), h.kpos, hB]
  have velocity {u : Hy ℝ} {a : V 3} (hu : Near (𝓝 c) u) (ha : Near (𝓝 a) (z u)) :
      Ev (DifferentiableAt ℝ z u) ∧ Near (𝓝 (-normal (canyonA L₀ (tx c a)))) (deriv z u) := by
    have ht : Ev (|u - c| < B⁻¹) := by vgrow [halo.mp hu, hB]
    have hd : Ev (DifferentiableAt ℝ z u ∧
        ‖deriv z u - -normal (A (tx u (z u)))‖ ≤ δ) := by
      filter_upwards [hz, ht] with i hz ht
      rw [sub_neg_eq_add]
      exact ⟨(hz.1 _ ht).1.differentiableAt (by decide), (hz.1 _ ht).2⟩
    refine ⟨(ev_and.mp hd).1, next (((h.frame_near (near_tx hu ha)).map_nhds
      normal_cont.continuousAt).neg) ?_⟩
    ugrow [(ev_and.mp hd).2, h.small, h.packet.mono fun hi => hi.tiny]
  obtain ⟨a, ha⟩ := existsZ (Near.const c)
  have center {u : Hy ℝ} (hu : Near (𝓝 c) u) : Near (𝓝 a) (z u) := by
    refine next ha (steady ?_ hu)
    intro t ht
    obtain ⟨b, hb⟩ := existsZ ht
    exact ⟨(velocity ht hb).1, bounded (velocity ht hb).2⟩
  by_cases he : a = x₀
  case neg =>
    refine ⟨fun _ => 0, fun u hu hx _ _ => helps_flat _ ?_ h.high⟩
    by_contra hr
    have hn := next (center hu) (y := X u) (by ugrow [lower hu hx, h.kpos, hr])
    exact he (hn.unique hx)
  subst a
  let g : Hy (ℝ → ℝ) := fun t => -(p ⬝ᵥ (X t - z t))
  refine ⟨weave K g, fun u hu hx hd hv => ?_⟩
  have hz' := center hu
  have hh := velocity hu hz'
  have hd' : Ev (HasDerivAt g (-(p ⬝ᵥ (deriv X u - deriv z u))) u) := by
    filter_upwards [hd, hh.1] with i hd hz
    simpa only [zero_dotProduct, zero_add] using!
      ((hasDerivAt_const u p).dotProduct (hd.hasDerivAt.sub hz.hasDerivAt)).neg
  have hn : Near (𝓝 (0 : V 3)) (X u - z u) := by simpa using hx.sub hz'
  have hg : g u ≲ ‖X u - z u‖ := by
    have hc : ContDiffAt ℝ 1 (fun d => -(p ⬝ᵥ d)) 0 := by
      exact (contDiffAt_const.dotProduct contDiffAt_id).neg
    have hb := lip hn (Near.const 0) hc
    simp only [dotProduct_zero, neg_zero, sub_zero, Real.norm_eq_abs] at hb
    unfold g
    ugrow [hb]
  refine helps_weave h.high ?_ ?_ ?_ hd' ?_ hp
  · ugrow [lower hu hx, h.kpos]
  · ugrow [hg, lower hu hx, h.kpos]
  · have ht := halo.mp hn
    simp only [sub_zero] at ht
    ugrow [hg, ht]
  · exact (tendsto_const_nhds.dotProduct (hv.sub hh.2).tendsto).neg

end

end Pair

structure Ride (L : Medium I) (Y : ℝ → State I) : Prop where
  deriv (u : ℝ) : HasDerivAt Y (rhs L (u, Y u)) u
  live (u : ℝ) : (Y u).1.2 ≠ 0

def stepV (z : Fine I) := speed (z.2, z.1.1.2)

lemma Ride.step {Y : ℝ → State I} (h : Ride L₀ Y) (u : ℝ) :
    HasDerivAt (fun t => (Y t).1.1) (stepV (fine L₀ (u, Y u))) u := by
  have he : stepV (fine L₀ (u, Y u)) = (rhs L₀ (u, Y u)).1.1 := by
    simp only [stepV, rhs, fieldR, rough, one_smul]
  rw [he]
  exact (h.deriv u).fst.fst

/-! ### Stability on fixed-duration blocks -/

lemma Pair.track (h : Pair P L₀ B ε K R A δ L)
    {Y₀ : ℝ → State I} {Y : Hy (ℝ → State I)}
    (h₀ : Ride L₀ Y₀) (hy : Ev (Ride L Y))
    {s t : Hy ℝ} {s₀ t₀ : ℝ} (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hst : Ev (s ≤ t)) (hi : Near (𝓝 (Y₀ s₀)) (Y s)) :
    Near (𝓝 (Y₀ t₀)) (Y t) := by
  refine next (ht.map_nhds (h₀.deriv _).continuousAt) ?_
  refine barrier (f := fun u => Y u - Y₀ u) ?_ hs ht hst ?_ h.pos h.small ?_
  · exact hy.mono fun hy u => ((hy.deriv u).sub (h₀.deriv u)).differentiableAt
  · have hn := halo.mp (hi.sub (hs.map_nhds (h₀.deriv _).continuousAt))
    simpa using hn
  intro c
  let x := (c, Y₀ c)
  let X : Hy (ℝ → V 3) := fun t => (Y t).1.1
  obtain ⟨w, hw⟩ := h.clip X c (Y₀ c).1.1 (stepV (fine L₀ x)) (Y₀ c).1.2
    (crossing_sign (good_at h.ref _) (h₀.live c))
  refine ⟨w, fun u hu he => ?_⟩
  have hr := hu.map_nhds (h₀.deriv _).continuousAt
  have hq : Near (𝓝 x) (u, Y u) := hu.prodMk (next hr he)
  have hc : ContDiffAt ℝ 1 stepV (fine L₀ x) := by
    have hp : ContDiffAt ℝ 1 (fun z => (z.2, z.1.1.2)) (fine L₀ x) :=
      contDiffAt_snd.prodMk contDiffAt_fst.fst.snd
    have hc := post hp (speed_cd (good_at h.ref _) (h₀.live c))
    exact hc
  have hd : Ev (HasDerivAt X (stepV (fine L (u, Y u))) u) :=
    hy.mono fun hy => hy.step _
  have hv := (h.fine_near hq).map_nhds hc.continuousAt
  have hhelp := hw u hu hq.snd.fst.fst (hd.mono fun h => h.differentiableAt)
    (hv.congr (hd.mono fun h => h.deriv.symm))
  refine ⟨hhelp.diff, hhelp.bound, ?_⟩
  have hA := h.delta (h₀.live c) hq
  have hB := lip hq (hu.prodMk hr) (rhs_cd h.ref (h₀.live c))
  have he : Ev (deriv (fun u => Y u - Y₀ u) u =
      (rhs L (u, Y u) - rhs L₀ (u, Y u)) +
      (rhs L₀ (u, Y u) - rhs L₀ (u, Y₀ u))) := by
    filter_upwards [hy] with i hy
    rw [sub_add_sub_cancel]
    exact ((hy.deriv u).sub (h₀.deriv u)).deriv
  simp only [Prod.mk_sub_mk, sub_self] at hB
  change Helps K (R (basept (u, Y u))) w u at hhelp
  vgrow [he, hA, hB, hhelp.saves, hhelp.diff.mono fun hi => hi.2, h.pos]

/-! ### Transfer of block test -/

open Damping (Freq coreI)

def journey (L : Medium I) (s : ℝ) (e : Phase) (t : ℝ) : State I :=
  (ray (met L) s e t, LC.transportHalf L.uncurry s e t)

lemma journey_self (L : Medium I) (s : ℝ) (e : Phase) : journey L s e s = (e, 1) := by
  simp [journey, LC.transportHalf_self]

omit [DecidableEq I] in
lemma lives (h : Sea P L₀) (s t : ℝ) {e : Phase} (he : e.2 ≠ 0) :
    Lives (met L₀) s e t := by
  have ht : Torus univ (met L₀) :=
    ⟨ordConnected_univ, fun _ => regular h _, fun _ _ => h.g_per _⟩
  exact ht.lives (mem_univ _) (mem_univ _) he

lemma regular_journey (h : Sea P L₀) (s : ℝ) {e : Phase} (he : e.2 ≠ 0) :
    Ride L₀ (journey L₀ s e) := by
  refine ⟨fun u => ?_, fun u => (lives h s u he).finish.2⟩
  have l := lives h s u he
  rw [rhs_eq h (show (u, journey L₀ s e u).2.1.2 ≠ 0 from l.finish.2)]
  exact l.deriv.prodMk (transport_deriv h l)

lemma Pair.block (h : Pair P L₀ B ε K R A δ L) (hL : Ev (Sea P L))
    {v b D : ℝ} (hb : FullTest L₀ v b D) (T : ℝ) :
    Ev (Block P L v b (D + 1) T) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun e =>
    ev_imp.mpr fun he => ev_forall.mpr fun t => ev_imp.mpr fun hst =>
    ev_imp.mpr fun ht => ev_imp.mpr fun hx => ?_
  obtain ⟨s₀, -, ns⟩ := isCompact_Icc.exists_near hs
  have ht' : Ev (t ∈ Icc 0 (P + T)) := by
    filter_upwards [hs, hst, ht] with i hs hst ht
    exact ⟨hs.1.trans hst, by linarith [hs.2]⟩
  obtain ⟨t₀, -, nt⟩ := isCompact_Icc.exists_near ht'
  have he' : Ev (e ∈ coreI ×ˢ {p : V 3 | rad p = 1}) := by
    filter_upwards [he, hx] with i he hx
    exact ⟨by simpa using hx.start, he⟩
  obtain ⟨e₀, he₀, ne⟩ :=
    (Damping.isCompact_coreI.prod (isCompact_rad_eq 1)).exists_near he'
  have he₀ : e₀.2 ≠ 0 := rad_pos_iff.mp (by rw [show rad e₀.2 = 1 from he₀.2]; norm_num)
  have hy : Ev (Ride L (journey L s e)) := by
    filter_upwards [hL, hx] with i hL hx using regular_journey hL s hx.lives.start.2
  have nj {u : Hy ℝ} {u₀ : ℝ} (nu : Near (𝓝 u₀) u) (hu : Ev (s ≤ u)) :
      Near (𝓝 (journey L₀ s₀ e₀ u₀)) (journey L s e u) :=
    h.track (regular_journey h.ref s₀ he₀) hy ns nu hu
      (by simpa only [journey_self] using ne.prodMk (Near.const 1))
  have hst₀ := ns.le nt hst
  have hx₀ : Cross L₀ s₀ e₀ t₀ := by
    refine ⟨lives h.ref _ _ he₀, fun u₀ hu₀ => ?_⟩
    rw [uIcc_of_le hst₀] at hu₀
    let u : Hy ℝ := max s (min u₀ t)
    have nu : Near (𝓝 u₀) u := by
      have nu := ns.max ((Near.const u₀).min nt)
      rwa [min_eq_left hu₀.2, max_eq_right hu₀.1] at nu
    have hu : Ev (s ≤ u) := .of_forall (by intro; exact le_max_left ..)
    rw [mem_preimage, sp_tx]
    apply (nj nu hu).fst.fst.closed Damping.isCompact_coreI.isClosed
    filter_upwards [hx, hst, hu] with i hx hst hu
    have hm := hx.mem u (by rw [uIcc_of_le hst]; exact ⟨hu, max_le hst (min_le_right ..)⟩)
    rw [mem_preimage, sp_tx] at hm
    exact hm
  have hr := hb _ _ _ hst₀ hx₀
  have nm : Near (𝓝 (mult (met L₀) s₀ e₀ t₀)) (mult (met L) s e t) :=
    (ne.snd.map_nhds continuous_rad.continuousAt).div
      ((nj nt hst).fst.snd.map_nhds continuous_rad.continuousAt) hx₀.lives.rad_pos.ne'
  have nd (w : ℝ) := (Near.const (D + 1)).add ((Near.const w).mul (nt.sub ns))
  have nj' := (Near.const (size I)).mul (nj nt hst).snd.norm
  have ht₁ := nj'.ev_lt ((nd v).map_nhds Real.continuous_exp.continuousAt)
    (hr.1.trans_lt (Real.exp_lt_exp.mpr (by linarith)))
  have ht₂ := (nm.map_nhds (Real.continuousAt_log hx₀.lives.mult_pos.ne').abs).ev_lt
    (nd b) (hr.2.trans_lt (by linarith))
  exact ev_and.mpr ⟨ht₁.mono fun h => h.le, ht₂.mono fun h => h.le⟩

def Cool (L : Medium I) (ν C : ℝ) :=
  Heat L.uncurry (-0.99) C ∧ Freq ν (met L) coreI

def Hot (L : Medium I) (ν : ℝ) :=
  (∃ C, Heat L.uncurry (-1) C) ∧ Freq ν (met L) coreI

def Reliable (P : ℝ) (L₀ : Medium I) (ν B C ε : ℝ) :=
  ∀ K R A δ L, Packet L₀ B ε K R A δ L → Sea P L → Cool L ν C

lemma reliable {ν : ℝ} (h : Sea P L₀) (hv : Hot L₀ ν) (B : ℝ) :
    ∃ C ≥ 1, ∃ ε > 0, Reliable P L₀ ν B C ε := by
  obtain ⟨⟨C, hC⟩, hf⟩ := hv
  obtain ⟨b, hb, D, hd, hh⟩ := FullTest.of_rates hC hf
  let d := min 0.01 ((ν - b) / 2)
  have hp : 0 < d := lt_min (by norm_num) (by linarith [hb.2])
  have hb' : b + d ∈ Ioo 0 ν :=
    ⟨add_pos hb.1 hp, by linarith [show d ≤ (ν - b) / 2 from min_le_right .., hb.2]⟩
  let T := (D + 1) / d
  have hT : D + 1 ≤ d * T := (mul_div_cancel₀ _ hp.ne').symm.le
  refine ⟨Real.exp (D + 1), Real.one_le_exp_iff.mpr (by linarith), ev_const.mp ?_⟩
  obtain ⟨ε, hε⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hpos : Ev (0 < ε) := hε.mem_of_within
  have htiny := near_zero_iff.mp hε.of_within
  refine ev_exists.mpr ⟨ε, ev_and.mpr ⟨hpos, ?_⟩⟩
  refine ev_forall.mpr fun K => ev_forall.mpr fun R => ev_forall.mpr fun A =>
    ev_forall.mpr fun δ => ev_forall.mpr fun L => ev_imp.mpr fun hpkt =>
    ev_imp.mpr fun hL => ?_
  have hpair : Pair P L₀ B ε K R A δ L := ⟨h, hpkt, htiny, hpos⟩
  filter_upwards [hpair.block hL hh T, hL] with i hblock hL
  have hall := hblock.full hL (by unfold T; positivity) hp.le hT
  exact ⟨hall.heat (by linarith [show d ≤ 0.01 from min_le_left ..]), hall.freq hb'⟩

end Frost

namespace Frost

private lemma weaker (n : ℕ) (K : Hy ℝ) : Budget.level n ≤ Budget.subpow n K := by
  rintro x ⟨C, hC, hx⟩
  ugrow [hx, hC.subpow_ok K]

variable {n : ℕ} {P K : Hy ℝ} {R : Hy (V 4 → ℝ)}

private lemma slipping {E : Type} [NormedAddCommGroup E]
    {f₀ f : Hy (V 4 → E)} (h : Slips n K R f₀ f) (high : Huge n K)
    (x : Hy (V 4)) (hp : Ev (0 < R x)) :
    ‖f x - f₀ x‖ ≺[Budget.level n] 1 + loss K (R x) := by
  obtain ⟨m, h⟩ := h
  have he : Ev (f x - f₀ x = f x - m x + (m x - f₀ x)) := .of_forall (by intro; abel)
  unfold loss
  vgrow [h x, high.log_subpow, high.log.pos, weaker n K, hp, he]

variable {I : Type} [Fintype I] [DecidableEq I] {L₀ L : Hy (Medium I)}

/-- Exponential tests with slack persist under perturbations obeying the
steep-coefficient estimates at level `n`. No comparison of potentials
is required. -/
lemma storm (high : Huge n K) (hs : Std n P) (hs' : Std n L₀)
    (h₀ : Ev (Sea P L₀)) (h : Ev (Sea P L)) (hr : Rifting n K R L₀ L)
    {ν : ℝ} (hot : Ev (Hot L₀ ν)) :
    ∃ C : Hy ℝ, Std n C ∧ Ev (1 ≤ C ∧ Cool L ν C) := by
  obtain ⟨A, B, δ, hB, hd, hw, hf⟩ := hr.a.frames
  have he : Ev (∃ C ≥ 1, ∃ ε > 0, Reliable P L₀ ν B C ε) := by
    filter_upwards [h₀, hot] with i h₀ hot using reliable h₀ hot B
  obtain ⟨C, hC, hC'⟩ := (Std.ev_exists (k := n) (by ustd [hs, hs', hB])).mp he
  obtain ⟨C1, he⟩ := ev_and.mp hC'
  obtain ⟨ε, hε, he⟩ := (Std.ev_exists (k := n) (by ustd [hs, hs', hB, hC])).mp he
  obtain ⟨hp, he⟩ := ev_and.mp he
  have he₁ : 1 ≲[Budget.level n] ε := by
    ugrow [hp, (show Std n ε⁻¹ by ustd [hε]).level_bound]
  have hk := weaker n K
  have tiny : Ev (|δ| ≤ ε) := by ugrow [hd, hk, he₁, hp]
  have frame (x : Hy (V 4)) :
      ‖A x - canyonA L₀ x‖ ≺[Budget.level n] 1 := by
    have hx := (hf x).1
    simp only [j1, Prod.mk_sub_mk] at hx
    vgrow [hx]
  have fa : Ev (∀ x, ‖A x - canyonA L₀ x‖ ≤ ε) :=
    ev_forall.mpr fun x => by ugrow [frame x, he₁, hp]
  have ca : Ev (∀ x, ‖canyonA L x - canyonA L₀ x‖ ≤ ε) := by
    refine ev_forall.mpr fun x => ?_
    have e : Ev (canyonA L x - canyonA L₀ x =
        canyonA L x - A x + (A x - canyonA L₀ x)) := .of_forall (by intro; abel)
    vgrow [frame x, (hf x).2, hk, e, he₁, hp]
  have ca' : Ev (∀ x, ‖rough L x - rough L₀ x‖ ≤ ε * (1 + loss K (R x))) := by
    refine ev_forall.mpr fun x => ?_
    have hrp := hw.mono fun hi => hi.1.pos x
    have hl : Ev (0 < loss K (R x)) := by unfold loss; ugrow [hrp, high.log.pos]
    simp only [rough, Prod.mk_sub_mk, sub_self]
    vgrow [slipping hr.a.grad high x hrp, slipping hr.b high x hrp, he₁, hp, hl]
  refine ⟨C, hC, ev_and.mpr ⟨C1, ?_⟩⟩
  filter_upwards [high.const_lt (Real.exp 1), hw, tiny, fa, ca, ca', he, h]
    with i high hw tiny fa ca ca' he h
  exact he K R A δ L ⟨high.le, hw.1, tiny, fa, ca, ca'⟩ h

end Frost

end

/-!
## Ray tests for the transposed problem

Coordinate formal adjoint with reversed slice time: half-transport
is transpose transport traversing the original ray backwards.
Cf. flux calculation III.G1.
-/

open scoped _root_.Matrix

namespace Reversal

def turn (k : V 4) (i : Fin 4) := -revSign i * k i

def roll (e : Phase) : Phase := (e.1, -e.2)

lemma time (k : V 4) : turn k 0 = k 0 := by simp [turn, revSign]

lemma space (k : V 4) : sp (turn k) = -sp k := by
  ext; simp [turn, sp, revSign]

lemma action (A : Mat 4 4) (k : V 4) :
    A *ᵥ turn k = turn (flipA A *ᵥ k) := by
  ext i
  simp only [turn, Matrix.mulVec, dotProduct, Finset.mul_sum, flipA, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold revSign
  split_ifs <;> ring

lemma norm_sq (A : Mat 4 4) (k : V 4) :
    bil A (turn k) (turn k) = bil (flipA A) k k := by
  rw [bil, bil, action]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold turn revSign
  split <;> ring

section
variable {F B : Mat 4 4} (hf : Sliced F) (hb : Sliced B)
    (ha : B⁻¹ = flipA F⁻¹) {p : V 3} (hp : p ≠ 0)

include hf hb ha

lemma temporal {k : V 4} (h : (Cone.ofSlice F).temporal (turn k)) :
    (Cone.ofSlice B).temporal k := by
  rwa [hb.temporal_iff, ha, ← norm_sq, ← time (flipA F⁻¹ *ᵥ k),
    ← action, ← hf.temporal_iff]

include hp

lemma lift : wav F (-p) = turn (wav B p) := by
  have h := wav_spec hb hp
  have ht : Wav F (turn (wav B p)) :=
    ⟨by rw [norm_sq, ← ha, h.null], by rw [action, time, ← ha]; exact h.neg⟩
  simpa only [space, sp_wav] using (ht.eq hf).symm

lemma hamilton : ham F (-p) = ham B p := by
  rw [← neg_inj, ← wav_time, lift hf hb ha hp, time, wav_time]

lemma velocity : Bichar.vel F (-p) = -Bichar.vel B p := by
  have hm : F⁻¹ *ᵥ wav F (-p) = turn (B⁻¹ *ᵥ wav B p) := by
    rw [lift hf hb ha hp, action, ← ha]
  have he : aff F (-p) = aff B p := by rw [aff, hm, time, aff]
  rw [raise_wav hf (neg_ne_zero.mpr hp), raise_wav hb hp, he] at hm
  refine smul_right_injective _ (aff_neg hb hp).ne ?_
  simpa only [space, sp_smul, sp_tang, smul_neg] using congrArg sp hm

end

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
lemma generator (q : DivLC I) (t : ℝ) (e : Phase) :
    LC.fiberRate q.lc.uncurry t e =
      let a := q.a t e.1
      let k := cov (met q.lc) t e
      (2 * (a *ᵥ k) 0)⁻¹ • (-∑ i, k i • q.b t e.1 i) := by
  simp only [LC.fiberRate, LC.rate, Ground.uncurry_tx]
  congr 1
  let d := divA q.a t e.1
  let k := cov (met q.lc) t e
  change (d ⬝ᵥ k) • _ - ∑ i, k i • (_ + d i • _) = _
  rw [dotProduct_comm]
  simp only [dotProduct, Finset.sum_smul, smul_add, smul_smul, Finset.sum_add_distrib, k]
  abel

variable {P : ℝ} {q : DivLC I} (hf : Sea P q.lc) (hb : Sea P q.back.lc)

include hf hb

lemma dual (t : ℝ) (x : V 3) :
    (met q.back.lc (tx t x))⁻¹ = flipA (met q.lc (tx (-t) x))⁻¹ := by
  rw [inv_at hb, inv_at hf, Ground.uncurry_tx, Ground.uncurry_tx]
  rfl

lemma transpose (t : ℝ) (e : Phase) (hp : e.2 ≠ 0) :
    LC.fiberRate q.lc.uncurry (-t) (roll e) = (LC.fiberRate q.back.lc.uncurry t e)ᵀ := by
  have hl : cov (met q.lc) (-t) (roll e) = turn (cov (met q.back.lc) t e) :=
    lift (slice_at hf _) (slice_at hb _) (dual hf hb _ _) hp
  simp only [generator, hl, Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_sum]
  rw [action, time]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [DivLC.back, DivLC.flip, DivLC.adj, turn, roll, smul_smul, mul_comm]

omit hf hb in
private lemma diff_ham {G : Met} {z : V 4} (hz : Regular G z) {p : V 3} (hp : p ≠ 0) :
    DifferentiableAt ℝ (fun x => ham (G x) p) z := by
  have hc : ContDiffAt ℝ 2 ((fun d => ham d.1 d.2) ∘ fun x => (G x, p)) z :=
    ContDiffAt.comp z (cd_ham hz.sliced hp) (hz.cd.prodMk contDiffAt_const)
  exact hc.differentiableAt (by norm_num)

lemma field_flip (t : ℝ) (e : Phase) (hp : e.2 ≠ 0) :
    field (met q.lc) (-t, roll e) = roll (-field (met q.back.lc) (t, e)) := by
  simp only [field, roll, Prod.fst_neg, Prod.snd_neg, neg_neg]
  refine Prod.ext (velocity (slice_at hf _) (slice_at hb _) (dual hf hb _ _) hp) ?_
  dsimp only
  rw [force, force, neg_inj]
  ext i
  change pd i.succ _ _ = pd i.succ _ _
  rw [← pd_tx_right (diff_ham (regular hf _) (neg_ne_zero.mpr hp)),
      ← pd_tx_right (diff_ham (regular hb _) hp)]
  exact congrArg (fun f : V 3 → ℝ => pd i f e.1)
    (funext fun _ => hamilton (slice_at hf _) (slice_at hb _) (dual hf hb _ _) hp)

omit hf hb in
private lemma deriv_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {f : ℝ → E} {v : E} (h : HasDerivAt f v (-t)) :
    HasDerivAt (fun s => f (-s)) (-v) t := by
  rw [← neg_one_smul ℝ]
  exact h.scomp t (hasDerivAt_id' _).neg

variable {s t : ℝ} {e : Phase}

lemma cross (h : Cross q.back.lc s e t) :
    Cross q.lc (-s) (roll e) (-t) ∧
    ray (met q.lc) (-s) (roll e) (-t) = roll (ray (met q.back.lc) s e t) := by
  let c := fun u => roll (ray (met q.back.lc) s e (-u))
  have lives {u} (hu : u ∈ uIcc (-s) (-t)) :=
    h.sub (show -u ∈ uIcc s t by simp only [mem_uIcc] at *; grind)
  rw [show roll (ray (met q.back.lc) s e t) = c (-t) by simp [c]]
  refine followsThrough ?_ (by simp [c]) ?_
  · intro u hu
    have l := (lives hu).lives
    refine ⟨⟨regular hf _, neg_ne_zero.mpr l.finish.2⟩, ?_⟩
    have hd := deriv_neg l.deriv
    have eq := field_flip hf hb (-u) _ l.finish.2
    rw [neg_neg] at eq
    change HasDerivWithinAt c (field _ (u, roll _)) _ _
    rw [eq]
    apply HasDerivAt.hasDerivWithinAt
    exact HasDerivAt.prodMk hd.fst (HasDerivAt.neg hd.snd)
  · intro u hu
    simpa only [c, roll, mem_preimage, sp_tx] using (lives hu).finish

lemma transport (h : Cross q.back.lc s e t) :
    (LC.transportHalf q.back.lc.uncurry s e t)ᵀ =
      LC.transportHalf q.lc.uncurry (-t)
        (ray (met q.lc) (-s) (roll e) (-t)) (-s) := by
  let b := LC.transportHalf q.back.lc.uncurry s e
  let f := LC.transportHalf q.lc.uncurry (-t) (ray (met q.lc) (-s) (roll e) (-t))
  let both := fun u => (b u)ᵀ * f (-u)
  have hd (u) (hu : u ∈ uIcc s t) : HasDerivAt both 0 u := by
    have l := (h.sub hu).lives
    obtain ⟨lu, he⟩ := cross hf hb (h.sub hu)
    have lt := (cross hf hb h).1
    have hdu := (transport_deriv hb l).matrix_transpose.matrix_mul
      (deriv_neg <| transport_deriv hf (lt.changeStart lu).lives)
    rw [lt.lives.comp lu.lives, he, transpose hf hb u _ l.finish.2, Matrix.transpose_mul,
      mul_neg, mul_assoc, add_neg_cancel] at hdu
    exact hdu
  have hbth : both t = both s := by
    have hs := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (fun u hu => (hd u hu).hasDerivWithinAt)
      (fun _ _ => (norm_zero.le)) left_mem_uIcc right_mem_uIcc
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hs
  simpa [both, b, f, LC.transportHalf_self] using hbth

lemma heat {v C : ℝ} (h : Heat q.lc.uncurry v C) :
    Heat q.back.lc.uncurry v C := by
  intro s t e hst ht
  rw [← Matrix.norm_transpose, transport hf hb ht,
    show t - s = -s - -t by ring]
  exact h _ _ _ (neg_le_neg hst) (cross hf hb ht).1.rev

lemma freq {v : ℝ} (h : Freq v (met q.lc) coreI) :
    Freq v (met q.back.lc) coreI := by
  obtain ⟨b, hb', C, h⟩ := h
  refine ⟨b, hb', C, fun s e t ht => ?_⟩
  obtain ⟨hu, he⟩ := cross hf hb ht
  have hh := h hu
  rwa [mult, he, roll, roll, rad_neg, rad_neg, neg_sub_neg, abs_sub_comm] at hh

lemma flux {J : Set ℝ} (hj : J ⊆ Ioi 0) (h : Ha.Efflux (met q.lc) (-1) J) :
    Ha.Efflux (met q.back.lc) 1 J := by
  refine ⟨fun z _ => slice_at hb z, fun z => ?_⟩
  rw [← tx_sp z]
  generalize z 0 = t; generalize sp z = x
  rw [sp_tx]
  intro hx
  have hn : x ≠ 0 := rad_pos_iff.mp (hj hx)
  rw [one_smul, grad_on_rim (by rwa [sp_tx]), sp_tx]
  apply temporal (slice_at hf _) (slice_at hb _) (dual hf hb t x)
  have ht := h.temporal (tx (-t) x) (by rwa [sp_tx])
  have hk : turn (tx 0 (dir x)) = -tx 0 (dir x) := by
    funext i
    cases i using Fin.cases <;> simp [turn, revSign]
  rw [neg_one_smul, grad_on_rim (by rwa [sp_tx]), sp_tx] at ht
  rwa [hk]

end Reversal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
