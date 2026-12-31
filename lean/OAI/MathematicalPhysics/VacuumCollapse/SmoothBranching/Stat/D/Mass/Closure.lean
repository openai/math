module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Radiance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.BillBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.Sail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Closing the mass identities for V.D6

* brightness recovery (`BrightTheory`);
* coherent cancellation (`FirstTheory`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

open scoped FilterAll Ultra.Grow

set_option autoImplicit false

/-!
# Recovery of physical brightness

See V.D6 and the single-launch spectrum. We transport the physical
spectrum from the chart side. After exploiting damping and the edge
margins this gives the brightness approximation of the stability argument.
-/

noncomputable section

section
open scoped Ultra.JGrow

open Ultra Render Render.Gas Micro Chart
open Set Filter
open scoped Topology FastInstances FastInstances.Normed

/-! ## Keeping local rows -/

private abbrev Edge (c : Chart) := c.zone (1/10)
private abbrev veil (c : Chart) := c.cut 0 (1/10)
private def spark (c : Chart) (q : Spectrum) (j : ℤ) : Light :=
  fun x => localGlint c q j (c.coords j x)

section

variable {c : Chart}

private theorem edge_time {y : V 4} (hy : y ∈ Edge c) : y 0 ∈ interval := by
  have := abs_le.mp hy.1
  constructor <;> linarith [this.1,this.2]

private theorem edge_zone (h : c.Works) {y : V 4} (hy : y ∈ Edge c) : y ∈ c.zone 1 :=
  h.zone_mono (by norm_num) hy

private theorem keep (h : c.Works) {x : V 4} (hx : x ≠ 0) (q : Spectrum) :
    ∀ᶠ z in 𝓝 x, ∀ ξ,
      glint c q z ξ = ∑ j ∈ c.rowsAt x, spark c q j z ξ := by
  filter_upwards [h.rows_near hx] with z hz
  intro ξ
  refine Finset.sum_subset hz (fun j _ hj => ?_)
  have he := h.cut_zero lamp_width (fun hy =>
    hj (h.mem_rowsAt.mpr (edge_zone h (y := c.coords j z) hy)))
  simp [localGlint,lampWeight,lamp,he,-one_div]

private theorem active (h : c.Works) {x : V 4} (hx : x ≠ 0) {q : Spectrum} {ξ : V 3}
    (hξ : (x,ξ) ∈ tsupport (Function.uncurry (glint c q))) :
    ∃ j, (x,ξ) ∈ tsupport (Function.uncurry (spark c q j)) := by
  by_contra! hn
  have hz (j) : ∀ᶠ w in 𝓝 (x,ξ), spark c q j w.1 w.2 = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (hn j)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hξ
  filter_upwards [continuousAt_fst.eventually (keep h hx q),
    (Filter.eventually_all_finite (c.rowsAt x).finite_toSet).mpr (fun j _ => hz j)]
    with w hw hz
  exact (hw w.2).trans (Finset.sum_eq_zero hz)

private theorem lit_spot (h : c.Works) {x : V 4} {q : Spectrum} {ξ : V 3} {j : ℤ}
    (hs : (x,ξ) ∈ tsupport (Function.uncurry (spark c q j))) :
    let y := c.coords j x
    y ∈ Edge c ∧
      (y 0,(sp y, (rayScale c y)⁻¹ • ξ)) ∈ tsupport (Function.uncurry (q j)) := by
  let Y (z : V 4 × V 3) := c.coords j z.1
  have hc : ContinuousAt Y (x,ξ) :=
    (h.contDiff_coords (n := 0) j).continuous.continuousAt.comp continuousAt_fst
  have hy : Y (x,ξ) ∈ Edge c := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hs
    filter_upwards [hc.eventually (h.cut_zero_near lamp_width hn)] with w hw
    change c.cut 0 (1/10) (c.coords j w.1) = 0 at hw
    simp [Function.uncurry,spark,localGlint,lampWeight,lamp,-one_div,hw]
  refine ⟨hy,?_⟩
  have ha : ContinuousAt (fun z => (rayScale c (Y z))⁻¹) (x,ξ) :=
    ((c.continuous_rho.continuousAt.comp hc).div_const c.B).inv₀
      (div_pos (h.rho_pos (edge_zone h hy)) h.bPos).ne'
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hs
  have ht : ContinuousAt (fun z => (Y z 0,(sp (Y z), (rayScale c (Y z))⁻¹ • z.2))) (x,ξ) := by
    exact ((continuous_apply 0).continuousAt.comp hc).prodMk_nhds
      ((show ContinuousAt (fun z => sp (Y z)) (x,ξ) from
        (show Continuous (fun z : V 4 => sp z) by unfold sp; fun_prop).continuousAt.comp hc).prodMk_nhds
      (ha.smul continuousAt_snd))
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with w hw
  exact mul_eq_zero_of_right _ hw

end

variable [Freq] {c : Hy Chart} {j : Hy ℤ} {g : Hy Tensor} {F : Hy Launch}
  {x : Hy (V 4)} {ξ : Hy (V 3)}

private abbrev Film := V 4 × V 3

private structure Angles (c : Hy Chart) (Y : Hy (Film → V 4)) : Prop where
  time : AllJetAt sharp 1 (fun z => c.D * (Y z 0 - Y 0 0)) 0
  space : AllJetAt sharp 1 (fun z => sp (Y z)) 0
  lampJets : AllJetAt sharp (c.damp (Y 0 0)) (fun z => lamp c (Y z)) 0
  rho : AllJetAt sharp 1 (fun z => c.rho (Y z)) 0

private theorem angles_of_valid (h : Valid c) (j : Hy ℤ) {x : Hy (V 4)}
    (hx : Ev (c.coords j x ∈ Edge c)) :
    Angles c (fun z => c.coords j (x + rad x • z.1)) := by
  have hz := (hx.and h.works).mono fun h => edge_zone h.2 h.1
  let Y : Hy (Film → V 4) := fun z => c.coords j (x + rad x • z.1)
  let Z : Hy (Film → V 4) := fun z => stretch c.D (Y z)
  have hj : AllJetAt sharp 1 (fun z => Z z - Z 0) 0 := by
    have hp := h.inverse_jet hz
    simp only [NiceAt,one_div,inv_inv] at hp
    have he : AllJetAt sharp 1 (fun z : Film => z.1) 0 := by jgrow []
    simpa only [Prod.fst_zero,Z,Y,smul_zero,add_zero] using he.comp_left hp
  have e : Ev (∀ z, stretch c.D⁻¹ (Z z) = Y z) :=
    h.dPos.mono fun h z => inv_stretch_stretch h.ne' _
  have hz' : Ev (stretch c.D⁻¹ (Z 0) ∈ c.zone 1) :=
    (hz.and e).mono fun h => by rw [h.2]; simpa [Y] using h.1
  change Angles c Y
  constructor
  · exact (hj.apply 0).congr (.of_forall (.of_forall fun z => by
      simp only [Z,Pi.sub_apply,stretch_tx,tx_zero,mul_sub]))
  · have hy := (h.stretch_jet hz').comp_centered (f := Z) hj
    exact (hy.map (spCLM 3)).congr (e.mono fun he => .of_forall fun z => by dsimp only; rw [he]; rfl)
  · have hl := ((h.cut_jet lamp_width (Z 0)).mul (h.damp_jet (Z 0))).comp_centered (f := Z) hj
    simp only [one_mul, Function.comp_apply] at hl
    exact (hl.mono (.of_ev_eq (e.mono fun he => by rw [he]))).congr
      (e.mono fun he => .of_forall fun z => by dsimp only; rw [he]; rfl)
  · exact ((h.rho_jet hz').comp_centered (f := Z) hj).congr
      (e.mono fun he => .of_forall fun z => by dsimp only; rw [Function.comp_apply,he])

private theorem surface_of_valid [Later] (h : Valid c) (y : Hy (V 4)) :
    ‖fderiv ℝ (veil c) y‖ ≲ₛ 1 := by
  have hv : Nice subpow 1 1 (veil c) :=
    (((h.screen lamp_width).natural.mono_budget sharp_le).stretch h.dSub.1).congr
      (h.dPos.mono fun hd => funext fun z => by
        simp only [Function.comp_apply,inv_stretch_stretch hd.ne'])
  exact (NiceAt.one_iff.mp (hv y)).fderiv.val

private theorem ratio_of_valid (h : Valid c) {y : Hy (V 4)}
    (hy : Ev (y ∈ Edge c)) : c.rho y ≐[sharp] 1 :=
  h.rho_bound ((h.works.and hy).mono fun h => edge_zone h.1 h.2)

private structure Daylight (c : Hy Chart) (g : Hy Tensor) (F : Hy Launch) : Prop where
  pilot : Pilot c g
  spec : GoodSpectrum c g F

namespace Daylight

variable (h : Daylight c g F)
include h

private theorem scale {y : Hy (V 4)} (hy : Ev (y ∈ Edge c)) :
    rayScale c y ≐[sharp] 1 := by
  unfold rayScale
  ugrow [ratio_of_valid h.pilot.valid hy, h.pilot.valid.bSize]

private theorem lit
    (hs : Ev ((x,ξ) ∈ tsupport (Function.uncurry (spark c (spectrum c g F) j)))) :
    Ev (c.coords j x ∈ Edge c) ∧ ‖ξ‖ ≐[age c (c.coords j x 0)] 1 := by
  let y : Hy (V 4) := c.coords j x
  let t : Hy ℝ := y 0
  let ζ : Hy (V 3) := (rayScale c y)⁻¹ • ξ
  have hq : Ev (y ∈ Edge c ∧ (t, sp y,ζ) ∈
      tsupport (Function.uncurry (spectrum c g F j))) :=
    (hs.and h.pilot.valid.works).mono fun h => lit_spot h.2 h.1
  have hr := (h.spec.supp j (hq.left.mono fun hu => edge_time hu) hq.right).2
  have hz : ‖ζ‖ ≐[age c t] 1 := by
    have hu : Ev (rad ζ ≤ √(3:ℕ) * ‖ζ‖) := .of_forall (rad_le ζ)
    have hl : Ev (‖ζ‖ ≤ rad ζ) := .of_forall (norm_le_rad ζ)
    ugrow [hr,hu,hl]
  simp only [ζ,norm_smul] at hz
  exact ⟨hq.left,show ‖ξ‖ ≐[age c t] 1 by
    ugrow [hz,h.scale hq.left,sharp_le_age c t]⟩

private theorem glows (j : Hy ℤ) {Y : Hy (Film → V 4)} (ha : Angles c Y)
    (hy : Ev (Y 0 ∈ Edge c)) (hξ : ‖ξ‖ ≐[age c (Y 0 0)] 1) (n : ℕ) :
    AllJetAt sharp (tail ξ ^ n * c.damp (Y 0 0))
      (fun z => localGlint c (spectrum c g F) j (Y z) (ξ + z.2)) 0 := by
  have hb := sharp_le_age c (Y 0 0)
  have hr := ha.rho.mono_budget hb
  have hscale : AllJetAt (age c (Y 0 0)) 1 (fun z => rayScale c (Y z)) 0 := by
    unfold rayScale
    jgrow [hr,h.pilot.valid.bSize,hb]
  let Z : Hy (Film → PS 3) :=
    fun z => (sp (Y z), (rayScale c (Y z))⁻¹ • (ξ + z.2))
  have hz : AllJetAt (age c (Y 0 0)) 1 Z 0 := by
    refine (ha.space.mono_budget hb).prodMk ?_
    jgrow [hscale,h.scale hy,hb,hξ]
  have hq := h.spec.plot (t := fun z => Y z 0) (z := Z) h.pilot.valid j
    (hy.mono fun hy => edge_time hy) le_rfl (ha.time.mono_budget hb)
    (hz.sub (.const hz.val))
  have hl : AllJetAt (age c (Y 0 0)) (c.damp (Y 0 0)^2)
      (fun z => lampWeight c (Y z) * c.rho (Y z) / rayScale c (Y z)^3) 0 := by
    unfold lampWeight
    jgrow [hr,hscale,h.scale hy,hb,ha.lampJets.mono_budget hb,Real.pi_pos]
  intro k
  have hj := hl.mul hq k
  refine ⟨hj.cd,h.pilot.valid.pay_bound (t := Y 0 0) one_pos (hj.bound.trans ?_)⟩
  have ht : tail ξ ≐[age c (Y 0 0)] 1 := by unfold tail; ugrow [hξ]
  have hp := ht.2.pow n
  simp only [one_pow] at hp
  simp only [Real.rpow_one]
  ugrow [hp]

private theorem spark_jets (x : Hy (V 4)) (ξ : Hy (V 3)) (j : Hy ℤ) (n : ℕ) :
    AllJetAt sharp (tail ξ ^ n * c.damp (c.coords j x 0))
      (probe (spark c (spectrum c g F) j) x ξ) 0 := by
  by_cases hs : Ev ((x,ξ) ∈ tsupport (Function.uncurry (spark c (spectrum c g F) j)))
  · obtain ⟨hy,hξ⟩ := h.lit hs
    simpa only [Prod.fst_zero,smul_zero,add_zero] using!
      h.glows j (angles_of_valid h.pilot.valid j hy)
        (by simpa) (ξ := ξ) (by simpa) n
  · refine AllJetAt.zero.congr ((ev_not.mpr hs).mono fun hs => ?_)
    have ht : Tendsto (fun z : Film => (x + rad x • z.1, ξ + z.2)) (𝓝 0) (𝓝 (x,ξ)) := by
      simpa [ContinuousAt] using (show Continuous (fun z : Film => (x + rad x • z.1, ξ + z.2))
        from by fun_prop).continuousAt (x := 0)
    exact ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)

variable [Later]

private theorem hard
    (hs : Ev ((x,ξ) ∈ tsupport (Function.uncurry (spark c (spectrum c g F) j)))) :
    ‖ξ‖ ≐ₛ 1 := by
  obtain ⟨hy,hξ⟩ := h.lit hs
  have hb := h.pilot.valid.age_subpow (in_interval_small (hy.mono fun hy => edge_time hy))
  exact ⟨hξ.1.mono hb,hξ.2.mono hb⟩

private theorem rapid : Rapid (glint c (spectrum c g F)) := by
  constructor
  · intro x ξ hx hs
    have : Ev (∃ j, (x,ξ) ∈ tsupport (Function.uncurry (spark c (spectrum c g F) j))) :=
      filter_all _i => active ¡(h.pilot.valid.works) ¡hx ¡hs
    obtain ⟨j,hj⟩ := ev_exists'.mp this
    exact h.hard hj
  intro x ξ hx n
  refine ((hsum_jet (s := c.rowsAt x)
    (w := fun j => tail ξ ^ n * c.damp (c.coords j x 0))
    (f := fun j => probe (spark c (spectrum c g F) j) x ξ)
    (fun j _ => h.spark_jets x ξ j n)).mono ?_).congr ?_
  · simp only [abs_mul,abs_of_pos (damp_pos ..),← Finset.mul_sum]
    have hs := h.pilot.valid.sum_damp x one_pos
    simp only [Real.rpow_one] at hs
    exact Budget.Bound.mul_right (.abs .rfl) hs
  · filter_upwards [hx,h.pilot.valid.works] with _ hx hc
    have ht : Tendsto (fun z : Film => x + rad x • z.1) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using (show Continuous (fun z : Film => x + rad x • z.1)
        from by fun_prop).continuousAt (x := 0)
    filter_upwards [ht.eventually (keep hc hx (spectrum c g F))] with z hz
    rw [Finset.sum_apply]
    exact hz (ξ + z.2)

private theorem shell :
    Ev (∀ x, Shell c (spectrum c g F) x Freq.N⁻¹ Freq.N) := by
  have hs : Ev (∀ x j ξ, spark c (spectrum c g F) j x ξ ≠ 0 →
      ‖ξ‖ ∈ Icc (Freq.N⁻¹) Freq.N) := by
    refine ev_forall.mpr fun x => ev_forall.mpr fun j => ev_forall.mpr fun ξ =>
      ev_imp.mpr fun hne => ?_
    have hh := h.hard (j := j) (x := x) (ξ := ξ)
      (hne.mono fun he => subset_tsupport _ he)
    simp only [mem_Icc]
    rw [ev_and]
    constructor <;> fgrow [hh, Freq.large,Freq.huge.pos]
  have hc : Ev (∀ x j ξ, ContinuousAt (spark c (spectrum c g F) j x) ξ) := by
    refine ev_forall.mpr fun x => ev_forall.mpr fun j => ev_forall.mpr fun ξ => ?_
    filter_upwards [(h.spark_jets x ξ j 0 0).cd] with _ hh
    have ht : Tendsto (fun ζ => ((0, ζ - ξ) : Film)) (𝓝 ξ) (𝓝 0) := by
      simpa [ContinuousAt] using! (show Continuous (fun ζ => ((0, ζ - ξ) : Film))
        from by fun_prop).continuousAt (x := ξ)
    simpa [ContinuousAt,probe,Function.comp_def] using hh.continuousAt.tendsto.comp ht
  filter_upwards [hs,hc,h.pilot.valid.works,Freq.huge.pos] with _ hs hc hv hn
  exact fun x => ⟨inv_pos.mpr hn,hv.bPos,fun _ hj => hv.rho_pos (hv.mem_rowsAt.mp hj),
    fun j _ => continuous_iff_continuousAt.mpr (hc x j), fun {_} _ => hs x _⟩

omit h [Freq] [Later] in
private theorem veil_size {b : Budget} (c : Hy Chart) (y : Hy (V 4)) :
    veil c y ≲[b] 1 :=
  .of_le (.of_forall (c.cut_nonneg ..)) (.of_forall (c.cut_le_one ..))

private theorem fuzz {q : Hy Spectrum}
    (hn : ∀ (j : Hy ℤ) {t : Hy ℝ}, Ev (t ∈ interval) →
      spectrum c g F j t ≋ q j t) :
    Function.uncurry (glint c (spectrum c g F)) ≋ Function.uncurry (glint c q) := by
  intro z
  simp only [dist_eq_norm,Function.uncurry,glint,← Finset.sum_sub_distrib]
  refine tiny_norm_hsum ((h.pilot.valid.rows_sub z.1).mono subpow_le_poly) fun j _ => ?_
  let y : Hy (V 4) := c.coords j z.1
  by_cases hy : Ev (y ∈ Edge c)
  · have hu := hn j (hy.mono fun hy => edge_time hy)
      (sp y, (rayScale c y)⁻¹ • z.2)
    have hd : c.damp (y 0) ≲[poly] 1 :=
      .of_le (.of_forall (c.damp_pos _).le) (.of_forall (c.damp_le_one _))
    have hl : lampWeight c y ≲[poly] 1 := by
      have hv : c.cut 0 (1/10) y ≲[poly] 1 := veil_size _ _
      unfold lampWeight lamp
      ugrow [hd,hv]
    simp only [dist_eq_norm] at hu
    simp only [localGlint,← mul_sub]
    fgrow [hu,hl,ratio_of_valid h.pilot.valid hy,h.scale hy,sharp_le,subpow_le_poly]
  · refine Tiny.zero.of_eq ?_
    filter_upwards [ev_not.mpr hy,h.pilot.valid.works] with _ hy hw
    unfold y at hy
    simp [localGlint,lampWeight,lamp,-one_div,hw.cut_zero lamp_width hy]

end Daylight

/-! ## Physical Liouville error -/

private def scaleK (c : Chart) (j : ℤ) : ℝ :=
  c.B^3 * ((2 : ℝ)^j)^2 / (2*Real.pi)^3

private def shiftDensity (c : Chart) (q : Spectrum) (j : ℤ) : Film → ℝ :=
  Function.uncurry (phaseDensity (spark c q j))

section
omit [Freq]
variable {c : Chart} {q : Spectrum} {j : ℤ} {g : Tensor}

open ContinuousLinearMap in
private def split : Film →L[ℝ] ℝ × PS 3 :=
  ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).comp (fst ℝ _ _)).prod
    (((spCLM 3).comp (fst ℝ _ _)).prod (snd ℝ _ _))

private theorem density_eq (hc : c.Works) (q : Spectrum) (j : ℤ) :
    shiftDensity c q j =
      (fun w => scaleK c j * ((veil c w.1 * veil c w.1) *
        Function.uncurry (q j) (split w))) ∘ c.phaseCoords j := by
  funext w
  let y := c.coords j w.1
  change rad w.1 ^ 2 * localGlint c q j y (rad w.1 • w.2) =
    scaleK c j * ((veil c y * veil c y) * q j (y 0)
      (sp y, (c.B * c.R j (y 0)) • w.2))
  by_cases hy : y ∈ Edge c
  · have hr : rad w.1 = c.R j (y 0) * c.rho y := by
      conv => lhs; rw [← hc.phys_coords j w.1,c.rad_phys]
    have he : (rayScale c y)⁻¹ * rad w.1 = c.B * c.R j (y 0) := by
      rw [hr]
      unfold rayScale
      field_simp [(hc.rho_pos (edge_zone hc hy)).ne']
    simp only [localGlint,lampWeight,lamp,smul_smul,he,scaleK,veil]
    rw [hr, ← c.damp_R j (y 0)]
    unfold rayScale
    have hb := hc.bPos
    have hrho := hc.rho_pos (edge_zone hc hy)
    field_simp
  · simp [localGlint,lampWeight,lamp,veil,-one_div,hc.cut_zero lamp_width hy]

private def drift (g : Tensor) (x : V 4) (p : V 3) : Film :=
  rad x • (Bichar.tang (Cyl.met g x) p, Bichar.force (Cyl.met g) x p)

private def rayPoint (c : Chart) (j : ℤ) (x : V 4) (p : V 3) : PS 3 :=
  (split (c.phaseCoords j (x,p))).2

private theorem density_flow {x : V 4} {p : V 3} (hc : c.Works)
    (hy : c.coords j x ∈ Edge c) (hp : p ≠ 0) (ha : Canonical c g) :
    let y := c.coords j x
    let t := y 0
    let z := rayPoint c j x p
    let v := hamVF (c.ham g j t) z
    DifferentiableAt ℝ (Function.uncurry (q j)) (t,z) →
    hTime (q j) t z + hamApply (c.ham g j t) (q j t) z = 0 →
    DifferentiableAt ℝ (shiftDensity c q j) (x,p) ∧
      fderiv ℝ (shiftDensity c q j) (x,p) (drift g x p) =
      c.rho y / c.D * (scaleK c j * (q j t z *
        (2 * veil c y * fderiv ℝ (veil c) y (tx 1 v.1)))) := by
  intro y t z v hd ht
  let w := c.phaseCoords j (x,p)
  rw [density_eq hc]
  have he := hd.hasFDerivAt.comp w split.hasFDerivAt
  have hf := ((hc.contDiff_cut lamp_width).differentiable (by simp) y).hasFDerivAt.comp w
    (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt
  have hK := (((hf.mul hf).mul he).const_mul (scaleK c j)).comp (x,p)
    (((hc.contDiff_phaseCoords (n := 1) j).differentiable one_ne_zero _).hasFDerivAt)
  refine ⟨hK.differentiableAt,(DFunLike.congr_fun hK.fderiv _).trans ?_⟩
  have eq : fderiv ℝ (c.phaseCoords j) (x,p) (drift g x p) =
      (c.rho y / c.D) • (tx 1 v.1, v.2) :=
    ha _ _ _ hp (hc.zone_mono (by norm_num) hy)
  rw [ContinuousLinearMap.comp_apply,eq,map_smul]
  let D := fderiv ℝ (veil c) y (tx 1 v.1)
  change c.rho y / c.D * (scaleK c j * (_ *
    fderiv ℝ (Function.uncurry (q j)) (t,z) (split (tx 1 v.1,v.2)) +
    q j t z * (veil c y * D + veil c y * D))) = _
  have hv : split (tx 1 v.1,v.2) = (1,hamVF (c.ham g j t) z) :=
    Prod.ext (tx_zero 1 v.1) (Prod.ext (sp_tx 1 v.1) rfl)
  rw [hv,← transport_joint _ hd,ht,mul_zero,zero_add,two_mul,add_mul]

private def errorRate (c : Chart) (g : Tensor) (q : Spectrum) (j : ℤ)
    (x : V 4) (p : V 3) : ℝ :=
  fderiv ℝ (shiftDensity c q j) (x,p) (drift g x p)

private theorem error_off {x : V 4} {p : V 3} (hc : c.Works)
    (hy : c.coords j x ∉ Edge c) :
    DifferentiableAt ℝ (shiftDensity c q j) (x,p) ∧ errorRate c g q j x p = 0 := by
  have hc' := ((hc.contDiff_coords (n := 0) j).continuous.comp continuous_fst).continuousAt
    (x := (x,p))
  have hz : shiftDensity c q j =ᶠ[𝓝 (x,p)] 0 := by
    filter_upwards [hc'.eventually (hc.cut_zero_near lamp_width hy)] with z hz
    change c.cut 0 (1/10) (c.coords j z.1) = 0 at hz
    simp [Function.uncurry,shiftDensity,phaseDensity,spark,localGlint,lampWeight,lamp,-one_div,hz]
  exact ⟨(differentiableAt_const _).congr_of_eventuallyEq hz,by
    rw [errorRate,hz.fderiv_eq]; simp⟩

end

namespace Daylight
open scoped VacuumCollapse.Extensions.Matrix

variable [Later] (h : Daylight c g F) {p : Hy (V 3)}

include h

omit [Later] in
private theorem tucked {y : Hy (V 4)} (hy : Ev (y ∈ Edge c))
    (hd : ¬ Tiny (c.damp (y 0))) (ζ : Hy (V 3)) :
    Ev (spectrum c g F j (y 0) (sp y, ζ) = 0 ∨ fderiv ℝ (veil c) y = 0) := by
  by_cases hq : Ev (spectrum c g F j (y 0) (sp y, ζ) = 0)
  · exact hq.mono fun h => .inl h
  have hr : Reach c (y 0) (sp y) :=
    (h.spec.supp j (z := (sp y,ζ)) (hy.mono fun hy => edge_time hy)
      ((ev_not.mpr hq).mono fun h => subset_tsupport _ h)).1
  filter_upwards [hy,h.pilot.valid.works,hr.zone_early h.pilot.valid hd] with _ hy hc hz
  right
  rw [Cyl.wrap_eq ((hc.norm_sp (edge_zone hc hy)).trans_lt (by norm_num)),tx_sp] at hz
  exact IsLocalMax.fderiv_eq_zero (.of_forall fun z => by
    simp only [veil,hc.cut_one lamp_width (mem_of_mem_nhds hz)]
    exact c.cut_le_one ..)

private theorem edge_flow (hp : Ev (p ≠ 0)) (hy : Ev (c.coords j x ∈ Edge c)) :
    Ev (DifferentiableAt ℝ (shiftDensity c (spectrum c g F) j) (x,p)) ∧
    Tiny (errorRate c g (spectrum c g F) j x p / rad x^2) := by
  let y : Hy (V 4) := c.coords j x
  let t : Hy ℝ := y 0
  let z : Hy (PS 3) := rayPoint c j x p
  let v : Hy (V 3 × V 3) := hamVF (c.ham g j t) z
  let R : Hy ℝ := spectrum c g F j t z
  let a : Hy ℝ := fderiv ℝ (veil c) y (tx 1 v.1)
  have hc := h.pilot.valid
  have ht : Ev (t ∈ interval) := hy.mono fun hy => edge_time hy
  have hq := h.spec.jet hc j ht z
  let e : Hy ℝ := errorRate c g (spectrum c g F) j x p
  have he : Ev (DifferentiableAt ℝ (shiftDensity c (spectrum c g F) j) (x,p) ∧
      e = c.rho y / c.D * (scaleK c j * (R * (2 * veil c y * a)))) :=
    filter_all _i =>
      density_flow ¡(hc.works) ¡hy ¡hp ¡(h.pilot.canonical)
        ((¡((hq 1).cd)).differentiableAt (by norm_num)) ((¡(h.spec.transport)) j t ¡ht z)
  refine ⟨he.left, ?_⟩
  by_cases hd : Tiny (c.damp t)
  · have hz : Ev (z.2 ≠ 0) :=
      filter_all _i => smul_ne_zero (mul_pos ¡(hc.bPos) (c.R_pos ..)).ne' ¡hp
    have hv : Ev (‖v.1‖ ≤ c.D) := filter_all _i =>
      (norm_le_rad _).trans ((¡(h.pilot.speed_chart)) j t z ¡hz)
    have hv' : ‖tx 1 v.1‖ ≲ₛ 1 := by
      simp only [norm_tx,norm_one]
      exact .max .rfl (.trans (.of_le (.of_forall (norm_nonneg _)) hv) hc.dSub.1)
    have ha : ‖a‖ ≲ₛ 1 := by unfold a; vgrow [hv',surface_of_valid hc y]
    have hr : c.rho y ≐[sharp] 1 := ratio_of_valid h.pilot.valid hy
    have hw : Ev (c.damp t * rad x = 2 ^ j * c.rho y) :=
      hc.works.mono fun h => h.damp_rad _ _
    have hK : Tiny (scaleK c j / rad x^2) := by
      unfold scaleK
      fgrow [hw,hr,hc.bSize,hd,sharp_le,subpow_le_poly]
    have hR : ‖R‖ ≲ₛ 1 := hq.val
    change Tiny (e / rad x^2)
    fgrow [he.right,hr,hc.dSub,hK,hR,ha,sharp_le,subpow_le_poly,veil_size (b := poly) c y]
  · have hk : Ev (R = 0 ∨ fderiv ℝ (veil c) y = 0) := h.tucked hy hd z.2
    refine Tiny.zero.of_eq ?_
    change Ev (0 = e / rad x^2)
    filter_upwards [he.right,hk] with _ he hk
    rw [he]
    rcases hk with hr|ha
    · simp [hr]
    · simp [a,ha]

private theorem flow (hp : Ev (p ≠ 0)) :
    Ev (DifferentiableAt ℝ (shiftDensity c (spectrum c g F) j) (x,p)) ∧
    Tiny (errorRate c g (spectrum c g F) j x p / rad x^2) := by
  by_cases hy : Ev (c.coords j x ∈ Edge c)
  · exact h.edge_flow hp hy
  · refine ⟨filter_all _i =>
      (error_off (g := g) ¡(h.pilot.valid.works) ¡(ev_not.mpr hy)).1,
      Tiny.zero.of_eq ?_⟩
    filter_upwards [h.pilot.valid.works,ev_not.mpr hy] with _ hc hy
    rw [(error_off hc hy).2,zero_div]

private theorem defect (hx : Ev (x ≠ 0)) (hp : Ev (p ≠ 0)) :
    liouville (Cyl.met g) (phaseDensity (glint c (spectrum c g F))) x p ≺[poly] rad x := by
  let q : Hy Spectrum := spectrum c g F
  have hd : Ev (∀ j, DifferentiableAt ℝ (shiftDensity c q j) (x,p)) :=
    ev_forall.mpr fun _ => (h.flow hp).1
  have he : Ev (rad x * liouville (Cyl.met g) (phaseDensity (glint c q)) x p =
      ∑ j ∈ c.rowsAt x, errorRate c g q j x p) := by
    filter_upwards [hx,hd,h.pilot.valid.works] with _ hx hd hc
    have hu : Function.uncurry (phaseDensity (glint c q)) =ᶠ[𝓝 (x,p)]
        fun w => ∑ j ∈ c.rowsAt x, shiftDensity c q j w := by
      filter_upwards [continuousAt_fst.eventually (keep hc hx q)] with w hw
      dsimp only [Function.uncurry,phaseDensity]
      rw [hw,Finset.mul_sum]
      rfl
    rw [liouville,← smul_eq_mul,← map_smul,hu.fderiv_eq,fderiv_fun_sum (fun i _ => hd i),
      sum_apply]
    rfl
  have ht : Tiny ‖∑ j ∈ c.rowsAt x, errorRate c g q j x p / rad x^2‖ := by
    refine tiny_norm_hsum ((h.pilot.valid.rows_sub x).mono subpow_le_poly) fun j _ => ?_
    have hk := (h.flow (j := j) (x := x) hp).2
    fgrow [hk]
  simp only [← Finset.sum_div] at ht
  have hr : Ev (0 < rad x) := hx.mono fun h => rad_pos_iff.mpr h
  fgrow [hr,ht,he]

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

private theorem tiny_transport (hx : Ev (x ≠ 0)) (hp : Ev (rad p = 1)) :
    Tiny (transport (Cyl.met g) (bright (glint c (spectrum c g F))) x p) := by
  have hr := h.rapid
  refine (hr.liouville_tiny hx hp (.of_forall fun _ => Bichar.tang_smul _ _)
    (.of_forall fun _ hu => Bichar.force_smul _ _ _ hu.le)
    (fun _ => h.defect hx)).of_eq ?_
  have hm := (h.pilot.nice.map (F := Mat 4 4) EAlg.mat).cd (.of_forall one_ne_zero) 1
  filter_upwards [hx,hp,h.pilot.good,hr.bright_lit.cd 1,hm] with _ hx hp hg hb hm
  have hp' : p ≠ 0 := rad_pos_iff.mp (by rw [hp]; norm_num)
  have hd : DifferentiableAt ℝ (Cyl.met g) x :=
    (hm.contDiffAt hx).differentiableAt (by norm_num)
  rw [transport_eq_liouville hd
    ((eventually_ne_nhds hx).mono fun y hy => hg y hy) hx
    (.of_forall (profile_bright _)) (fun p _ => (hb x hx p).differentiableAt (by norm_num)) hp',
    hp,chi_one,one_pow,one_pow,mul_one,one_mul]

private theorem recovery (hf : Ev (∀ y, y ≠ 0 → Profile 1 (F y))) :
    Recovery (g,F) (glint c (spectrum c g F)) := by
  refine ⟨h.rapid,?_,fun hx hp => h.tiny_transport hx hp⟩
  filter_upwards [h.shell,h.pilot.valid.works,hf] with _ hs hc hf
  intro y hy
  obtain ⟨r,hr,he⟩ := start_partition hc hy
  refine (hs _).trace (hf _ hy) hr ?_
  intro j hj ξ
  dsimp only
  have ht : c.coords j (tx 0 y) 0 = 0 := by simp [Chart.coords]
  rw [ht,spectrum_zero,← mul_pow]
  exact congrArg (· ^ 2) (he j hj F ξ)

private theorem stress (hx : Ev (x ≠ 0)) :
    Ev (stressTen (g x) (bright (glint c (spectrum c g F)) x) =
      shine c g (spectrum c g F) x) := by
  filter_upwards [hx,h.pilot.good,h.shell] with _ hx hg hs
  exact (hs x).stress g
    (fun _ hp => (cd_bare (n := 0) contDiffAt_const contDiffAt_id (hg x hx) hp).continuousAt)
    (fun _ hr _ _ => bare_smul _ _ hr)

end Daylight

/-! ## Assembly -/

variable {d : Hy Core}

private theorem daylight [TransportAPI] (hg : Pilot c g) (hf : LightCost sharp F 1) :
    Daylight c g F := ⟨hg, goodSpectrum hg hf⟩

private theorem Day.lamp [TransportAPI] (hd : Day c d) : Daylight c d.g d.launch :=
  daylight hd.calibrated.base hd.background.launch

private theorem light_recovery [Later] [TransportAPI] (hg : Pilot c g) (hf : LightCost sharp F 1) :
    Recovery (g,F) (glint c (spectrum c g F)) :=
  (daylight hg hf).recovery (hf.profile_start.mono fun h y _ => h y)

omit [Freq] in
public theorem makeBrightTheory [TransportAPI] [Wave.PolarBase] :
    BrightTheory := by
  constructor
  · intro _ _ _ _ hd
    exact hd.lamp.rapid
  · intro _ _ _ _ _ hd hd' hn
    exact hd.lamp.fuzz (fun j =>
      spectrum_fuzz hd.calibrated.base hd'.calibrated.base hn.g
        hd.background.launch hd'.background.launch hn.launch j)
  · intro _ _ _ _ hd
    filter_upwards [hd.lamp.shell, hd.valid.works, hd.background.good, hd.background.pos]
      with _ hs hc hg hp
    funext x
    by_cases hx : x = 0
    · subst x; exact zero_benchmark hc _ _
    exact (hs x).benchmark ⟨hg _ hx, hp hx⟩
  · intro _ _ c d hd
    have hr : Recovery (d.1 + (0,0)) (sun c d) := by
      simp only [Prod.mk_zero_zero,add_zero]
      exact light_recovery hd.calibrated.base hd.background.launch
    simpa only [add_zero] using hr.lightNear Drift.zero hd.weather
  · intro _ _ c d w H hd hw hf x
    by_cases hx : Ev (x ≠ 0)
    · have h : Drift w H := ⟨hw,hf⟩
      have hm := light_recovery (h.pilot hd) (h.light hd.background)
      have hu := daylight (h.pilot hd) (h.light hd.background)
      refine .trans (.of_ev_eq ?_) (Recovery.stress hm h hd.weather hx)
      filter_upwards [hu.stress hx] with _ hs
      rw [hs]
    refine .trans (.of_ev_eq ?_) .zero
    filter_upwards [ev_not.mpr hx, hd.valid.works] with _ hx hc
    simp [not_ne_iff.mp hx, mist, shine,hc.rowsAt_zero]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Mass.makeBrightTheory

end

/-!
# The coherent cancellation (V.D6)

It would be costly to estimate all the individual short-shift interactions
and then contract over noise. We keep a contracted wave input **as a
whole**, applying the deterministic angular approximation once to that
input.
-/

noncomputable section

section

open Ultra Micro Render EAlg
open scoped FastInstances FastInstances.Normed

/-! ## Exact identity

`probeCubic` uses the same multiplicities and coefficients as `hit`,
evaluated on a pair of test inputs. The outer jet is a free variable. -/

def readJet (N : ℝ) (x : V 4) : Tensor →ₗ[ℝ] Jets ℝ where
  toFun f := N • jetS N f x
  map_add' _ _ := by simp only [jetS, jPhys_add, Jets.scale_add, smul_add]
  map_smul' r f := by
    simp only [jetS, jPhys_smul, Jets.scale_smul, RingHom.id_apply]
    exact smul_comm _ _ _

def mixJet (N : ℝ) (B : Primitive) (x : V 4) : Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Jets ℝ :=
  (B + B.flip).compr₂ (N • readJet N x)

theorem mixJet_eq (N : ℝ) (B : Primitive) (x : V 4) (u v : Tensor) :
    mixJet N B x u v = N^2 • jetS N (B u v + B v u) x := by
  rw [sq, mul_smul]
  rfl

def scaleG (N : ℝ) (d : Core) (x : V 4) : Jets ℝ :=
  (d.row x).g.scale N⁻¹

def probeCubic (N : ℝ) (d : Core) (B : Primitive) (x : V 4) :
    Jets ℝ →ₗ[ℝ] Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Ten ℝ where
  toFun w := LinearMap.mk₂ ℝ
    (fun u v => braid (scaleG N d x) w (readJet N x u) (readJet N x v) (mixJet N B x u v))
    (fun _ _ _ => by rw [map_add, map_add, LinearMap.add_apply, braid_add_mid])
    (fun _ _ _ => by rw [map_smul, map_smul, LinearMap.smul_apply, braid_smul_mid])
    (fun _ _ _ => by rw [map_add, map_add, braid_add_right])
    (fun _ _ _ => by rw [map_smul, map_smul, braid_smul_right])
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => braid_add_left ..
  map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => braid_smul_left ..

section

variable (N : ℝ) (d : Core) (B : Primitive) (x : V 4)

theorem probe_eq (w : Jets ℝ) (u v : Tensor) :
    probeCubic N d B x w u v = braid (scaleG N d x) w
      (N • jetS N u x) (N • jetS N v x) (mixJet N B x u v) := rfl

attribute [irreducible] probeCubic

variable {N} {Ω : Type} [Fintype Ω]

theorem probe_physical (hN : N ≠ 0) (u v : Tensor) :
    N • ((3 : ℝ) • cubicOp d u u v x -
      (2 : ℝ) • quadOp d u (B u v + B v u) x) =
      probeCubic N d B x (N • jetS N u x) u v := by
  rw [probe_eq, mixJet_eq, pow_two, mul_smul, braid_smul_left, braid_smul_mid,
    braid_smul_right, scaleG, jetS, jetS, jetS, braid_scale,
    cubicOp_apply, quadOp_apply, pow_two, mul_smul, smul_inv_smul₀ hN, smul_inv_smul₀ hN]
  rfl

theorem probe_sample (A : Ω → Tensor) (v : Tensor) :
    (∑ b, probeCubic N d B x (N • jetS N (A b) x) (A b) v) =
    ∑ i, probeCubic N d B x (Pi.single i 1) (combo A (sample N A x i)) v := by
  have h (b : Ω) :
      N • jetS N (A b) x = ∑ i, sample N A x i b • (Pi.single i 1 : Jets ℝ) := by
    funext j
    simp [sample, Pi.single_apply]
  simp only [h, combo, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  exact Finset.sum_comm

/-- Observe the cubic residual against a column test. The two inputs in
each probe are the same wave contracted against the matching jet row
and against the test, respectively. -/
theorem probe_one (hN : N ≠ 0) (A μ : Ω → Tensor) (w : Ω → ℝ) :
    N • combo (cubicOne d B A μ) w x =
      (∑ i : JetIx, probeCubic N d B x (Pi.single i 1)
        (combo A (sample N A x i)) (combo A w)) - N • combo μ w x := by
  rw [← probe_sample]
  simp only [combo, cubicOne, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, map_sum]
  simp only [smul_sub]
  rw [Finset.sum_sub_distrib, smul_sub]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  rw [smul_comm, probe_physical _ _ _ hN, map_smul _ (w t)]

end

/-- Sum of hits against two trains. -/
def totalHit (d : Core) (p : Face) (x : V 4) (i : JetIx) (u v : Train) : Ten ℂ :=
  u.sum (fun s => v.sum (hit d p x i s))

def blend (p : Face) (x : V 4) (u v : Train) : Jets ℂ :=
  u.sum (fun s => v.sum (interaction p x s))

theorem totalHit_eq (d : Core) (p : Face) (x : V 4) (i : JetIx) (u v : Train) :
    totalHit d p x i u v =
      braid (Jets.const (d.g x)) (Pi.single i 1)
        (u.sum Tone.jet) (v.sum Tone.jet) (blend p x u v) := by
  simp only [totalHit, blend, Train.sum, hit, braid_sum_mid, braid_sum_right]

theorem blend_eq (p : Face) (x : V 4) (u v : Train) :
    blend p x u v =
      u.sum (fun s => v.sum (fun t => (p.run x s t).jet)) +
      v.sum (fun t => u.sum (fun s => (p.run x t s).jet)) := by
  simp only [blend, Train.sum, interaction, Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

/-! ## Response on an arbitrary tone -/

open MeasureTheory

section
variable (d : Core) (s : V 4 → V 3 → ℝ) (p : Face) (x : V 4)

/-- One outer slot's contribution to a total response. -/
def invoice (i : JetIx) (v : Train) : Ten ℂ :=
  v.sum fun t => ∫ ξ, scatter d s p x i ξ t

theorem sum_invoice (v : Train) :
    (∑ i, invoice d s p x i v) = v.sum (response d s p x) :=
  Finset.sum_comm

def scatterL (i : JetIx) (ξ : V 3) (k : V 4) : Ten ℂ →ₗ[ℂ] Ten ℂ where
  toFun a := scatter d s p x i ξ ⟨k, a⟩
  map_add' _ _ := by simp only [scatter, hit_add_right, Finset.sum_add_distrib]
  map_smul' z a := by
    change scatter d s p x i ξ (Tone.scale z ⟨k, a⟩) = _
    simp only [scatter, hit_scale_right, Finset.smul_sum, RingHom.id_apply]

theorem scatter_basis (i : JetIx) (ξ : V 3) (t : Tone) :
    scatter d s p x i ξ t =
      ∑ j, t.amp j • scatter d s p x i ξ ⟨t.k, Pi.single j 1⟩ := by
  have h : t.amp = ∑ j, t.amp j • (Pi.single j 1 : Ten ℂ) := by
    funext j
    simp [Pi.single_apply]
  change scatterL d s p x i ξ t.k t.amp = _
  conv_lhs => rw [h, map_sum]
  simp only [map_smul]
  rfl

theorem bill_response (he : ∀ k l, p x (-k) (-l) = p x k l)
    (t : Tone)
    (hi : ∀ i j, Integrable fun ξ => scatter d s p x i ξ ⟨t.k, Pi.single j 1⟩) :
    t.bill (force d s p x) = response d s p x t := by
  have h (i : JetIx) :
      (∫ ξ, scatter d s p x i ξ t) =
        ∑ j, t.amp j • ∫ ξ, scatter d s p x i ξ ⟨t.k, Pi.single j 1⟩ := by
    rw [funext fun ξ => scatter_basis d s p x i ξ t]
    rw [integral_finsetSum]
    · simp_rw [integral_smul]
    · exact fun j _ => (hi i j).smul (t.amp j)
  simp only [response, h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  change _ = ∑ j, t.amp j • response d s p x ⟨t.k, Pi.single j 1⟩
  funext l
  simp only [Tone.bill, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [force_column d s p x he, mul_comm]

end

/-! ## Quadrature

We know the outer-pairing answer for shifted evaluations of jets, as an
integral. We want to feed that model to a deterministic approximation.
For this use one quadrature, targeting not only all the shifts but also the
interaction with the **entire** unpaired train. -/

section

variable (d : Core) (s : V 4 → V 3 → ℝ) (p : Face) (x : V 4) (i : JetIx)
  (m : Finset (V 3)) (w : V 3 → ℝ)

def samples : Train where
  ι := V 3 × Mark
  inhabitedIndex := inferInstance
  s := m ×ˢ Finset.univ
  tone z := (pt d s x i z.1 z.2).scale (w z.1)

def reads (b : V 4) (ξ : V 3) : Jets ℂ :=
  ∑ a, (pt d s x i ξ a).atShift b

theorem samples_atShift (b : V 4) :
    (samples d s x i m w).sum (Tone.atShift b) = ∑ ξ ∈ m, w ξ • reads d s x i b ξ := by
  simp only [Train.sum, samples, Finset.sum_product, Tone.atShift_scale, reads,
    Finset.smul_sum, Complex.coe_smul]

theorem samples_totalHit (v : Train) :
    totalHit d p x i (samples d s x i m w) v =
      ∑ ξ ∈ m, w ξ • v.sum (scatter d s p x i ξ) := by
  simp only [totalHit, Train.sum, samples, Finset.sum_product, hit_scale_left, scatter,
    Finset.smul_sum, Complex.coe_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem reads_zero {ξ : V 3} (h : s x ξ = 0) (b : V 4) : reads d s x i b ξ = 0 := by
  simp [reads, pt, Tone.atShift_scale, h]

theorem scatter_zero {ξ : V 3} (h : s x ξ = 0) (t : Tone) :
    scatter d s p x i ξ t = 0 := by
  simp [scatter, pt, hit_scale_left, h]

theorem samples_size {C : ℝ} {K : Set (V 3)} (h : ∀ ξ ∈ m, ξ ∈ K)
    (hw : ∀ ξ, 0 ≤ w ξ) (hv : ∑ ξ ∈ m, w ξ = volume.real K)
    (hb : ∀ ξ ∈ K, ∀ a, ‖(pt d s x i ξ a).amp‖ ≤ C) :
    (samples d s x i m w).sum (fun t => ‖t.amp‖) ≤
      volume.real K * (Fintype.card Mark * C) := by
  rw [← hv, Finset.sum_mul]
  simp only [Train.sum, samples, Finset.sum_product, Tone.scale, Complex.coe_smul,
    norm_smul, Real.norm_of_nonneg (hw _), ← Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_left ?_ (hw ξ)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb ξ (h ξ hξ) a)

end

variable [Freq]
local notation "N" => Freq.N

/-- Compact active window at a center. -/
structure Aperture (d : Hy Core) (s : Hy (V 4 → V 3 → ℝ)) (p : Hy Face)
    (x : Hy (V 4)) (K : Hy (Set (V 3))) : Prop where
  compact : Ev (IsCompact K)
  measure : volume.real K ≲ₛ 1
  vanishes : Ev (∀ ξ ∉ K, s x ξ = 0)
  paying (i : JetIx) {ξ : Hy (V 3)} (h : Ev (ξ ∈ K)) (a : Hy Mark) :
    ‖(pt d s x i ξ a).amp‖ ≲ₛ 1 ∧ ‖(pt d s x i ξ a).k‖ ≐ₛ 1
  cont (i : JetIx) : Ev (Continuous (Function.uncurry (reads d s x i)))
  scatt (i : JetIx) {t : Hy Tone} (ht : ‖t.k‖ ≐ₛ 1) :
    Ev (Continuous fun ξ => scatter d s p x i ξ t)

variable {d : Hy Core} {s : Hy (V 4 → V 3 → ℝ)} {p : Hy Face}
  {x : Hy (V 4)} {K : Hy (Set (V 3))}

theorem Aperture.scatt_int (h : Aperture d s p x K) (i : JetIx)
    {t : Hy Tone} (ht : ‖t.k‖ ≐ₛ 1) :
    Ev (Integrable fun ξ => scatter d s p x i ξ t) := by
  filter_upwards [h.compact, h.vanishes, h.scatt i ht] with _ hK hv hc
  refine hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK ?_)
  exact fun ξ hξ => by_contra fun hn => hξ (scatter_zero _ _ _ _ _ (hv ξ hn) _)

/-- Evenness of the face makes the force give the exact full response. -/
theorem Aperture.sum_invoice_eq (h : Aperture d s p x K)
    (he : Face.Smooth p) {v : Hy Train} (hv : Train.Hard v) :
    Ev ((∑ i, invoice d s p x i v) = v.sum (Tone.bill (force d s p x))) := by
  have : ∀ [UIdx], Nonempty v.ι := v.inhabitedIndex
  have hbi : Ev (∀ j ∈ v.s, (v.tone j).bill (force d s p x) = response d s p x (v.tone j)) := by
    refine ev_forall'.mpr fun j => ev_imp.mpr fun hj => ?_
    have hi : Ev (∀ i l, Integrable fun ξ => scatter d s p x i ξ ⟨(v.tone j).k, Pi.single l 1⟩) :=
      Filter.eventually_all.mpr fun i => ev_forall.mpr fun l => h.scatt_int i (hv.freq j hj)
    exact (hi.and he.even).mono fun h => bill_response _ _ _ _ (h.2 _) _ h.1
  filter_upwards [hbi] with _ hbi
  rw [sum_invoice]
  exact (Finset.sum_congr rfl hbi).symm

theorem Aperture.samples_hard (h : Aperture d s p x K) (i : JetIx)
    {m : Hy (Finset (V 3))} {w : Hy (V 3 → ℝ)}
    (hm : Ev (∀ ξ ∈ m, ξ ∈ K)) (hw : Ev (∀ ξ, 0 ≤ w ξ))
    (hv : Ev (∑ ξ ∈ m, w ξ = volume.real K)) :
    Train.Hard (samples d s x i m w) where
  size := by
    obtain ⟨C,hC,_,hb⟩ := subpow.uniform (fun z : (V 3 × Mark) => z.1 ∈ K)
      (fun z => ‖(pt d s x i z.1 z.2).amp‖) (fun _ => 1) (fun _ hz => (h.paying i hz _).1)
    simp only [abs_norm, abs_one, mul_one] at hb
    refine Budget.Bound.trans (y := volume.real K * (Fintype.card Mark * C))
      (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => norm_nonneg _)) ?_)
      (by fgrow [h.measure, hC])
    filter_upwards [hb, hm, hw, hv] with _ hb hm hw hv
    exact samples_size d s x i m w hm hw hv (fun ξ hξ a => hb (ξ, a) hξ)
  freq z hz := (h.paying i
    ((hm.and hz).mono fun h => h.1 z.1 (Finset.mem_product.mp h.2).1) z.2).2

/-- A train that models the pairing benchmark, and whose contribution
to the hits is the integral invoice (both up to small error). -/
theorem Aperture.exists_samples (h : Aperture d s p x K)
    (i : JetIx) {v : Hy Train} (hv : Train.Hard v) :
    ∃ u : Hy Train, Train.Hard u ∧
      (∀ b : Hy (V 4), Short b →
        ‖u.sum (Tone.atShift b) - benchmark d s x i b‖ ≲ₛ N⁻¹) ∧
      ‖totalHit d p x i u v - invoice d s p x i v‖ ≲ₛ N⁻¹ := by
  have : ∀ [UIdx], Nonempty v.ι := v.inhabitedIndex
  let G : Hy (V 3 → Ten ℂ) := fun ξ => v.sum (scatter d s p x i ξ)
  have hc : Ev (Continuous G) := by
    have hj : Ev (∀ j ∈ v.s, Continuous fun ξ => scatter d s p x i ξ (v.tone j)) :=
      ev_forall'.mpr fun j => ev_imp.mpr fun hj => h.scatt i (hv.freq j hj)
    exact hj.mono fun h => continuous_finsetSum _ h
  have hi : Ev ((∫ ξ, G ξ) = invoice d s p x i v) := by
    have hj : Ev (∀ j ∈ v.s, Integrable fun ξ => scatter d s p x i ξ (v.tone j)) :=
      ev_forall'.mpr fun j => ev_imp.mpr fun hj => h.scatt_int i (hv.freq j hj)
    exact hj.mono fun h => integral_finsetSum _ h
  have hw := ((((h.compact.and (h.cont i)).and h.vanishes).and hc).and Freq.huge.pos).mono
    (fun ⟨⟨⟨⟨hk, hr⟩, ho⟩, hg⟩, hn⟩ => quadrature volume hk
      (isCompact_closedBall (0 : V 4) (N ^ (0.001 : ℝ)))
      hr.continuousOn hg.continuousOn
      (fun _ _ ξ hξ => reads_zero _ _ _ _ (ho ξ hξ) _)
      (fun ξ hξ => Finset.sum_eq_zero fun _ _ => scatter_zero _ _ _ _ _ (ho ξ hξ) _)
      (inv_pos.mpr hn))
  obtain ⟨m, hm⟩ := ev_exists.mp hw
  obtain ⟨w, hw⟩ := ev_exists.mp hm
  simp only [ev_and] at hw
  obtain ⟨hm, hw, hvol, hr, hg⟩ := hw
  have hcost : N⁻¹ * volume.real K ≲ₛ N⁻¹ := by fgrow [h.measure]
  refine ⟨_, h.samples_hard i hm hw hvol, ?_, ?_⟩
  · intro b hb
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hcost
    filter_upwards [hb, hr] with _ hb hr
    rw [samples_atShift, benchmark]
    exact hr b (by simpa)
  · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hcost
    filter_upwards [hg, hi] with _ hg hi
    rw [samples_totalHit, ← hi]
    exact hg

/-! ## Comparison estimates -/

section

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f g f' g' : Hy E} {ε δ : Hy ℝ}

def Error (ε : Hy ℝ) (f g : Hy E) : Prop := ‖f - g‖ ≲ₛ ε

namespace Error

theorem mono (h : Error ε f g) (he : ε ≲ₛ δ) : Error δ f g :=
  Budget.Bound.trans h he

theorem symm (h : Error ε f g) : Error ε g f := by
  unfold Error
  conv_lhs => enter [i]; rw [norm_sub_rev]
  exact h

theorem trans (h : Error ε f g) (h' : Error ε g f') : Error ε f f' :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..)))
    (Budget.Bound.add h h')

theorem of_eq (h : Ev (f = g)) : Error ε f g := by
  unfold Error
  ugrow [show Ev (‖f - g‖ = 0) from h.mono fun h => by rw [h, sub_self, norm_zero]]

theorem add (h : Error ε f g) (h' : Error ε f' g') : Error ε (f + f') (g + g') := by
  unfold Error
  conv_lhs => enter [i]; rw [add_sub_add_comm]
  unfold Error at h h'
  vgrow [h, h']

theorem sub (h : Error ε f g) (h' : Error ε f' g') : Error ε (f - f') (g - g') := by
  unfold Error
  conv_lhs => enter [i]; rw [sub_sub_sub_comm]
  unfold Error at h h'
  vgrow [h, h']

theorem left (h : Error ε f g) (hg : ‖g‖ ≲ₛ ε) : ‖f‖ ≲ₛ ε :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_add_norm_sub ..)))
    (hg.add h.symm)

theorem sum {ι : Type*} {s : Finset ι} {x y : Hy (ι → E)}
    (h : ∀ i : ι, Error ε (x i) (y i)) :
    Error ε (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_eq (.of_forall (by simp))
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih

theorem map [NormedSpace ℝ E] [NormedSpace ℝ F] (h : Error ε f g) (L : E →L[ℝ] F) :
    Error ε (L f) (L g) := by
  simp only [Error, ← map_sub]
  unfold Error at h
  vgrow [h]

theorem const_smul [NormedSpace ℝ E] (h : Error ε f g) (a : ℝ) :
    Error ε (a • f) (a • g) :=
  h.map (a • ContinuousLinearMap.id ℝ E)

theorem mul [NormedSpace ℂ E] {x y : Hy ℂ}
    (hf : ‖f‖ ≲ₛ 1) (he : Error δ f g)
    (hx : Error ε x y) (hy : ‖y‖ * δ ≲ₛ ε) :
    Error ε (x • f) (y • g) := by
  refine trans (g := y • f) ?_ ?_
  · simp only [Error, ← sub_smul, norm_smul]
    exact (Budget.Bound.mul hx hf).trans (by ugrow [])
  · simp only [Error, ← smul_sub, norm_smul]
    exact (Budget.Bound.mul (.refl _) he).trans hy

variable {ι : Type} [Fintype ι]

private theorem eval_bound {z : Hy (ι → E)} (h : ‖z‖ ≲ₛ δ) (i : ι) :
    ‖z i‖ ≲ₛ δ :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))) h

theorem eval {x y : Hy (ι → E)} (h : Error ε x y) (i : ι) :
    Error ε (x i) (y i) := eval_bound h i

theorem inject {x y : Hy (ι → ℝ)} (h : Error ε x y) :
    Error ε (injectVec ℂ x) (injectVec ℂ y) :=
  h.map (LinearMap.toContinuousLinearMap (injectVec ℂ))

end Error
end

omit [Freq] in
theorem norm_inject {ι : Type} [Fintype ι] (x : ι → ℝ) :
    ‖injectVec ℂ x‖ = ‖x‖ := by
  have he (i) : ‖injectVec ℂ x i‖₊ = ‖x i‖₊ := by
    ext
    exact Complex.norm_real _
  rw [Pi.norm_def, Pi.norm_def]
  simp_rw [he]

/-- Bounded quadratic and cubic coefficients; freezing of background. -/
structure Freezes (g g' : Hy (Jets ℝ)) : Prop where
  two : ‖quad g‖ ≲ₛ 1
  three : ‖cubic g‖ ≲ₛ 1
  delta_two : Error N⁻¹ (quad g) (quad g')
  delta_three : Error N⁻¹ (cubic g) (cubic g')

namespace Error

variable {ε : Hy ℝ}

private theorem term {c c' : Hy (Ten ℝ)} {x y : Hy ℂ} (he : N⁻¹ ≲ₛ ε)
    (hc : ‖c‖ ≲ₛ 1) (hd : Error N⁻¹ c c') (hx : Error ε x y) (hy : ‖y‖ ≲ₛ 1) :
    Error ε (x • injectVec ℂ c) (y • injectVec ℂ c') :=
  mul (by simp only [norm_inject]; exact hc) hd.inject hx (by ugrow [hy, he])

theorem braid_bound {g g' : Hy (Jets ℝ)} {u v u' v' m m' : Hy (Jets ℂ)}
    (hg : Freezes g g')
    (hu : Error ε u u') (hv : Error ε v v') (hm : Error ε m m')
    (hu' : ‖u'‖ ≲ₛ 1) (hv' : ‖v'‖ ≲ₛ 1) (hv0 : ‖v‖ ≲ₛ 1)
    (hm' : ‖m'‖ ≲ₛ N ^ (0.001 : ℝ)) (he : N ^ (-0.5 : ℝ) ≲ₛ ε) (i : JetIx) :
    Error ε (braid g (Pi.single i 1) u v m) (braid g' (Pi.single i 1) u' v' m') := by
  simp only [braid, act₃, act₂, contract_single, one_smul]
  refine sub (const_smul ?_ _) (const_smul ?_ _)
  · simp only [act₁, contract_eq_sum, Finset.smul_sum]
    refine sum fun j => sum fun k => ?_
    have hc := eval_bound (eval_bound (eval_bound hg.three i) j) k
    have hd := ((hg.delta_three.eval i).eval j).eval k
    refine mul ?_ (term (by fgrow [he, freq_hints]) hc hd (hv.eval k)
      (eval_bound hv' k)) (hu.eval j) (by ugrow [eval_bound hu' j])
    simp only [norm_smul, norm_inject]
    ugrow [hc, eval_bound hv0 k]
  · simp only [act₁, contract_eq_sum]
    refine sum fun j => mul ?_ ((hg.delta_two.eval i).eval j).inject (hm.eval j)
      (by fgrow [he, eval_bound hm' j, freq_hints])
    simp only [norm_inject]
    exact eval_bound (eval_bound hg.two i) j

end Error

theorem blend_bound (hp : Face.Smooth p) (hx : Ev (x ≠ 0)) {u v : Hy Train}
    (hu : Train.Hard u) (hv : Train.Hard v) :
    ‖blend p x u v‖ ≲ₛ N ^ (0.001 : ℝ) := by
  simp only [blend_eq]
  vgrow [hp.run_bound hx hu hv, hp.run_bound hx hv hu]

variable {B : Hy Primitive}

omit [Freq] in
theorem probe_complex (N0 : ℝ) (d : Core) (B : Primitive) (x : V 4) (i : JetIx)
    (F G : Tensor) :
    injectVec ℂ (probeCubic N0 d B x (Pi.single i 1) F G) =
      braid (scaleG N0 d x) (Pi.single i 1)
        (injectVec ℂ (N0 • jetS N0 F x))
        (injectVec ℂ (N0 • jetS N0 G x))
        (injectVec ℂ (N0^2 • jetS N0 (B F G) x) + injectVec ℂ (N0^2 • jetS N0 (B G F) x)) := by
  have he : injectVec ℂ (Pi.single i 1) = Pi.single i 1 := by
    funext j
    change ((Pi.single i 1 : Jets ℝ) j : ℂ) = _
    simp only [Pi.single_apply]
    split <;> simp
  rw [probe_eq, injectVec_braid, he, mixJet_eq, jetS, jetS, jetS, jPhys_add, Jets.scale_add,
    smul_add, map_add]
  rfl

theorem probe_compare
    (hg : Freezes (scaleG N d x) (Jets.const (d.g x)))
    (hp : Face.Smooth p) (hB : Face.Approximates p (fun a b => B a b)) (hx : Ev (x ≠ 0))
    {F G : Hy Tensor} (hf : Input F) (hG : Input G)
    {u v : Hy Train} (hu : Train.Hard u) (hv : Train.Hard v)
    {E : Hy ℝ} (he : Ev (0 ≤ E))
    (hfu : Train.Models u x F E) (hgv : Train.Models v x G E)
    (hg0 : ‖N • jetS N G x‖ ≲ₛ 1) (i : JetIx) :
    Error (N ^ (-theta / 4) + N ^ (0.002 : ℝ) * E)
      (injectVec ℂ (probeCubic N d B x (Pi.single i 1) F G)) (totalHit d p x i u v) := by
  simp only [probe_complex, totalHit_eq]
  have hE : E ≲ₛ N ^ (-theta / 4) + N ^ (0.002 : ℝ) * E := by dgrow [he, freq_hints]
  refine Error.braid_bound hg (Error.mono hfu.center hE) (Error.mono hgv.center hE) ?_
    hu.jet hv.jet (by simpa only [norm_inject]) (blend_bound hp hx hu hv)
    (by dgrow [he, freq_hints]) i
  simp only [blend_eq]
  exact Error.add (hB hx hf hG hu hv he hfu hgv) (hB hx hG hf hv hu he hgv hfu)

/-! ## Pointwise cancellation -/

variable {Ω : Hy Type} [∀ [UIdx], Fintype Ω] {A μ : Family (Ω → Tensor)}

structure White (A : Family (Ω → Tensor)) (x : Hy (V 4)) : Prop where
  input {w : Family (Ω → ℝ)} : Test w → Input (combo A w)
  read {w : Family (Ω → ℝ)} : Test w → ‖N • jetS N (combo A w) x‖ ≲ₛ 1
  sample (i : JetIx) : Test (sample N A x i)

omit [Freq] in
theorem jetCombo (N0 : ℝ) {ι : Type} [Fintype ι] (A : ι → Tensor)
    (x : V 4) (v : ι → ℝ) :
    N0 • jetS N0 (combo A v) x = ∑ t, v t • (N0 • jetS N0 (A t) x) := by
  change readJet N0 x _ = _
  simp only [combo, map_sum, map_smul]
  rfl

/-- Express the paired model as a deterministic train. -/
theorem paired_train
    (hx : Ev (x ≠ 0)) (h : Aperture d s p x K)
    (hP : Pair A (benchmark d s)) (i : JetIx)
    {v : Hy Train} (hv : Train.Hard v) :
    ∃ u : Hy Train, Train.Hard u ∧
      Train.Models u x (combo A (sample N A x i)) (N ^ (-0.004 : ℝ)) ∧
      Error N⁻¹ (totalHit d p x i u v) (invoice d s p x i v) := by
  obtain ⟨u, hu, hr, he⟩ := h.exists_samples i hv
  refine ⟨u, hu, fun b hb => ?_, he⟩
  simp only [jetCombo]
  exact Error.trans (hP hx i hb) ((Error.symm (hr b hb)).mono (by fgrow [freq_hints]))

theorem cancellation
    (hx : Ev (x ≠ 0)) (h : Aperture d s p x K)
    (hg : Freezes (scaleG N d x) (Jets.const (d.g x)))
    (hp : Face.Smooth p) (hB : Face.Approximates p (fun a b => B a b))
    (hw : White A x)
    (hP : PlaneRule A μ (force d s p) (benchmark d s))
    {w : Family (Ω → ℝ)} (ht : Test w) :
    ‖N • combo (cubicOne d B A μ) w x‖ ≲ₛ N ^ (-theta / 4) := by
  obtain ⟨v, hv, hm, he⟩ := hP.unpaired hx ht
  have hi (i : JetIx) : Error (N ^ (-theta / 4))
      (injectVec ℂ (probeCubic N d B x (Pi.single i 1)
        (combo A (sample N A x i)) (combo A w))) (invoice d s p x i v) := by
    obtain ⟨u, hu, hm', he'⟩ := paired_train hx h hP.paired i hv
    have hc := probe_compare hg hp hB hx (hw.input (hw.sample i)) (hw.input ht) hu hv
      (Freq.huge.rpow_pos _ |>.mono fun h => h.le) hm' hm (hw.read ht) i
    exact (hc.mono (by dgrow [freq_hints])).trans (he'.mono (by dgrow [freq_hints]))
  have hc := ((Error.sum (s := Finset.univ) hi).trans
    (.of_eq (h.sum_invoice_eq hp hv))).trans
      ((Error.symm he).mono (by dgrow [freq_hints]))
  unfold Error at hc
  simp only [← map_sum, ← map_sub, norm_inject] at hc
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hc
  filter_upwards [Freq.huge.pos] with _ hN
  rw [probe_one _ _ _ hN.ne']

/-! ## Paying the input assumptions -/

open scoped ContDiff Matrix.Norms.Elementwise

open Set

private theorem freeze [Later] (hd : Background d) (hx : Ev (x ≠ 0))
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : Jets ℝ → G}
    (hq : ∀ g : Jets ℝ, g.Regular → ContDiffAt ℝ ∞ q g) :
    ‖q (scaleG N d x)‖ ≲ₛ 1 ∧ Error N⁻¹ (q (scaleG N d x)) (q (Jets.const (d.g x))) := by
  let f : Hy (ℝ → G) := fun t => q ((d.row x).g.scale t)
  have hj (t : Hy ℝ) (ht : Ev (t ∈ Icc (0:ℝ) 1)) : AllJetAt subpow 1 f t := by
    have hh := Halo.of_isCompact (k := 2) isCompact_Icc ht
    have hr := hd.row_halo hx
    let r (z : ℝ × RowArg) := q (z.2.g.scale z.1)
    have hqr := (hh.prod hr).allJetAt (f := r) (by
      rintro ⟨t,w⟩ ⟨-, hw : w.Admissible⟩
      have hs := (Jets.scale_contDiff (n := ∞)).comp_contDiffAt (t,w)
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)
      exact (hq _ (hw.regular.reg.scale t)).comp (t,w) hs)
    exact (((AllJetAt.id hh.bound).prodMk (.const hr.bound)).comp_left hqr).mono_budget sharp_le
  have h1 : Ev (N⁻¹ ∈ Icc (0:ℝ) 1) :=
    Freq.huge.one_lt.mono fun h =>
      ⟨inv_nonneg.mpr (zero_le_one.trans h.le), inv_le_one_of_one_le₀ h.le⟩
  refine ⟨(hj _ h1).val, ?_⟩
  obtain ⟨C,hc,hp,hu⟩ := subpow.uniform (fun t => t ∈ Icc (0:ℝ) 1)
    (fun t => ‖fderiv ℝ f t‖) (fun _ => 1) (fun t ht => (hj t ht).fderiv.val)
  have hdif : Ev (∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      (hj t ht 1).cd.mono fun h => h.differentiableAt (by simp)
  refine ⟨C,hc,hp,?_⟩
  filter_upwards [hu,hdif,h1] with _ hu hdif h1
  simp only [abs_norm,abs_one,mul_one] at hu ⊢
  have he : q (Jets.const (d.g x)) = f 0 := by
    unfold f
    rw [Jets.scale_zero, ← Core.row_g0]
  rw [he]
  change ‖f N⁻¹ - f 0‖ ≤ _
  simpa using (convex_Icc ..).norm_image_sub_le_of_norm_fderiv_le hdif hu
    (left_mem_Icc.mpr zero_le_one) h1

private theorem freezes [Later] (hd : Background d) (hx : Ev (x ≠ 0)) :
    Freezes (scaleG N d x) (Jets.const (d.g x)) := by
  obtain ⟨a,b⟩ := freeze hd hx (q := quad) (fun _ h => (quad_cd h).of_le le_top)
  obtain ⟨c,e⟩ := freeze hd hx (q := cubic) (fun _ h => (cubic_cd h).of_le le_top)
  exact ⟨a,c,b,e⟩

private theorem aperture [Wave.PolarBase] [Later] (h : Mill d s p) (hx : Ev (x ≠ 0)) :
    ∃ K : Hy (Set (V 3)), Aperture d s p x K := by
  obtain ⟨K,hK,hv,hs⟩ := h.rapid.box
  let L : Hy (Set (V 3)) := (fun ξ => (x,ξ)) ⁻¹' tsupport (Function.uncurry s)
  have hl : Ev (L ⊆ K) := (hs.and hx).mono fun h _ => h.1 x h.2 _
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hK,hl] with _ hK hl
    exact hK.of_isClosed_subset
      ((isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id)) hl
  · refine .trans (.of_le (.of_forall measureReal_nonneg) ?_) hv
    filter_upwards [hl,hK] with _ hl hK using measureReal_mono hl hK.measure_lt_top.ne
  · exact .of_forall fun ξ hξ =>
      image_eq_zero_of_notMem_tsupport (f := Function.uncurry s) (x := (x,ξ)) hξ
  · exact fun i _ hξ => h.rapid.pt_hard h.day hx (h.rapid.supp hx hξ) i
  · intro i
    unfold reads Function.uncurry
    exact h.rapid.glimmer h.day hx i
  · exact fun i _ ht => h.scatter_cont hx i ht

omit [Freq] in
private theorem dot_ball {ι : Type} [Fintype ι] (r : ι → ℝ) :
    ∃ v : ι → ℝ, Ball 1 (fun i => (v i : ℂ)) 1 ∧
      Ball 1 (fun i => (r i : ℂ)) (∑ i, v i * r i) := by
  let s := √(∑ i, r i ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : ∑ i, r i ^ 2 = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have h (x : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (hx : ∑ i, x i ^ 2 ≤ a ^ 2) :
      Ball 1 (fun i => (x i : ℂ)) a := by
    refine ⟨ha,fun t => le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) ?_⟩
    simpa using hx
  refine ⟨(fun i => s⁻¹ * r i), h _ _ zero_le_one ?_, ?_⟩
  · simp only [mul_pow, ← Finset.mul_sum, he]
    rw [← mul_pow]
    rcases eq_or_ne s 0 with h | h <;> simp [h]
  · simp only [mul_assoc, ← sq, ← Finset.mul_sum, he]
    have : s⁻¹ * s ^ 2 = s := by
      rcases eq_or_ne s 0 with h | h
      · simp [h]
      · rw [sq, inv_mul_cancel_left₀ h]
    rw [this]
    exact h r s hs he.le

private theorem from_test {r : Family (Ω → ℝ)} {C : Hy ℝ}
    (h : ∀ v : Family (Ω → ℝ), Test v → (∑ i, v i * r i) ≲ₛ C) :
    OBall subpow 1 (fun i => (r i : ℂ)) C := by
  have : Ev (∃ v : Ω → ℝ, Ball 1 (fun i => (v i : ℂ)) 1 ∧
      Ball 1 (fun i => (r i : ℂ)) (∑ i, v i * r i)) := .of_forall (dot_ball r)
  obtain ⟨v,hv⟩ := ev_exists'.mp this
  exact ⟨_,hv.right, h v (RBall.of_ball hv.left)⟩

private theorem whiten (hx : Ev (x ≠ 0))
    (hP : PlaneRule A μ (force d s p) (benchmark d s))
    (hi : ∀ v : Family (Ω → ℝ), Test v → Input (combo A v)) :
    White A x := by
  have hr (v : Family (Ω → ℝ)) (hv : Test v) :
      ‖N • jetS N (combo A v) x‖ ≲ₛ 1 := by
    obtain ⟨u,hu,hm,-⟩ := hP.unpaired hx hv
    simp only [← norm_inject]
    have ht := hm.center.trans (show N^(-0.004 : ℝ) ≲ₛ 1 by dgrow [freq_hints])
    vgrow! [ht,hu.jet]
  refine ⟨fun {v} => hi v, fun {v} => hr v, fun i => from_test ?_⟩
  intro v hv
  refine .trans (.of_abs_le ?_) (hr v hv)
  filter_upwards with _
  rw [abs_norm,jetCombo]
  simpa [sample, Finset.sum_apply] using
    norm_le_pi_norm (∑ t, v t • (N • jetS N (A t) x)) i

private theorem cubic_ball [Wave.PolarBase] [Later] (hx : Ev (x ≠ 0))
    (h : Mill d s p) (hB : Face.Approximates p (fun a b => B a b))
    (hP : PlaneRule A μ (force d s p) (benchmark d s))
    (hi : ∀ v : Family (Ω → ℝ), Test v → Input (combo A v)) (i : Hy SymIx) :
    OBall subpow 1 (fun t => (cubicOne d B A μ t x i : ℂ)) (Npow (-1 - theta / 8)) := by
  obtain ⟨K,hK⟩ := aperture h hx
  refine from_test fun v hv => ?_
  have hc := cancellation hx hK (freezes h.day hx) h.smooth hB (whiten hx hP hi) hP hv
  suffices ‖combo (cubicOne d B A μ) v x‖ ≲ₛ N ^ (-1 - theta / 8) from
    .trans (.of_abs_le (by
      filter_upwards with _
      rw [abs_norm]
      simpa [combo,Finset.sum_apply] using norm_le_pi_norm (combo (cubicOne d B A μ) v x) i)) this
  simp only [norm_smul] at hc
  dgrow [freq_hints,hc]

/-! ## Paying by masks -/

variable {P : Hy Type}

private theorem bundle_sum [∀ [UIdx], Nonempty Ω] (hn : Nat.cast (Fintype.card Ω) ≲[poly] 1)
    (h : ∀ i : Family Ω, CBundle True N (A i)) : CBundle True N (∑ i, A i) := by
  have hz : Ev (∀ i, A i 0 = 0) := Testable.ev_all fun i => (h i).at_zero
  refine CBundle.of_spot
    (hz.mono fun h => by simp only [Finset.sum_apply,h,Finset.sum_const_zero]) ?_
  intro j
  simp only [map_sum]
  replace hn : (Finset.univ (α := Ω)).card ≲[poly] 1 := by simpa using hn
  exact ⟨.hsum hn (fun i _ => ((h i).spot j).low),
    fun ht hp => .hsum hn (fun i _ => ((h i).spot j).packet ht hp)⟩

private def frame (j : ℤ) (t : ℝ) : Tensor →ₗ[ℝ] (V 3 → Ten ℂ) where
  toFun f y i := Cyl.spot j f (tx t y) i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Freq] in
private theorem frame_def (j : ℤ) (t : ℝ) (f : Tensor) :
    (fun y => Cyl.spot j (fun x i => (f x i : ℂ)) (tx t y)) = frame j t f := by
  funext y i
  change _ = (Cyl.spot j f (tx t y) i : ℂ)
  simp [Cyl.spot,Cyl.look_apply]

omit [Freq] in
private theorem expand (L : Ten ℝ →L[ℝ] ℂ) (v : Ten ℝ) :
    ∑ i, L (Pi.single i 1) * (v i : ℂ) = L v := by
  conv => rhs; rw [← Finset.univ_sum_single v,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← Complex.real_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem frame_slice {f : Hy Tensor} {C : Hy ℝ}
    (h : ∀ (j : Hy ℤ) (t : Hy ℝ), OBall subpow 1 (vanalyze (frame j t f)) C) :
    CSlice subpow f C := by
  intro j L t
  let g : Hy (SymIx → V 3 → ℂ) := fun i y => frame j t f y i
  have hv (i : SymIx) : OBall subpow 1 (analyze (g i)) C := by
    obtain ⟨r, hr, hr'⟩ := h j t
    exact ⟨r,hr.mono (fun hu => hu.reindex (f := fun k => (k,i))
      (fun _ _ => congrArg Prod.fst)),hr'⟩
  refine RBall.congr (RBall.sum (t := Finset.univ)
    (f := fun i => L (Pi.single i 1) • analyze (g i)) fun i _ => ?_) ?_
  · simpa only [one_mul] using (hv i).smul (a := L (Pi.single i 1)) (.const _)
  · filter_upwards with _
    simp only [← map_smul, ← map_sum]
    exact congrArg analyze (funext fun y => by
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact expand _ _)

variable [MaskTheory]

private theorem white_combo [∀ [UIdx], Nonempty Ω]
    {W : Family (P → Ω → Tensor)} (hn : Nat.cast (Fintype.card Ω) ≲[poly] 1)
    (h : MBill (mask false) true True N W (Npow (-2.5))) (r : Family P)
    (v : Family (Ω → ℝ)) (hv : Test v) : Input (combo (W r) v) := by
  refine ⟨bundle_sum hn (fun i => (h.bundle r i).const_smul ?_), frame_slice ?_⟩
  · have : |v i| ≲ₛ 1 := by simpa using RBall.coord hv i
    exact (Budget.Bound.of_abs_le (.of_forall (by intro; simp))).trans (this.mono subpow_le_poly)
  · intro j t
    have ht := Tariff.Cost.masked_test_real (h.cost j t) hn r v hv
    simp only [frame_def,mul_one] at ht
    simp only [combo,map_sum,map_smul,LinearMap.map_smul_of_tower]
    exact ht

omit [Freq] [MaskTheory] in
private theorem synth_hs {ι : Type} [Fintype ι] {f : ι → V 3 → Ten ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, Continuous (f i))
    (h : ∀ y a, Ball 1 (fun i => f i y a) r) :
    Ball 1 (fun i : ι × _ => vanalyze (f i.1) i.2) (√(Fintype.card SymIx) * r) := by
  let F : V 3 → (SymIx × ι) → ℂ := fun y i => f i.2 y i.1
  have hF : Continuous F := continuous_pi fun i => (continuous_apply i.1).comp (hc i.2)
  suffices Ball 1 (vanalyze F) (√(Fintype.card SymIx) * r) from
    this.reindex (f := fun i : ι × Λ 3 × SymIx => (i.2.1, i.2.2, i.1))
      (by rintro ⟨i,k,a⟩ ⟨j,l,b⟩; simp +contextual)
  rw [ball_vanalyze_iff (memLp_tvol hF _)]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_trans (integral_mono_of_nonneg (.of_forall (by intro; positivity))
    (integrable_const (Fintype.card SymIx * r^2)) ?_)
  · simp
  · apply Filter.Eventually.of_forall
    intro y
    dsimp only
    rw [Fintype.sum_prod_type, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ => ?_
    simpa using (h y a).bound Finset.univ

omit [MaskTheory] in
private theorem frame_hs [∀ [UIdx], Nonempty Ω] {C : Hy ℝ}
    (hB : ∀ i : Family Ω, CBundle False N (A i))
    (h : ∀ x : Hy (V 4), ∀ a : Hy SymIx,
      OBall subpow 1 (fun i => (A i x a : ℂ)) C)
    (j : Hy ℤ) (t : Hy ℝ) :
    OBall subpow 1 (fun i : Ω × _ => vanalyze (frame j t (A i.1)) i.2) C := by
  have hc : Ev (∀ i, Continuous (frame j t (A i))) :=
    Testable.ev_all fun i => (((hB i).low.spot j).reg.slice t).cont.mono fun h =>
      continuous_pi fun a => Complex.continuous_ofReal.comp ((continuous_apply a).comp h)
  have hf (y : Hy (V 3)) (a : Hy SymIx) :
      OBall subpow 1 (fun i => frame j t (A i) y a) C := by
    let w : Hy (V 4) := Cyl.wrap (tx t y)
    have := (h (Cyl.dy j w) a).rsmul (mask_bound Cyl.mask_spotIn w)
    simp only [one_mul] at this
    apply RBall.congr this
    filter_upwards with _
    funext i
    simp [w,frame,Cyl.spot,Cyl.look_apply]
  obtain ⟨c,hc',hn,hu⟩ := uniform_gauge (wg_evValid 1) (fun _ => True)
    (fun p : V 3 × SymIx => fun i => frame j t (A i) p.1 p.2) (fun _ => C)
    fun p _ => hf p.1 p.2
  exact ⟨_, filter_all _i => synth_hs (mul_nonneg ¡hn (abs_nonneg _)) ¡hc
    (fun y a => (¡hu) (y,a) trivial), .mul_left (.const _) (.mul_left hc' (.abs .rfl))⟩

omit [Freq] in
public theorem makeFirstTheory [Wave.PolarBase] : FirstTheory := by
  constructor
  intro _ _ d s p B P Ω _ _ _ A μ hd hs hp hB hn hw hP hc
  refine ⟨Freq.scale,Npow.tame _,fun k => hc k.1 k.2, fun j t => ?_⟩
  refine masked.cost_of_hs (Npow.tame _).nz fun r => ?_
  simp only [Function.uncurry,frame_def]
  refine frame_hs (hc r) (fun x a => ?_) j t
  by_cases hx : Ev (x = 0)
  · have hz : Ev (∀ i, cubicOne d B (A r) (μ r) i 0 = 0) :=
      Testable.ev_all fun i => (hc r i).at_zero
    apply RBall.congr RBall.zero
    filter_upwards [hz,hx] with _ hz hx
    funext i; simp [hx,hz]
  exact cubic_ball (ev_not.mpr hx) ⟨hd,hs,hp⟩ hB (hP r) (white_combo hn hw r) a

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Mass.makeFirstTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass
