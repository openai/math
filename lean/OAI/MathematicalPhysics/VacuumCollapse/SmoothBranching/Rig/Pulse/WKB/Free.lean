module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.AngularAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB.Angular
import Mathlib.Tactic.ScopedNS
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat pulse estimates

An application of the angular summation estimates to Cartesian
superpositions, including the free profile of Mk2.1.

The radial window `bandpass` may itself depend on the scale; `recover`
is the conversion from the two-window integral to the Cartesian one.
`shade` is the corresponding amplitude for a profile. We also use it
as data for the short WKB construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB

set_option autoImplicit false
noncomputable section

public section

section
open scoped PJ PlotJet Ultra.Grow

open Ultra EAlg Filter Set Topology MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed

local notation "Y" => V 3
local notation "Z" => V 4

variable {b : Budget}

/-! ## Window -/

def bandpass (L : ℝ) : Window ℝ where
  band := Icc (L⁻¹ / 2) (2 * L)
  wt a := Real.smoothTransition (2 * (a * L) - 1) * Real.smoothTransition (2 - a/L)

section
open Real.smoothTransition
variable {L a : ℝ}

private lemma bp_valid (h : 0 < L) : Valid (bandpass L) := by
  refine ⟨isCompact_Icc, fun a ha => ?_⟩
  by_cases l : L⁻¹ / 2 ≤ a
  · exact mul_eq_zero_of_right _ (zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ h).mpr (le_of_not_ge fun g => ha ⟨l,g⟩))))
  · refine mul_eq_zero_of_left (zero_of_nonpos ?_) _
    have g := not_le.mp l
    rw [← one_div, lt_div_iff₀ (by norm_num), lt_div_iff₀ h] at g
    linear_combination g.le

private lemma bp_one (h : 0 < L) (ha : a ∈ Icc L⁻¹ L) : (bandpass L).wt a = 1 := by
  change _ * _ = _
  have g := ha.1
  rw [← one_div, div_le_iff₀ h] at g
  have e : a/L ≤ 1 := (div_le_one h).mpr ha.2
  rw [one_of_one_le (by linarith only [g]), one_of_one_le (by linarith only [e]), mul_one]

private lemma bp_pos (h : 0 < L) (ha : a ∈ (bandpass L).band) : 0 < a :=
  lt_of_lt_of_le (by positivity) ha.1

private lemma bp_cont : Continuous (bandpass L).wt :=
  (Real.smoothTransition.continuous.comp (continuous_const.mul
    (continuous_id.mul continuous_const) |>.sub continuous_const)).mul
      (Real.smoothTransition.continuous.comp
        (continuous_const.sub (continuous_id.div_const _)))
end

lemma jet_transition (b : Budget) (x : Hy ℝ) :
    AllJetAt b 1 Real.smoothTransition x := by
  by_cases h : Ev (x ∈ Icc 0 1)
  · exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiffAt) h
  by_cases neg : Ev (x < 0)
  · refine .congr AllJetAt.zero (neg.mono fun g => ?_)
    exact (gt_mem_nhds g).mono fun _ e => Real.smoothTransition.zero_of_nonpos e.le
  have gt : Ev (1 < x) := by
    filter_upwards [ev_not.mpr h, ev_not.mpr neg] with _ h n
    exact lt_of_not_ge fun l => h ⟨not_lt.mp n,l⟩
  exact (AllJetAt.const (by ugrow [])).congr (gt.mono fun g =>
    (lt_mem_nhds g).mono fun _ e => Real.smoothTransition.one_of_one_le e.le)

lemma radial {L : Hy ℝ} (h : Ev (0 < L)) (he : L ≐[b] 1) :
    Radial b (bandpass L) := by
  have key {a : Hy ℝ} (ha : Ev (a ∈ (bandpass L).band)) : a ≐[b] 1 := by
    change Ev (L⁻¹ / 2 ≤ a ∧ a ≤ 2*L) at ha
    ugrow [h,he,ha]
  refine ⟨⟨h.mono fun p => bp_valid p,?_,fun ha => by ugrow [key ha],?_⟩,?_⟩
  · simp only [bandpass,Real.volume_real_Icc]
    apply Ultra.Budget.Bound.max
    · ugrow [h,he]
    · ugrow []
  · intro a ha
    dsimp only [bandpass]
    have x : AllJetAt b 1 (fun l => 2*(l*L)-1) a := by plotjet [key ha,he]
    have y : AllJetAt b 1 (fun l => 2-l/L) a := by plotjet [key ha,he]
    pjet [x.comp_left (jet_transition b _),y.comp_left (jet_transition b _)]
  · intro a ha
    exact ⟨key ha,(h.and ha).mono fun g => bp_pos g.1 g.2⟩

/-! ## Polar conversion -/

@[expose] def ray (j : Mode) : Y := j.1 • dir j.2

section
variable {l : ℝ} {n : Y}

lemma ray_rad (hl : 0 < l) (hn : n ≠ 0) : rad (ray (l,n)) = l := by
  simp [ray,rad_smul,abs_of_pos hl, rad_dir hn]

lemma ray_dir (hl : 0 < l) (hn : n ≠ 0) : dir (ray (l,n)) = dir n := by
  simp [ray,dir_smul hl,dir_eq (rad_dir hn)]

lemma ray_phase (hl : 0 < l) (hn : n ≠ 0) (z : Z) :
    Profile.freq (ray (l,n)) ⬝ᵥ z = l * planar z n := by
  rw [Profile.freq,ray_rad hl hn]
  nth_rw 1 [← tx_sp z]
  rw [tx_dot]
  simp [planar,ray,mul_add,sub_eq_add_neg]

lemma ray_cont (j : Mode) (hn : j.2 ≠ 0) : ContinuousAt ray j :=
  continuousAt_fst.smul ((differentiableAt_dir hn).continuousAt.comp continuousAt_snd)
end

lemma jet_ray {j : Hy Mode} (hl : j.1 ≲[b] 1) (hn : rad j.2 ≐ 1) :
    AllJetAt b 1 ray j := by
  obtain ⟨h,p⟩ := ann_bounds hn
  have x : AllJetAt b 1 (fun i => i) j := .id (by simp only [Prod.norm_def]; exact .max (by ugrow [hl]) (b.of_bound p))
  unfold ray
  pjet [x,jet_dir x.snd h (b.of_bound hn.2)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma recover [CompleteSpace E] {L : ℝ} {f : Y → E} {g : Mode → E} (h : 0 < L) (hf : Continuous f)
    (hb : ∀ ξ, f ξ ≠ 0 → rad ξ ∈ Icc L⁻¹ L)
    (hg : ∀ j, 0 < j.1 → j.2 ≠ 0 → g j = j.1 ^ 2 • f (ray j)) :
    synth (both (bandpass L)) g = ∫ ξ, f ξ := by
  have hc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_rad_le L) (fun ξ hξ => (hb ξ hξ).2)
  have fit : Fittable (both (bandpass L)) g := by
    refine (valid_both (bp_valid h)).fit fun j hj => ?_
    have hn := ring_ne hj.2
    have c : ContinuousAt g j :=
      ((continuousAt_fst.pow 2).smul (hf.continuousAt.comp (ray_cont _ hn))).congr <| by
        filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (bp_pos h hj.1)),
          continuousAt_snd.eventually (eventually_ne_nhds hn)] with i hi hi' using (hg i hi hi').symm
    exact ((bp_cont.continuousAt.comp continuousAt_fst).mul
      (button_cd.continuous.continuousAt.comp continuousAt_snd)).smul c
  rw [synth_both fit]
  refine radial_sum hf hc (fun l hl => (bp_valid h).2 l (fun hp => (bp_pos h hp).not_ge hl))
    (fun l hl n hn => ?_)
  rw [hg _ hl (ring_ne hn)]
  change _ • l^2 • f (ray (l,n)) = l^2 • f (ray (l,n))
  rcases eq_or_ne (f (ray (l,n))) 0 with e | e
  · rw [e,smul_zero,smul_zero]
  · rw [bp_one h ((ray_rad hl (ring_ne hn)) ▸ hb _ e), one_smul]

/-! ## Cartesian amplitude -/

section

private def lamp (f : Y → Z → E) (q : Z → Z) (p : Mode × Z) :=
  p.1.1 ^ 2 • f (ray p.1) (q p.2)

@[expose] def stripe (q : Z → Z) (p : Y × Z) := planar (q p.2) p.1

variable {f : Hy (Y → Z → E)} {r A : Hy ℝ} {z : Hy Z}

private lemma lamp_jet {m : Hy (Window ℝ)} (hm : Radial b m) {j : Hy Mode}
    (hj : Ev (j ∈ (both m).band)) (hf : Free.test b r A f z (ray j)) :
    AllJetAt b A (lamp f (disk (R r z) z).go) (j,0) := by
  obtain ⟨hl,hn⟩ := mem_both.mp hj
  unfold lamp
  change AllJetAt b A (fun p : Mode × Z => p.1.1 ^ 2 • f (ray p.1) (z + R r z • p.2)) _
  plotjet [(both_ok hm).bounded hj]
    via [hf,jet_ray (hm.freq hl).1.1 (mem_ring hn)]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private lemma lamp_eq {L : ℝ} (r : ℝ) {q : Z → Z} {f : Y → Z → E} (h : 0 < L)
    (hf : ∀ ξ, ContDiffAt ℝ 0 (fun p : Y × Z => f p.1 (q p.2)) (ξ,0))
    (hb : ∀ᶠ y in 𝓝 0, ∀ ξ, f ξ (q y) ≠ 0 → rad ξ ∈ Icc L⁻¹ L) :
    (fun y => Free.wave r f (q y)) =ᶠ[𝓝 0]
      glow (bandpass L) r (stripe q) (lamp f q) := by
  have c : ∀ᶠ y in 𝓝 0, ∀ ξ, rad ξ ≤ L →
      ContDiffAt ℝ 0 (fun p : Y × Z => f p.1 (q p.2)) (ξ,y) :=
    (isCompact_rad_le L).eventually_forall_of_forall_eventually fun ξ _ =>
      (continuousAt_snd.prodMk continuousAt_fst).eventually
        ((hf ξ).eventually (by simp))
  filter_upwards [hb,c] with y hb c
  symm
  refine recover h ?_ (fun ξ e => hb ξ ?_) ?_
  · have cf : Continuous (fun ξ => f ξ (q y)) := by
      rw [continuous_iff_continuousAt]
      intro ξ
      rcases le_or_gt (rad ξ) L with g|g
      · exact ((c ξ g).comp ξ (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
      · exact (continuousAt_const (y := 0)).congr
          ((continuous_rad.continuousAt.eventually (lt_mem_nhds g)).mono fun ξ g =>
            (not_ne_iff.mp (fun e => g.not_ge (hb ξ e).2)).symm)
    have g := (Profile.continuous_freq.dotProduct (continuous_const (y := q y))).div_const r
    exact (continuous_const.mul (Complex.continuous_ofReal.comp g)).cexp.smul cf
  · intro g
    exact e (by rw [g,smul_zero])
  · rintro ⟨l,n⟩ hl hn
    dsimp only [lamp,spiral,chirp,stripe]
    rw [ray_phase hl hn,div_mul_eq_mul_div,smul_comm]

lemma free_estimates (hr : Ev (0 < r)) (hf : Free.Symbol b r A f z) :
    Free.Estimates b r A f z := by
  obtain ⟨L,he,hb⟩ := hf.band
  have hm := radial (ev_and.mp hb).1 he
  let q : Hy (Z → Z) := fun [_] => (disk (R r z) z).go
  have hu : Carrier b r z q 0 (stripe q) :=
    planar_carrier hr (by ugrow []) (.of_forall (disk ..).center) (plot_disk hr b z)
  have ha : Level b (bandpass L) A (lamp f q) 0 :=
    fun _ hj => lamp_jet hm hj (hf.jet _)
  have eqn : Ev ((fun y => Free.wave r f (q y)) =ᶠ[𝓝 0]
      glow (bandpass L) r (stripe q) (lamp f q)) := by
    have c : Ev (∀ ξ, ContDiffAt ℝ 0 (fun p : Y × Z => f p.1 (q p.2)) (ξ,0)) := by
      simpa only [Nat.cast_zero] using ev_forall.mpr (fun ξ => (hf.jet ξ 0).cd)
    filter_upwards [hb,c,hu.center,(hu.plot 0).cd] with _ hb c e cq
    exact lamp_eq r hb.1 c (cq.continuousAt.eventually (e.symm ▸ hb.2))
  constructor
  · intro n
    let p : Hy (Z → Z) := fun [_] => (lens r 1 z).go
    have hp : Looks b r 1 z p 0 := looks_lens hr (by ugrow []) z
    obtain ⟨u,eu,hj,e⟩ := hp.disk_probe hr
    have bu : Carrier b r z p 0 (stripe p) :=
      planar_carrier hr hu.bounded hp.center (hp.full hr)
    have ba : Level b (bandpass L) A (fun s => lamp f q (s.1,u s.2)) 0 := by
      intro j g
      plotjet [(both_ok hm).bounded g] via [ha j g,hj] matching [eu]
    refine (glow_decay bu hm ba hp n).congr ?_
    filter_upwards [eqn,e,eu,(hj 0).cd] with _ eqn e eu c
    have c : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,eu] using c.continuousAt
    filter_upwards [e,c.eventually eqn] with y e eqn
    change p y = q (u y) at e
    change Free.wave r f (p y) = _
    simp only [glow,chirp,stripe,e]
    exact eqn
  · intro h hz hq n
    refine (leak_cone hu hm ha hz ?_ n).congr eqn
    intro j hj hd
    obtain ⟨hl,hn⟩ := mem_both.mp hj
    obtain ⟨s,p⟩ := hm.freq hl
    have er := (p.and hn).mono fun g => ray_rad g.1 (ring_ne g.2)
    have ed := (p.and hn).mono fun g =>
      congrArg (fun x => rad (x - bearing h z)) (ray_dir g.1 (ring_ne g.2))
    exact lamp_jet hm hj (hq (ray j) (by ugrow [er,s]) (by ugrow [ed,hd]))

end

/-! ## Profile -/

open Profile (re im)

@[expose] def realPart : Ten ℂ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨re,Profile.re_add⟩,Profile.re_smul⟩

lemma realPart_apply (a : Ten ℂ) : realPart a = re a := rfl

@[expose] def shade (p : Profile) (j : Mode) := (2 * j.1) • p (ray j)

lemma shade_TT {p : Profile} (hp : p.Good) (l : ℝ) (n : Y) (hl : 0 < l) (hn : n ≠ 0) :
    TT (dir n) (re (shade p (l,n))) ∧ TT (dir n) (im (shade p (l,n))) := by
  rw [← ray_dir hl hn,shade,Profile.re_smul,Profile.im_smul]
  exact ⟨(hp.re _).smul _,(hp.im _).smul _⟩

lemma shade_jet {p : Hy Profile} (hp : ∀ ξ : Hy Y, AllJetAt b 1 p ξ)
    {j : Hy Mode} (hl : j.1 ≲[b] 1) (hn : rad j.2 ≐ 1) :
    AllJetAt b 1 (shade p) j := by
  unfold shade
  plotjet [hl,(ann_bounds hn).2,jet_ray hl hn] via [hp (ray j)]

lemma wave_eq {L : ℝ} {p : Profile} (hp : p.Good) (h : 0 < L) (hb : p.Band L)
    (r : ℝ) (q : Z → Z) (x : Z) :
    Profile.wave p (r⁻¹ • q x) =
      re (glow (bandpass L) r (stripe q) (fun s => shade p s.1) x) := by
  rw [Profile.wave,← Profile.re_smul,← integral_smul]
  symm
  refine congrArg re (recover h ?_ ?_ ?_)
  · let f (ξ : Y) := Complex.exp (Complex.I * (Profile.freq ξ ⬝ᵥ r⁻¹ • q x : ℝ)) / rad ξ
    refine (hp.continuous_weight (w := f) ?_).const_smul (2 : ℝ)
    intro ξ hξ
    have d := Profile.continuous_freq.dotProduct (continuous_const (y := r⁻¹ • q x))
    exact (continuousAt_const.mul d.continuousAt.ofReal).cexp.div
      continuous_rad.continuousAt.ofReal (Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr hξ))
  · intro ξ e
    exact hb ξ (fun g => e (by rw [g,smul_zero,smul_zero]))
  · rintro ⟨l,n⟩ hl hn
    dsimp only [shade,spiral,chirp,stripe]
    rw [dotProduct_smul,ray_phase hl hn,ray_rad hl hn,smul_eq_mul,
      show r⁻¹ * (l * planar (q x) n) = l/r * planar (q x) n by ring]
    simp only [← Complex.coe_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    congr 1
    field_simp

section

variable [Zoom]

lemma shade_quiet {p : Hy Profile} {S : Hy (Set Y)} (hs : Ev (Profile.Support p S))
    {w : Hy Y} (hc : Clear S w) {j : Hy Mode} (hj : Ev (0 < j.1 ∧ j.2 ≠ 0))
    (hd : rad (dir j.2 - w) ≺[Zoom.subp] 1) :
    AllJetAt Zoom.subp 0 (shade p) j := by
  obtain ⟨δ,hδ,hs'⟩ := hc
  have e : Ev (rad (dir j.2 - w) < δ) := by ugrow [hd,hδ,(ev_and.mp hs').1]
  refine .congr AllJetAt.zero ?_
  filter_upwards [hs,hj,e,hs'] with _ hs hj e hc
  have c := (differentiableAt_dir hj.2).continuousAt.comp (x := j) continuousAt_snd
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hj.1),
    continuousAt_snd.eventually (eventually_ne_nhds hj.2),
    (continuous_rad.continuousAt.comp (c.sub continuousAt_const)).eventually
      (gt_mem_nhds e)] with i hi hn he
  have hu : dir i.2 ∉ S :=
    fun g => he.not_ge ((hc.2 _ g (rad_dir hn)).trans_eq (rad_sub_comm ..))
  have hv : p (ray i) = 0 := not_ne_iff.mp fun h => hu (ray_dir hi hn ▸ hs (ray i) h)
  rw [shade,hv,smul_zero]

open Zoom

private lemma slack [Early] (z : Hy Z) : subp ≤ flat z := by
  have hs := sizes (r := 1) (.of_forall zero_lt_one) z
  have h : Huge 0 (Zoom.b⁻¹ * R 1 z) := b_huge.mono <| by
    filter_upwards [b_pos,hs] with _ p hs
    exact le_mul_of_one_le_right (by positivity) (hs.2.1.trans hs.2.2)
  exact (h.le_subpow_iff (Budget.subpow_powers _ _)).mpr (by ugrow [b_tick,hs])

private lemma estimates [Early] {p : Hy Profile} (hp : Band p) (z : Hy Z) (n : ℕ) :
    Thin (flat z) 1 (1 / (R 1 z * d 1 z ^ n)) (Profile.wave p) z ∧
    ∀ {S : Hy (Set Y)}, Ev (Profile.Support p S) →
      ∀ {h : Hy Half}, Ev (OnCone h 1 z) → Clear S (bearing h z) →
      Reg (flat z) 1 (1 / (R 1 z ^ n)) (Profile.wave p) z := by
  obtain ⟨L,he,hb⟩ := hp.support
  have h := (ev_and.mp hb).1
  have pos := h.mono fun l => zero_lt_one.trans_le l
  have hm : Radial subp (bandpass L) := radial pos (by ugrow [he,h])
  let a : Hy (Mode × Z → Ten ℂ) := fun [_] s => shade p s.1
  have ha : Level subp (bandpass L) 1 a 0 := by
    intro j hj
    obtain ⟨hl,hn⟩ := mem_both.mp hj
    unfold a
    plotjet [(both_ok hm).bounded hj]
      via [shade_jet hp.jet (hm.freq hl).1.1 (mem_ring hn)]
  have finish {q : Hy (Z → Z)} {A B : Hy ℝ}
      (g : AllJetAt subp A (glow (bandpass L) 1 (stripe q) a) 0)
      (e : Ev (A = B)) : AllJetAt (flat z) B (fun x => Profile.wave p (q x)) 0 := by
    have c := g.clm_comp (L := realPart) (.const _)
    refine ((c.mono (by ugrow [e])).mono_budget (slack z)).congr ?_
    filter_upwards [hp.good,pos,hb] with _ hg hp hb
    exact .of_forall fun x => by simpa [realPart_apply] using wave_eq hg hp hb.2 1 q x
  have hp' : Ev (0 < (1 : ℝ)) := .of_forall zero_lt_one
  constructor
  · have hl := looks_lens hp' (.refl (b := subp) 1) z
    exact finish (glow_decay (planar_carrier hp' (by ugrow []) hl.center (hl.full hp')) hm ha hl n)
      (.of_forall (by simp [mul_comm]))
  · intro S hs h hz hc
    refine finish (leak_cone (planar_carrier (z := z) hp' (by ugrow []) (.of_forall (disk ..).center)
      (plot_disk hp' subp z)) hm ha hz ?_ n) (.of_forall (by simp))
    intro j hj hd
    obtain ⟨hl,hn⟩ := mem_both.mp hj
    unfold a
    plotjet [(both_ok hm).bounded hj] via [shade_quiet hs hc
      ((hm.freq hl).2.and (hn.mono fun g => ring_ne g)) hd]

end

lemma angularTheory : AngularTheory where
  free := free_estimates
  wave hp z n := (estimates hp z n).1
  wave_quiet := by
    intro _ _ p hp S hs h z hz hc n
    exact (estimates hp z n).2 hs hz hc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Pulse.WKB.angularTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB
