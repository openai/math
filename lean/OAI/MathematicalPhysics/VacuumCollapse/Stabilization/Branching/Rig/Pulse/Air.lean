module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Quarter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.PlaneSolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# The inner model for phase theory

From profiles to radiating solutions to quadratic vacuum.

Free superpositions: the linearized reduced operator annihilates each
frequency by TT polarization, hence the wave. The solver's polarization
recovery applies.

The phase radiating hypotheses follow from polarization and decay;
double-null contraction of the TT slot gains the squared mismatch angle.

Snapshots solving through second order are vacuum through second order.
Bianchi each time gives a homogeneous elliptic equation for the gauge.
Decay gives vanishing by an elementary harmonic argument.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-!
## Flat wave and radiating estimates

-/

section
open scoped SmoothBranching.RealArith

/-! ## Free superpositions solve the flat reduced equation -/

section

open MeasureTheory

local notation "N" => V 3

def sinusoid (z : X) (ξ : N) : ℂ :=
  Complex.exp (Complex.I * (Profile.freq ξ ⬝ᵥ z : ℝ)) / rad ξ

def paired (p : Profile) (z : X) (ξ : N) : H :=
  (2:ℝ) • realSlot (sinusoid z ξ • p ξ)

variable {p : Profile} (hp : p.Good)
include hp

lemma annihilate (z : X) (ξ : N) :
    Λ 0 (Profile.freq ξ) *ᵥ paired p z ξ = 0 := by
  have e : Profile.freq ξ = rad ξ • wick (dir ξ) := by
    rw [Profile.freq,wick,← tx_smul,mul_one,smul_neg,rad_smul_dir]
  rw [e,Λ_smul,smul_mulVec]
  rcases eq_or_ne ξ 0 with rfl | h
  · simp
  rw [show Λ 0 (wick (dir ξ)) *ᵥ paired p z ξ = 0 from ?_,smul_zero]
  refine (Λ_kernel (rad_eq_one.mp (rad_dir h))).mpr ?_
  rw [paired,real_slot,sub_eq_add_neg]
  exact (((hp.re ξ).smul _).add (((hp.im ξ).smul _).neg)).smul _

variable [Profile.WaveTheory]

lemma paired_hessian (z : X) (i j : Ix) :
    let g := fun ξ => (Profile.freq ξ i * Profile.freq ξ j) • paired p z ξ
    Integrable g ∧ (∫ ξ, g ξ) = -pd i (pd j p.wave) z := by
  let a := fun ξ => Profile.freq ξ i * Profile.freq ξ j
  have hi : Integrable (fun ξ => (-(a ξ):ℝ) • sinusoid z ξ • p ξ) := by
    simp only [← smul_assoc]
    refine hp.integrable_weight ?_
    intro ξ h
    have c := Profile.continuous_freq
    have d := (c.dotProduct (continuous_const (y := z))).continuousAt (x := ξ)
    have x := (continuousAt_const (y := Complex.I)).mul d.ofReal
    exact ((((continuous_apply i).comp c).mul ((continuous_apply j).comp c)).neg.continuousAt).smul
      (x.cexp.div continuous_rad.continuousAt.ofReal
        (Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr h)))
  have g := realSlot.integrable_comp hi
  have e := hp.pds_wave [i,j] z
  have eq (ξ : N) :
      ((Complex.I * Profile.freq ξ i) * (Complex.I * Profile.freq ξ j) *
        Complex.exp (Complex.I * (Profile.freq ξ ⬝ᵥ z : ℝ)) / rad ξ) • p ξ =
      (-a ξ) • sinusoid z ξ • p ξ := by
    rw [← smul_assoc,Complex.real_smul,sinusoid]
    congr 1
    rw [show (Complex.I * (Profile.freq ξ i:ℂ)) * (Complex.I * Profile.freq ξ j) =
        Complex.I^2 * (a ξ:ℂ) by simp only [a,Complex.ofReal_mul]; ring,
        Complex.I_sq, Complex.ofReal_neg, neg_one_mul, mul_div_assoc]
  simp only [List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,eq] at e
  change pd i (pd j p.wave) z = _ • realSlot _ at e
  rw [← realSlot.integral_comp_comm hi] at e
  have t (ξ : N) : (Profile.freq ξ i * Profile.freq ξ j) • paired p z ξ =
      - (2:ℝ) • realSlot ((-a ξ) • sinusoid z ξ • p ξ) := by
    rw [map_smul,paired,neg_smul,neg_smul,smul_neg,neg_neg]
    exact smul_comm ..
  simp only [t,e,integral_smul]
  exact ⟨g.smul (-(2:ℝ)),neg_smul ..⟩

lemma wave_lin [Gravity.API] [CovarianceAPI] : Lin 1 p.wave = 0 := by
  funext z
  rw [lin_flatP ((hp.cd_wave.of_le (by decide)).contDiffAt),flatP]
  let g := fun i j ξ => flatCoeff i j *ᵥ ((Profile.freq ξ i * Profile.freq ξ j) • paired p z ξ)
  have hi i j : Integrable (g i j) :=
    (mulVecB (flatCoeff i j)).integrable_comp (paired_hessian hp z i j).1
  have e i j : flatCoeff i j *ᵥ pd i (pd j p.wave) z = -(∫ ξ, g i j ξ) := by
    change _ = -(∫ ξ, mulVecB (flatCoeff i j)
      ((Profile.freq ξ i * Profile.freq ξ j) • paired p z ξ))
    rw [ContinuousLinearMap.integral_comp_comm _ (paired_hessian hp z i j).1,
        (paired_hessian hp z i j).2,map_neg,neg_neg]
    rfl
  have hi' i : Integrable (fun ξ => ∑ j, g i j ξ) :=
    integrable_finsetSum _ (fun _ _ => hi ..)
  simp only [e,Finset.sum_neg_distrib,neg_neg,
    ← integral_finsetSum _ (fun _ _ => hi _ _),
    ← integral_finsetSum _ (fun _ _ => hi' _)]
  simp only [g,mulVec_smul,← smul_mulVec,← sum_mulVec,flatCoeff_symbol,annihilate hp,
    integral_zero,Pi.zero_apply]

end

/-! ## Free wave estimates -/

lemma Band.lin [Zoom] [Gravity.API] [CovarianceAPI] [Profile.WaveTheory]
    {p : Hy Profile} (hp : Band p) : Ev (Lin 1 (Profile.wave p) = 0) :=
  hp.good.mono fun h => wave_lin h

lemma Band.polar [Zoom] [Early] [Gravity.API] [Calibrated] [CovarianceAPI]
    [Profile.WaveTheory] [FourierTheory]
    {p : Hy Profile} (hp : Band p) (z : Hy X) (j : ℕ) :
    Polar (Pulse.flat z) 1 (1 / (R 1 z * d 1 z ^ j)) (Profile.wave p) z := by
  refine house_flat.polar (.of_forall (mem_univ _)) (FourierTheory.wave hp z j)
    fun _ _ y hy hd => ⟨?_,?_⟩
  · have nn (x : Hy X) : Ev (0 < d 1 x ^ j) :=
      (positive_d (.of_forall one_pos) x).mono fun p => pow_pos p _
    exact ((FourierTheory.wave hp y j).mono_budget hy.budget).mono
      (by ugrow [hy.radial,hd.pow j,nn z,nn y,sizes (.of_forall one_pos) z])
  · exact Seen.zero.congr (hp.lin.mono fun h => .of_forall (congrFun h))

/-- Bearing outside the free beam on either cone. -/
def Shade [Bench] (w : Hy ℝ) (z : Hy X) (a : Hy Plan) : Prop :=
  Ev (∃ h, OnCone h w z ∧ bearing h z ∉ (a.origin weak).sector (δ/8))

section

variable [Bench] [Brief] {a : Hy Plan} {L : ℝ} {w : Hy ℝ} {z : Hy X}

lemma Quiet.shade (h : Quiet w z a L) (hl : 0 ≤ L) : Shade w z a := by
  filter_upwards [Quiet.mono hl h,δ_tick.1] with i h d
  obtain ⟨e,c,m⟩ := h
  exact ⟨e,c,Plan.miss d.1 d.2 m⟩

omit [Brief] in
lemma shade_scale {c w' : Hy ℝ} (hc : Ev (0 < c)) (he : Ev (w' = c * w)) :
    Shade w' (c • z) a ↔ Shade w z a :=
  ev_iff.mp (by
    filter_upwards [hc,he] with i hc he
    simp only [he,onCone_smul hc,bearing_smul hc])

lemma shade_axis (hw : weak = false) {h : Hy Half}
    (hc : Ev (OnCone h w z))
    (hx : Ev (rad (bearing h z - axis) ≤ 0.0015)) :
    Shade w z a := by
  filter_upwards [hc,hx,δ_tick.1] with i hc hx d
  refine ⟨_,hc,?_⟩
  rw [hw]
  exact Plan.miss d.1 d.2
    (Plan.quiet_mono d.1 (by norm_num : (0:ℝ) ≤ 1) (Plan.side_quiet d.1 d.2 a hx))

end

structure Entry [Zoom] [Bench] (p : Hy Profile) (a : Hy Plan) : Prop where
  band : Band p
  support : Ev (Profile.Support p (a.origin weak).area)
  quarter : weak = false → Ev (Profile.Quarter p)

namespace Entry

variable [Zoom] [Bench] [Early] [Brief] [FourierTheory]
  {p : Hy Profile} {a : Hy Plan} (e : Entry p a)
include e

lemma dim {z : Hy X} (hs : Shade 1 z a) (j : ℕ) :
    Pulse.Reg (Pulse.flat z) 1 (1 / R 1 z ^ j) (Profile.wave p) z := by
  obtain ⟨h,hc⟩ := ev_exists.mp hs
  refine FourierTheory.wave_quiet e.band e.support
    (hc.mono fun g => g.1) ⟨δ/16, by ugrow [δ_tick,mac_subp], ?_⟩ j
  filter_upwards [hc,δ_pos] with i hc d
  refine ⟨by positivity,fun v hv _ => ?_⟩
  by_contra! l
  have m := Beam.area_subset_sector _ (show 0 < δ/16 by positivity) hv
  exact hc.2 (Beam.sector_of_near m (by rarith [l]))

lemma melody [Profile.WaveTheory] [Gravity.API] [Calibrated] [CovarianceAPI] :
    Melody a 0 1 (Profile.wave p) where
  note z :=
    ⟨(e.band.polar z 0).mono (by ugrow []),
      fun q => (e.dim (q.shade le_rfl) 1).mono (by ugrow []),False.elim⟩
  quarter w := (e.band.good.and (e.quarter w)).mono fun h => quarter_wave h.1 h.2

end Entry

/-! ## From polarization to phase hypothesis -/

lemma Thin.fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : Budget} {A : Hy ℝ} {f : Hy (X → E)} {z : Hy X}
    (hf : Thin β 1 A f z) :
    AllJetAt β A f z :=
  have h : Ev ((0:ℝ) < 1) := .of_forall one_pos
  roundAt_one.mp ((hf.small h).shrink (positive_d h z) (by ugrow [sizes h z]))

namespace Null
open scoped SmoothBranching.Rig.Pulse.PJ

open SmoothBranching.Rig.Profile

local notation "N" => V 3

def mismatch (n : N) (h : Half) (z : X) := rad (n - bearing h z)

lemma angle {n : N} (hn : rad n = 1) {z : X} {h : Half}
    (hc : OnCone h 1 z) :
    h.sign * ρ z * (mismatch n h z)^2 = 2*(U n z - s h z) := by
  have e : (h.sign * ρ z) • bearing h z = sp z :=
    (sp_tx ..).symm.trans (congrArg sp (put_s h z))
  have g := congrArg (dotProduct n) e
  rw [dotProduct_smul,smul_eq_mul] at g
  have u : U n z = z 0 - n ⬝ᵥ sp z := by
    unfold U
    conv_lhs => rw [← tx_sp z,tx_dot,neg_dotProduct,one_mul,← sub_eq_add_neg]
  rw [mismatch,rad_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (bearing h z) n,
      ← rad_sq,← rad_sq,hn,hc.unit,u,s,← g]
  ring

private lemma pos : Ev ((0:ℝ) < 1) := .of_forall one_pos

lemma radius (z : Hy X) :
    Ev (1 ≤ Phase.M z ∧ R 1 z ≤ Phase.M z ∧ Phase.M z ≤ 2 * R 1 z) :=
  .of_forall (by
    intro
    unfold Phase.M
    refine ⟨le_add_of_nonneg_right (rad_nonneg _), ?_,?_⟩
    · simpa only [abs_one] using R_le 1 z
    · have a := r_le_R 1 z
      rw [abs_one] at a
      rarith [a,rad_le_R 1 z])

lemma flux (n : Hy N) (z : Hy X) :
    (1 / (R 1 z)^2) ≲ Phase.flux n z ∧
    (U n z / ((R 1 z)^2 * d 1 z)) ≲ Phase.flux n z := by
  unfold Phase.flux
  have q : Ev (|Phase.Q z / R 1 z| ≤ d 1 z) :=
    .of_forall (by
      intro
      rw [Phase.Q,← rad_sq]
      exact right_le_soft 1 (Q z / R 1 z))
  ugrow [q,radius z,sizes pos z]

variable {n : Hy N} {h : Hy Half} {z : Hy X}
  (hc : Ev (OnCone h 1 z))

include hc

lemma narrow (hn : Ev (rad n = 1)) :
    (mismatch n h z + 1 / R 1 z)^2 / (R 1 z * d 1 z) ≲ Phase.flux n z := by
  ugrow [cone_sizes pos hc, (hn.and hc).mono (fun e => angle e.1 e.2),
    sign_size h, sizes pos z, flux n z]

variable {β : Budget}

lemma watch (n : Hy N) :
    AllJetAt β (mismatch n h z + 1 / R 1 z) (fun y => L n - L (bearing h y)) z := by
  have q := (reg_bearing β pos hc)
  have m : Ev (‖n - bearing h z‖ ≤ mismatch n h z) := .of_forall (norm_le_rad _)
  have v : AllJetAt β (mismatch n h z + 1 / R 1 z) (fun y => n - bearing h y) z := by
    intro k
    have g := (((q.fderiv pos).thin pos).fixed.neg k)
    refine (JetAt.of_hasFDerivAt (g.mono (by ugrow [m,sizes pos z]))
      (by ugrow [m,sizes pos z]) ?_).of_le (.of_forall (Nat.le_succ _))
    exact ((q.thin pos).diff pos).mono fun t => t.mono fun _ e => e.hasFDerivAt.const_sub n
  simp only [L,← tx_sub,sub_self]
  pjet [v]

omit hc in
def double (v : X) : H →L[ℝ] ℝ :=
  (dotProductB v).comp ((mulVecB.flip v).comp mat)

omit hc in
lemma bil_eq (v : X) (p : H) : double v p = v ⬝ᵥ mat p *ᵥ v := rfl

omit hc in
lemma tt_double {p : H} {w : N} (hp : TT w p) (v : X) :
    double v p = double (v - L w) p := by
  rw [bil_eq,bil_eq,show L w = ray w from rfl,mulVec_sub,hp.ray,sub_zero,
      sub_dotProduct,dotProduct_mulVec (ray w),← mulVec_transpose,
      (isSymm_mat _).eq,hp.ray,zero_dotProduct,sub_zero]

omit hc in
lemma bound_double {A B : Hy ℝ} {f : Hy Fabric} {v : Hy (X → X)}
    (hf : AllJetAt β A f z) (hv : AllJetAt β B v z) :
    AllJetAt β (A*B^2) (fun y => double (v y) (f y)) z := by
  simp only [bil_eq]
  pjet [hf.map mat,hv]

omit hc in
lemma null_pd {f : Hy Fabric} (hf : Polar β 1 (1 / R 1 z) f z)
    (hn : Ev (rad n = 1)) (i : Ix) :
    AllJetAt β (Phase.flux n z) (fun y => double (L n) (pd i f y)) z := by
  have v : AllJetAt β 1 (fun _ => L n) z := by
    unfold L
    refine .const ?_
    have h : Ev (‖tx 1 n‖ ≤ 1 + 1) :=
      hn.mono fun e => (norm_le_rad _).trans (by
        simpa [ρ,e] using rad_le' (tx 1 n))
    ugrow [h]
  have d := hf.thin.pd pos i
  rcases cone_cases 1 z with ⟨h,hc⟩ | off
  · have a := (bound_double ((hf.pd_off pos hc i).fixed) v).mono
      (by ugrow [flux n z] : _ ≲[β] Phase.flux n z)
    have b := (bound_double ((d.illuminate pos hc).fixed) (watch hc n)).mono
      (by ugrow [narrow hc hn] : _ ≲[β] Phase.flux n z)
    refine (a.add b).congr ?_
    refine hc.mono fun c => c.eventually.mono fun y k => ?_
    dsimp only [illuminated]
    rw [← tt_double (tt_TT (rad_eq_one.mp k.unit) _),
      ← map_add,sub_mulVec,one_mulVec,sub_add_cancel]
  · exact (bound_double d.fixed v).mono (by ugrow [off_sizes pos off, sizes pos z, flux n z])

omit hc in
lemma flux_jet {f : Hy Fabric} (hf : Polar β 1 (1 / R 1 z) f z)
    (hn : Ev (rad n = 1)) :
    AllJetAt β (Phase.flux n z) (fderiv ℝ (Phase.LL n f)) z := by
  refine roundAt_one.mp (Seen.of_clm_apply fun v => ?_)
  have g (i : Ix) : AllJetAt β (Phase.flux n z)
      (fun y => v i • double (L n) (pd i f y)) z := by
    pjet [null_pd hf hn i]
  refine roundAt_one.mpr ((AllJetAt.sum (s := Finset.univ) (fun i _ => g i)).congr ?_)
  refine (hf.thin.diff pos).mono fun d => d.mono fun y k => ?_
  change fderiv ℝ (double (L n) ∘ f) y v = ∑ i : Ix, _
  rw [((double _).hasFDerivAt.comp y k.hasFDerivAt).fderiv]
  conv_lhs => rw [show v = ∑ i : Ix, v i • Pi.single i 1 by
                      funext j; simp [Pi.single_apply]]
  rw [map_sum]
  simp only [map_smul]
  rfl

omit hc in
lemma toll [Zoom] [Early] (z : Hy X) : Pulse.flat z ≤ Phase.slack z := by
  have h : Huge 0 (b⁻¹ * Phase.M z) := b_huge.mono (by ugrow [radius z,b_pos])
  exact FlatCost.of_poly h (by ugrow [h.same_poly,radius z])

end Null

lemma Note.radiating [Zoom] [Bench] [Early] {p : Hy Plan} {L : ℝ} {f : Hy Fabric}
    (hf : Note p L 1 f) :
    Phase.Radiating f where
  size z := (((hf z).thin.fixed).mono_budget (Null.toll z)).mono
    (by ugrow [Null.radius z])
  null hn z := (Null.flux_jet ((hf z).polar.mono (by ugrow [])) hn).mono_budget (Null.toll z)

end

/-!
## Quadratic vacuum

-/

section

namespace Check
open SmoothBranching.Extensions

/-! ## Harmonic vanishing

Elementary local maximum argument; as for the transverse Laplacian
in RigM.Potential.Lab.Screen.
-/

def lap (F : X → ℝ) (x : X) : ℝ :=
  ∑ i : Ix, pd i (pd i F) x

lemma lap_max {F : X → ℝ} (hf : ContDiff ℝ 2 F)
    {x} (h : IsLocalMax F x) : lap F x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  let v : X := Pi.single i 1
  let c (t : ℝ) := x + t • v
  have hc t : HasDerivAt c v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  let g t := pd i F (c t)
  have d t : HasDerivAt (F ∘ c) (g t) t :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ (hc t)
  have z : c 0 = x := by simp [c]
  have d' : HasDerivAt g (pd i (pd i F) x) 0 := by
    rw [← z]
    exact ((hf.pd (m := 1) _ (by decide)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ (hc 0)
  have gz : g 0 = 0 := by dsimp only [g]; rw [z, pd, h.fderiv_eq_zero]; rfl
  by_contra! pos
  have tc : Tendsto c (𝓝 0) (𝓝 x) := z ▸ (hc 0).continuousAt
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (c t) ≤ F x ∧ 0 < slope g 0 t := by
    exact ((tc.eventually h).filter_mono nhdsWithin_le_nhds).and
      (((hasDerivAt_iff_tendsto_slope.mp d').mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds pos))
  obtain ⟨t, ht, b⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope (F ∘ c) g ht
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
  have bn := (b (right_mem_Ioc.mpr ht)).1
  have bp := (b (Ioo_subset_Ioc_self hr)).2
  rw [slope_def_field, gz, sub_zero, sub_zero, hr', Function.comp_apply,
    Function.comp_apply, z, sub_zero] at bp
  exact bp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bn) ht.le) hr.1.le)

variable {F G : X → ℝ}

lemma lap_sub (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G) (y) :
    lap (fun x => F x - G x) y = lap F y - lap G y := by
  rw [lap, lap, lap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pds_fun_sub (l := [i, i]) hf.contDiffAt hg.contDiffAt

lemma lap_sq (a : ℝ) (y) :
    lap (fun z => a * z 1 ^ 2) y = 2 * a := by
  have d (i : Ix) : pd i (fun z => a * z 1 ^ 2) =
      fun z => (if 1 = i then 2 * a else 0) * z 1 := by
    funext z
    rw [pd_const_mul]
    simp_rw [sq]
    rw [pd_fun_mul (differentiableAt_apply ..) (differentiableAt_apply ..), pd_proj]
    split <;> ring
  simp only [lap, d, pd_const_mul, pd_proj]
  simp

lemma weak_max (hf : ContDiff ℝ 2 F) (hl : ∀ x, lap F x = 0)
    (hd : Tendsto F (cocompact _) (𝓝 0)) (x) : F x ≤ 0 := by
  by_contra! pos
  obtain ⟨s, hs, b⟩ := mem_cocompact.mp (hd (gt_mem_nhds (half_pos pos)))
  have r {y} (h : F x / 2 ≤ F y) : y ∈ s := by
    by_contra he
    exact h.not_gt (b he)
  have hx := r (half_le_self pos.le)
  have c : Continuous (fun y : X => y 1 ^ 2) := by fun_prop
  have bnd := (hs.image c).bddAbove
  obtain ⟨m, hm⟩ := bnd
  obtain ⟨a, ha, e⟩ : ∃ a : ℝ, 0 < a ∧ a * m < F x / 2 := by
    have t : Tendsto (fun a => a * m) (𝓝[>] 0) (𝓝 0) := by
      have t₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using t₀.mul_const m
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (t.eventually (gt_mem_nhds (half_pos pos)))).exists
  have hc : ContDiff ℝ 2 (fun y : X => -a * y 1 ^ 2) := by fun_prop
  obtain ⟨y, hy, h⟩ := hs.exists_isMaxOn ⟨x, hx⟩ (hf.sub hc).continuous.continuousOn
  have p : F x / 2 < F y := by
    have g := h hx
    simp only [mem_ofPred_eq] at g
    have b : a * y 1 ^ 2 ≤ a * m := mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) ha.le
    linarith only [g, b, e, show 0 ≤ a * x 1 ^ 2 by positivity]
  have n := hf.continuous.continuousAt.eventually (le_mem_nhds p)
  have d := lap_max (hf.sub hc) (h.isLocalMax (show s ∈ 𝓝 y from mem_of_superset n fun _ => r))
  rw [lap_sub hf hc, hl, lap_sq] at d
  linarith only [d, ha]

lemma harmonic_zero (hf : ContDiff ℝ 2 F) (hl : ∀ x, lap F x = 0)
    (hd : Tendsto F (cocompact _) (𝓝 0)) : F = 0 := by
  funext x
  refine le_antisymm (weak_max hf hl hd x) (sub_nonpos.mp ?_)
  have h0 : ContDiff ℝ 2 (fun _ : X => (0:ℝ)) := contDiff_const
  refine weak_max (h0.sub hf) (fun x => ?_) ?_ x
  · rw [lap_sub h0 hf, hl]
    unfold lap pd; simp
  · simpa using hd.neg

/-! ## Flat gauge -/

def back : Fabric := fun _ => mink
def up : VField := fun _ => e₀

def div (f : Fabric) : VField :=
  fun x => dvg (WJ.j1 back x) (WJ.j1 f x)

def fixTerm (v : VField) : Fabric := rawZ back up v

def gaugeTerm (f : Fabric) : VField := rawC back up f

open SmoothBranching.WJ

lemma back_cd {n : ℕ∞ω} : ContDiff ℝ n back := contDiff_const

lemma back_j (x : X) : j2 back x = ((mink,0),0) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change pd i back x = 0
    unfold pd back; simp
  · change pd i (pd j back) x = 0
    unfold pd back; simp

lemma back_chr (x : X) (i a b : Ix) : chr (j1 back x) i (ix a b) = 0 := by
  rw [show j1 back x = (mink,0) from congrArg Prod.fst (back_j x)]
  simp [chr_ix]

lemma div_apply (f : Fabric) (x : X) (i : Ix) :
    div f x i = ∑ j, dualMat (pd j f x) j i := by
  simp [div,dvg_apply,back_chr]
  rfl

lemma fix_dual (v : VField) (x : X) (j i : Ix) :
    dualMat (fixTerm v x) j i =
      (-(2:ℝ)⁻¹) * (pd j v x i + pd i v x j) := by
  rw [fixTerm,rawZ,show B (back x) (up x) = W from B_mink,dualMat_W,mat_apply,killing_ix]
  simp only [back_chr,zero_mul,Finset.sum_const_zero]
  simp only [j1,grad]
  ring

lemma fix_cd {v : VField} {n : ℕ∞ω} (hv : ContDiff ℝ (n+1) v) :
    ContDiff ℝ n (fixTerm v) := by
  refine (mulVecB (B mink e₀)).contDiff.comp (contDiff_iff_contDiffAt.mpr (fun x =>
    killing_cd (j1_cd back_cd.contDiffAt le_rfl) (j1_cd hv.contDiffAt le_rfl) det_mink))

def read (i j : Ix) : H →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => dualMat p i j
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl
  }

def row (v : VField) (i : Ix) : X → ℝ := fun x => v x i

def trace (v : VField) : X → ℝ :=
  fun x => ∑ i, pd i (row v i) x

variable {v : VField}

lemma row_cd {n : ℕ∞ω} (hv : ContDiff ℝ n v) (i : Ix) : ContDiff ℝ n (row v i) :=
  contDiff_pi.mp hv i

lemma trace_cd (hv : ContDiff ℝ 3 v) : ContDiff ℝ 2 (trace v) :=
  ContDiff.sum fun i _ => (row_cd hv i).pd i (by decide)

lemma elliptic (hv : ContDiff ℝ 3 v) (hz : div (fixTerm v) = 0) (i : Ix) :
    lap (row v i) = -pd i (trace v) := by
  funext x
  have t j : (fun y => read j i (fixTerm v y)) = fun y =>
      (-2⁻¹) * (pd j (row v i) y + pd i (row v j) y) := by
    funext y
    unfold row
    rw [pd_apply (hv.differentiable (by decide) y), pd_apply (hv.differentiable (by decide) y)]
    exact fix_dual ..
  have z j k := ((row_cd hv j).pd k (m:=2) (by decide)).differentiable (by decide) x
  have d := (fix_cd (n:=2) hv).differentiable (by decide) x
  rw [Pi.neg_apply,eq_neg_iff_add_eq_zero,lap]
  unfold trace
  rw [pd_fun_sum (fun _ _ => z ..)]
  apply (mul_eq_zero_iff_left (by norm_num : -(2:ℝ)⁻¹ ≠ 0)).mp
  have g := div_apply (fixTerm v) x i
  rw [hz] at g
  rw [← Finset.sum_add_distrib,Finset.mul_sum, show (0:ℝ) = _ from g]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = read j i _
  have e : pd j (pd i (row v j)) x = pd i (pd j (row v j)) x :=
    pds_comm (l := [j]) (r := [i]) ((row_cd hv j).contDiffAt.of_le (by change (2:ℕ∞ω) ≤ _; decide))
  rw [← pd_clm_comp (read j i) d,t,pd_const_mul,pd_fun_add (z i j) (z j i),e]

lemma trace_identity (hv : ContDiff ℝ 3 v) (x : X) :
    lap (trace v) x = ∑ i, pd i (lap (row v i)) x := by
  have hr i j := (row_cd hv i).pd j (m := 2) (by decide)
  calc
    _ = ∑ j, ∑ i, pd j (pd j (pd i (row v i))) x :=
      Finset.sum_congr rfl fun j _ => pds_fun_sum (l := [j,j])
        (fun i _ => (hr i i).contDiffAt)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have d j := ((hr i j).pd j (m := 1) (by decide)).differentiable (by decide) x
      unfold lap
      rw [pd_fun_sum (fun j _ => d j)]
      exact Finset.sum_congr rfl fun j _ => pds_comm (l := [j,j]) (r := [i]) (row_cd hv i).contDiffAt

lemma lap_trace (hv : ContDiff ℝ 3 v) (hz : div (fixTerm v) = 0) (x : X) :
    lap (trace v) x = 0 := by
  have h := trace_identity hv x
  simp only [elliptic hv hz,pd_neg,Finset.sum_neg_distrib] at h
  exact eq_zero_of_neg_eq h.symm

lemma extinguish (hv : ContDiff ℝ 3 v)
    (hd : Tendsto v (cocompact X) (𝓝 0))
    (ht : Tendsto (trace v) (cocompact X) (𝓝 0))
    (hz : div (fixTerm v) = 0) : fixTerm v = 0 := by
  have zl := harmonic_zero (trace_cd hv) (lap_trace hv hz) ht
  have zv : v = 0 := by
    funext x i
    have g := elliptic hv hz i
    rw [zl] at g
    have h := harmonic_zero ((row_cd hv i).of_le (by decide)) (fun y => by rw [g]; simp [pd])
      (tendsto_pi_nhds.mp hd i)
    exact congrFun h x
  rw [zv]
  funext x
  have e : killing (j1 back x) (j1 (0 : VField) x) = 0 := by
    apply ten_ext; intro a b
    simp [killing_ix,j1,grad,pd]
  rw [fixTerm,rawZ,e,mulVec_zero,Pi.zero_apply]

def error (f : Fabric) : Fabric := fixTerm (gaugeTerm f)

/-- Sufficient conditions for the Bianchi argument. -/
structure Fading (f : Fabric) : Prop where
  cd : ContDiff ℝ 4 f
  stall : div (error f) = 0 → error f = 0

/-! ## Decay -/

lemma gauge_row (f : Fabric) (x : X) (i : Ix) :
    gaugeTerm f x i = ∑ j, read j i (pd j (binder back up f) x) := by
  rw [gaugeTerm,rawC,show A (back x) (up x) = 1 from A_mink, one_mulVec]
  exact div_apply (binder back up f) x i

lemma gauge_row_jet {β : Budget} {c : Hy ℝ} {f : Hy Fabric} {z : Hy X}
    (hf : AllJetAt β c f z) (i : Ix) :
    AllJetAt β c (row (gaugeTerm f) i) z := by
  have g : AllJetAt β c (binder back up f) z :=
    hf.map (mulVecB (B mink e₀))
  unfold row
  simp only [gauge_row]
  exact AllJetAt.sum (fun j _ => (g.pd j).map _)

section

variable [Zoom] [Early]

lemma decay {E : Type} [NormedAddCommGroup E] {f : Hy (X → E)}
    (h : ∀ z : Hy X, ‖f z‖ ≲[Pulse.flat z] 1 / R 1 z) :
    Ev (Tendsto f (cocompact X) (𝓝 0)) := by
  have g : Ev (∀ z, b⁻¹ ≤ ‖z‖ → ‖f z‖^2 * ‖z‖ ≤ 1) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    ugrow [hz,h z,reach 1 z,FlatCost.size z,b_pos]
  refine g.mono fun g => Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop b⁻¹),
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (1/ε^2))]
    with z hz h
  rw [dist_zero_right]
  by_contra! l
  have e := (div_lt_iff₀' (by positivity : 0 < ε^2)).mp h
  exact e.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le l 2)
    (norm_nonneg _)).trans (g z hz))

lemma fading [Bench] {p : Hy Plan} {L : ℝ} {f : Hy Fabric}
    (hf : Note p L 1 f) : Ev (Fading f) := by
  have g (z : Hy X) (i : Ix) : AllJetAt (Pulse.flat z) (1 / R 1 z)
      (row (gaugeTerm f) i) z :=
    gauge_row_jet ((hf z).thin.fixed.mono (by ugrow [])) i
  have v (z : Hy X) : AllJetAt (Pulse.flat z) (1 / R 1 z) (gaugeTerm f) z :=
    .pi (g z)
  have d (z : Hy X) : AllJetAt (Pulse.flat z) (1 / R 1 z) (trace (gaugeTerm f)) z :=
    .sum (fun i _ => (g z i).pd i)
  have a : Ev (ContDiff ℝ 3 (gaugeTerm f)) := by
    simp only [contDiff_iff_contDiffAt, ev_forall]; exact fun z => (v z 3).cd
  filter_upwards [hf.cd 4,a,decay (fun z => (v z).val),decay (fun z => (d z).val)]
    with i h a e k
  exact ⟨h,extinguish a e k⟩

end

/-! ## First order -/

lemma back_zero (x : X) : rawEin back x = 0 := by
  rw [rawEin,back_j]
  simpa [scaleJet2,scaleJet1] using ein_scale 0 0 ((mink,0),0)

lemma div_neg (f : Fabric) : div (-f) = -div f := by
  rw [← neg_one_smul ℝ f]
  funext x
  rw [div,Pulse.j1_smul,dvg_smul,neg_one_smul]
  rfl

lemma lin_decode (f : Fabric) (x : X) :
    W *ᵥ Lin 1 f x = rawLin back f x + error f x := by
  rw [Lin,dress_one,ground_one,Pulse.up_one,Pi.one_apply,decode_one,
    mulVec_mulVec,mul_inv_mat det_W,one_mulVec]
  rfl

lemma quad_decode (f : Fabric) (x : X) :
    W *ᵥ Quad 1 f x = rawQuad back f x := by
  rw [Quad,dress_one,ground_one,Pi.one_apply,decode_one,
    mulVec_mulVec,mul_inv_mat det_W,one_mulVec]
  rfl

variable {f g : Fabric}

lemma close (hf : Fading f) (h : g + error f = 0) (hz : div g = 0) :
    g = 0 := by
  have e : error f = -g := by rwa [eq_neg_iff_add_eq_zero,add_comm]
  have j : error f = 0 := hf.stall (by rw [e,div_neg,hz,neg_zero])
  rwa [j,add_zero] at h

lemma first [GeometryAPI] (hf : Fading f) (hz : Lin 1 f = 0) :
    rawLin back f = 0 := by
  refine close hf ?_ ?_
  · funext x
    rw [Pi.add_apply,← lin_decode,hz,Pi.zero_apply,mulVec_zero]
  · funext x
    have h := dvg_fderiv_ein (x := x) back_cd.contDiffAt
      (hf.cd.contDiffAt.of_le (by decide)) det_mink 0
    change div (rawLin back f) x + _ *ᵥ rawEin back x = 0 at h
    rwa [back_zero,mulVec_zero,add_zero] at h

/-! ## Second order -/

def paper (f g : Fabric) (a : ℝ) : Fabric :=
  back + a • (f + a • g)

def remainder (f g : Fabric) (a : ℝ) : Fabric := fun x =>
  rawLin back g x +
    Taylor.second (ein 0) (a,j2 back x,j2 f x + a • j2 g x)

lemma paper_zero (f g : Fabric) : paper f g 0 = back := by simp [paper]

lemma remainder_zero (f g : Fabric) :
    remainder f g 0 = rawLin back g + rawQuad back f := by
  funext x
  rw [remainder,zero_smul,add_zero,Taylor.second,ite_eq_left rfl]
  rfl

lemma paper_cd {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (a : ℝ) :
    ContDiff ℝ n (paper f g a) :=
  back_cd.add ((hf.add (hg.const_smul a)).const_smul a)

section

variable (hf : Fading f) (hg : Fading g)
include hf hg

lemma expansion (hz : rawLin back f = 0) (a : ℝ) :
    rawEin (paper f g a) = a^2 • remainder f g a := by
  funext x
  rcases eq_or_ne a 0 with rfl | h
  · simp [paper_zero,back_zero]
  have d := hf.cd.contDiffAt (x := x) |>.of_le (show (2:ℕ∞ω) ≤ 4 by decide)
  have k := hg.cd.contDiffAt (x := x) |>.of_le (show (2:ℕ∞ω) ≤ 4 by decide)
  rw [rawEin,paper,j2_line back_cd.contDiffAt _ _, j2_line d k,
    Pi.smul_apply,remainder,Taylor.second,ite_eq_right h, smul_add (a^2)]
  · dsimp only
    rw [smul_inv_smul₀ (pow_ne_zero _ h),map_add,map_smul]
    change _ = a^2 • rawLin back g x +
      (_ - rawEin back x - a • (rawLin back f x + a • rawLin back g x))
    rw [back_zero,hz,Pi.zero_apply,zero_add,smul_smul,← sq]
    abel
  · exact d.add (k.const_smul a)

lemma paper_tends (x : X) :
    TendsCAt 1 (𝓝 0) (paper f g) (paper f g 0) x :=
  back_cd.contDiffAt.tendsCAt.add ((tendsCAt_const tendsto_id).smul
    ((hf.cd.contDiffAt.of_le (by decide)).tendsCAt.add
      ((tendsCAt_const tendsto_id).smul (hg.cd.contDiffAt.of_le (by decide)).tendsCAt)))

lemma remainder_tends (x : X) :
    TendsCAt 1 (𝓝 0) (remainder f g) (remainder f g 0) x := by
  have e : ContDiffAt ℝ ∞ (ein 0) (j2 back x) :=
    ein_cd contDiffAt_const contDiffAt_id det_mink
  have j : ContDiffAt ℝ 1 (j2 back) x := j2_cd back_cd.contDiffAt le_rfl
  have k := j2_cd (x:=x) (m:=1) hf.cd.contDiffAt (by decide)
  have l := j2_cd (x:=x) (m:=1) hg.cd.contDiffAt (by decide)
  have d : ContDiffAt ℝ 1 (rawLin back g) x :=
    ((e.fderiv_right (by decide)).comp x j).clm_apply l
  have t : TendsCAt 1 (𝓝 (0:ℝ)) (fun a _ => a) (fun _ => 0) x :=
    tendsCAt_const tendsto_id
  exact d.tendsCAt.add ((t.prodMk (j.tendsCAt.prodMk
    (k.tendsCAt.add (t.smul l.tendsCAt)))).andThen
      ((Taylor.second_diag_cd e _).of_le (by decide)).tendsCAt)

omit hf hg in
lemma tend_j1 {r : ℝ → Fabric} {x : X} (hr : TendsCAt 1 (𝓝 0) r (r 0) x) :
    ContinuousAt (fun a => j1 (r a) x) 0 := by
  let l := 𝓝 (0:ℝ)
  have p : Tendsto (fun a => (a,x)) l (l ×ˢ 𝓝 x) := tendsto_id.prodMk tendsto_const_nhds
  unfold j1
  refine ContinuousAt.prodMk (hr.tendsto.comp p) ?_
  have d := hr.fderiv_right (m:=0) (by decide)
  refine continuousAt_pi.mpr fun i => ?_
  exact (d.clm_apply tendsCAt_fixed).tendsto.comp p

lemma paper_val (x : X) : Tendsto (fun a => paper f g a x) (𝓝 0) (𝓝 mink) := by
  have h := paper_tends hf hg x
  rw [paper_zero] at h
  exact h.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

omit hf hg in
lemma dvg_limit [GeometryAPI] {u v : ℝ → Fabric} {x : X}
    (du : TendsCAt 1 (𝓝 0) u (u 0) x) (dv : TendsCAt 1 (𝓝 0) v (v 0) x)
    (cu : ∀ a, ContDiff ℝ 3 (u a))
    (det : (mat (u 0 x)).det ≠ 0) (e : ∀ a, rawEin (u a) = a^2 • v a) :
    dvg (j1 (u 0) x) (j1 (v 0) x) = 0 := by
  let D : Jet1 H × Jet1 H → X := fun p => dvg p.1 p.2
  have c : ContinuousAt D (j1 (u 0) x,j1 (v 0) x) :=
    (dvg_cd (n:=1) (x := (j1 (u 0) x,j1 (v 0) x))
      contDiffAt_fst contDiffAt_snd det).continuousAt
  have cd := c.tendsto.comp ((tend_j1 du).tendsto.prodMk_nhds (tend_j1 dv).tendsto)
  refine tendsto_nhds_unique (cd.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (f := 𝓝[≠] (0:ℝ))).congr' ?_)
  have hd := eventually_det_ne (tend_j1 du).fst.tendsto det
  filter_upwards [self_mem_nhdsWithin,
    hd.filter_mono nhdsWithin_le_nhds] with a ha d
  have h := dvg_ein (cu a).contDiffAt d 0
  change dvg _ (j1 (rawEin (u a)) x) = 0 at h
  rw [e,Pulse.j1_smul,dvg_smul] at h
  exact ((smul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha)).symm

variable [GeometryAPI]

lemma remainder_div (hz : rawLin back f = 0) :
    div (remainder f g 0) = 0 := by
  funext x
  rw [div,← paper_zero f g]
  exact dvg_limit (paper_tends hf hg x) (remainder_tends hf hg x)
    (paper_cd (hf.cd.of_le (by decide)) (hg.cd.of_le (by decide)))
    (by rw [paper_zero]; exact det_mink) (expansion hf hg hz)

lemma second (hz : rawLin back f = 0) (he : Lin 1 g + Quad 1 f = 0) :
    remainder f g 0 = 0 := by
  refine close hg ?_ (remainder_div hf hg hz)
  rw [remainder_zero]
  funext x
  rw [Pi.add_apply,Pi.add_apply,add_right_comm,
    ← lin_decode, ← quad_decode,← mulVec_add,← Pi.add_apply,he,Pi.zero_apply,
    mulVec_zero]

end

variable [GeometryAPI] [CurvatureAPI]

lemma ricci_eq {x : X} (hf : ContDiffAt ℝ 2 f x) (h : (mat (f x)).det ≠ 0) :
    Coord.ricci (fun y => mat (f y)) x =
      (2⁻¹ : ℝ) • mat ((dewitt (f x))⁻¹ *ᵥ rawEin f x) := by
  rw [rawEin,ein_ricci hf h,mulVec_smul,mulVec_mulVec,
    inv_mul_mat (dewitt_det h),one_mulVec,map_smul,inv_smul_smul₀ (by norm_num),
    zero_smul,sub_zero,mat_ten]
  have e := (mat_isMetricAt hf h).isSymm_ricci
  exact (symmMat_of_isSymm e).symm

open Asymptotics

lemma ricci_little {u : ℝ → Fabric} {r : ℝ → Fabric} {x : X}
    (cu : ∀ a, ContDiff ℝ 2 (u a))
    (hu : Tendsto (fun a => u a x) (𝓝 0) (𝓝 mink))
    (ht : TendsCAt 1 (𝓝 0) r 0 x) (he : ∀ a, rawEin (u a) = a^2 • r a) :
    (fun a => Coord.ricci (fun y => mat (u a y)) x) =o[𝓝 0] (fun a => a^2) := by
  have c : ContinuousAt (fun p => (dewitt p)⁻¹) mink := by
    exact (dewitt_cd (n := 1) contDiffAt_id det_mink).continuousAt.matrix_inv
      (dewitt_det det_mink)
  have hr : Tendsto (fun a => r a x) (𝓝 0) (𝓝 0) :=
    ht.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  have m := (c.tendsto.comp hu).matrix_mulVec hr
  have t := ((mat.continuous.tendsto _).comp m).const_smul (2⁻¹ : ℝ)
  rw [mulVec_zero,map_zero,smul_zero] at t
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [(Metric.tendsto_nhds.mp t) ε hε, eventually_det_ne hu det_mink] with a l d
  rw [ricci_eq (cu a).contDiffAt d,he,Pi.smul_apply,mulVec_smul,map_smul,
    smul_comm ((2:ℝ)⁻¹) (a^2),norm_smul,mul_comm ε]
  rw [dist_zero_right] at l
  exact mul_le_mul_of_nonneg_left l.le (norm_nonneg _)

lemma vacuum {p : Profile} (hf : Fading p.wave) (hg : Fading g)
    (hl : Lin 1 p.wave = 0) (he : Lin 1 g + Quad 1 p.wave = 0) :
    Phase.Vacuum p g := by
  intro x
  have heq a : Phase.metric (Phase.quad p g a) =
      fun y => mat (paper p.wave g a y) := by
    funext y
    simp only [Phase.metric,Phase.quad,paper,smul_add,smul_smul,sq,Pi.add_apply,back]
  simp only [heq]
  have h := first hf hl
  have t := remainder_tends hf hg x
  rw [second hf hg h he] at t
  exact ricci_little (paper_cd (hf.cd.of_le (by decide)) (hg.cd.of_le (by decide)))
    (paper_val hf hg x) t (expansion hf hg h)

end Check

lemma phase_base [Zoom] [Bench] [Early] [GeometryAPI] [CurvatureAPI]
    {p : Hy Profile} {a : Hy Plan} {L : ℝ} {g : Hy Fabric}
    (hp : Band p) (hw : Note a 0 1 (Profile.wave p)) (hg : Note a L 1 g)
    (hl : Ev (Lin 1 (Profile.wave p) = 0))
    (he : Ev (Lin 1 g + Quad 1 (Profile.wave p) = 0)) :
    Phase.Base p g := by
  refine ⟨hp.good,?_,hw.radiating,hg.radiating⟩
  filter_upwards [Check.fading hw,Check.fading hg,hl,he] using fun _ => Check.vacuum

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
