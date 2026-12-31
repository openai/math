module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot.Epilogue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot

/-!
# Forming a focus packet

In the halo of a focus we package the conormal estimates after saturation,
including wave transport and the two-sided leading wave.

Ends with the assembly provider for `Shop.Builder` of the interior API.
See Hl, cf. [V] K.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Reef Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Reef.Cove hiding diamond
open SmoothBranching.Stab.Laser.Focus SmoothBranching.Stab.Laser.Focus.Profiles
open scoped Quick
attribute [local instance] staff

abbrev context (c : Spot) := c.k.context c.i
abbrev len (c : Spot) (z : Hy (V 4)) : Hy ℝ := c.freq.K⁻¹ + rz z
abbrev ratio (c : Spot) (z : Hy (V 4)) : Hy ℝ := ratios c.freq.K z

variable {c : Spot} {z : Hy (V 4)}

/-! ## Chart magnification -/

lemma len_est (c : Spot) (z : Hy (V 4)) : c.len z ≐[c.cost] rho c.a z := by
  have e : Ev (0 < rho c.a z ∧ rho c.a z ≤ c.len z ∧ c.len z ≤ 2 * rho c.a z) := by
    filter_upwards [c.freq.a_pow,c.pier.a_ok] with _ h b
    unfold len
    rw [← h]
    exact ⟨rho_pos b.1 _,by rw [add_comm]; exact rho_upper _ _,
      by linarith [rz_le_rho c.a z, le_rho c.a z]⟩
  have p := e.mono fun i ↦ i.1.le
  refine ⟨(.of_le (e.mono fun i ↦ i.1.le.trans i.2.1)
    (e.mono fun i ↦ i.2.2) : c.len z ≲[c.cost] 2 * rho c.a z).trans (by ugrow []),
    .of_le p (e.mono fun i ↦ i.2.1)⟩

lemma ratio_est (c : Spot) (z : Hy (V 4)) :
    c.ratio z ≐[c.cost] c.a^4 / rho c.a z := by
  have h : c.ratio z ≐[c.cost] c.a^4 / c.len z := by
    have e : Ev (c.ratio z = c.a^4 / c.len z) := c.freq.a_pow.mono fun i ↦ by
      unfold ratio ratios
      rw [i,mul_inv,div_eq_mul_inv]; rfl
    exact ⟨.of_ev_eq e,.of_ev_eq (e.mono Eq.symm)⟩
  ugrow [h,c.len_est z]

def center (c : Spot) (z : Hy (V 4)) : Hy (V 4 → V 4) :=
  fun y ↦ Polar.base c.a z + sh (c.len z / rho c.a z) y

lemma centered (c : Spot) (z : Hy (V 4)) :
    Center c.cost (c.center z) 0 :=
  (Center.const (c:=Polar.base c.a z)).add (.of_jet
    ((JAt.const (c:=c.len z / rho c.a z) (by ugrow [c.len_est z])).sh1
      (.id (.const _))))

lemma center_at (c : Spot) (z : Hy (V 4)) :
    Ev (Polar.base c.a z = c.center z 0) :=
  .of_forall (by intro; simp [center,sh])

lemma zoom_eq (c : Spot) (z : Hy (V 4)) :
    Ev (∀ y, zoom 1 (c.len z) z y = sh (rho c.a z) (c.center z y)) := by
  filter_upwards [c.pier.a_ok] with _ h y
  change bOK c.a c.a at h
  rw [zoom,center,one_mul,sh_add,sh_base h.1,sh_sh,mul_div_cancel₀ _ (rho_pos h.1 z).ne']
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma magnify {f : Hy (X → E)} {b : Hy ℝ}
    (h : c.pier.Con z b (f ∘ c.chart)) :
    Conorm c.freq c.context z b f := by
  apply ((c.centered z).run (h.congr_point (c.center_at z))).congr
  exact (c.zoom_eq z).mono fun i ↦ .of_forall fun y ↦ congrArg (f ∘ c.chart) (i y)

lemma magnify_wave {f : Hy (X × ℝ → E)} {b : Hy ℝ}
    (h : ∀ θ : Hy ℝ,
      c.pier.Angle z θ b (fun y ↦ f (c.chart y.1,y.2))) :
    ConormWF c.freq c.context z b f := by
  intro θ
  have w := Center.self (x:=((0:X),θ)) (β:=c.cost)
  apply (((w.fst.comp (c.centered z)).pair w.snd).run ((h θ).congr_point
    ((c.center_at z).mono fun i ↦ Prod.ext i rfl))).congr
  exact (c.zoom_eq z).mono fun i ↦ .of_forall fun y ↦
    congrArg f (Prod.ext (congrArg c.chart (i y.1)) rfl)

structure Macro (c : Spot) (z : Hy X) : Prop where
  core : c.Core
  halo : Halo z

structure OuterSite (c : Spot) (z : Hy X) : Prop extends Macro c z where
  exterior : Exterior c.freq z

lemma Macro.dia (g : c.Macro z) : Ev (Polar.diamond c.low z) :=
  g.halo.ev (diamond.eventually (by simpa [Polar.diamond,rz] using g.core.low.shell.pos))

lemma Macro.left (g : c.Macro z) :
    Ev (c.loc ∘ c.chart =ᶠ[𝓝 z] id) :=
  g.dia.mono fun i ↦ i.eventually.mono fun _ j ↦ g.core.low.left j

namespace OuterSite

variable (g : c.OuterSite z)
include g

lemma wide : Ev (8 * c.a^4 < rz z) := by
  have n : Ev (8 < Real.log c.freq.K) := by
    ugrow [c.freq.huge.log.one_strict,c.freq.log_pos]
  filter_upwards [g.exterior,n,c.freq.a_pow,c.freq.K_pos] with _ h n e k
  rw [e,← div_eq_mul_inv, div_lt_iff₀ k,mul_comm]
  exact n.trans h

lemma punctured : Ev (punct c.low z) :=
  g.dia.and (g.wide.mono fun i ↦ lt_of_le_of_lt (by positivity) i)

lemma flat : Ev (frac c.a z ≤ 1/4) := by
  filter_upwards [g.wide] with _ h
  rw [frac,div_le_iff₀]
  · linarith [rz_le_rho c.a z,rz_nonneg z]
  · exact lt_of_lt_of_le (lt_of_le_of_lt (by positivity) h) (rz_le_rho ..)

lemma width : rho c.a z ≲[c.cost] rz z := by
  have h : rho c.a z ≲[c.cost] 2 * rz z := .of_le
    (.of_forall ((rz_nonneg z).trans (rz_le_rho _ _)))
    (g.wide.mono fun i ↦ by linarith [rho_upper c.a z,rz_nonneg z])
  ugrow [h]

lemma from_axis {f : Hy (V 4 → E)} (h : Axis c.cost c.low f) :
    c.pier.Con z 1 f := by
  have pos : Ev (0 < rho c.a z) := c.freq.a_pos.mono fun i ↦ rho_pos i.ne' _
  refine h.eval (s:=rho c.a z) (z:=Polar.base c.a z) ?_ pos ?_
  · filter_upwards [pos,g.wide,g.dia,c.freq.a_pos] with _ p w d a
    refine ⟨p.le, ?_,by rwa [sh_base a.ne']⟩
    rw [ann,max_eq_left (rz_nonneg _),Polar.base,rz_sh (by positivity),
      inv_mul_eq_div,lt_div_iff₀ p,div_lt_iff₀ p]
    constructor
    · linarith [rho_upper c.a z,rz_nonneg z]
    · linarith [rz_le_rho c.a z]
  have n : Near (𝓝 0) (rho c.a z) := by
    simpa [rz] using! (c.pier.a_near.prodMk g.halo).map_nhds continuous_rho.continuousAt
  have j : Real.log (rho c.a z) ≲[c.cost] 4 * Real.log c.a := by
    apply Budget.Bound.of_abs_le
    filter_upwards [n.ev (ge_mem_nhds zero_lt_one),pos,c.freq.a_pos] with _ e p a
    have j := Real.log_le_log (by positivity) (le_rho c.a z)
    norm_num [Real.log_pow] at j
    rw [abs_of_nonpos (Real.log_nonpos p.le e)]
    exact (neg_le_neg j).trans (neg_le_abs _)
  have k : Real.log c.a ≲[c.cost] 1 := c.pier.log_a
  ugrow [j,k]

lemma adj_flat {y : Hy X} (e : c.Adj z y) :
    Ev (frac c.a y ≤ 1/2) := by
  have i : Ev (c.a^8 ≤ c.a^4) :=
    ((c.pier.a_near.pow 4).ev (ge_mem_nhds (by norm_num : (0:ℝ)^4 < 1))).mono fun j ↦
      (by rw [show 8=4+4 from rfl,pow_add]
          exact mul_le_of_le_one_left (by positivity) j)
  filter_upwards [i,g.wide,e,c.freq.a_pos] with _ i w e a
  have d : rz z - rz y ≤ 2 * c.a^4 := calc
    _ ≤ rad (sp (z-y)) := rad_sub_rad_le (sp z) (sp y)
    _ ≤ _ := (rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) ((norm_sp_le _).trans
      (by rw [← dist_eq_norm,dist_comm]; exact e.trans i)) (norm_nonneg _) (by norm_num))
  change 0 < c.a at a
  rw [frac,div_le_iff₀ (rho_pos a.ne' _)]
  linarith [rz_le_rho c.a y,pow_nonneg a.le 4]

lemma ratio_poly : 1 ≲[c.freq.poly] c.ratio z := by
  have h : rho c.a z ≐[c.freq.poly] 1 := c.pier.paid g.dia
  ugrow [h,(c.ratio_est z).2.mono c.freq.sub_le,c.freq.a_poly]

lemma len_small : c.len z ≲[c.cost] 1 := by
  have h : rho c.a z ≲[c.cost] rz z := g.width
  have e : Ev (rz z ≤ 1) := (g.halo.map_nhds continuous_rz.continuousAt).ev
    (ge_mem_nhds (by simp [rz]))
  exact (c.len_est z).1.trans (h.trans (.of_le (.of_forall (rz_nonneg _)) e))

end OuterSite

lemma Macro.seat (g : c.Macro z) : c.pier.Seat c.low z :=
  ⟨g.core.low.hall,g.dia⟩

variable {u : Hy State}

lemma Photo.eik_tame (p : c.Photo u) (g : c.Macro z) (i : Half) :
    TameAt c.freq.poly (c.cove.eik c.a u i) z :=
  ((g.seat.hall.chart_jet g.dia).mono_budget (Budget.base_le _)).comp_left
    (p.symbol g.seat (sliceFixed ((g.seat.still p.mild).branch i)))

lemma Photo.eik (p : c.Photo u) (g : c.OuterSite z) (i : Half) :
    Conorm c.freq c.context z (c.a^2 * c.ratio z)
      (c.symbol u (c.cove.branch c.a u i)) := by
  have r : Far.FadesAt c.freq (c.cove.eik c.a u i) z := by
    refine fades fun y e ↦ ?_
    have m : c.Macro y := ⟨g.core,e.near g.halo⟩
    exact ⟨(p.eik_tame m i).jet,p.exact.eik i _ m.dia (g.adj_flat e)⟩
  have h : SmoothJetAt c.cost (c.a^2 * c.ratio z) (c.cove.eik c.a u i) z := by
    refine ⟨fun n ↦ ⟨(r n).1,?_⟩,(p.eik_tame g.toMacro i).sm_if⟩
    have b : jnorm n (c.cove.eik c.a u i) z ≺[c.freq.poly] c.a^2 * c.ratio z := by
      ugrow [(r n).2,c.freq.a_poly,g.ratio_poly]
    exact c.cost.of_bound b.strict.bound
  have k : Center c.cost (zoom 1 (c.len z) z) 0 := by
    unfold zoom; simp only [one_mul]
    exact Center.const.add (.of_jet
      ((JAt.const (c:=c.len z) (by ugrow [g.len_small])).sh1 (.id (.const _))))
  exact k.run (h.congr_point (.of_forall (by intro; simp [zoom])))

/-! ## Collinear condition -/

section

open EAlg.Reduced

variable [ReducedAPI]

lemma circular_rhs {u : Ten ℝ} {ζ : V 4} {A : Ten ℂ} (hu : Good u)
    (hp : quadChar (body u) ζ = 0) (p : Param) (h : circular u ζ A) (θ : ℝ) :
    qform.q (p,u) (modGrad ζ (carrier 1 A θ)) (modGrad ζ (carrier 1 A θ)) =
    (-intensity u ((-Complex.I) • A) ((-Complex.I) • A) / 2) • Reduced.emit u ζ := by
  let v : Fast (Ten ℝ) :=
    (((carrier 1 ((-Complex.I) • A) θ,0),0),(carrier 1 A θ,0),0)
  have j : v.2.1.1 = deriv (carrier 1 ((-Complex.I) • A)) θ := by
    rw [deriv_carrier,smul_smul]
    simp; rfl
  rw [← fastQuad_circular hu hp p v (h.smul _) θ rfl j, QForm.fastQuad_eq,
    QForm.fastBil_apply, show v.2.2 = 0 from rfl, smul_zero, sub_zero]

lemma collinear {ζ : V 4} {A : Ten ℂ} {v : Ten ℝ × Ten ℝ} {x : V 4}
    (hu : Good (c.k.base x)) (hp : quadChar (body (c.k.base x)) ζ = 0)
    (h : circular (c.k.base x) ζ A) (r : wavelet v = carrier 1 A) :
    c.context.Collinear x ζ v := by
  unfold Context.Collinear
  rw [r]; dsimp only
  intro θ
  constructor
  · change symb (fderiv ℝ (psym ∘ Prod.snd) (c.k.param x,c.k.base x)
      (0,carrier 1 A θ)) ζ = 0
    rw [((psym_diff hu).hasFDerivAt.comp (f:=Prod.snd)
      (c.k.param x,c.k.base x) hasFDerivAt_snd).fderiv, symb_eq]
    exact fderiv_psym_lorenz hu hp (lor_carrier h.1 θ)
  · exact (circular_rhs hu hp (c.k.param x) h θ).trans
      (circular_rhs hu hp (c.k.param x) h 0).symm

end

open scoped Real

def pair (f : ℝ → Ten ℝ) : Ten ℝ × Ten ℝ := (f 0, f (π/2))

lemma pair_carrier (A : Ten ℂ) :
    wavelet (pair (carrier 1 A)) = carrier 1 A := by
  funext θ i
  have o (t : ℝ) : oscK 1 t = ↑(Real.cos t) + ↑(Real.sin t) * Complex.I := by
    simp only [oscK, Int.cast_one,mul_one]
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp [wavelet,pair,carrier,o,-Complex.ofReal_sin,-Complex.ofReal_cos]
  ring

lemma first_eq {f : ℝ → Ten ℝ} (h : Musical 1 1 f) (θ : ℝ) :
    carrier 1 (harmon 1 f) θ = f θ := by
  simpa [show Finset.Ioc (0:ℤ) 1 = {1} by decide] using h.trig.sum_carrier h.mean θ

lemma radius_pair {f : ℝ → Ten ℝ} (h : Musical 1 1 f) (r : ℝ) :
    wavelet (pair (r • f)) = carrier 1 (r • harmon 1 f) := by
  rw [← pair_carrier]
  exact congrArg (wavelet ∘ pair) (funext fun θ ↦ by rw [carrier_smul,first_eq h]; rfl)

/-! ## Transported waves -/

def crest (c : Spot) (i : Half) (A : DomeAmp) (z : V 4) : Ten ℝ × Ten ℝ :=
  pair fun θ ↦ rz z • c.cove.flash i A (z,θ)

def beam (c : Spot) (i : Half) (A : DomeAmp) : V 4 → Ten ℝ × Ten ℝ :=
  c.crest i A ∘ c.loc

def rim (i : Half) (A : DomeAmp) (p : ℝ × V 3) : Ten ℝ × Ten ℝ :=
  pair fun θ ↦ seedScreen i A ((p.1,i.sign • p.2),θ)

def side (b : Bool) : Half := if b then .back else .out

lemma rim_match (A : DomeAmp) (t : ℝ) (n : V 3) :
    rim .back A (t,n) = -rim .out A (t,-n) := by
  simp [rim,pair,seedScreen,Half.sign,carrier_neg]

structure Film (c : Spot) (A : Hy DomeAmp) (u : Hy State) : Prop extends c.Photo u where
  glint : c.pier.Glint c.low (c.cove.dawn A) u
  seed : c.pier.Rune c.cost c.low A

lemma inv_wavelet {f : ℝ → Ten ℝ} (h : Musical 1 1 f) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r⁻¹ • wavelet (pair (r • f)) θ = f θ := by
  rw [radius_pair h,carrier_smul,first_eq h,inv_smul_smul₀ hr.ne']

lemma cast_pair {f : ℝ → Ten ℝ} (h : Musical 1 1 f) {ζ : V 4} {v}
    (e : circular v ζ (harmon 1 f)) (r : ℝ) :
    ∃ A, circular v ζ A ∧ wavelet (pair (r • f)) = carrier 1 A :=
  ⟨_,by simpa using e.smul (r:ℂ),radius_pair h r⟩

lemma Core.coord (g : c.Core) {z} (hz : Polar.diamond c.low z) :
    Tendsto c.loc (𝓝 (c.chart z)) (𝓝 z) := by
  simpa [g.low.left hz] using
    (show ContinuousAt c.loc (c.chart z) from
      (g.geometry.toChart_cd _ ⟨_,g.low.shell.dia hz,rfl⟩).continuousAt).tendsto

variable {A : Hy DomeAmp}

namespace Film

variable (p : c.Film A u)
include p

lemma cone (h : Ev (punct c.low z)) (i : Half) :
    Ev (∀ᶠ x in 𝓝 (c.chart z), ∀ θ, c.context.coneWave (c.beam i A) θ x =
      c.cove.flash i A (c.loc x,θ)) := by
  filter_upwards [h,p.seed.pure i] with _ hz k
  filter_upwards [(p.core.coord hz.1).eventually hz.eventually] with x hx θ
  exact inv_wavelet (k _ hx).1 hx.2 θ

lemma col [Reduced.ReducedAPI] (h : Ev (punct c.low z)) (i : Half) :
    Ev (c.context.Collinear (c.chart z) (grad (c.cove.φ i) (c.chart z))
      (c.beam i A (c.chart z))) := by
  filter_upwards [h,p.seed.pure i] with _ hz k
  obtain ⟨_,a,b⟩ := cast_pair (k z hz).1 (k z hz).2 (rz z)
  rw [beam,Function.comp_apply,p.core.low.left hz.1]
  have g := p.core.low.shell
  exact collinear (g.good hz) (g.char hz i) a b

lemma trace (g : c.Macro z) (i : Half) (n : Hy (V 3)) (hn : Ev (rad n = 1)) :
    SmoothJetAt c.cost 1 (rim i A) (z 0,n) := by
  have h : Ev (Dome c.low (z 0,i.sign • n)) :=
    (g.dia.and hn).mono fun ⟨k,l⟩ ↦
      ⟨dia_time k, by dsimp; rw [rad_smul,l]; cases i <;> simp [Half.sign]⟩
  have j : Center c.cost (fun w ↦ (w.1,i.sign • w.2)) (z 0,n) := by
    unfold Center
    simp only [Prod.mk_sub_mk,← smul_sub]
    have s := JAt.id_center (s:=True) (x:=(z 0,n)) (β:=c.cost)
    exact s.fst.prodMk ((JAt.const (c:=i.sign) (by ugrow [])).smul1 s.snd)
  exact j.run (((p.seed.screen i).tame 0 _ h).prodMk ((p.seed.screen i).tame (π/2) _ h))

variable [Transit]

lemma stream (i : Half) : c.pier.Streams i c.cost c.low 1 (seedScreen i A) (c.cove.flash i A) :=
  p.seed.flash p.core.low.hall i

lemma transport [Reduced.ReducedAPI] (h : Ev (punct c.low z)) (i : Half) :
    Ev (∀ θ, (c.context.baseLC (c.chart z)).transport
      (jCov (c.cove.φ i) (c.chart z)) (j1 (c.context.coneWave (c.beam i A) θ) (c.chart z)) = 0) := by
  filter_upwards [h,p.cone h i,(p.stream i).strong] with _ hz e k θ
  have eq : c.context.baseLC = c.cove.lc := by
    unfold Context.baseLC Context.lin
    rw [show c.context.F = Reduced.qform from rfl,Reduced.qform_one]; rfl
  rw [eq,j1_congr (e.mono fun _ j ↦ j θ)]
  exact k _ hz θ

lemma amplitude (g : c.OuterSite z) (i : Half) :
    Conorm c.freq c.context z 1 (c.beam i A) := by
  have a := (p.stream i).regular.axis
  have j : c.pier.Con z 1 (c.crest i A) :=
    (g.from_axis (a 0)).prodMk (g.from_axis (a (π/2)))
  apply magnify (Pier.Con.germ j ?_)
  exact g.left.mono fun e ↦ e.mono fun _ i ↦ congrArg _ i.symm

lemma axis (h : Ev (punct c.low z)) (i : Half) :
    ‖c.beam i A (c.chart z) - rim i A (z 0,dir (sp z))‖ ≲[c.cost] rz z := by
  have b (θ) := (p.stream i).bound z θ h
  have m : ‖c.crest i A z - rim i A (z 0,dir (sp z))‖ ≲[c.cost] rz z := by
    simp only [Prod.norm_def]
    exact (b 0).max (b (π/2))
  exact Budget.Bound.trans (.of_ev_eq (h.mono fun j ↦ by
    rw [beam,Function.comp_apply,p.core.low.left j.1])) m

lemma off_chart (h : Ev (punct c.low z)) (i : Half) (k : ¬ c.pier.Active i z) :
    Ev (∀ᶠ y in 𝓝 z, ∀ θ, c.cove.flash i A (y,θ) = 0) := by
  obtain ⟨S,a,n⟩ := p.core.low.hall.core.away p.core.low.range h k
  have e : Ev (∀ y ∈ S, punct c.low y → ∀ θ, c.cove.flash i A (y,θ) = 0) :=
    ev_forall.mpr fun y ↦ ev_imp.mpr fun s ↦ ev_imp.mpr fun d ↦
      (p.stream i).regular.support y d (n y s)
  filter_upwards [e,h,a] with _ t d b
  filter_upwards [b,d.eventually] with _ u v using t _ u v

lemma off (h : Ev (punct c.low z)) (i : Half) (k : ¬ c.pier.Active i z) :
    Ev (c.beam i A =ᶠ[𝓝 (c.chart z)] 0) := by
  filter_upwards [p.off_chart h i k,h] with _ w d
  filter_upwards [(p.core.coord d.1).eventually w] with x hx
  simp [beam,crest,pair,hx]

end Film

def oddPart (c : Spot) (b : ℝ) (u : State) : WaveFn :=
  fun y ↦ b^4 • halfOdd u.2.2 (c.loc y.1,y.2)

def evenPart (c : Spot) (b : ℝ) (u : State) : WaveFn :=
  fun y ↦ b^4 • halfEven u.2.2 (c.loc y.1,y.2)

/-- Nonlinear WKB profiles corresponding to the prescribed seed. -/
def profiles (c : Spot) (b : ℝ) (A : DomeAmp) (u : State) : Profiles SymIx where
  mean := c.mean u
  phase := c.phase b u
  odd := c.oddPart b u
  even := c.evenPart b u
  φ i := c.cove.branch b u (side i)
  A i := c.beam (side i) A
  trace i := rim (side i) A

lemma ratio_small (c : Spot) (z : Hy X) :
    Ev (0 < c.ratio z) ∧ c.ratio z ≲[c.cost] 1 := by
  constructor
  · filter_upwards [c.freq.K_pos] with _ k
    exact inv_pos.mpr (mul_pos k (add_pos_of_pos_of_nonneg (inv_pos.mpr k) (rz_nonneg z)))
  have h : c.a^4 ≲[c.cost] rho c.a z :=
    .of_le (.of_forall (by intro; positivity)) (.of_forall (le_rho ..))
  ugrow [h,c.ratio_est z]

lemma pull_wave {f g : Hy WaveFn} {b d : Hy ℝ}
    (h : ∀ θ : Hy ℝ, c.pier.Angle z θ b f)
    (cost : c.a^4 * b ≲[c.cost] d)
    (eq : Ev (∀ᶠ y in 𝓝 z, ∀ θ, c.a^4 • f (y,θ) = g (c.chart y,θ))) :
    ConormWF c.freq c.context z d g := by
  apply magnify_wave
  intro θ
  have j : c.pier.Angle z θ d (c.a^4 • f) :=
    (JAt.smul (.const (c:=c.a^4) (by ugrow [])) (h θ)).mono cost
  exact j.germ eq

lemma wave_parts (u : WaveFn) (x : X × ℝ) :
    halfOdd u x + halfEven u x = u x := by
  rw [halfOdd,halfEven,← smul_add]
  module

lemma Macro.parts (g : c.Macro z) {b d e o : Hy ℝ}
    (hw : ∀ θ : Hy ℝ, c.pier.Angle z θ b u.2.2)
    (he : ∀ θ : Hy ℝ, c.pier.Angle z θ d (halfEven u.2.2))
    (kb : c.a^4 * b ≲[c.cost] o) (kd : c.a^4 * d ≲[c.cost] e)
    (eo : e ≲[c.cost] o) :
    ConormWF c.freq c.context z o (c.oddPart c.a u) ∧
    ConormWF c.freq c.context z e (c.evenPart c.a u) := by
  have k : ConormWF c.freq c.context z e (c.evenPart c.a u) := by
    refine pull_wave he kd ?_
    exact g.left.mono fun i ↦ i.mono fun _ j θ ↦ by simp [evenPart,show c.loc _ = _ from j]
  have w : ConormWF c.freq c.context z o (c.oddPart c.a u + c.evenPart c.a u) := by
    refine pull_wave hw kb ?_
    exact g.left.mono fun i ↦ i.mono fun _ j θ ↦ by
      simp [oddPart,evenPart,show c.loc _ = _ from j,← smul_add,wave_parts]
  refine ⟨fun θ ↦ ((w θ).sub ((k θ).mono eo)).congr ?_,k⟩
  exact .of_forall (.of_forall fun _ ↦ (add_sub_cancel_right _ _).symm)

namespace Film

variable (p : c.Film A u)
include p

lemma wave (g : c.Macro z) :
    ConormWF c.freq c.context z (c.a * c.ratio z) (c.oddPart c.a u) ∧
    ConormWF c.freq c.context z (c.a^2 * c.ratio z * (c.ratio z + c.a^2))
      (c.evenPart c.a u) := by
  refine g.parts (b:=c.a / rho c.a z) (d:=c.a^2 / rho c.a z * (frac c.a z + c.a^2))
    (fun θ ↦ p.stamp.wave z θ g.dia) (fun θ ↦ p.glint.even z θ g.dia) ?_ ?_ ?_
  · ugrow [c.ratio_est z]
  · unfold frac
    ugrow [c.ratio_est z,(c.ratio_small z).1]
  · ugrow [c.ratio_small z,c.freq.a_sub]

lemma rapid (g : c.Macro z) (k : c.pier.Cold z) (n : ℕ) :
    ConormWF c.freq c.context z (c.a * c.ratio z^n) (c.oddPart c.a u) ∧
    ConormWF c.freq c.context z (c.a^2 * c.ratio z^n) (c.evenPart c.a u) := by
  refine g.parts (b:=c.a / rho c.a z * frac c.a z^n)
    (d:=c.a^2 / rho c.a z * frac c.a z^n)
    (fun θ ↦ p.glint.rapid n z θ g.dia k) (fun θ ↦ p.glint.rapid_even n z θ g.dia k) ?_ ?_ ?_
  · unfold frac
    ugrow [(c.ratio_est z).2.pow n,c.ratio_est z,(c.ratio_small z).2]
  · unfold frac
    ugrow [(c.ratio_est z).2.pow n,c.ratio_est z,(c.ratio_small z).2]
  · ugrow [c.freq.a_sub]

lemma slow (g : c.Macro z) :
    Conorm c.freq c.context z (c.a^2) (fun x ↦ c.mean u x - c.k.base x) := by
  apply magnify ((p.stamp.mean _ g.dia).germ ?_)
  filter_upwards [g.left] with _ e
  filter_upwards [e] with y j
  change u.1 y = c.k.base (c.chart y) + u.1 (c.loc (c.chart y)) - _
  rw [show c.loc _ = y from j, add_sub_cancel_left]

lemma phase (g : c.Macro z) :
    Conorm c.freq c.context z (c.len z) (fun x ↦ c.phase c.a u x - c.loc x 0) := by
  apply magnify
  have j := (p.stamp.lag g.core.low.hall).phase z g.dia
  apply (j.weaken (c.len_est z).2).germ
  filter_upwards [g.left] with _ e
  filter_upwards [e] with y i
  rw [Function.comp_apply, show c.loc _ = _ from i]
  rfl

lemma excess (g : c.OuterSite z) (i : Half) :
    Conorm c.freq c.context z (c.a^2 * rz z)
      (fun x ↦ c.cove.branch c.a u i x - c.cove.φ i x) := by
  apply magnify
  apply ((p.stamp.phase i z g.dia).weaken (Budget.Bound.rfl.mul g.width)).germ
  filter_upwards [g.left,g.flat,g.dia,c.freq.a_pos] with _ e f d a
  have k := g.core.low.shell
  have r := k.core.branch_germ (k.dia d) a.ne' (f.trans_lt (by norm_num)) u i
  filter_upwards [e,(g.core.geometry.chart_cd _ (k.dia d)).continuousAt.eventually r] with y i h
  rw [Function.comp_apply,h,show c.cove.toChart _ = y from i,add_sub_cancel_left]

lemma parity (g : c.Macro z) :
    Ev (∀ θ, c.oddPart c.a u (c.chart z,θ + π) = -c.oddPart c.a u (c.chart z,θ) ∧
      c.evenPart c.a u (c.chart z,θ + π) = c.evenPart c.a u (c.chart z,θ)) := by
  filter_upwards [g.dia,p.stamp.circle] with _ d h θ
  have e : u.2.2 (z,θ+π+π) = u.2.2 (z,θ) := by rw [add_assoc,← two_mul]; exact (h z d).1 _
  simp only [oddPart,evenPart,halfOdd,halfEven,g.core.low.left d,e]
  constructor
  · rw [← smul_neg,← smul_neg, neg_sub]
  · rw [add_comm]

omit p in
lemma state :
    Ev (∀ x, c.phys c.a u x = c.mean u x +
      c.oddPart c.a u (x,c.freq.K * c.phase c.a u x) +
      c.evenPart c.a u (x,c.freq.K * c.phase c.a u x)) := by
  filter_upwards [c.freq.a_pow] with _ e x
  rw [oddPart,evenPart,add_assoc,← smul_add,wave_parts,phys,Cove.phys,
    div_eq_inv_mul,e,inv_inv]
  rfl

variable [Transit]

lemma dawn_chart (h : Ev (punct c.low z)) (i : Bool) (k : ¬c.pier.Active (side (!i)) z) :
    Ev (∀ᶠ y in 𝓝 z, ∀ θ, c.context.coneWave (c.beam (side i) A) θ (c.chart y) =
      c.cove.dawn A (y,θ)) := by
  filter_upwards [h,p.off_chart h _ k,p.cone h (side i)] with _ d n a
  have t : ContinuousAt c.chart z :=
    (p.core.geometry.chart_cd _ (p.core.low.shell.dia d.1)).continuousAt
  filter_upwards [n,d.eventually,t.eventually a] with y j e l θ
  rw [l,p.core.low.left e.1,dawn,LinearMap.add_apply,Pi.add_apply]
  cases i
  · change _ = c.cove.flash (side (!false)) A _ + _
    rw [j,zero_add]; rfl
  · change _ = _ + c.cove.flash (side (!true)) A _
    rw [j,add_zero]; rfl

lemma refined (g : c.OuterSite z) (i : Bool) (k : ¬c.pier.Active (side (!i)) z) :
    ConormWF c.freq c.context z (c.a * c.ratio z * (c.ratio z + c.a^2))
      (fun q => c.oddPart c.a u q - (c.a / c.freq.K) • c.context.coneWave
        (c.beam (side i) A) q.2 q.1) := by
  refine pull_wave (b:=c.a / rho c.a z * (frac c.a z + c.a^2))
    (fun θ ↦ p.glint.odd z θ g.dia (g.flat.mono fun i ↦ i.trans (by norm_num))) ?_ ?_
  · unfold frac
    ugrow [c.ratio_est z,(c.ratio_small z).1]
  · filter_upwards [p.dawn_chart g.punctured i k,g.left,c.freq.a_pow] with _ e w r
    filter_upwards [e,w] with y a b θ
    rw [oddPart,show c.loc _ = y from b,a,Pi.sub_apply,Pi.smul_apply,smul_sub,
      smul_smul,r,div_eq_inv_mul]
    rfl

lemma branch (g : c.OuterSite z) :
    Branch c.freq c.context (c.profiles c.a A u) z := by
  have h := g.punctured
  by_cases e : ∃ i : Bool, c.pier.Active (side i) z
  · obtain ⟨i,a⟩ := e
    have R := g.core.low
    have k : ¬c.pier.Active (side (!i)) z := fun k ↦
      (by cases i <;> decide : side i ≠ side (!i))
        (R.hall.core.active_unique R.range h a k)
    refine .inl ⟨i,ev_and.mpr ⟨?_,p.off h _ k⟩,p.refined g i k⟩
    filter_upwards [g.dia,g.flat,c.freq.a_pos,R.lane_active h a] with _ d f b l
    exact R.shell.core.phase_branch (R.shell.dia d) b.ne'
      (f.trans_lt (by norm_num)) ((R.aim_lane d l).trans' (by norm_num)) u
  · have k : c.pier.Cold z := by
      intro _ i a
      cases i
      · exact e ⟨false,a⟩
      · exact e ⟨true,a⟩
    refine .inr ⟨?_,p.rapid g.toMacro k⟩
    exact eventually_all.mpr fun i ↦ p.off h _ fun a ↦ e ⟨i,a⟩

variable [Reduced.ReducedAPI]

lemma outer (g : c.OuterSite z) :
    Outer c.freq c.context c.k.param (c.profiles c.a A u) z where
  phase _ := p.excess g _
  eik _ := p.eik g _
  amplitude _ := p.amplitude g _
  axis _ := p.axis g.punctured _
  transport := eventually_all.mpr fun _ ↦ p.transport g.punctured _
  collinear := eventually_all.mpr fun _ ↦ p.col g.punctured _
  branch := p.branch g

theorem good (g : c.Macro z) :
    GoodAt c.freq c.context c.k.param (c.phys c.a u) (c.profiles c.a A u) z where
  state := (state (c:=c) (u:=@u)).mono fun i ↦ i _
  param := by
    change Conorm _ _ _ _ (fun x ↦ c.k.param x - c.k.param x)
    simp only [sub_self]
    exact JAt.zero
  mean := p.slow g
  phase := p.phase g
  odd := (p.wave g).1
  even := (p.wave g).2
  parity := p.parity g
  trace _ := p.trace g _
  matching := .of_forall fun _ _ ↦ rim_match ..
  outer h := p.outer ⟨g,h⟩

theorem packet : Focus.Packet c.freq c.context c.k.param (c.phys c.a u) :=
  ⟨c.profiles c.a A u,fun _ h ↦ p.good ⟨p.core,h⟩⟩

end Film

/-! ## Interior cell implementation -/

variable [Reduced.ReducedAPI] [Spindle] [Loom]
  [Transit] [Tram] [Passages] [SeedAPI] [Reduced.PolarAPI] [Quart.Theory] [PhaseAPI]

theorem promise {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {δ r D} {α : P →L[ℝ] ℝ} {nl}
    (inp : c.Supply δ r D A) (tune : Tune α nl) :
    c.Promise δ r D A α nl (c.cell A α) where
  builds := builds inp tune
  responds := responds inp tune
  result {s t} h l := by
    have a := album inp.core h
    have p := a.photo t l
    have support := inp.core.support p.stamp
    have f : c.Film (α t • A) (s t) :=
      ⟨p,a.glint t l,inp.gained inp.core.low.range (knob α l)⟩
    exact {
      joint := a.jet l
      resid := a.resid l
      near := p.near
      support := support
      match_edge := (inp.core.realize.and support).mono fun ⟨e,k⟩ ↦ e _ k
      regular _ := p.regular
      packet := f.packet
      test := pocket_test inp tune l h }
  reply h solo := ((album inp.core h).photo _ solo.limited).reply solo

@[instance_reducible]
def makeStaff : Staff := staff

theorem makeBuilder : @Builder makeStaff where
  promise := promise

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Polar.Shop.Spot.makeStaff Stabilization.Branching.Stab.Laser.Polar.Shop.Spot.makeBuilder

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot
