module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit.Equation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

/-!
# The screened fields on a patch, viewed as harmonic expansions (V K1.4)

The lens part of [V] K8:

* `Lensing`: beam comparison, traces and leading amplitude identification
  on the outer face.
* Exact expansions (`book`): `output`, the harmonic amplitudes extracted
  directly from the fields; then `spin` for changing the phase.
* Core amplitude estimates by elementary size bounds on terms.
* Exterior estimates: even in the inner region above radius 1/k,
  outer expansions for each harmonic (by matching) give the sharp bounds,
  before rotation. Include rotation via angular localization: purely a
  bookkeeping change near the beams, and off them `output` is rapid in p.
* `lens`: the certificate, also using phase, mean, eikonal estimates from
  `Playback`, `Equation`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

noncomputable section

open Set Filter Topology

open scoped Accelerate

open ER Veil Focus Focus.Rows

namespace Lensing

/-! ## Leading optical data

`A`, the radius-scaled outer amplitude of a leading beam, and its phase
correction `chi` are regular through radius zero in sky variables,
with explicit traces. Here we prove the beam equations (in particular,
circularity via the weighted action), rates and trace identities, and
localization to separated angles. Then we identify the leading formal
amplitude coefficient on the outer face (positive harmonic), by the
starting condition.
-/

open scoped Matrix

def branch (s : Bool) : Branch := if s then .incoming else .outgoing

/-- Angular cutoff to this sign. -/
def cut (h : Hub) (s : Bool) (x : Pt) : ℝ :=
  if s then selector h x else 1 - selector h x

/-- Base phase; uses the correction `Hub.chi`. -/
def phase (h : Hub) (s : Bool) : ScalF :=
  fun x => x 0 + rad x * h.chi (branch s) x

/-- Leading profile (amplitude), scaled up by radius. -/
def A (h : Hub) (T : Tip) (s : Bool) : Lens.CTenF :=
  fun x => poleSign s • liftTip h (branch s) (T 1) x

def tip (T : Tip) (s : Bool) (z : ℝ × X 3) : Ten ℂ :=
  poleSign s • T 1 (X.cons z.1 ((branch s).sgn • z.2))

variable {h : Hub} {x : Pt} (hh : h.Good)
variable {K : Scale}

/-! ### Optical transport and circularity -/

section
variable (s : Bool)
local notation "B" => (branch s)
local notation "y" => (Hub.label h B x)
local notation "p" => (Axis.fire (Hub.ax h) (Hub.G h) y (x 0))

/-- Unscaled, in lab frame. -/
def lab (h : Hub) (T : Tip) (s : Bool) : Lens.CTenF :=
  (fun x => (rad x)⁻¹ • A h T s x) ∘ h.ax.localize

theorem sign : (B).sgn = - poleSign s := by cases s <;> simp [branch, Branch.sgn, poleSign]

variable {T : Tip}
include hh

theorem home (hx : x ∈ h.punct) : h.ax.localize p = x := hh.walk_here B hx

theorem amp (hx : x ∈ h.punct) :
    lab h T s p =
      Conic.RC h.ax h.s h.g y (x 0) *ᵥ ((-(x 0 - y 0)⁻¹) • T 1 y) := by
  rw [lab, Function.comp_apply, home hh s hx, A, liftTip, Matrix.mulVec_smul,
    smul_smul, smul_smul, hh.duration B hx]
  have e : -((B).sgn * rad x * h.ratio B x)⁻¹ =
      (rad x)⁻¹ * poleSign s * (h.ratio B x)⁻¹ := by
    rw [sign]
    cases s <;> simp [poleSign, mul_comm]
  rw [e]
  rfl

theorem normalized (hx : x ∈ h.punct) :
    (x 0 - y 0) • ((Conic.RC h.ax h.s h.g y (x 0))⁻¹ *ᵥ lab h T s p) = -(T 1 y) := by
  rw [amp hh s hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (hh.conic (hh.sync_punct B hx)).detC),
    Matrix.one_mulVec, smul_smul, mul_neg,
    mul_inv_cancel₀ (sub_ne_zero.mpr (hh.clock_ne B hx)), neg_one_smul]

theorem cfront (hA : COn ⊤ (A h T s) h.punct) (hx : x ∈ h.punct) :
    h.s.cfront h.g (h.readPhase B) (lab h T s) p = 0 := by
  have sm := ((cat_rad hx.2).inv hx.2.ne').smul (hA x hx)
  have ax := hh.ax_fire y (diamond_time (h.dom_sub hx.1))
  have c : CAt ⊤ (lab h T s) p := ContDiffAt.comp _ (f := h.ax.localize)
    (by rw [home hh s hx]; exact sm) ax.localize_reg
  have e : (fun t => (t - y 0) • ((Conic.RC h.ax h.s h.g y t)⁻¹ *ᵥ
      lab h T s (h.ax.fire h.G y t))) =ᶠ[𝓝 (x 0)] fun _ => -(T 1 y) := by
    filter_upwards [hh.walk_near B hx] with t ht
    simpa only [Hub.walk_time, ht.2] using normalized (T := T) hh s ht.1
  unfold Hub.readPhase
  rw [(hh.conic (hh.sync_punct B hx)).cfront_eq
    (hh.clock_ne B hx) (hh.heart.decodes B (h.dom_sub hx.1) hx.2) (c.lower le_top),
    e.deriv_eq, deriv_const, Matrix.mulVec_zero, smul_zero]

/-- Base geometric-optics conditions. Opticality from the ray phase;
transport from the conic normalized derivative (`normalized`, `cfront`
above); Lorenz constraint and circularity along the ray from propagation
and action identities applied to circular tip data. -/
theorem beam (hA : COn ⊤ (A h T s) h.punct) (hx : x ∈ h.punct)
    (spin : ∀ z ∈ h.unit, Quartic.Circular (h.g (h.ax.pos (z 0))) (X.tail z) (T 1 z))
    {ℓ : ScalF} (scale : ∀ x ∈ h.dom,
      CAt 1 ℓ (h.ax.lab x) ∧ Raw.z (h.s.a (h.ax.lab x)) = grad4 ℓ (h.ax.lab x)) :
    Lens.BeamEq h.s h.g (phase h s ∘ h.ax.localize) (lab h T s) (h.ax.lab x) := by
  have c := hh.conic (hh.sync_punct B hx)
  have sc : Conic.ScaleOK h.ax h.s h.g y (x 0) ℓ := by
    intro t ht
    have hd := hh.walk_dom B hx ht
    have tc := diamond_time (h.dom_sub hd)
    rw [Hub.walk_time] at tc
    simpa only [Hub.walk, hh.lab_aim y tc] using scale _ hd
  let z := (-(x 0 - y 0)⁻¹) • (T 1 y)
  have sz : Quartic.Circular (h.g (h.ax.pos (y 0))) (X.tail y) z :=
    (spin _ (hh.label_unit B hx)).smul ↑(-(x 0 - y 0)⁻¹)
  have sz0 : Raw.symC (R := ℂ) (fun i => invTen (h.g (h.ax.pos (y 0))) i)
      (fun i => h.ax.q h.G y (y 0) i) z = 0 := by
    rw [c.launch.q_self (hh.label_unit B hx).2]
    exact sz.1
  have germ : phase h s ∘ h.ax.localize =ᶠ[𝓝 p] h.readPhase B := by
    rw [hh.fire_label B hx]; exact (hh.readPhase_germ B hx).symm
  have grad : grad4 (phase h s ∘ h.ax.localize) p = h.ax.q h.G y (x 0) := by
    rw [grad4_congr germ, hh.fire_label B hx]
    exact funext (hh.read_pd B hx)
  rw [← hh.fire_label B hx]
  constructor
  · rw [grad]
    unfold Raw.quad Raw.bil
    rw [invTen_unpack]
    exact c.clear.q_null
  · rw [Frozen.cfront, grad4_congr germ, hes4_congr germ]
    exact cfront hh s hA hx
  · rw [grad, amp hh s hx]
    exact (c.lorenzC z).mpr sz0
  · rw [amp hh s hx]
    have e := c.actionC sc sz0 sz0
    have zero : Raw.deWitt (R := ℂ) (fun i => invTen (h.g (h.ax.pos (y 0))) i) z z = 0 := sz.2
    rw [zero, smul_zero] at e
    exact (smul_eq_zero.mp e).resolve_left (c.density_pos ℓ).ne'

end

/-! ### Sky rates -/

variable {G : Gauge}
include hh

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℋ (Sky → F)}

theorem bound (hu : Regular G (Face.outer.sky h) u) :
    CN G h.punct (fun _ => 1) (u ∘ Face.outer.view) :=
  fun _ hx =>
    (hu.estimates _ (hx.mono fun p => Face.view_sky p)).comp
      (Face.drift_view (f := Face.outer) hh hx).fits_one

variable [CompleteSpace F]

theorem rate (hu : Regular G (Face.outer.sky h) u) {v : ℋ (Pt → F)}
    (e : Ev (∀ x ∈ h.punct, v x = u (Face.outer.view x) - u (0, hat x))) :
    CN G h.punct rad v := by
  intro x hx
  have d := bound hh (Sky.diff_reg hu hh) x hx
  have both := (sym_rad (G := G) (hx.mono fun p => p.2)).smul d
  simp only [mul_one] at both
  apply both.congr
  evt [hx, hu.cOn, e] with hx hu e
  filter_upwards [h.open_punct.eventually_mem hx] with y hy
  have z := Sky.recover hu (Face.view_sky hy)
  simpa [e y hy, Face.view] using z.symm

end

theorem phase_smooth (s : Bool) : COn ⊤ (phase h s) h.punct := by
  intro x hx
  have c := (hh.phase_head (branch s)).plain.smooth x hx
  exact (contDiffAt_pi.mp contDiffAt_id 0).add
    ((cat_rad hx.2).mul (c.clm Complex.reCLM))

theorem chi_rate (s : Bool) :
    CN ordinary h.punct rad (fun x => h.chi (branch s) x - poleSign s) := by
  have g : Regular ordinary (Face.outer.sky h)
      (fun p => -(branch s).sgn * h.factor (branch s) p) :=
    Hub.deck_regular fun _ hp => contDiffAt_const.mul (hh.factor_reg _ hp)
  apply rate hh g
  exact Ev.all fun x hx => by
    have d : (0, hat x) ∈ h.deck :=
      h.deck_sub (Face.skyZero (Hub.hat_unit (h.punct_cone hx)))
    rw [Hub.factor_view, hh.factor_zero _ d rfl, mul_one, Hub.chi, sign, neg_neg]

def loft (h : Hub) (T : Tip) (s : Bool) : Sky → Ten ℂ :=
  fun p => poleSign s • skyLift h (branch s) (T 1) p

omit hh in
theorem loft_view : ∀ T, A h T = fun s => loft h T s ∘ Face.outer.view := by
  intro T; funext s x; simp [A, loft, skyLift_view]

section
variable {T : ℋ Tip} (ht : Regular G h.unit (T 1))
include ht

theorem loft_reg (s : Bool) : Regular G (Face.outer.sky h) (loft h T s) :=
  (Regular.fixed _).smul (hh.lift_regular _ ht)

theorem amp_smooth (s : Bool) : Ev (COn ⊤ (A h T s) h.punct) := by
  simp only [loft_view]
  exact (loft_reg hh ht s).cOn.mono fun p _ hx =>
    CAt.chain (f := Face.outer.view) (p _ (Face.view_sky hx)) (Sky.cat_outer_view hx.2)

theorem amp_cn (s : Bool) : CN G h.punct (fun _ => 1) (A h T s) := by
  simp only [loft_view]
  exact bound hh (loft_reg hh ht s)

theorem amp_lim (s : Bool) :
    CN G h.punct rad (fun x => A h T s x - tip T s (x 0, dir x)) := by
  apply rate hh (loft_reg hh ht s)
  exact Ev.all fun x hx => by
    have r := Hub.hat_unit (h.punct_cone hx)
    rw [loft_view]
    simp [tip, loft, skyLift, hh.skyCage_axis _ r, hh.tag_axis _ r, dilate]

omit hh in
theorem tip_reg (s : Bool) : Regular G (Lens.tipSet h.dom) (tip T s) := by
  let f (z : ℝ × X 3) := X.cons z.1 ((branch s).sgn • z.2)
  have sub : Lens.tipSet h.dom ⊆ h.clocks ×ˢ shell 3 := by
    rintro z ⟨p, q⟩
    exact ⟨by simpa [Hub.clocks] using diamond_time (h.dom_sub p), q⟩
  have reg : Regular G (Lens.tipSet h.dom) f :=
    .inside sub (h.compact_clocks.prod (isCompact_shell _)) fun _ _ =>
      X.contDiff_cons.contDiffAt.comp _ (f := fun z : ℝ × X 3 => (z.1, (branch s).sgn • z.2))
        (contDiffAt_fst.prodMk (by fun_prop))
  apply (Regular.fixed _).smul (ht.comp reg ?_)
  exact Ev.all fun {_} {z} hz => by
    constructor
    · change (f z) 0 ∈ h.times
      simpa [f, Hub.times, Hub.dom, rad] using hz.1
    · simp [f, rad, len_smul, (branch s).abs_sgn, show len z.2 = 1 from hz.2]

end

/-! ### Angular separation, leading identity -/

def fundamental : Tone := ⟨1, 0, false⟩

variable {T : ℋ Tip} {c : ℋ Coil} (hr : Coil.Round h K c T)
include hr

omit hh in
theorem pilot : Trace.OK h K (T 1) :=
  hr.tip.good fundamental rfl

theorem gated :
    Ev (∀ x ∈ h.punct, ∀ s, A h T s x ≠ 0 → selector h x = if s then 1 else 0) := by
  evt [(pilot hr).support (1/4) (by linarith only [hh.b_small, hh.small])] with src
  intro x hx s nz
  have p := src _ (hh.label_unit (branch s) hx)
    (fun e => nz (by simp [A, liftTip_eq, e]))
  have v := (hh.selector_germ _ hx.2 ((hh.small_ap hx p).trans (by norm_num))).eq_of_nhds
  cases s <;> exact v

theorem separated : Ev (∀ x ∈ h.punct, A h T true x = 0 ∨ A h T false x = 0) := by
  evt [gated hh hr] with q
  intro x hx
  by_contra! ne
  have s : selector h x = 1 := q x hx _ ne.1
  simpa [s] using q x hx _ ne.2

/-- In the positive harmonic, after angular cutoff, the formal
coefficient is exactly A on this branch. -/
theorem positive (l : IdS) :
    Ev (∀ x ∈ h.punct, ∀ s,
      cut h s x • coef fundamental (c.amp .outer l) x = A h T s x l) := by
  evt [gated hh hr, hr.start.wave l fundamental rfl] with q w
  intro x hx s
  have e : coef fundamental (c.amp .outer l) x = A h T true x l + A h T false x l := by
    simpa [A, branch, poleSign, sub_eq_add_neg] using! w x hx
  have key (b) : cut h s x • A h T b x l = if s = b then A h T b x l else 0 := by
    by_cases z : A h T b x = 0
    · simp [z]
    have c := q x hx b z
    cases s <;> cases b <;> simp [cut, c]
  rw [e, smul_add, key, key]
  cases s <;> simp

end Lensing

namespace Transmit
open scoped Dominance Price
open Coil Gauge

variable {K : Scale}
local notation "k" => (K.val)
local notation "a" => (step K.val)

/-! ## Exact expansions

Modes are grouped from the evaluation; the zero harmonic gets any
negligible change on top. We will separate out two branches with the
angular cutoff, using rotations to undo the phase change. This gives
exact expressions everywhere, regardless of the branch being active.
-/

def modes (c : Coil) : Finset ℤ := Finset.Icc (-(depth c : ℤ)) (depth c)

def singleKey (j : ℤ) : FilterKey := fun i => decide (j = i ∧ i ≠ 0)

def raw (c : Coil) (k' : ℝ) (j : ℤ) : Lens.CTenF :=
  fun x l => mixdown c k' (singleKey j) (.amp l) ((0, x), 0)

def spur (h : Hub) (c : Coil) (k' : ℝ) (g : TenF) : Lens.CTenF :=
  fun x => (k' * screenScale k' x) •
    (fun l => ((g (h.ax.lab x) l - c.metric h k' 0 x l : ℝ) : ℂ))

/-- Harmonic amplitude before any change of phase. Mode 0 accounts
for the spur (the tiny change); all other modes come from frequency
filtering the blend. -/
def output (h : Hub) (c : Coil) (k' : ℝ) (g : TenF) (j : ℤ) : Lens.CTenF :=
  raw c k' j + if j = 0 then spur h c k' g else 0

def spin (h : Hub) (c : Coil) (k' : ℝ) (χ : Y → ℝ) (j : ℤ) (x : Pt) :=
  Lens.cis (j * (k' * screenScale k' x) * (joint h c k' (0, x) - χ (0, x)))

/-- The series in both formats. For the exterior representation, use the
phase of the appropriate branch; the amplitude undoes the change from the
joint phase, by `spin`. For the core representation similarly undo the
change to pure time phase; here include period p in the amplitude itself. -/
def book (h : Hub) (c : Coil) (k' : ℝ) (T : Tip) (g : TenF) : Lens.Series where
  modes := modes c
  mean x := mean c k' (0, x)
  coreAmp j x :=
    period k' x • spin h c k' 0 j x • output h c k' g j x
  amp v j x :=
    spin h c k' (chi c k' (Lensing.branch v)) j x •
      Lensing.cut h v x • output h c k' g j x
  phase v := branchPhase c k' (Lensing.branch v)
  phase₀ := Lensing.phase h
  A := Lensing.A h T
  tip := Lensing.tip T

variable {h : Hub} {c : ℋ Coil}

theorem size (hc : Ready h K c) :
    K.Bd 0 (fun [Cur] => ((modes c).card : ℝ)) := by
  have eq (c : Coil) : (modes c).card = depth c + 1 + depth c := by
    rw [modes, Int.card_Icc]; omega
  simp only [eq, Nat.cast_add, Nat.cast_one]
  have hd := ((depth_dom hc).add (Dom.const 1)).add (depth_dom hc)
  apply Scale.Bd.of_dom; simpa using hd

theorem freq_dom (hc : Ready h K c) {j : ℋ ℤ} (hj : Ev (j ∈ modes c)) :
    K.g.Dom (fun [Cur] => (j : ℝ)) 1 := by
  refine Dom.trans (Dom.of_le ?_) (depth_dom hc)
  evt [hj]
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hj)

theorem has_modes (hc : Ready h K c) : Ev (1 ∈ modes c ∧ -1 ∈ modes c) := by
  evt [fine hc] with hf
  have := hf.depth.1.1
  simp [modes]; omega

section
variable {c : Coil} {x : Pt}

theorem render_sum (k' : ℝ) (l : Strand) (θ : ℝ) :
    ∑ j ∈ modes c, Lens.cis (j*θ) * render c k' (singleKey j) l ((0, x), 0) =
      render c k' (fun i => decide (i ≠ 0)) l ((0, x), θ) := by
  simp only [render, cut, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hm : i.k ∈ modes c := by
    simp [Tone.n] at hi
    simp [modes, Tone.k]
    omega
  rw [Finset.sum_eq_single_of_mem _ hm]
  · by_cases z : i.k = 0
    · simp [muted, singleKey, z]
    · simp [muted, singleKey, z, mode, Lens.cis, Tone.cis,
        mul_assoc, mul_comm, mul_left_comm]
  · intro j _ hj
    simp [muted, singleKey, hj]

theorem raw_sum (hc : Fine h c) [Cur] (K : Scale) (hx : x ∈ h.dom)
    (θ : ℝ) (l : IdS) :
    ∑ j ∈ modes c, Lens.cis (j*θ) * raw c K.val j x l =
      c.blend K.val 0 (.amp l) θ x := by
  rw [← hc.mix_all (fun i => decide (i ≠ 0)) K (.amp l) ((0, x), θ) hx θ
    (fun _ _ hi => ⟨decide_eq_true hi, Or.inl rfl⟩)]
  simp only [raw, mixdown, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    ← Finset.smul_sum, render_sum]

def castSum (h : Hub) (c : Coil) (k' : ℝ) (g : TenF) (x : Pt) :=
  ∑ j ∈ modes c, Lens.cis (j * angle h c k' (0, x)) • output h c k' g j x

theorem playback [Cur] (hc : Fine h c) (K : Scale) (hx : x ∈ h.dom) (g : TenF) :
    g (h.ax.lab x) =
      mean c K.val (0, x) + period K.val x • Lens.realPart (castSum h c K.val g x) := by
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, Lens.realPart, castSum, Finset.sum_apply,
    output, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [raw_sum hc K hx]
  have hm : 0 ∈ modes c := by simp [modes]
  rw [Finset.sum_eq_single_of_mem _ hm (by intros; simp [*])]
  have hp : period K.val x * (K.val * screenScale K.val x) = 1 := by
    have := K.pos.ne'
    have := (screen_pos K x).ne'
    unfold period
    field_simp
  rw [ite_eq_left rfl, show Lens.cis ((0 : ℤ) * _) = 1 by simp [Lens.cis], one_mul, Complex.add_re,
    Complex.ofReal_re, mul_add]
  rw [show (spur h c K.val g x l).re = _ from Complex.smul_re .., Complex.ofReal_re]
  rw [smul_eq_mul, ← mul_assoc, hp, one_mul, ← add_assoc]
  exact (add_sub_cancel ..).symm

theorem unspin (k' : ℝ) (χ : Y → ℝ) (j : ℤ) :
    Lens.cis (j * k' * wavePhase k' χ (0, x)) * spin h c k' χ j x =
      Lens.cis (j * angle h c k' (0, x)) := by
  rw [spin, Lens.cis, Lens.cis, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  apply congrArg Lens.cis
  unfold angle wavePhase
  ring

theorem read_inner [Cur] (hc : Fine h c) (K : Scale) (hx : x ∈ h.dom) (T : Tip) (g : TenF) :
    g (h.ax.lab x) = (book h c K.val T g).inner K.val x := by
  have step (j : ℤ) :
      Lens.cis (j * K.val * x 0) * spin h c K.val 0 j x =
        Lens.cis (j * angle h c K.val (0, x)) := by
    simpa [wavePhase] using unspin (x := x) K.val 0 j (h := h) (c := c)
  rw [playback hc K hx g]
  simp only [Lens.Series.inner, book, smul_comm (Lens.cis _) (period _ _),
    smul_smul (Lens.cis _), step, ← Finset.smul_sum, castSum]
  congr 1
  ext
  simp [Lens.realPart]

theorem read_outer [Cur] (hc : Fine h c) (K : Scale) (hx : x ∈ h.dom)
    (hr : K.val⁻¹ < rad x) (T : Tip) (g : TenF) :
    g (h.ax.lab x) = (book h c K.val T g).outer K.val x := by
  have hp : Lens.p K.val x = period K.val x := by
    rw [period, (germ_s (by price [K.pos])).eq_of_nhds]
    rfl
  rw [playback hc K hx g, Lens.Series.outer, hp]
  simp only [book, branchPhase, smul_smul (Lens.cis _), unspin, castSum]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [← smul_add, ← add_smul, Lensing.cut]
end

/-! ## Estimated extraction of modes -/

@[expose] public def Tiny (h : Hub) (K : Scale) (c : ℋ Coil) (g : ℋ TenF) (x : ℋ Pt) :=
  ∀ M : ℝ, Rate K x 1 (K.val ^ M) (g ∘ h.ax.lab - c.metric h K.val 0)

variable {x : ℋ Pt} {f : Face} {g : ℋ TenF}
local notation "s" => (screenScale k x)
local notation "p" => (k⁻¹ / s)
local notation "m" => (cn k x)

theorem Tiny.rate (tiny : Tiny h K c g x) (t : Site h K x) (l : IdS) (N : ℕ) :
    Rate K x m (gain k N) (fun y => spur h c k g y l) := by
  have sm := ((tiny (-1 - N/16)).cost t.cn_lo).apply l
  apply (((Sym.const (Dom.refl («a» := k))).mul t.scale).smul (sm.clm Complex.ofRealCLM)).mono
  dominance only [t.s_small, t.s_pos]

/-- Keep only the specified formal frequencies/orders of an amplitude.
Only primal tones at frequency j ≠ 0 can contribute. -/
def trunk (c : Coil) (k' : ℝ) (f : Face) (keep : Finset Tone) (j : ℤ) : Lens.CTenF :=
  fun y l => cut c k' (singleKey j) (.front f (.amp l)) keep ((0, y), 0)

variable {j : ℋ ℤ}
section
variable (hc : Ready h K c) (tiny : Tiny h K c g x) (t : Site h K x)
variable {size : ℋ ℝ} {N : ℕ} {keep : Finset Tone}
include hc tiny t

/-- To extract from `output` only the tones to keep: pay individually
for discarded modes and cover the budget for that face. -/
theorem prune (b : Budget K x f (singleKey j) N size) (sub : keep ⊆ below N)
    (charge : ∀ l (i : Tone), i.δ = false → Ev (j = i.k) → i.k ≠ 0 → i ∉ keep →
      Rate K x m size (charged k i (c.amp f l) ∘ face f k)) :
    Rate K x m size (output h c k g j - trunk c k f keep j) := by
  apply Sym.pi
  intro l
  have rr : Rate K x m size (fun y => raw c k j y l - trunk c k f keep j y l) := by
    refine at_zero (freeze (thin false keep sub Dom.refl ?_ (mix_error hc t (.amp l) b 0)))
    intro i hd hi
    simp only [singleKey, decide_eq_true_eq, Ev.and_iff, Ev.const_iff] at hi
    exact charge l i (le_antisymm hd bot_le) hi.1 hi.2
  by_cases e : Ev (j = 0)
  · apply (rr.add ((tiny.rate t l N).mono b.high)).congr
    evt [e]
    simp [output, e, add_sub_right_comm]
  · apply rr.congr
    evt [Ev.not_iff.mpr e] with ne
    simp [output, ne]

theorem prune_all (b : Budget K x f (singleKey j) N size)
    (charge : ∀ l (i : Tone), Ev (j = i.k) → i.k ≠ 0 →
      Rate K x m size (charged k i (c.amp f l) ∘ face f k)) :
    Rate K x m size (output h c k g j) := by
  have r := prune hc tiny t b (Finset.empty_subset _) (fun l i _ e h _ => charge l i e h)
  apply via r
  intro _ y
  funext l
  simp [trunk, cut]

end

/-! ## Prices by parity -/

local notation "τ" => (Lens.parityScale k j)

/-- Each nonzero frequency has a minimum order from parity alone:
one if odd, two if even. Thus a^toll agrees with τ of that frequency. -/
def toll (i : Tone) : ℕ := 2 - i.n % 2

variable {i : Tone} {l : IdS}

theorem toll_dom (e : Ev (j = i.k)) : K.g.Dom (a ^ toll i) τ := by
  refine Dom.refl.congr_right ?_
  evt [e]
  have := i.admits.2.2
  rw [Lens.parityScale, e]
  by_cases even : i.n % 2 = 0
  · rw [ite_eq_left (Int.even_iff.mpr (by omega)), toll, even]; rfl
  · rw [ite_eq_right (by rw [Int.even_iff]; omega), toll, show i.n % 2 = 1 by omega]
    exact pow_one _

theorem toll_bounds (i : Tone) : 1 ≤ toll i ∧ toll i ≤ 2 := by unfold toll; omega

theorem toll_le (hi : i.k ≠ 0) : toll i ≤ i.n := by
  have := i.admits
  unfold toll
  omega

theorem parity_lower : K.g.Dom (a^2) τ := by
  refine Dom.of_le ?_
  evt []
  unfold Lens.parityScale Lens.a
  simp only [step]
  split
  · exact le_rfl
  · rw [norm_pow, Real.norm_eq_abs]
    price +logs only [K.one_lt]

/-- Phase factor estimate. -/
theorem spin_bound (hc : Ready h K c) (t : Site h K x)
    (hj : Ev (j ∈ modes c))
    {χ : ℋ (Y → ℝ)} (hχ : Rate K x m 1 (fun y => χ (0, y)))
    {n : ℋ (Fin 4 → ℝ)}
    (hn : ∀ i, K.g.Dom (m i) (n i))
    (hn' : ∀ i, K.g.Dom (p⁻¹ * m i) (n i)) :
    Rate K x n 1 (spin h c k χ j) := by
  have r := ((Sym.const (freq_dom hc hj)).mul
    ((Sym.const (Dom.refl («a» := k))).mul t.scale)).mul
    ((at_zero (joint_rate hc t)).sub hχ)
  have dw := (r.mono (show K.g.Dom _ p⁻¹ by dominance only [t.s_pos])).drift.reprice (t := 1) hn
    (by simpa only [one_mul] using hn')
  apply via dw.phase
  intro _ y
  simp [spin, Lens.cis, mul_comm]

/-! ## Core estimates

Here p is order one. Estimate at cost k for each spatial derivative;
the spin is harmless. On the inner face the tone price buys the full
order, giving at least τ.
-/

theorem to_core (t : Site h K x) (i : Fin 4) :
    K.g.Dom (m i) (Lens.coreCost k i) := by
  unfold Lens.coreCost
  by_cases e : i = 0
  · simp [cn, e, Dom.refl]
  · simpa [e] using t.cn_hi i

variable {T : ℋ Tip}

theorem core_amp (hc : Ready h K c) (t : Site h K x)
    (tiny : Tiny h K c g x) (hj : Ev (j ∈ modes c))
    (core : Ev (rad x < 100 / k)) :
    Rate K x (Lens.coreCost k) τ ((book h c k T g).coreAmp j) := by
  have o : On K x .inner := by
    unfold On
    have lt : Ev (100/k < 3*a^3) := by dominance only []
    evt [core, lt]; exact core.trans lt
  have sk : K.g.Dom s k⁻¹ := by
    refine Dom.of_const (C := 101) ?_
    evt [core]
    price [s_range (x := x) (K := K), rad_nonneg x, K.pos]
  have out : Rate K x m τ (output h c k g j) := by
    have r : K.g.Dom (gain k 8) τ := by dominance only [parity_lower (K := K) (j := j)]
    refine prune_all hc tiny t (o.budget t r) (fun l i e hi => ?_)
    apply (sharp_tag hc t o.tail_ok 0 (by intros; omega)).mono
    simp only [priceTag, cash, pow_zero, mul_one]
    dominance only [toll_dom (K := K) e, toll_le hi, t.s_pos, sk]
  have sp : Rate K x m 1 (spin h c k 0 j) :=
    spin_bound hc t hj (Sym.fixed 0) (fun _ => Dom.refl)
      (fun _ => by dominance only [sk, t.s_pos])
  apply (t.pp.smul (sp.smul out) |>.mono ?_).cost (to_core t)
  dominance only [t.s_large, t.s_pos]

/-! ## Exterior estimates

Above radius 1/k, compare amplitudes to those of geometrical optics. For
each frequency the target accuracy is `τ * ε`, with ε = p + a² (recall
there is an additional p prefactor in the ansatz).

We can read from the outer expansion throughout this region, even to
accuracy `τ * ε * p^M` for any M. Use the budget rule of `Linear`. In
the inner region reaching the rim, where we switch faces, pay for
truncating the mode's corner expansion on either face. A contributing
mode of order n has n ≥ toll (τ = a^toll). With opposite truncation
depth N, the error price is

* p^(n/4) s^(N/4) on outer,
* s^(n/4) p^(N/4) on inner.

So we always get at least τ, times high powers of s or p;
here s ≲ a³ ≲ p.
-/

structure Ext (h : Hub) (K : Scale) (x : ℋ Pt) : Prop extends Site h K x where
  rim : Ev (1 < K.val * rad x)

namespace Ext
variable (e : Ext h K x)
include e

theorem punct : Ev (x ∈ h.punct) :=
  e.dom.and (e.rim.mono (fun hr => by price [K.pos]))

theorem near : Ev (∀ᶠ y in 𝓝 x, y ∈ h.punct ∧ 1 ≤ rad (dilate k y)) := by
  evt [e.punct, e.rim] with hx hr
  filter_upwards [h.open_punct.mem_nhds hx,
    (continuous_const.mul continuous_rad).continuousAt.eventually (lt_mem_nhds hr)]
    with y hy hr'
  exact ⟨hy, by rw [rad_dilate K.pos.le]; exact hr'.le⟩

theorem selector : Ev (Coil.weight h k =ᶠ[𝓝 x] Corner.selector h) := by
  evt [e.near] with he
  filter_upwards [he] with y hy
  rw [Coil.weight, (cut_germ hy.2).eq_of_nhds, selector_dilate K.pos]

theorem cut (v : Bool) : Rate K x m 1 (Lensing.cut h v) := by
  have w := e.toSite.weight.congr (e.selector.mono (fun h => h.symm))
  cases v
  · exact (Sym.fixed 1).sub w
  · exact w

theorem scale : Ev (s = rad x) := e.rim.mono (fun hr => (germ_s hr.le).eq_of_nhds)

theorem cost : Ev (m = Corner.cost x) := by
  evt [e.scale] with he
  unfold cn Corner.cost
  rw [he]

theorem to_m (i : Fin 4) : K.g.Dom (Corner.cost x i) (m i) :=
  Dom.refl.congr_right (e.cost.mono (fun h => congrFun h.symm i))

theorem report {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℋ (Pt → F)}
    {w : ℋ (ℝ → ℝ)}
    (hu : Rate K x m (w s) u) :
    K.g.Sym ⊤ u x (Corner.cost x) (w (rad x)) :=
  (hu.cost (fun i => Dom.refl.congr_right (e.cost.mono (fun h => congrFun h i)))).mono
    (Dom.refl.congr_right (e.scale.mono (fun h => congrArg _ h)))
end Ext

local notation "ε" => (p + a^2)

theorem floor_p : K.g.Dom p ε := by
  refine Dom.of_le ?_
  evt []
  price [screen_pos K x, K.pos]

theorem floor_a : K.g.Dom (a^2) ε := by
  refine Dom.of_le ?_
  evt []
  price [screen_pos K x, K.pos]

theorem outer_budget (e : Ext h K x) (M : ℕ) :
    Budget K x .outer (singleKey j) (16+16*M) (τ * ε * p^M) where
  high := by
    dominance only [parity_lower (K := K) (j := j), floor_a (K := K) (x := x),
      e.toSite.s_pos, e.toSite.s_small]
  change o := by
    change On K x .inner at o
    refine ⟨e.rim.mono (fun r => r.le), fun f i pass => ?_⟩
    simp only [singleKey, decide_eq_true_eq, Ev.and_iff, Ev.const_iff] at pass
    apply Dom.trans («a» := a^toll i * p * p^M)
      _ (((toll_dom pass.1).mul floor_p).mul Dom.refl)
    cases f <;> simp only [priceTag, cash, flip] <;>
      dominance only [toll_le pass.2, toll_bounds i, o.s_inner,
        e.toSite.s_large, e.toSite.s_pos]

/-! ### Outer amplitudes beyond leading order

* order 2: absent by the no-two condition;
* orders toll+2 (3 and 4): by parity and matching (the latter kills
  opposite order 0), gain same opposite order;
* higher orders (n ≥ toll+4): for the same reason gain opposite order toll,
  leaving at least four powers of outer cost.
-/

theorem amp_void (hc : Ready h K c) (hi : i.k ≠ 0)
    {r : ℕ} (hz : r = 0 ∨ i.n % 4 ≠ r % 4) :
    VoidTerm h c .outer (.amp l) i r := by
  rcases hz with rfl | gap
  · apply void_flip hc
    rintro u h0 ⟨hu, _⟩
    have := u.admits
    omega
  · exact void_parity hc gap

theorem amp_rest (hc : Ready h K c) (e : Ext h K x) (two : NoTwo h c)
    (hd : i.δ = false) (hi : i.k ≠ 0) (hn : i.n ≠ 1) :
    Rate K x m (a ^ toll i * ε) (charged k i (c.amp .outer l)) := by
  have ht := toll_le hi
  have ok := e.rim.mono fun r => r.le
  rcases show i.n = 2 ∨ i.n = toll i + 2 ∨ toll i + 4 ≤ i.n by unfold toll at *; omega
    with h2 | mid | high
  · exact erased_price (f := .outer) (z := h.punct)
      (e.punct.mono fun hx => h.open_punct.mem_nhds hx)
      (two i (Tick.ext h2 hd) l)
  · apply (sharp_tag hc e.toSite (fun _ => ok) i.n
      (fun _ hr => amp_void hc hi (by unfold toll at mid; omega))).mono
    simp only [priceTag, cash, flip]
    dominance only [floor_a (K := K) (x := x), mid, e.toSite.s_pos]
  · apply (sharp_tag hc e.toSite (fun _ => ok) (toll i)
      (fun _ hr => amp_void hc hi (by unfold toll at hr; omega))).mono
    simp only [priceTag, cash, flip]
    dominance only [floor_p (K := K) (x := x), high, e.toSite.s_pos, e.toSite.s_large]

open Lensing (fundamental)

def pair : Finset Tone := {fundamental, fundamental.opp}

theorem pair_mem (hn : i.n = 1) (hd : i.δ = false) : i ∈ pair := by
  obtain ⟨_, _, d⟩ := i
  change d = false at hd
  subst d
  simp [pair, fundamental, Tone.opp, Tone.n] at hn ⊢
  omega

theorem main_amp (hc : Ready h K c) (tiny : Tiny h K c g x) (e : Ext h K x)
    (two : NoTwo h c) :
    Rate K x m (τ * ε) (output h c k g j - trunk c k .outer pair j) := by
  have b := outer_budget (j := j) e 0
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one] at b
  have sub : pair ⊆ below 16 := by
    simp [pair, Finset.insert_subset_iff, fundamental, Tone.opp, Tone.n]
  refine prune hc tiny e.toSite b sub (fun l i hd freq hi hpair => ?_)
  exact (amp_rest hc e two hd hi (fun hn => hpair (pair_mem hn hd))).mono
    ((toll_dom freq).mul Dom.refl)

theorem pair_value (c : Coil) (k' : ℝ) (j : ℤ) (y : Pt) :
    trunk c k' .outer pair j y l =
      step k' • (if j = 1 then coef fundamental (c.amp .outer l) y
        else if j = -1 then coef fundamental.opp (c.amp .outer l) y else 0) := by
  by_cases hj : j = 1 <;>
    simp [trunk, cut, pair, muted, singleKey, ite_apply, fundamental, mode, charged, face, side,
      Tone.opp, Tone.n, Tone.k, Tone.cis, Coil.amp, hj]

theorem unrotated (hc : Ready h K c) (tiny : Tiny h K c g x) (e : Ext h K x)
    (two : NoTwo h c) (round : Round h K c T) (v : Bool) :
    Rate K x m (τ * ε)
      (fun y => Lensing.cut h v y • output h c k g j y -
        a • (book h c k T g).harmonic v j y) := by
  apply Sym.pi
  intro l
  have r := (e.cut v).smul ((main_amp (j := j) hc tiny e two).apply l)
  simp only [one_mul] at r
  apply r.congr
  evt [e.punct, Lensing.positive e.good round l, fine hc] with hx pos hf
  filter_upwards [h.open_punct.mem_nhds hx] with y hy
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, smul_sub]
  congr 1
  rw [pair_value, smul_comm (Lensing.cut h v y)]
  simp [Lens.Series.harmonic, book, ite_apply, ← pos y hy v,
    Coil.amp, (hf.slot (.front .outer (.amp l)) fundamental).1 y hy]

/-! ## Off-axis phase rotations

We need not charge any derivatives for rotations on a slightly
enlarged cap: there they are moot (or amplitude cut off). Off caps,
amplitudes are rapid in p, and first bounding in faster boxes (extra
derivative cost p⁻¹) loses nothing.
-/

theorem rapid (hc : Ready h K c) (e : Ext h K x) (tiny : Tiny h K c g x)
    (off : Ev (¬h.angles (1/4) x)) (M : ℕ) :
    Rate K x m (τ * ε * p^M) (output h c k g j) := by
  refine prune_all hc tiny e.toSite (outer_budget e M) (fun l i _ _ => ?_)
  have hh := e.good
  have small : h.b < 1/8 := by price [hh.b_small, hh.small]
  apply Sym.zero.congr
  evt [off, e.punct, (hc.spec.outer i trivial).rays l _ small] with ho hx rays
  filter_upwards [Hub.off_near hx.2 ho, h.open_punct.mem_nhds hx] with y oy hy
  have z : coef i (c.amp .outer l) y = 0 := by
    by_contra ne
    obtain ⟨B, cap⟩ := rays y hy ne
    exact oy (Hub.angles_ap.mpr ⟨B, ((hh.small_ap hy cap).trans_le (by norm_num)).le⟩)
  simp [charged, face, z]

theorem rotation (hc : Ready h K c) (e : Ext h K x) (tiny : Tiny h K c g x)
    (v : Bool) (hj : Ev (j ∈ modes c)) :
    Rate K x m (τ*ε)
      (fun y => (spin h c k (chi c k (Lensing.branch v)) j y - 1) •
        Lensing.cut h v y • output h c k g j y) := by
  by_cases hp : Ev (h.angles (1/4) x)
  · apply Sym.zero.congr
    evt [hp, e.punct, e.selector] with hp hx sel
    obtain ⟨B, hb⟩ := Hub.angles_ap.mp hp
    filter_upwards [e.good.selector_germ B hx.2 (hb.trans_lt (by norm_num)), sel] with y hy he
    cases v <;> cases B <;>
      simp [Lensing.cut, Lensing.branch, spin, joint, he, hy, Lens.cis]
  obtain ⟨f, o⟩ := exists_on K x
  let n : ℋ (Fin 4 → ℝ) := fun i => p⁻¹ * m i
  have hn (i) : K.g.Dom (m i) (n i) := by
    unfold n
    dominance only [e.toSite.s_pos, e.toSite.s_large]
  have sp := spin_bound hc e.toSite hj
    (χ := chi c k (Lensing.branch v))
    (at_zero (freeze ((close_chi hc e.toSite o _).rep.bound 0)))
    hn (fun _ => Dom.refl)
  apply recost (c := n) p
  · intro M
    exact (((sp.sub (Sym.fixed 1)).smul
      (((e.cut v).smul (rapid hc e tiny (Ev.not_iff.mpr hp) M)).cost hn)).mono
        (by simp [Dom.refl]))
  · intro i
    unfold n
    dominance only []

theorem fast_amp (hc : Ready h K c) (two : NoTwo h c)
    (round : Round h K c T) (e : Ext h K x)
    (tiny : Tiny h K c g x) (v : Bool) (hj : Ev (j ∈ modes c)) :
    Rate K x m (τ * ε) ((book h c k T g).amp v j - a • (book h c k T g).harmonic v j) := by
  apply via ((rotation hc e tiny v hj).add (unrotated hc tiny e two round v))
  intro _ y
  rw [sub_smul, one_smul, sub_add_sub_cancel]
  rfl

/-! ## Phase estimates

The formal constant term of the phase correction compared to base:
on outer same; inner difference costs radius there (above 1/k).
-/

theorem phase_delta (hc : Ready h K c) (e : Ext h K x)
    (v : Bool) :
    Rate K x m (a^2) (fun y =>
      chi c k (Lensing.branch v) (0, y) - h.chi (Lensing.branch v) y) := by
  let B₀ := Lensing.branch v
  obtain ⟨f, o⟩ := exists_on K x
  have r := phase_low (B₀ := B₀) hc e.toSite o
  cases f
  · apply r.congr
    evt [e.near, (hc.spec.outer 0 trivial).phase B₀ rfl] with hh ph
    filter_upwards [hh] with y hy
    rw [face, id_eq, ph y hy.1]; rfl
  · have d : K.g.Dom (rad x) (a^2) := by dominance only [o.s_inner, e.scale]
    apply (r.sub (((Lensing.chi_rate e.good v x e.punct).of_ordinary.cost e.to_m).mono d)).congr
    evt [e.near, (hc.spec.inner 0 trivial).phase B₀ rfl] with hh ph
    filter_upwards [hh] with y hy
    rw [face, ph _ (Hub.dilate_cyl.mpr (h.dom_cyl hy.1.1)) hy.2]
    simp [B₀, Lensing.sign]

theorem phase_move (hc : Ready h K c) (e : Ext h K x)
    (v : Bool) :
    Rate K x m (a^2*s) (branchPhase c k (Lensing.branch v) - Lensing.phase h v) := by
  apply ((phase_delta hc e v).mul e.toSite.scale).congr
  evt [e.rim] with hr
  filter_upwards [germ_s hr.le] with y hy
  rw [Pi.sub_apply, branchPhase, wavePhase, Lensing.phase, hy]
  ring

theorem phase_init (e : Ext h K x) (v : Bool) :
    ordinary.Sym ⊤ (Lensing.phase h v - Lens.signedTime v) x (cost x) (rad x ^ 2) := by
  simp only [sq]
  apply ((sym_rad (e.punct.mono (fun hx => hx.2))).mul (Lensing.chi_rate e.good v x e.punct)).congr
  evt []
  refine Eventually.of_forall (fun y => ?_)
  rw [Pi.sub_apply, Lensing.phase, Lens.signedTime]
  ring

theorem book_eik (hc : Ready h K c) (e : Ext h K x) (v : Bool) :
    Rate K x m (a^2*p) ((book h c k T g).eik h.ax v) :=
  eik_estimate hc e.toSite e.rim (Lensing.branch v)

/-! ## Specification -/

variable {U : Set Pt}

theorem ext_sub [Cur] (hu : U ⊆ h.dom) :
    Lens.exterior k U ⊆ h.punct :=
  fun _ hx => ⟨hu hx.1, (inv_pos.mpr K.pos).trans hx.2⟩

theorem tip_sub (hu : U ⊆ h.dom) :
    Lens.tipSet U ⊆ Lens.tipSet h.dom :=
  fun _ hx => ⟨hu hx.1, hx.2⟩

theorem smooth_book (hc : Ready h K c) (hh : h.Good)
    (ht : Regular K.g h.unit (T 1))
    (hu : U ⊆ h.dom) : Ev ((book h c k T g).Smooth k U) := by
  evt [Ev.forall_finite.mpr (fun v => (Lensing.tip_reg ht v).cOn),
    Ev.forall_finite.mpr (Lensing.amp_smooth hh ht), fine hc] with ht ha hf
  refine ⟨?_, ?_,
    fun v _ hx => Lensing.phase_smooth hh v _ (ext_sub hu hx),
    fun v _ hx => ha v _ (ext_sub hu hx),
    fun v _ hx => ht v _ (tip_sub hu hx)⟩
  · intro x hx
    exact contDiffAt_pi.mpr (fun l =>
      (hf.slow_cat K l (z := (0, x)) (hu hx)).chain (f := fun y => (0, y))
        (contDiffAt_const.prodMk contDiffAt_id))
  · intro v x hx
    have dx : CAt ⊤ (fun x : Pt => x 0) x := contDiffAt_pi.mp contDiffAt_id 0
    exact dx.add (cat_scale.mul
      ((hf.χ K (Lensing.branch v) (z := (0, x)) (hu hx.1)).chain (f := fun y => (0, y))
        (contDiffAt_const.prodMk contDiffAt_id)))

/-- Lens certificate for any placement of the screen metric in a
smooth field up to negligible errors (on the region U). -/
public theorem lens (hc : Ready h K c) (hh : h.Good)
    (round : Round h K c T) (two : NoTwo h c)
    {ℓ : ScalF} (scale : ∀ x ∈ h.dom,
      let q := h.ax.lab x
      CAt 1 ℓ q ∧ Raw.z (h.s.a q) = grad4 ℓ q)
    (hu : U ⊆ h.dom)
    (hs : Ev (∀ x ∈ U, CAt ⊤ g (h.ax.lab x)))
    (small : ∀ x : ℋ Pt, Ev (x ∈ U) → Tiny h K c g x) :
    ∃ F, Lens.Spec K U h.ax h.g g F (Lens.BeamEq h.s h.g) := by
  have ht := (Lensing.pilot round).regular
  have core (x : ℋ Pt) (hx : Ev (x ∈ Lens.core k U)) : Site h K x :=
    ⟨hh, hx.mono (fun h => hu h.1)⟩
  have ext (x : ℋ Pt) (hx : Ev (x ∈ Lens.exterior k U)) : Ext h K x :=
    ⟨⟨hh, hx.mono (fun h => hu h.1)⟩, hx.mono (fun h => by price [h.2, K.pos])⟩
  refine ⟨book h c k T g, ?_⟩
  exact {
    smooth := smooth_book hc hh ht hu
    metric x hx := by evt [hx, hs]; exact hs _ hx
    modes := has_modes hc
    size := size hc
    freq j hj := by
      apply Scale.Bd.of_dom
      simpa using freq_dom hc hj
    core_repr := (fine hc).mono (fun hf _ hx => read_inner hf K (hu hx.1) _ _)
    repr := (fine hc).mono (fun hf _ hx => read_outer hf K (hu hx.1) hx.2 _ _)
    core_mean x hx := (at_zero (mean_diff hc (core x hx))).cost (to_core (core x hx))
    core_fast j x hj hx := core_amp hc (core x hx) (small _ (hx.mono (·.1))) hj (hx.mono (·.2))
    mean x hx := (ext x hx).report (w := fun _ => a^2) (at_zero (mean_diff hc (ext x hx).toSite))
    fast v j hj x hx :=
      (ext x hx).report (w := fun r => Lens.parityScale k j * (k⁻¹/r + a^2))
        (fast_amp hc two round (ext x hx) (small _ (hx.mono (·.1))) v hj)
    phase₀ v x hx := phase_init (ext x hx) v
    phase v x hx := (ext x hx).report (w := fun r => a^2*r) (phase_move hc (ext x hx) v)
    eik v x hx := (ext x hx).report (w := fun r => a^2 * (k⁻¹/r)) (book_eik hc (ext x hx) v)
    A v x hx := Lensing.amp_cn hh ht v x (ext x hx).punct
    tip v z hz := (Lensing.tip_reg ht v).estimates z (hz.mono (fun h => tip_sub hu h))
    limit v x hx := (Lensing.amp_lim hh ht v x (ext x hx).punct).val
    match_tip := by evt []; simp [book, Lensing.tip, Lensing.branch, poleSign, Branch.sgn]
    sep := (Lensing.separated hh round).mono (fun h _ hx => h _ (ext_sub hu hx))
    wave := Ev.forall_finite.mpr fun v => by
      evt [Lensing.amp_smooth hh ht v, round.spin] with ha spin
      exact fun _ hx => Lensing.beam hh v ha (ext_sub hu hx) spin scale
  }

end Transmit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
