module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine.Matrix
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Choosing the transport and the weights

The vector field `wind` for transporting the phase shift agrees with the
null generator in a core and is extended throughout, outgoing wherever
needed. Because of this extension we work with a damping `stop` (zero
on the packet). For the L² estimates we will also use an age weight and,
in a higher estimate, a localization to the core.

* `Point`: pointwise assumptions
* `loss`: net damping, very strong outside
* `taper`: localization
* `stretch`: anisotropic norm for differentiating the transport equation;
  `Point.conn_small`: its deformation is dominated by damping. In
  particular we can use it in the core where we have to work with only
  mild decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll TensorLinear Ultra.Grow

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open _root_.Filter _root_.Set WJ Ultra

sb_fix_matrix

variable {ι : Type} [Fintype ι]

variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)} {x : Hy Vt}

structure Point (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι)) (x : Hy Vt) : Prop
    extends Site s z δ d x where
  swift : z = .torus → Swift s d.ε
  slow : z ≠ .torus → d.ε ≲ 1
  per : z = .torus → Ev d.Repeats

lemma Ready.point (r : Ready s z δ d) (hx : Ev (x ∈ d.here z)) : Point s z δ d x :=
  ⟨r.site x hx,r.swift,r.slow,r.per⟩

lemma h_pos (s : Scale) : Ev (0 < H s) := (hFacts s).2.left

lemma Ready.cell_point (r : Ready s z δ d) (hx : Ev (x ∈ d.cell z)) : Point s z δ d x :=
  r.point (hx.mono fun h => z.box_sub _ _ h)

open Real (smoothTransition)

def slowLog (h : ℝ) := √(Real.log h)

section
omit [Fintype ι]
variable (d : Engine ι) (h : ℝ)

def mask (x : Vt) := smoothTransition (9/2 - d.g.r x)

def pace (x : Vt) := tx 1 (sp (d.X x))

def fallback (x : Vt) := tx 1 (h • sp (d.n x))

/-- Field of transport, an extension of `X` from the core. -/
def wind (x : Vt) : Vt :=
  d.mask x • d.pace x + (1 - d.mask x) • d.fallback h x

lemma step (x : Vt) : d.wind h x 0 = 1 := by simp [wind,pace,fallback]

def mute (x : Vt) := smoothTransition (d.g.r x - 1)
def stop (x : Vt) := h^64 * d.mute x

def logW (x : Vt) := 2*d.ε*x 0 - slowLog h * d.age x
def W (x : Vt) := Real.exp (d.logW h x)

def changeW (x : Vt) := adv (d.wind h) (d.logW h) x
def loss (x : Vt) := 2*d.stop h x - d.changeW h x - divergence (d.wind h) x

def thread (x : Vt) := h^12 * d.mask x
def warp (x : Vt) := d.mask x • d.L x

def stretch (x : Vt) : M := 1 + (h^12) • d.warp x
def loosen (x : Vt) : M := 1 - (d.thread h x / (1 + d.thread h x)) • d.L x

def thrust (x : Vt) := adv (d.wind h) (d.stretch h) x +
  d.stretch h x * shear (d.wind h) x

def conn (x : Vt) := d.thrust h x * d.loosen h x

def gate (x : Vt) := smoothTransition (3 - d.g.r x)
def roof : Zone → Rf
  | .torus => fun _ => 1
  | .chamber .. => fun x => smoothTransition (d.b - x 0)
def taper (z : Zone) (x : Vt) := d.gate x ^ 10001 * d.roof z x

lemma W_pos (x : Vt) : 0 < d.W h x := Real.exp_pos _

lemma stop_zero {x : Vt} (p : d.g.r x ≤ 1) : d.stop h x = 0 := by
  rw [stop,mute,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr p),mul_zero]

lemma stop_full {x : Vt} (p : 2 ≤ d.g.r x) : d.stop h x = h^64 := by
  rw [stop,mute,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

lemma stop_nn (x : Vt) : 0 ≤ d.stop h x :=
  mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

lemma mask_one {x : Vt} (p : d.g.r x ≤ 7/2) : d.mask x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma mask_zero {x : Vt} (p : 9/2 ≤ d.g.r x) : d.mask x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma mask_range (x : Vt) : d.mask x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma gate_nn (x : Vt) : 0 ≤ d.gate x := Real.smoothTransition.nonneg _

lemma gate_one {x : Vt} (p : d.g.r x ≤ 2) : d.gate x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma roof_nn (z : Zone) (x : Vt) : 0 ≤ d.roof z x :=
  match z with
  | .torus => zero_le_one
  | .chamber .. => Real.smoothTransition.nonneg _

lemma taper_nn (z : Zone) (x : Vt) : 0 ≤ d.taper z x :=
  mul_nonneg (pow_nonneg (d.gate_nn x) _) (d.roof_nn ..)

lemma taper_top {z : Zone} (n : z ≠ .torus) {x : Vt} (e : x 0 = d.b) :
    d.taper z x = 0 := by
  cases z
  · exact (n rfl).elim
  simp only [taper,roof,e,sub_self,Real.smoothTransition.zero,mul_zero]

lemma taper_zero {x : Vt} (p : 3 ≤ d.g.r x) : d.taper z x = 0 := by
  rw [taper,gate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr p),
    zero_pow (by decide), zero_mul]

lemma thread_nn (x : Vt) : 0 ≤ d.thread h x :=
  mul_nonneg (by positivity) (d.mask_range x).1

lemma stretch_eq (x : Vt) : d.stretch h x = 1 + d.thread h x • d.L x := by
  rw [stretch,warp,thread,mul_smul]

lemma invert (x : Vt) : d.loosen h x * d.stretch h x = 1 := by
  have p : d.L x * d.L x = d.L x := (screen_screen _).proj
  have n : 0 < 1 + d.thread h x := add_pos_of_pos_of_nonneg one_pos (d.thread_nn h x)
  let c := d.thread h x
  have e : c / (1 + c) * (1 + c) = c := div_mul_cancel₀ _ n.ne'
  rw [loosen,stretch_eq]
  change (1 - (c / (1 + c)) • d.L x) * (1 + c • d.L x) = 1
  tensor_linear [p,e]

lemma conn_force (x : Vt) : d.conn h x * d.stretch h x = d.thrust h x := by
  rw [conn,mul_assoc,invert,mul_one]

end

lemma Ready.one (r : Ready s z δ d) (hx : Ev (x ∈ d.T)) (p : Ev (d.g.r x ≤ 2)) :
    Ev (d.taper z x = 1) := by
  have i : Ev (d.roof z x = 1) := by
    cases z
    · exact .of_forall rfl
    · filter_upwards [hx,r.early (by simp)] with _ m l
      have := l _ m
      exact Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [i,p] with _ j k
  rw [taper,j,d.gate_one k,mul_one,one_pow]

lemma ramp {f : Hy Rf}
    (c : Ev (ContDiffAt ℝ 3 f x)) (j : (‖f x‖ ≲ 1) → JetAt .base 2 (H s) f x) :
    Mint s (fun y => smoothTransition (f y)) x := by
  rcases cut 0 (f x) with i|i
  · rcases cut (f x) 1 with k|k
    · have b : ‖f x‖ ≲ 1 := by ugrow [i,k]
      exact (Mint.of_raw c b ((j2_of_jet (j b)).trans (by ugrow [hLarge s]))).post
        _ (fun _ => Real.smoothTransition.contDiffAt (n := 3))
    · exact (Mint.C 1).congr (filter_all _ =>
        ((¡c).continuousAt.eventually (lt_mem_nhds ¡k)).mono fun _ l =>
          Real.smoothTransition.one_of_one_le l.le)
  · exact (Mint.C 0).congr (filter_all _ =>
      ((¡c).continuousAt.eventually (gt_mem_nhds ¡i)).mono fun _ l =>
        Real.smoothTransition.zero_of_nonpos l.le)

omit [Fintype ι] in
lemma roof_mint : Mint s (d.roof z) x := by
  cases z
  · exact .C _
  · apply ramp (.of_forall (contDiffAt_const.sub (contDiff_apply ..).contDiffAt))
    intro b
    apply JetAt.mono (A := 1) _ (by ugrow [hLarge s])
    exact JetAt.of_hasFDerivAt (k := 1)
      (jetK (-(ContinuousLinearMap.proj 0) : Vt →L[ℝ] ℝ)) (Budget.bound_base.mpr b)
      (.of_forall (.of_forall fun _ => (hasFDerivAt_apply ..).const_sub _))

namespace Point

variable (p : Point s z δ d x)
include p

lemma radius_cd : Ev (ContDiffAt ℝ 3 d.g.r x) :=
  p.geo.cdr.mono fun c => c.of_le (by decide)

lemma radius_jet : JetAt .base 2 (H s) d.g.r x :=
  jet_of_j2 (p.geo.cdr.mono fun c => c.of_le (by decide)) p.geo.r

lemma fade (a : ℝ) : Mint s (fun y => smoothTransition (a - d.g.r y)) x :=
  ramp (p.radius_cd.mono fun c => contDiffAt_const.sub c)
    fun _ => ((jetK a).mono (by ugrow [hLarge s])).sub p.radius_jet

lemma mask_mint : Mint s d.mask x := p.fade _
lemma gate_mint : Mint s d.gate x := p.fade _

lemma taper_mint : Mint s (d.taper z) x :=
  (p.gate_mint.post (fun a => a^10001)
    (fun _ => contDiffAt_id.pow 10001)).mul roof_mint

lemma mute_mint : Mint s d.mute x :=
  ramp (p.radius_cd.mono fun c => c.sub contDiffAt_const)
    fun _ => p.radius_jet.sub ((jetK _).mono (by ugrow [hLarge s]))

lemma stop_cd : Ev (ContDiffAt ℝ 3 (d.stop (H s)) x) :=
  p.mute_mint.cd.mono fun c => contDiffAt_const.mul c

lemma stop_jet : JetAt .base 2 (H s^72) (d.stop (H s)) x :=
  (p.mute_mint.jet.const_smul (show H s^64 ≲[Budget.base] H s^64 from .rfl)).mono
    (by ugrow [])

lemma helm_mint : Mint s d.n x :=
  Mint.of_raw (p.cdn.mono fun c => c.of_le (by decide)) (Budget.bound_base.mp p.helm.val)
    ((j2_of_jet p.helm).trans (by ugrow [hLarge s]))

lemma fallback_cd : Ev (ContDiffAt ℝ 3 (d.fallback (H s)) x) :=
  p.helm_mint.space.cd.mono fun c => (txCLE 3).contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := (1:ℝ))).prodMk (c.const_smul (H s)))

lemma fallback_jet : JetAt .base 2 (H s) (d.fallback (H s)) x := by
  have j : JetAt .base 2 (H s) (fun y => H s • sp (d.n y)) x :=
    ((p.helm.map (spCLM 3)).const_smul (show H s ≲[Budget.base] H s from .rfl)).mono
      (by ugrow [])
  exact (((jetK (1:ℝ)).mono (by ugrow [hLarge s])).prodMk j).map
    (txCLE 3).toContinuousLinearMap

lemma live_or_zero :
    Live s z δ d x ∨ Ev (d.mask =ᶠ[𝓝 x] 0) := by
  rcases cut 5 (d.g.r x) with i|i
  · right
    filter_upwards [p.radius_cd,i] with _ c l
    have l' : 9/2 < d.g.r x := by linarith
    exact (c.continuousAt.eventually (lt_mem_nhds l')).mono fun _ g => d.mask_zero g.le
  · exact .inl ⟨p.toSite,i⟩

lemma masked {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Fn E)}
    (h : Live s z δ d x → Mint s f x) :
    Mint s (fun y => d.mask y • f y) x := by
  rcases p.live_or_zero with l|e
  · exact p.mask_mint.smul (h l)
  · exact (Mint.C 0).congr (e.mono fun g => g.mono fun y k => by simp [k])

lemma warp_mint : Mint s d.warp x := p.masked Live.screen_mint

lemma pilot_mint : Mint s (fun y => d.mask y • d.pace y) x :=
  p.masked fun l => (Mint.C _).cons l.ray_mint.space

lemma mask_rest : Mint s (fun y => 1 - d.mask y) x :=
  (Mint.C _).sub p.mask_mint

lemma wind_cd : Ev (ContDiffAt ℝ 3 (d.wind (H s)) x) :=
  filter_all _ => (¡p.pilot_mint.cd).add ((¡p.mask_rest.cd).smul ¡p.fallback_cd)

lemma wind_jet : JetAt .base 2 (H s^9) (d.wind (H s)) x :=
  (p.pilot_mint.jet.mono (by ugrow [hLarge s])).add
    ((p.mask_rest.jet.smul p.fallback_jet (.const _)).mono (by ugrow []))

lemma stretch_cd : Ev (ContDiffAt ℝ 3 (d.stretch (H s)) x) :=
  p.warp_mint.cd.mono fun c => contDiffAt_const.add (c.const_smul (H s^12))

lemma stretch_jet : JetAt .base 2 (H s^20) (d.stretch (H s)) x :=
  ((jetK _).mono (by ugrow [hLarge s])).add
    ((p.warp_mint.jet.const_smul (show H s^12 ≲[Budget.base] H s^12 from .rfl)).mono
      (by ugrow []))

lemma stretch_size : ‖d.stretch (H s) x‖ ≲ H s^20 :=
  Budget.bound_base.mp p.stretch_jet.val

lemma wind_size : ‖d.wind (H s) x‖ ≲ H s^9 :=
  Budget.bound_base.mp p.wind_jet.val

lemma shear_size : ‖shear (d.wind (H s)) x‖ ≲ H s^9 := by
  simp only [shear_norm]; exact grad_of_jet (jet1 1 p.wind_jet)

lemma div_size : divergence (d.wind (H s)) x ≲ H s^9 := by
  simp only [div_shear]
  mgrow [p.shear_size]

end Point

omit [Fintype ι] in
lemma loose_bound : ‖d.loosen (H s) x‖ ≲ 1 := by
  have n : Ev (0 ≤ d.thread (H s) x) := .of_forall (thread_nn ..)
  unfold loosen L screen
  mgrow [n]

lemma Live.pace_eq (l : Live s z δ d x) : Ev (d.pace =ᶠ[𝓝 x] d.X) :=
  l.germ.mono fun g => g.mono fun y c => by
    rw [pace,← c.step]
    exact tx_sp _

namespace Point

variable (p : Point s z δ d x)
include p

lemma fallback_out (edge : Ev (d.edge z δ x)) : High (d.n x ⬝ᵥ d.fallback (H s) x) := by
  have e : Ev (d.n x ⬝ᵥ d.fallback (H s) x =
      d.n x 0 + H s * (sp (d.n x) ⬝ᵥ sp (d.n x))) :=
    .of_forall (by intro; rw [dot_split,fallback]; simp [dotProduct_smul])
  unfold High
  mgrow [e,p.edge edge,p.helm_mint.val,hLarge s,h_pos s]

lemma wind_out (edge : Ev (d.edge z δ x)) : High (d.n x ⬝ᵥ d.wind (H s) x) := by
  rcases p.live_or_zero with l|e
  · exact (l.outward.mix (p.fallback_out edge) (.of_forall (mask_range d x))).congr
      (l.pace_eq.mono fun g => by
        rw [wind,g.eq_of_nhds,dotProduct_add,dotProduct_smul,dotProduct_smul]; rfl)
  · exact (p.fallback_out edge).congr
      (e.mono fun g => by simp [wind,g.eq_of_nhds])

lemma wind_outer (r : Ev (z.collar δ x)) :
    High (grad Phase.outer x ⬝ᵥ d.wind (H s) x) :=
  (p.wind_out (r.mono Or.inl)).congr (filter_all _ => by rw [(¡p.outer) ¡r])

lemma wind_inner (r : Ev (|d.σ x| ≤ 1 / 4)) :
    High (grad d.σ x ⬝ᵥ d.wind (H s) x) :=
  (p.wind_out (r.mono Or.inr)).congr (filter_all _ => by rw [(¡p.inner) ¡r])

lemma thrust_size : ‖d.thrust (H s) x‖ ≲ H s^29 := by
  unfold thrust adv
  mgrow [(JetAt.fderiv (k := 1) p.stretch_jet).val,p.shear_size,p.stretch_size,p.wind_size]

lemma conn_size : ‖d.conn (H s) x‖ ≲ H s^29 := by
  unfold conn
  mgrow [p.thrust_size,loose_bound (d := d) (s := s) (x := x)]

end Point

/-! ## Core -/

def Deep (d : Hy (Engine ι)) (x : Hy Vt) := Ev (d.g.r x < 7/2)

namespace Point

variable (p : Point s z δ d x)
include p

lemma live (i : Deep d x) : Live s z δ d x :=
  ⟨p.toSite,i.mono fun h => h.trans (by norm_num)⟩

lemma mask_on (i : Deep d x) : Ev (d.mask =ᶠ[𝓝 x] (fun _ => 1)) :=
  filter_all _ => ((¡p.radius_cd).continuousAt.eventually (gt_mem_nhds ¡i)).mono
    fun _ h => d.mask_one h.le

lemma flown (i : Deep d x) : Ev (d.wind (H s) =ᶠ[𝓝 x] d.X) := by
  filter_upwards [p.mask_on i,(p.live i).pace_eq] with _ m e
  filter_upwards [m,e] with y m e
  simp [wind,m,e]

lemma core (i : Deep d x) : Ev (d.wind (H s) x = d.X x) :=
  (p.flown i).mono fun e => e.eq_of_nhds

lemma taper_zone : Deep d x ∨ Ev (d.taper z =ᶠ[𝓝 x] 0) := by
  rcases cut (7/2) (d.g.r x) with i|i
  · right
    filter_upwards [p.radius_cd,i] with _ c i
    exact (c.continuousAt.eventually (lt_mem_nhds
      (show 3 < d.g.r x from (by norm_num : (3:ℝ) < 7/2).trans_le i))).mono
        fun _ h => d.taper_zero h.le
  · exact .inl i

end Point

lemma shear_congr {X Y : Vf} {x : Vt} (e : X =ᶠ[𝓝 x] Y) :
    shear X x = shear Y x := by
  simp [shear,jacmat,pd,e.fderiv_eq]

lemma div_congr {X Y : Vf} {x : Vt} (e : X =ᶠ[𝓝 x] Y) :
    divergence X x = divergence Y x := by
  rw [div_shear,div_shear,shear_congr e]

lemma split_screen {q v : Vt} {P N : M} {c : ℝ}
    (s : Screen P q) (e : N *ᵥ q = v) (n : 1 + c ≠ 0) :
    N * (1 - (c / (1 + c)) • P) =
      (1+c)⁻¹ • N + (c/(1+c)) • ((q ⬝ᵥ q)⁻¹ • Matrix.vecMulVec v q) := by
  rw [s.form,screen]
  have b : (1+c)⁻¹ + c/(1+c) = 1 := by field_simp
  tensor_linear [e,b]

namespace Point

variable (p : Point s z δ d x) (i : Deep d x)
include p i

lemma gain : divergence (d.wind (H s)) x ≲ 1 := by
  have e := (p.flown i).mono div_congr
  ugrow [e,(p.live i).div]

lemma warp_force : Ev (d.thrust (H s) x = shear d.X x +
    H s^12 • (adv d.X d.L x + d.L x * shear d.X x)) := by
  filter_upwards [p.mask_on i,p.flown i,(p.live i).screen_mint.diff] with _ m e c
  have g : d.stretch (H s) =ᶠ[𝓝 x] (fun y => 1 + H s^12 • d.L y) :=
    m.mono fun _ h => by simp [stretch,warp,h]
  rw [thrust,adv,adv,g.fderiv_eq,e.eq_of_nhds,shear_congr e,g.eq_of_nhds,
      fderiv_const_add,fderiv_fun_const_smul c]
  simp only [smul_apply,add_mul,one_mul,smul_add,smul_mul_assoc]
  abel

lemma warped : ‖d.thrust (H s) x‖ ≲ H s^12 := by
  have a : ‖shear d.X x‖ ≲ H s^8 := by
    simp only [shear_norm]; exact (p.live i).ray_mint.grad_le
  mgrow [a,p.warp_force i,(p.live i).adv_proj,(p.live i).flex,hLarge s]

lemma connection : ‖d.conn (H s) x‖ ≲ 1 := by
  have l := p.live i
  have e : Ev (d.conn (H s) x =
      (1 + H s^12)⁻¹ • d.thrust (H s) x + (H s^12 / (1 + H s^12)) •
        ((d.q x x ⬝ᵥ d.q x x)⁻¹ • Matrix.vecMulVec (adv d.X (d.q x) x) (d.q x x))) := by
    filter_upwards [l.optic,p.mask_on i,p.warp_force i] with _ o m t
    rw [conn,loosen,thread,m.eq_of_nhds,mul_one]
    refine split_screen o.char.screen ?_ (by positivity)
    rw [t,Matrix.add_mulVec,Matrix.smul_mulVec,o.follows,smul_zero,add_zero,o.push]
  mgrow [e,p.warped i,l.unit,l.adv_speed,hLarge s]

end Point

/-! ## Weight -/

lemma log_cost (s : Scale) :
    (1 ≺ Real.log (H s)) ∧ Ev (0 < Real.log (H s) ∧ Real.log (H s) ≤ H s) := by
  have h : Ev (1 < H s) := by ugrow [hLarge s,h_pos s]
  refine ⟨?_,(filter_all _ => ⟨Real.log_pos ¡h,Real.log_le_self (¡(h_pos s)).le⟩)⟩
  rintro ⟨C,q,b⟩
  have j : Ev (H s ≤ Real.exp C) :=
    filter_all _ => (Real.log_le_iff_le_exp ¡(h_pos s)).mp
      ((le_abs_self _).trans (by simpa using ¡b))
  exact (hLarge s) (by ugrow [h,j])

lemma slowLog_cost (s : Scale) :
    (1 ≺ slowLog (H s)) ∧ Ev (0 < slowLog (H s)) ∧ (slowLog (H s) ≲ H s) := by
  unfold slowLog
  ugrow [log_cost s]

def logSlope (d : Engine ι) (h : ℝ) (x : Vt) : Vt →L[ℝ] ℝ :=
  (2*d.ε) • ContinuousLinearMap.proj 0 - slowLog h • fderiv ℝ d.age x

omit [Fintype ι] in
lemma slope {d : Engine ι} {x : Vt} (c : DifferentiableAt ℝ d.age x) (h : ℝ) :
    HasFDerivAt (d.logW h) (d.logSlope h x) x :=
  ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 x).const_smul (2*d.ε)).sub (c.hasFDerivAt.const_smul (slowLog h))

namespace Point
variable (p : Point s z δ d x)
include p

lemma W_size : (d.W (H s) x ≲ H s * w d.ε x ^ 2) ∧
    (w d.ε x ^ 2 ≲ H s * d.W (H s) x) := by
  have i : Ev (|slowLog (H s) * d.age x| ≤ Real.log (H s)) := by
    unfold slowLog
    ugrow [p.clock.val,log_cost s]
  have j : Ev (0 < d.W (H s) x ∧ d.W (H s) x ≤ H s * w d.ε x ^ 2 ∧
      w d.ε x ^ 2 ≤ H s * d.W (H s) x) := by
    filter_upwards [i,h_pos s] with _ i q
    refine ⟨d.W_pos ..,?_⟩
    rw [W,logW,w,← Real.exp_nat_mul,Nat.cast_ofNat,mul_assoc]
    have e (a : ℝ) : H s * Real.exp a = Real.exp (Real.log (H s) + a) := by
      rw [Real.exp_add,Real.exp_log q]
    rw [e,e,Real.exp_le_exp,Real.exp_le_exp]
    rw [abs_le] at i
    constructor <;> linarith
  ugrow [j]

lemma speed : d.ε ≲ H s := by
  by_cases n : z = .torus
  · exact (p.swift n).bound
  · ugrow [p.slow n,hLarge s]

lemma log_jet : JetAt .base 1 (H s) (d.logSlope (H s)) x :=
  ((jetK (ContinuousLinearMap.proj 0 : Vt →L[ℝ] ℝ)).const_smul
    (show 2*d.ε ≲[Budget.base] H s by ugrow [p.speed]) |>.mono (by ugrow [])).sub
      ((p.clock.fderiv.const_smul (Budget.bound_base.mpr (slowLog_cost s).2.2)).mono (by ugrow []))

lemma log_cd : Ev (ContDiffAt ℝ 2 (d.logW (H s)) x) :=
  p.clock.cd.mono fun c => (contDiffAt_const.mul (contDiff_apply ..).contDiffAt).sub
    (contDiffAt_const.mul c)

lemma log_diff : Ev (HasFDerivAt (d.logW (H s)) (d.logSlope (H s) x) x) :=
  p.clock.cd.mono fun c => slope (c.differentiableAt (by decide)) _

lemma W_cd : Ev (ContDiffAt ℝ 2 (d.W (H s)) x) := p.log_cd.mono fun c => c.exp

lemma W_jet : JetAt .base 2 (H s^2 * d.W (H s) x) (d.W (H s)) x := by
  have g : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt (d.W (H s)) (d.W (H s) y • d.logSlope (H s) y) y) :=
    p.clock.cd.mono fun c => (c.eventually (by decide)).mono fun _ c' =>
      (slope (c'.differentiableAt (by decide)) _).exp
  have j : JetAt .base 0 (d.W (H s) x) (d.W (H s)) x :=
    JetAt.of_order_zero (p.W_cd.mono fun c => c.of_le (by decide)) (by ugrow [])
  have k := JetAt.of_hasFDerivAt (j.smul (jet1 0 p.log_jet) (.const _))
    (by ugrow [hLarge s]) g
  exact (JetAt.of_hasFDerivAt (k.smul p.log_jet (.const _))
    (by ugrow [hLarge s]) g).mono (by ugrow [])

lemma change_eqn :
    Ev (d.changeW (H s) x = 2*d.ε - slowLog (H s) * (grad d.age x ⬝ᵥ d.wind (H s) x)) :=
  p.log_diff.mono fun h => by
    rw [changeW,adv,h.fderiv,logSlope,grad_dot]
    simp [step]

lemma adv_W :
    Ev (adv (d.wind (H s)) (d.W (H s)) x = d.W (H s) x * d.changeW (H s) x) :=
  p.log_cd.mono fun c => by
    unfold adv W
    rw [(c.differentiableAt (by decide)).hasFDerivAt.exp.fderiv]; rfl

lemma change_bound : d.changeW (H s) x ≲ H s^10 := by
  mgrow [p.change_eqn,p.speed,slowLog_cost s,hLarge s,p.wind_size,grad_of_jet (jet1 1 p.clock)]

lemma deep_change (i : Deep d x) :
    (1 ≺ d.changeW (H s) x) ∧ Ev (d.changeW (H s) x < 0) := by
  by_cases n : z = .torus
  · have e : Ev (d.changeW (H s) x = 2*d.ε) := by
      filter_upwards [p.per n,p.change_eqn] with _ a e
      rw [e,a.age,grad_dot,fderiv_zero]
      simp
    ugrow [e,(p.swift n).neg,(p.swift n).fast]
  · have j : High (grad d.age x ⬝ᵥ d.wind (H s) x) :=
      ((p.live i).rises n).congr ((p.core i).mono fun e => by rw [e])
    ugrow [j.1,j.2,p.change_eqn,p.slow n,slowLog_cost s]

lemma full (f : Ev (2 ≤ d.g.r x)) :
    (H s^64 ≲ d.loss (H s) x) ∧ Ev (0 < d.loss (H s) x) := by
  have g := f.mono (d.stop_full (H s))
  unfold loss
  ugrow [p.change_bound,p.div_size,hLarge s,g]

lemma loss_large :
    (1 ≺ d.loss (H s) x) ∧ Ev (0 < d.loss (H s) x) := by
  rcases cut 2 (d.g.r x) with i|i
  · ugrow [p.full i,hLarge s]
  · have k : Deep d x := i.mono fun l => l.trans (by norm_num)
    have n : Ev (0 ≤ d.stop (H s) x) := .of_forall (stop_nn ..)
    unfold loss
    ugrow [p.deep_change k,p.gain k,n]

lemma conn_small : ‖d.conn (H s) x‖ ≺ d.loss (H s) x := by
  rcases cut 2 (d.g.r x) with i|i
  · ugrow [p.full i,hLarge s,p.conn_size]
  · have k : Deep d x := i.mono fun l => l.trans (by norm_num)
    ugrow [p.connection k,p.loss_large]

end Point

omit [Fintype ι] in
lemma roof_adv (d : Engine ι) (z : Zone) (h : ℝ) (x : Vt) :
    adv (d.wind h) (d.roof z) x ≤ 0 := by
  cases z
  · simp [adv,roof]
  · have j := ((Real.smoothTransition.contDiffAt (n := 1)
      (x := d.b - x 0)).differentiableAt (by decide)).hasDerivAt
    have g := j.comp_hasFDerivAt x ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 x).const_sub d.b)
    change fderiv ℝ (smoothTransition ∘ fun y => d.b - y 0) x _ ≤ 0
    rw [g.fderiv]
    simpa [step] using Real.smoothTransition.monotone.deriv_nonneg (x := d.b - x 0)

lemma max_rule (a : Hy ℝ) : Ev (a ≤ max a 0 ∧ 0 ≤ max a 0 ∧
    (max a 0 = a ∨ max a 0 = 0)) :=
  .of_forall ⟨le_max_left ..,le_max_right ..,max_choice ..⟩

lemma adv_mul {f g : Rf} {x : Vt} (X : Vf)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    adv X (fun y => f y * g y) x = adv X f x * g x + f x * adv X g x := by
  simp [adv,fderiv_fun_mul df dg]; ring

lemma adv_pow {f : Rf} {x : Vt} (X : Vf) (n : ℕ) (df : DifferentiableAt ℝ f x) :
    adv X (fun y => f y ^ n) x = n * f x ^ (n-1) * adv X f x := by
  rw [adv,fderiv_fun_pow n df,nsmul_eq_mul]; rfl

namespace Point

variable (p : Point s z δ d x)
include p

lemma taper_adv_le :
    Ev (adv (d.wind (H s)) (d.taper z) x ≤
      10001 * d.gate x ^ 10000 * adv (d.wind (H s)) d.gate x * d.roof z x) := by
  filter_upwards [p.gate_mint.diff,
    (roof_mint (d:=d) (x:=x) (s:=s) (z:=z)).diff] with _ g r
  unfold taper
  rw [adv_mul _ (g.fun_pow _) r,adv_pow _ _ g]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (gate_nn ..) _) (roof_adv ..))

lemma gate_adv_size : adv (d.wind (H s)) d.gate x ≲ H s^17 := by
  unfold adv
  mgrow [p.gate_mint.fd,p.wind_size]

lemma gate_adv_zero (i : Ev (d.g.r x < 2)) :
    Ev (adv (d.wind (H s)) d.gate x = 0) := by
  filter_upwards [i,p.radius_cd] with _ i c
  have g : d.gate =ᶠ[𝓝 x] (fun _ => 1) :=
    (c.continuousAt.eventually (gt_mem_nhds i)).mono fun _ l => d.gate_one l.le
  simp [adv,g.fderiv_eq]

lemma taper_adv :
    max (adv (d.wind (H s)) (d.taper z) x) 0 ≺₀
      d.loss (H s) x * d.taper z x + (H s^300000)⁻¹ := by
  have b := max_rule (adv (d.wind (H s)) (d.taper z) x)
  rcases cut 2 (d.g.r x) with i|i
  · have f : Ev (0 ≤ d.taper z x ∧ d.taper z x = d.gate x ^ 10001 * d.roof z x) :=
      .of_forall ⟨taper_nn ..,rfl⟩
    ugrow [b,p.full i,hLarge s,f,p.taper_adv_le,p.gate_adv_size,
      (roof_mint (d:=d) (x:=x) (s:=s) (z:=z)).val]
  · ugrow [b,p.taper_adv_le,p.gate_adv_zero i]

end Point

lemma grid {E : Type} {f : Fn E} (h : Periodic f) (x : Vt) (k : Micro.Λ 3) :
    f (x + lattice k) = f x := periodic_iff.mp h x k

lemma Ready.repeats (r : Ready s z δ d) : Ev (z = .torus → d.Repeats) :=
  ev_imp.mpr fun e => r.per (ev_const.mp e)

namespace Repeats
omit [Fintype ι]
variable {d : Engine ι} (r : d.Repeats) (h : ℝ)
include r

lemma p_per : Periodic d.p := r.g.φ.grad
lemma n_per : Periodic d.n := by rw [r.n]; exact .const _
lemma L_per : Periodic d.L := r.p_per.comp _
lemma mask_per : Periodic d.mask := r.g.r.comp (fun a => smoothTransition (9/2 - a))

lemma G_per : Periodic d.G :=
  periodic_iff.mpr fun _ _ => by simp only [G,grid r.g.g_,grid r.p_per]

lemma X_per : Periodic d.X :=
  periodic_iff.mpr fun _ _ => by simp only [X,grid r.G_per,grid r.p_per]

lemma mass_per : Periodic d.mass :=
  periodic_iff.mpr fun _ _ => by simp only [mass,grid r.G_per,grid r.p_per]

lemma wind_per : Periodic (d.wind h) :=
  periodic_iff.mpr fun _ _ => by
    simp only [wind,pace,fallback,grid r.mask_per,grid r.X_per,grid r.n_per]

lemma stop_per : Periodic (d.stop h) :=
  periodic_iff.mpr fun _ _ => by simp only [stop,mute,grid r.g.r]

lemma stretch_per : Periodic (d.stretch h) :=
  periodic_iff.mpr fun _ _ => by simp only [stretch,warp,grid r.mask_per,grid r.L_per]

lemma W_per : Periodic (d.W h) :=
  periodic_iff.mpr fun _ _ => by simp [W,logW,r.age,lattice]

lemma taper_per (z : Zone) : Periodic (d.taper z) :=
  periodic_iff.mpr fun _ _ => by
    simp only [taper,gate,grid r.g.r]
    cases z <;> simp [roof,lattice]

end Repeats

/-! ## Dot product calculus -/

def he (f : Rf) (x : Vt) : M := Matrix.of (hess f x)

def contracted (u : Hess (ι → ℝ)) (v : ι → ℝ) : M :=
  Matrix.of fun i j => u i j ⬝ᵥ v

def crossed (a b : Fin 4 → ι → ℝ) : M :=
  Matrix.of fun i j => a i ⬝ᵥ b j

def lower (f g : Field ι) (x : Vt) : M :=
  contracted (hess f x) (g x) + crossed (grad f x) (grad g x) +
    (crossed (grad f x) (grad g x))ᵀ

section
variable {f g : Field ι} {x : Vt}

lemma grad_dotting (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    grad (fun y => f y ⬝ᵥ g y) x =
      Matrix.of (grad f x) *ᵥ g x + Matrix.of (grad g x) *ᵥ f x := by
  funext i
  rw [grad,pd_dotProduct df dg,dotProduct_comm (f x)]
  rfl

lemma he_dotting (cf : ContDiffAt ℝ 2 f x) (cg : ContDiffAt ℝ 2 g x) :
    he (fun y => f y ⬝ᵥ g y) x =
      lower f g x + contracted (hess g x) (f x) := by
  ext i j
  have df := cf.differentiableAt (by decide)
  have dg := cg.differentiableAt (by decide)
  have ef := (cf.pd j (m:=1) le_rfl).differentiableAt (by decide)
  have eg := (cg.pd j (m:=1) le_rfl).differentiableAt (by decide)
  have e : pd j (fun y => f y ⬝ᵥ g y) =ᶠ[𝓝 x]
      (fun y => pd j f y ⬝ᵥ g y) + (fun y => f y ⬝ᵥ pd j g y) :=
    ((cf.eventually (by decide)).and (cg.eventually (by decide))).mono fun _ h =>
      pd_dotProduct (h.1.differentiableAt (by decide)) (h.2.differentiableAt (by decide))
  change pd i (pd j (fun y => f y ⬝ᵥ g y)) x =
    pd i (pd j f) x ⬝ᵥ g x + pd i f x ⬝ᵥ pd j g x +
    pd j f x ⬝ᵥ pd i g x + pd i (pd j g) x ⬝ᵥ f x
  rw [e.pd_eq,pd_add (ef.dotProduct dg) (df.dotProduct eg),
      pd_dotProduct ef dg,pd_dotProduct df eg,dotProduct_comm (f x)]
  abel

lemma box_dotting (A : M) (cf : ContDiffAt ℝ 2 f x) (cg : ContDiffAt ℝ 2 g x) :
    A ⋈ he (fun y => f y ⬝ᵥ g y) x = A ⋈ lower f g x + boxJet A (hess g x) ⬝ᵥ f x := by
  rw [he_dotting cf cg]
  simp [cross,contracted,boxJet,mul_add,Finset.sum_add_distrib,
    sum_dotProduct,smul_dotProduct]

lemma init_dotting (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (h : j1 g x = 0) :
    j1 (fun y => f y ⬝ᵥ g y) x = 0 := by
  have k : g x = 0 := congrArg Prod.fst h
  have i : grad g x = 0 := congrArg Prod.snd h
  simp [j1,grad_dotting df dg,i,k]

end

lemma mat_bound {A : Hy M} {r : Hy ℝ} (h : ∀ i j : Fin 4, ‖A i j‖ ≲ r) : ‖A‖ ≲ r :=
  pi_bound fun i => pi_bound (h i)

lemma contracted_le (u : Hy (Hess (ι → ℝ))) (v : Hy (ι → ℝ)) :
    ‖contracted u v‖ ≲ ‖u‖ * ‖v‖ := by
  refine mat_bound fun i j => ?_
  change ‖u i j ⬝ᵥ v‖ ≲ _
  have : Ev (‖u i j‖ ≤ ‖u‖) :=
    .of_forall ((norm_le_pi_norm ..).trans (norm_le_pi_norm ..))
  mgrow [this]

lemma crossed_le (a b : Hy (Fin 4 → ι → ℝ)) :
    ‖crossed a b‖ ≲ ‖a‖ * ‖b‖ := by
  refine mat_bound fun i j => ?_
  change ‖a i ⬝ᵥ b j‖ ≲ _
  have : Ev (‖a i‖ ≤ ‖a‖ ∧ ‖b j‖ ≤ ‖b‖) :=
    .of_forall ⟨norm_le_pi_norm ..,norm_le_pi_norm ..⟩
  mgrow [this]

lemma lower_le (f g : Hy (Field ι)) (x : Hy Vt) :
    ‖lower f g x‖ ≲ ‖j2 f x‖ * ‖j1 g x‖ := by
  unfold lower j2 j1
  mgrow [contracted_le (hess f x) (g x),crossed_le (grad f x) (grad g x)]

/-! ## Source -/

def fuel (d : Engine ι) (x : Vt) :=
  d.mask x • ((-1/2 : ℝ) • ((d.mass x)⁻¹ • d.g.μ x))

def source (d : Engine ι) (U : Field ι) (x : Vt) := d.fuel x ⬝ᵥ U x

lemma Repeats.source_per {d : Engine ι} {U : Field ι}
    (r : d.Repeats) (g : Periodic U) : Periodic (d.source U) :=
  periodic_iff.mpr fun _ _ => by
    simp only [source,fuel,grid r.mask_per,grid r.mass_per,grid r.g.μ,grid g]

lemma Live.mu_cd (l : Live s z δ d x) : Ev (ContDiffAt ℝ 3 d.g.μ x) :=
  l.beam.cdμ.mono fun c => c.of_le (by decide)

lemma Live.mu_jet (l : Live s z δ d x) : JetAt .base 2 (H s) d.g.μ x :=
  jet_of_j2 (l.mu_cd.mono fun c => c.of_le (by decide)) l.beam.μ

lemma Live.mu_size (l : Live s z δ d x) : ‖d.g.μ x‖ ≲ H s :=
  Budget.bound_base.mp l.mu_jet.val

lemma Live.mu_mint (l : Live s z δ d x) :
    Mint s (fun y => (H s)⁻¹ • d.g.μ y) x :=
  Mint.of_raw (l.mu_cd.mono fun c => c.const_smul _) (by vgrow [l.mu_size])
    (j2_of_jet ((l.mu_jet.const_smul (show (H s)⁻¹ ≲[Budget.base] (H s)⁻¹ from .rfl)).mono
      (by ugrow [hLarge s])))

namespace Point
variable (p : Point s z δ d x)
include p

lemma mixture : Mint s (fun y => d.mask y •
    ((-1/2 : ℝ) • (((H s)⁻¹ * (d.mass y)⁻¹) • ((H s)⁻¹ • d.g.μ y)))) x :=
  p.masked fun l => (Mint.C _).smul (l.in_mass.smul l.mu_mint)

lemma fuel_supply :
    Ev (ContDiffAt ℝ 3 d.fuel x) ∧ ‖j2 d.fuel x‖ ≲ H s ^ 10 := by
  let f : Hy (Field ι) := fun y => d.mask y •
    ((-1/2 : ℝ) • (((H s)⁻¹ * (d.mass y)⁻¹) • ((H s)⁻¹ • d.g.μ y)))
  have i : Mint s f x := p.mixture
  have g : Ev (d.fuel =ᶠ[𝓝 x] (fun y => H s ^ 2 • f y)) :=
    (h_pos s).mono fun e => .of_forall fun y => by
      simp only [fuel,f,← mul_smul]
      congr 1; field_simp
  exact ⟨(filter_all _ => ((¡i.cd).const_smul (H s ^ 2)).congr_of_eventuallyEq ¡g),
    j2_of_jet (((i.jet.const_smul (show H s^2 ≲[Budget.base] H s^2 from .rfl)).mono
      (by ugrow [])).congr g)⟩

lemma fuel_cd : Ev (ContDiffAt ℝ 2 d.fuel x) :=
  p.fuel_supply.1.mono fun c => c.of_le (by decide)

lemma source_cd {U : Hy (Field ι)} (c : Ev (ContDiffAt ℝ 3 U x)) :
    Ev (ContDiffAt ℝ 3 (d.source U) x) :=
  filter_all _ => (¡p.fuel_supply.1).dotProduct ¡c

lemma burns (U : Hy (Field ι)) (i : Deep d x) :
    Ev (-2*d.mass x * d.source U x = d.g.μ x ⬝ᵥ U x) := by
  filter_upwards [p.mask_on i,(p.live i).mass_ne] with _ g n
  rw [source,fuel,g.eq_of_nhds,one_smul,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul]
  field_simp

end Point

variable {U : Hy (Field ι)} {f Y : Hy Rf}

/-- Pointwise budget for the forcing in the phase-shift equation. -/
structure Load (s : Scale) (d : Hy (Engine ι)) (f : Hy Rf) (x : Hy Vt) (a : Hy ℝ) : Prop where
  val : f x ≲ H s ^ 10 * a
  grad : ‖grad f x‖ ≲ H s ^ 10 * a
  he : ‖he f x‖ ≲ s.K * H s ^ 10 * a
  box : d.A x ⋈ Engine.he f x ≲ H s ^ 10 * a

structure Fueled (s : Scale) (z : Zone) (d : Hy (Engine ι)) (f : Hy Rf) : Prop where
  cd : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 3 f x)
  cold : Ev (d.Cold (d.here z) f)
  per : Ev (z.repeats f)
  load : Often z d (fun x A => Load s d f x (amplitude d.ε x A))

lemma soft_cd (u : Soft s z d U) (hx : Ev (x ∈ d.here z)) :
    Ev (ContDiffAt ℝ 3 U x) :=
  filter_all _ => (¡u.cd) _ ¡hx

lemma source_load (p : Point s z δ d x) {a : Hy ℝ}
    (cd : Ev (ContDiffAt ℝ 3 U x))
    (g : ‖j1 U x‖ ≲ 1 * a) (h : ‖hess U x‖ ≲ s.K * a)
    (b : ‖d.op U x‖ ≲ 1 * a) : Load s d (d.source U) x a := by
  have low : ‖lower d.fuel U x‖ ≲ H s ^ 10 * a := by
    ugrow [lower_le d.fuel U x,g,p.fuel_supply.2]
  have j := p.fuel_supply.2
  unfold j2 at j
  unfold j1 at j g
  have t : Ev (ContDiffAt ℝ 2 d.fuel x ∧ ContDiffAt ℝ 2 U x) :=
    filter_all _ => ⟨¡p.fuel_cd,(¡cd).of_le (by decide)⟩
  unfold source
  constructor
  · mgrow [j,g]
  · have e := t.mono fun t =>
      grad_dotting (t.1.differentiableAt (by decide)) (t.2.differentiableAt (by decide))
    mgrow [e,j,g]
  · have e := t.mono fun t => he_dotting t.1 t.2
    vgrow [e,low,contracted_le (hess U x) (d.fuel x),h,j,hFacts s]
  · have e := t.mono fun t => box_dotting (d.A x) t.1 t.2
    unfold op at b
    mgrow [e,j,low,b,p.lip.val]

lemma Ready.fueled (r : Ready s z δ d) (u : Soft s z d U) : Fueled s z d (d.source U) where
  cd := ev_forall.mpr fun _ => ev_imp.mpr fun hx => (r.point hx).source_cd (soft_cd u hx)
  cold := by
    have c : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 2 d.fuel x) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hx => (r.point hx).fuel_cd
    filter_upwards [c,u.cd,u.cold] with _ c g h
    exact ⟨fun x hx b => init_dotting ((c x hx).differentiableAt (by decide))
      ((g x hx).differentiableAt (by decide)) (h.init x hx b),
      fun x hx l => by rw [source,h.off x hx l,dotProduct_zero]⟩
  per := filter_all _ => fun t => ((¡r.repeats) t).source_per ((¡u.per) t)
  load := by
    majorize [often z d,u.bill.point,u.hessian.point,u.wave.point] with x A hx g h b
    exact source_load (r.point hx) (soft_cd u hx) g h b

structure Flight (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι)) (f Y : Hy Rf) : Prop where
  ready : Ready s z δ d
  fuel : Fueled s z d f
  shift : Ev (Shift z d.a d.b d.σ (d.wind (H s)) (d.stop (H s)) f Y)

lemma Ready.launch (r : Ready s z δ d) (u : Fueled s z d f) :
    ∃ Y : Hy Rf, Flight s z δ d f Y := by
  have cd : Ev (∀ x ∈ d.here z,
      ContDiffAt ℝ 3 (d.wind (H s)) x ∧ ContDiffAt ℝ 3 (d.stop (H s)) x ∧
      DifferentiableAt ℝ d.σ x ∧
      (|d.σ x| ≤ 1 / 4 → 0 < grad d.σ x ⬝ᵥ d.wind (H s) x) ∧
      (z.collar δ x → 0 < grad Phase.outer x ⬝ᵥ d.wind (H s) x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have p := r.point hx
    exact p.wind_cd.and (p.stop_cd.and
      ((p.rim.cd.mono fun c => c.differentiableAt (by decide)).and
        ((ev_imp.mpr fun i => (p.wind_inner i).1).and
          (ev_imp.mpr fun i => (p.wind_outer i).1))))
  have e : Ev (∃ Y, Shift z d.a d.b d.σ (d.wind (H s)) (d.stop (H s)) f Y) :=
    filter_all _ => Phase.shift r.width (step _ _)
      ⟨(fun t => ((¡r.repeats) t).wind_per _),(fun t => ((¡r.repeats) t).stop_per _),¡u.per⟩
      (fun x hx =>
        have i := (¡cd) x hx
        ⟨i.1,i.2.1,(¡u.cd) x hx,i.2.2.1,(¡u.cold).off x hx,i.2.2.2⟩)
  obtain ⟨Y,b⟩ := ev_exists.mp e
  exact ⟨Y,r,u,b⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine
