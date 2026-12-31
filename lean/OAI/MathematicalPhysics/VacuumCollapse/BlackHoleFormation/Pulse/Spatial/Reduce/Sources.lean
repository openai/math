module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.ModelProof
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLinearity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Sources for the error system

Background fields for both curvature and connection, and
the size of their defects in the reduced equations.
The background uses an approximate (linear Kerr)
solution plus a curvature field solving an **exact**
linear equation at Minkowski.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce

set_option autoImplicit false

noncomputable section
open scoped SmoothBranching.Ultra.Grow

open AP Set Filter SmoothBranching.Ultra
open Entropy hiding V
open AP.KP.Rad
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Background and residual structure

The background is the linear Kerr model plus an exact flat critical
solution added to curvature. The model's defect is quadratic in spin;
this in particular means that (in the application's small-spin regime)
we can stay closer to it than to Schwarzschild.
-/

section
public structure SmoothPair (c : Pt → Conn) (v : Pt → W) (p : Pt) : Prop where
  conn : ContDiffAt ℝ ∞ c p
  curv : ContDiffAt ℝ ∞ v p
  degC : DegZero c p
  degV : DegZero v p

/-! ### Linear Kerr as a function of parameters -/

@[expose] public section

abbrev Pad := (ℝ × AP.Pt) × SmoothBranching.V 3

def approx (z : Pad) : State := KP.model z.1.1 z.2 z.1.2

private def defect (z : Pad) : State := apRes 1 1 (KP.model z.1.1 z.2) z.1.2

variable (a : SmoothBranching.V 3)

def moment (p : Pt) := weight 0 32 p • ((-3 : ℝ) • a)

def feed (p : Pt) : Pad := ((weight 0 16 p, seat p), moment a p)

private theorem lk_balanced (p : Pt) :
    balanced (lk a) p = KP.model (weight 0 16 p) (moment a p) := by
  funext y
  rw [balanced, lk, KP.model_zoom _ _ (Real.exp_pos _).ne', moment,
    show 32 = 16 + 16 from rfl, weight_add, weight_16, Real.exp_neg, mul_one, pow_two]

theorem lk_cyl (p : Pt) : cyl (lk a) p = approx (feed a p) := by
  rw [← balanced_seat, lk_balanced]
  rfl

end

section
variable [KP.ModelTheory]

private theorem cd_approx {z : Pad} (hz : z.1.2.u ≠ 0) :
    ContDiffAt ℝ ∞ approx z :=
  (KP.ModelTheory.smooth _ _ _ hz).comp z
    (f := fun z => (z.1.1, z.2, z.1.2))
    (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))

private theorem cd_defect {y : ℝ × AP.Pt} (hy : y.2.u ≠ 0) :
    ContDiffAt ℝ ∞ defect (y, 0) := by
  have h : ContDiffAt ℝ ∞ (fun z : (ℝ × SmoothBranching.V 3) × AP.Pt =>
      apRes 1 1 (KP.model z.1.1 z.1.2) z.2) ((y.1, 0), y.2) := by
    refine apLaw_sound.cd_joint_resid
      (a₀ := fun _ => apParam 1 1) (u₀ := fun z => KP.model z.1 z.2)
      (x := ((y.1, (0 : SmoothBranching.V 3)), y.2)) (n := ∞) ?_ ?_ (by simp) le_rfl ?_
    · exact contDiffAt_const.prodMk (contDiffAt_snd.fst.snd.prodMk contDiffAt_const)
    · exact (KP.ModelTheory.smooth _ _ _ hy).comp ((y.1, (0 : SmoothBranching.V 3)), y.2)
        (f := fun z => (z.1.1, z.1.2, z.2))
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    · exact KP.good_model y.1 0 y.2
  unfold defect
  exact h.fun_comp (y, 0) (f := fun z => ((z.1.1, z.2), z.1.2))
    ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)

variable {y : ℝ × AP.Pt}

private theorem defect_zero (hy : y.2.u ≠ 0) :
    defect (y, 0) = 0 ∧ ∀ a, fderiv ℝ defect (y, 0) (0, a) = 0 := by
  have err (a : SmoothBranching.V 3) :
      let g := defect ∘ (fun t : ℝ => (y, t • a))
      g 0 = 0 ∧ HasDerivAt g 0 0 := by
    dsimp only
    simp only [Function.comp_def, defect, apRes_reduceMap (KP.ModelTheory.diff _ _ _ hy)]
    exact KP.throughFirst _ _ hy reduceMap
  refine ⟨by simpa using (err 0).1, fun a => ?_⟩
  have h : HasDerivAt (fun t : ℝ => (y, t • a)) (0, a) 0 :=
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a)
  have hd := ((cd_defect hy).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt_of_eq 0 h (by simp)).unique (err a).2

end

/-! ### The chosen background -/

@[expose] public section

def lead (H : Crit) (p : Pt) := weight 0 16 p • H p

variable (a : SmoothBranching.V 3) (H : Crit)

def cone := cylC (lk a)
def wave (p : Pt) := cylW (lk a) p + lead H p

theorem error_conn (s : Raw) (p : Pt) :
    cylC s p - cone a p = connErr a s p := rfl

theorem error_curv (s : Raw) (p : Pt) :
    cylW s p - wave a H p = weylErr a H s p := by
  rw [wave, lead, weight_16, ← sub_sub]
  rfl

theorem reg_cone (p : Pt) : Reg (p.x, cone a p) := by
  rw [cone, cylC, lk_cyl]
  have h : SameFrame (State.ofConn (approx (feed a p)).conn 0) (approx (feed a p)) := rfl
  unfold Reg
  rw [h.good]
  exact KP.good_model (weight 0 16 p) (moment a p) (seat p)

end

variable {p : Pt} {H : Crit}

private theorem cd_lead (hg : H.Good) (hp : p.Work) :
    ContDiffAt ℝ ∞ (lead H) p := (cd_weight _ _).smul (hg.cd _ hp)

public theorem smooth_cyl {s : Raw} (hc : ContDiffAt ℝ ∞ s p.ap) (he : EquivAt s p.ap) :
    SmoothPair (cylC s) (cylW s) p :=
  ⟨cd_cylC hc, cd_cylW hc, fun _ hr => congrArg State.conn (deg_cyl he _ hr),
    fun _ hr => congrArg State.psi (deg_cyl he _ hr)⟩

variable [KP.ModelTheory] (a : SmoothBranching.V 3)

private theorem cd_lk (hp : p.q ≠ 0) : ContDiffAt ℝ ∞ (lk a) p.ap :=
  KP.ModelTheory.cd _ _ _ hp

public theorem smooth_bg (hg : H.Good) (hp : p.Work) :
    SmoothPair (cone a) (wave a H) p := by
  have h := smooth_cyl (cd_lk a hp.2)
    (KP.ModelTheory.equiv 1 ((-3 : ℝ) • a) _ hp.2)
  refine ⟨h.conn, h.curv.add (cd_lead hg hp), h.degC, fun r hr => ?_⟩
  unfold wave lead
  rw [h.degV r hr]
  exact congrArg (fun v => cylW (lk a) p + weight 0 16 p • v) (hg.homog p hp _ hr)

/-! ### Residuals -/

private theorem rRes_bg (hp : p.q ≠ 0) :
    rRes (cone a) (wave a H) p =
      (defect (feed a p)).conn - rad (p.x, cone a p) (lead H p) := by
  have h := rRes_cyl (cd_lk a hp)
  rw [lk_balanced] at h
  rw [rRes, wave, map_add, ← sub_sub]
  exact congrArg (· - _) h

private theorem bRes_bg (hg : H.Good) (hp : p.Work) :
    bRes (cone a) (wave a H) p =
      (defect (feed a p)).psi +
        (bia (p.x, cone a p) - bia (p.x, mink)) (jet (lead H) p) := by
  have hc := cd_lk a hp.2
  have h := bRes_cyl hc
  have z : bia (p.x, mink) (jet (lead H) p) = 0 := critical hg hp
  rw [lk_balanced] at h
  rw [sub_apply, z, sub_zero]
  unfold bRes wave
  rw [jet_add ((cd_cylW hc).differentiableAt (by simp))
    ((cd_lead hg hp).differentiableAt (by simp)), map_add]
  exact congrArg (· + _) h

end

/-!
## Weights and observation points

Let l be the left edge. We use weights with a common extra factor σ(l)⁻¹,
to let the *scaled* data be small also when doing persistence at high orders.
The conversion in either direction is uniform at arbitrary t.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {d α l : Hy ℝ} {p : Hy Pt}

/-! ### Weight jets -/

private theorem jet_exp (c : ℝ) (b : Hy ℝ) :
    JetAt .base k (Real.exp (c * p.t + b)) (fun y => Real.exp (c * y.t + b)) p := by
  have hn : Near (𝓝 0) (-p + p) := by simpa only [neg_add_cancel] using Near.const (0 : Pt)
  have cd : ContDiffAt ℝ k (fun y : Pt => Real.exp (c * y.t)) 0 :=
    (contDiffAt_const.mul contDiffAt_fst.fst).exp
  have h := ((JetAt.of_near (b := .base) cd hn).comp_add_left (-p)).const_smul
    (.refl (Real.exp (c * p.t + b)))
  simp only [mul_one] at h
  refine h.congr (.of_forall (.of_forall fun y => ?_))
  dsimp only
  rw [smul_eq_mul, ← Real.exp_add]
  congr 1
  change _ = _ + c * (-p.t + y.t)
  ring

public section
open SmoothBranching.Ultra.Extensions

theorem jet_weight (l : Hy ℝ) (n : ℕ) :
    JetAt .base k (weight l n p) (weight l n) p := jet_exp _ _

theorem jet_weight_inv (l : Hy ℝ) (n : ℕ) :
    JetAt .base k (weight l n p)⁻¹ (fun y => (weight l n y)⁻¹) p := by
  simp only [weight, ← Real.exp_neg, neg_add, neg_mul, neg_neg]
  exact jet_exp _ _

theorem jet_weight_zero (n : ℕ) :
    JetAt .base k (σ p.t ^ n) (weight 0 n) p := by
  simp only [← weight_zero]
  exact jet_weight ..

/-- Uniform change of weights for pairs. -/
theorem unweight (l : Hy ℝ) (n : ℕ) {f : Hy (Bool → Pt → E)} :
    Twin d k (α * σ p.t ^ n) f p ↔
      Twin d k (α * σ l) (fun i y => (weight l n y)⁻¹ • f i y) p := by
  constructor
  · intro h
    exact ((Twin.single (jet_weight_inv l n)).smul h).mono (by simp only [weight_eq]; ugrow [])
  · intro h
    have m := (Twin.single (jet_weight l n)).smul h
    simp only [smul_inv_smul₀ (weight_ne _ _ _)] at m
    exact m.mono (by simp only [weight_eq]; ugrow [])

/-- With an extra power. -/
theorem unweight_gain (l : Hy ℝ) (n : ℕ) {f : Hy (Bool → Pt → E)}
    (h : Twin d k (α * σ p.t ^ (n + 1)) f p) :
    Twin d k (α * σ l * σ p.t) (fun i y => (weight l n y)⁻¹ • f i y) p := by
  simp only [pow_succ', ← mul_assoc] at h
  exact ((unweight l n).mp h).mono (by ugrow [])

theorem tiny (hl : Near atTop l) : σ l ≺ 1 :=
  near_zero_iff.mp ((Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hl.tendsto).atBot_div_const (by norm_num))))

theorem decay {t : Hy ℝ} {m n : ℕ} (ht : Ev (0 ≤ t)) (hm : m ≤ n) :
    σ t ^ n ≲ σ t ^ m :=
  .of_le (.of_forall (pow_nonneg (Real.exp_pos _).le _)) (ht.mono fun ht =>
    pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos_of_nonneg ht) (by norm_num))) hm)

theorem near_regular {q : Hy Q} (hq : Ev (‖q‖ ∈ Icc (1 / 2 : ℝ) 2)) :
    ∃ q₀ : Q, q₀ ≠ 0 ∧ Near (𝓝 q₀) q := by
  obtain ⟨q₀, hn⟩ := exists_near_of_norm_le (hq.mono fun h => h.2)
  exact ⟨q₀, norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hn.norm.closed isClosed_Icc hq).1), hn⟩

theorem near_small {L R : ℝ} (ht : Ev (p.t ∈ Icc L R))
    (hx : Ev (p.x ∈ Icc (0 : ℝ) (7 / 5))) (hq : Ev p.Regular) :
    ∃ z : Pt, z.t ∈ Icc L R ∧ z.Work ∧ Near (𝓝 z) p := by
  obtain ⟨t, tI, tn⟩ := isCompact_Icc.exists_near ht
  obtain ⟨x, xI, xn⟩ := isCompact_Icc.exists_near hx
  obtain ⟨q, q0, qn⟩ := near_regular hq
  exact ⟨_, tI, ⟨xI, q0⟩, (tn.prodMk xn).prodMk qn⟩

theorem small_bound {z : Pt} (hn : Near (𝓝 z) p) (n : ℕ) : α ≲ α * σ p.t ^ n := by
  have nz (p : Pt) : σ p.t ^ n ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  have c : Continuous (fun p : Pt => σ p.t ^ n) :=
    (Real.continuous_exp.comp (continuous_fst.fst.neg.div_const 16)).pow _
  have h : (σ p.t ^ n)⁻¹ ≲ 1 := AuxJet.near_real (hn.map_nhds (c.continuousAt.inv₀ (nz z)))
  ugrow [h, show Ev (σ p.t ^ n ≠ 0) from .of_forall (nz _)]

/-- Standard limit in all but t. -/
structure Pose (l : Hy ℝ) (p : Hy Pt) (z : AP.Pt) : Prop where
  work : Ev p.Work
  near : Near (𝓝 z) (seat p)
  angle : z.u ≠ 0
  depth : z.w ∈ Icc (0 : ℝ) (7 / 5)
  far : Near atTop l
  inside : Ev (l ≤ p.t)

namespace Pose

variable {z : AP.Pt} (h : Pose l p z)
include h

theorem far_t : Near atTop p.t :=
  tendsto_atTop_mono' _ h.inside h.far.tendsto

theorem decay {m n : ℕ} (hm : m ≤ n) : σ p.t ^ n ≲ σ p.t ^ m :=
  Reduce.decay (h.far_t.ev (eventually_ge_atTop 0)) hm

theorem scale : σ p.t ≲ σ l := by
  refine .of_le (.of_forall (Real.exp_pos _).le) ?_
  filter_upwards [h.inside] with _ ht
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ht) (by norm_num))

theorem shifted {n : ℕ} (hn : 2 ≤ n) : weight l n p ≲ σ p.t := by
  simp only [weight_eq]
  ugrow [h.decay hn, h.scale]

theorem small {j : ℕ} (hj : 1 ≤ j) : σ p.t ^ j ≺ 1 := by
  have t := h.decay hj
  simp only [pow_one] at t
  exact t.trans_strict (tiny h.far_t)

theorem visible : Seam.Visible k seat p z :=
  have i : Seam.Center k (fun q => q) p := .id
  (((Seam.Center.const 1).prod i.fst.snd).prod i.snd).visible h.near

private theorem jet_twin {v : Hy (Bool → Pt → W)} (hv : Twin d (k + 1) α v p) :
    Twin d k α (fun i => jet (v i)) p := by
  have t : Twin d k 1 (fun _ => seat) p := .single h.visible.jet
  refine (hv.of_le (Nat.le_succ _)).prodMk (.pi fun i => ?_)
  have a := hv.fderiv.clm_apply (t.map_near (contDiffAt_leg i) (fun _ => h.near))
  simp only [mul_one] at a
  exact a

end Pose

theorem pose_exists (hl : Near atTop l) (ht : Ev (l ≤ p.t))
    (hp : Ev p.Work) (hq : Ev p.Regular) : ∃ z, Pose l p z := by
  obtain ⟨q, hq₀, hqn⟩ := near_regular hq
  obtain ⟨x, hx, hxn⟩ := isCompact_Icc.exists_near (hp.mono fun h => h.1)

  exact ⟨_, hp, ((Near.const 1).prodMk hxn).prodMk hqn,
    hq₀, hx, hl, ht⟩

end

end

/-!
## External field and forcing estimates

Leading curvature is the model plus a critical wave. Passing this
wave through the model Bianchi operator costs an extra 16 weights,
using that it is an exact solution at the flat connection.
-/

open Seam (J Visible)

variable {a : Hy (SmoothBranching.V 3)} {l α : Hy ℝ} {p : Hy Pt} {z : AP.Pt}
  {k : ℕ}

/-! ### Linear Kerr -/

namespace Pose

private theorem moment_jet : JetAt .base k (σ p.t ^ 32 * ‖a‖) (moment a) p := by
  refine (jet_weight_zero 32).smul (.const (Budget.bound_base.mpr ?_)) (.const k)
  simp only [norm_smul]
  exact (Bound.refl _).const_mul _

variable (h : Pose l p z)
include h

private theorem weigh : Visible k (weight 0 16) p 0 :=
  J.visible (jet_weight_zero 16) (h.small (by decide))

variable (ha : ‖a‖ ≲ 1)
include ha

private theorem moment_tiny : σ p.t ^ 32 * ‖a‖ ≺ 1 := by
  ugrow [tiny h.far_t, ha]

variable [KP.ModelTheory]

/-- Model estimates; allow a bounded change of depth along a radial path. -/
public theorem model {x : Hy (Pt → ℝ)} {x₀ : ℝ} (hx : Visible k x p x₀) :
    let s : Hy (Pt → State) := fun y => cyl (lk a) ((y.t, x y), y.q)
    Visible k (fun y => (s y).conn) p mink ∧
    Seam.J k (σ p.t ^ 16) (fun y => (s y).conn - mink) p ∧
    Seam.J k (σ p.t ^ 16) (fun y => (s y).psi) p ∧
    Seam.J k (σ p.t ^ 32) (fun y => (s y).psi - weight 0 16 y • mass) p := by
  dsimp only
  simp only [lk_cyl]
  let r : Hy (Pt → AP.Pt) := fun y => ((1, x y), y.q)
  let r₀ : AP.Pt := ((1, x₀), z.u)
  have hr : Visible k r p r₀ := ((Visible.const 1).prod hx).prod h.visible.snd
  have jm : Seam.J k (σ p.t ^ 32) (moment a) p :=
    J.weaken moment_jet (by ugrow [ha])
  have jw : Seam.J k (σ p.t ^ 16) (fun y => (weight 0 16 y, moment a y)) p :=
    (jet_weight_zero 16).prodMk (jm.weaken (h.decay (by decide)))
  have cd := cd_approx (z := ((0, r₀), 0)) h.angle
  have psi (m : ℝ) r : (approx ((m, r), 0)).psi = m • mass :=
    congrArg State.psi (model_zero_spin m r)
  have flat (r : AP.Pt) : (approx ((0, r), 0)).conn = mink := model_flat r
  have size := hr.vanish jw (h.small (by decide))
    (fun z => let s := approx ((z.2.1, z.1), z.2.2); (s.conn - mink, s.psi))
    (by
      have c := cd.comp (r₀, (0 : ℝ × SmoothBranching.V 3)) (f := fun z => ((z.2.1, z.1), z.2.2))
        ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd)
      exact (c.fst.sub contDiffAt_const).prodMk c.snd)
    (.of_forall fun r => by simp [flat, psi])
  have ef := ((h.weigh.prod hr).prod (jm.visible (h.small (by decide)))).map _ cd
  refine ⟨(flat r₀) ▸ ef.fst, size.fst, size.snd, ?_⟩
  exact (h.weigh.prod hr).vanish jm (h.small (by decide))
    (fun z => (approx z).psi - z.1.1 • mass)
    (cd.snd.sub (contDiffAt_fst.fst.smul contDiffAt_const))
    (.of_forall fun z => sub_eq_zero.mpr (psi ..))

public theorem args : Visible k (fun y => (y.x, cone a y)) p (z.w, mink) :=
  h.visible.fst.snd.prod (h.model ha h.visible.fst.snd).1

private theorem bia_change :
    Seam.J k (σ p.t ^ 16) (fun y => bia (y.x, cone a y) - bia (y.x, mink)) p :=
  (h.args ha).mapSub (h.visible.fst.snd.prod (.const _)) (by
    change Seam.J _ _ (fun y : Pt => (y.x - y.x, cone a y - mink)) _
    simp only [sub_self]
    exact JetAt.zero.prodMk (h.model ha h.visible.fst.snd).2.1) _ (cd_bia (reg_mink _))

private theorem radial : Seam.J k 1 (fun y => rad (y.x, cone a y)) p :=
  ((h.args ha).map _ cd_rad).jet

private theorem defect_small (hs : ‖a‖ ^ 2 ≲ α) :
    Seam.J k (α * σ p.t ^ 64) (fun y => defect (feed a y)) p :=
  J.weaken ((h.weigh.prod h.visible).vanish_sq moment_jet (h.moment_tiny ha) _
    (cd_defect h.angle)
    ((continuousAt_snd.snd.eventually_ne h.angle).mono fun _ => defect_zero))
    (by ugrow [hs])

end Pose

/-! ### One-sided transfer -/

public theorem rectangle {P : Pt → Prop} {p : Pt} (s t : Set ℝ)
    (hs : IsOpen s) (ht : IsOpen t) (hs' : p.t ∈ closure s) (ht' : p.x ∈ closure t)
    (hp : p.q ≠ 0) (h : ∀ y : Pt, y.t ∈ s → y.x ∈ t → y.q ≠ 0 → P y) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, P y := by
  have m : p ∈ closure ((s ×ˢ t) ×ˢ {0}ᶜ) := by
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨⟨hs', ht'⟩, subset_closure hp⟩
  refine (mem_closure_iff_frequently.mp m).mono fun z hz => ?_
  filter_upwards [((hs.prod ht).prod isClosed_singleton.isOpen_compl).mem_nhds hz] with y hy
  exact h y hy.1.1 hy.1.2 hy.2

private theorem from_work {P : Pt → Prop} {p : Pt} (hp : p.Work)
    (h : ∀ y : Pt, y.Work → P y) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, P y :=
  rectangle univ (Ioo 0 (7 / 5)) isOpen_univ isOpen_Ioo (subset_closure (mem_univ _))
    (by rw [closure_Ioo (by norm_num)]; exact hp.1)
    hp.2 (fun y _ hx hy => h y ⟨Ioo_subset_Icc_self hx, hy⟩)

/-! ### Bounds with the profile -/

public theorem spin_finite (hα : α ≲ 1) (hs : ‖a‖ ^ 2 ≲ α) : ‖a‖ ≲ 1 := by
  ugrow [hs, hα]

variable {H : Hy (Bool → Crit)} {d : Hy ℝ}

/-- Estimates for lower-order external variables, and forcing arising
from both backgrounds not being exact solutions. The radial residual
costs 16 weights. Crucially the Bianchi residual is second order and
costs 32, using that the critical term solves the flat equation (hence
`bia_change` enters). Both also benefit from a small coefficient α
absorbing spin squared and critical-data sizes. -/
public theorem background_estimates [KP.ModelTheory]
    (h : Pose l p z) (hα : α ≲ 1) (hs : ‖a‖ ^ 2 ≲ α)
    (hg : Ev (∀ i, (H i).Good)) (ht : Twin d (k + 1) α H p) :
    Twin d k (σ p.t ^ 16) (fun i => jet (wave a (H i))) p ∧
    Twin d k (α * σ p.t ^ 16) (fun i => rRes (cone a) (wave a (H i))) p ∧
    Twin d k (α * σ p.t ^ 32) (fun i => bRes (cone a) (wave a (H i))) p := by
  have ha := spin_finite hα hs
  have lead_twin : Twin d (k + 1) (α * σ p.t ^ 16) (fun i => lead (H i)) p :=
    ((Twin.single (jet_weight_zero 16)).smul ht).mono (by ugrow [])
  have jet_wave : Twin d k (σ p.t ^ 16) (fun i => jet (wave a (H i))) p := by
    refine h.jet_twin ((Twin.single (h.model ha h.visible.fst.snd).2.2.1).add (lead_twin.mono ?_))
    ugrow [hα]
  have defect_twin {n : ℕ} (hn : n ≤ 64) :
      Twin d k (α * σ p.t ^ n) (fun _ y => defect (feed a y)) p :=
    (Twin.single (h.defect_small ha hs)).mono (.mul .rfl (h.decay hn))

  have radial_twin :
      Twin d k (α * σ p.t ^ 16) (fun i => rRes (cone a) (wave a (H i))) p := by
    have b := (Twin.single (h.radial ha)).clm_apply (lead_twin.of_le (Nat.le_succ k))
    simp only [one_mul] at b
    apply ((defect_twin (by decide)).map State.connL |>.sub b).congr
    intro i
    filter_upwards [h.work] with _ hp
    filter_upwards [(continuousAt_snd (p := p)).eventually_ne hp.2] with y hy
    exact rRes_bg a hy

  have bianchi_twin :
      Twin d k (α * σ p.t ^ 32) (fun i => bRes (cone a) (wave a (H i))) p := by
    have b := (Twin.single (h.bia_change ha)).clm_apply (h.jet_twin lead_twin)
    apply AuxJet.transfer_twin
      (((defect_twin (by decide)).map State.psiL).add (b.mono (by ugrow [])))
    · filter_upwards [h.work, hg] with _ hp hg
      intro i
      have hh := smooth_bg a (hg i) hp
      exact (cd_bRes hh.conn hh.curv (reg_cone ..)).of_le (WithTop.coe_le_coe.mpr le_top)
    · filter_upwards [h.work, hg] with _ hp hg
      exact from_work hp (fun _ hy i => bRes_bg a (hg i) hy)

  exact ⟨jet_wave, radial_twin, bianchi_twin⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce
