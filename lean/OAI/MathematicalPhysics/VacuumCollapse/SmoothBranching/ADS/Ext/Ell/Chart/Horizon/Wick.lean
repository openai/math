module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartWarm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Horizon.Horizon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Coframe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Vacuum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Hol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Holo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Extension through the bolt

Holomorphic extensions and the analytic elliptic equation;
sewing and estimates; conclusion of `WickTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Horizon

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Collar: Holomorphic extensions on the collar

Local bounded holomorphic extensions (on halos of the bolt)
yield one extension on a collar of standard width. We apply
this to the normalized error.
-/

section

open Ax Lib Ell.Reg Ultra _root_.Filter

/-! ### Globalize germs -/

def BoltGerms (f : Hy (V 4 → CM₄)) : Prop :=
  ∀ y : V 4, rho y = 0 → ∃ F : Hy Tube, HolBound (emb y) F ∧
    ∀ p : Hy (V 4), Halo y p → Ev (F (emb p) = f p)

lemma compact_limit {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {x : Hy X} (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, Near (𝓝 a) x :=
  hs.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)

/- A local holomorphic extension at any bolt point has
a canonical value on that halo. -/

namespace Global

def re (z : Z 4) : V 4 := fun i => (z i).re
def im (z : Z 4) : V 4 := fun i => (z i).im

def path (z : Z 4) (t : ℂ) := emb (re z) + t • emb (im z)
def arc (z : Z 4) (t : ℝ) := re z + t • im z

def Test (f : V 4 → CM₄) (z : Z 4) (F : Tube) :=
  (∀ t : ℂ, ‖t‖ < 2 → DifferentiableAt ℂ F (path z t)) ∧
  ∀ t : ℝ, ‖t‖ < 2 → F (emb (arc z t)) = f (arc z t)

def extension (f : V 4 → CM₄) : Tube := fun z => Classical.epsilon (Test f z) z

variable {f : V 4 → CM₄} {z : Z 4}

lemma continue_test {F : Tube} (h : Test f z F) :
    AnalyticOnNhd ℂ (F ∘ path z) (Metric.ball 0 2) :=
  Ana.Holo.analyticOnNhd Metric.isOpen_ball fun t ht => by
    have dt : DifferentiableAt ℂ (path z) t := by unfold path; fun_prop
    exact ((h.1 t (mem_ball_zero_iff.mp ht)).comp t dt).differentiableWithinAt

lemma unique {F G : Tube} (h : Test f z F) (g : Test f z G) :
    F z = G z := by
  have e : path z Complex.I = z := by
    funext i
    change ((z i).re : ℂ) + Complex.I * (z i).im = _
    rw [mul_comm, Complex.re_add_im]
  rw [← e]
  refine along_real (continue_test h) (continue_test g) (convex_ball ..).isPreconnected
    (Metric.mem_ball_self (by norm_num)) ?_
    (show Complex.I ∈ Metric.ball 0 2 by norm_num [Metric.mem_ball])
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<2)] with t ht
  have k := mem_ball_zero_iff.mp ht
  have u : path z t = emb (arc z t) := by
    rw [path, arc, map_add, map_smul, Complex.coe_smul]
  rw [Function.comp_apply, Function.comp_apply,u,h.2 t k,g.2 t k]

lemma forced {F : Tube} (h : Test f z F) : F z = extension f z :=
  unique (G := Classical.epsilon (Test f z)) h (Classical.epsilon_spec ⟨_,h⟩)

lemma shadow {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {t : Hy X} (h : Ev (‖t‖ < 2)) : ∃ c, Near (𝓝 c) t :=
  let ⟨c,_,hc⟩ := compact_limit (isCompact_closedBall (0:X) 2)
    (h.mono fun ht => mem_closedBall_zero_iff.mpr ht.le)
  ⟨c,hc⟩

lemma localize {f : Hy (V 4 → CM₄)} (h : BoltGerms f)
    (y : V 4) (hy : rho y = 0) :
    HolBound (emb y) (extension f) ∧
    ∀ p : Hy (V 4), Halo y p → Ev (extension f (emb p) = f p) := by
  obtain ⟨F,hf,e⟩ := h y hy
  have agree (z : Hy (Z 4)) (hz : Halo (emb y) z) :
      Ev (F z = extension f z) := by
    have z' := ((halo_std ..).mp hz).tendsto
    have r : Near (𝓝 y) (re z) := by
      have c : Continuous re := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
      exact c.continuousAt.tendsto.comp z'
    have i : Near (𝓝 0) (im z) := by
      have c : Continuous im := continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i)
      exact c.continuousAt.tendsto.comp z'
    suffices Ev (Test f z F) from this.mono forced
    apply Eventually.and
    · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨c,hc⟩ := shadow ht
      refine (hf _ ((halo_std ..).mpr ?_)).1
      have near := (r.map emb.continuous.continuousAt).tendsto.add
        (hc.tendsto.smul (i.map emb.continuous.continuousAt).tendsto)
      rw [map_zero,smul_zero,add_zero] at near
      exact near
    · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨c,hc⟩ := shadow ht
      refine e _ ((halo_std ..).mpr ?_)
      have near := r.tendsto.add (hc.tendsto.smul i.tendsto)
      rw [smul_zero,add_zero] at near
      exact near
  refine ⟨hf.cong agree,fun p hp => ?_⟩
  have hz := ((halo_std ..).mp hp).map emb.continuous.continuousAt
  filter_upwards [agree (emb p) ((halo_std ..).mpr hz), e p hp] with _ h₁ h₂
  exact h₁.symm.trans h₂

end Global

lemma cd_germ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : Hy E} {f : Hy (E → F)} (h : HolBound x f) :
    Ev (ContDiffAt ℂ ω f x) := by
  obtain ⟨r,hr,C,he⟩ := holBound_iff.mp h
  filter_upwards [he] with _ h
  exact (Ana.Holo.analyticOnNhd Metric.isOpen_ball
    (fun y hy => (h y hy).1.differentiableWithinAt) _ (Metric.mem_ball_self hr)).contDiffAt

/-! ### Saturate the collar -/

def joint (a : ℝ) (z : Z 4) : Prop :=
  ContDiffAt ℂ ω (Function.uncurry background) ((a:ℂ),z)

def Good (α M : ℝ) (f : V 4 → CM₄) (F : Tube) : Prop :=
  (∀ y, rho y ≤ α^2 → F (emb y) = f y) ∧
  (∀ y, rho y ≤ α^2 → ∀ z : Z 4, dist z (emb y) < 2*α →
    ContDiffAt ℂ ω F z ∧ ‖F z‖ ≤ M ∧ ∀ a : ℝ, |a| ≤ α → joint a z)

lemma bolt_limit {r : Hy ℝ} (hr : Near (𝓝 0) r)
    {y : Hy (V 4)} (hy : Ev (rho y ≤ r)) :
    ∃ c, rho c = 0 ∧ Near (𝓝 c) y := by
  have e : Ev (rho y ≤ 1) := by
    filter_upwards [hy, hr.ev (ge_mem_nhds zero_lt_one)] with _ h k using h.trans k
  obtain ⟨c,_,hc⟩ := compact_limit (compact_rho 1) e
  exact ⟨c,le_antisymm (le_of_tendsto_of_tendsto
    (hc.map continuous_rho.continuousAt).tendsto hr.tendsto hy) (rho_nonneg c),hc⟩

lemma good_halo {f : Hy (V 4 → CM₄)} (h : BoltGerms f) {α M : Hy ℝ}
    (hr : Near (𝓝 0) α) (hm : Near atTop M) :
    Ev (Good α M f (Global.extension f)) := by
  have hs : Near (𝓝 0) (α^2) := by
    have k := hr.tendsto.pow 2
    rw [sq (0:ℝ),zero_mul] at k
    exact k
  apply Eventually.and
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨c,hc,n⟩ := bolt_limit hs hy
    exact (Global.localize h c hc).2 y ((halo_std ..).mpr n)
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_forall.mpr fun z =>
    ev_imp.mpr fun hz => ?_
  obtain ⟨c,hc,n⟩ := bolt_limit hs hy
  have nz : Halo (emb c) z := by
    refine ((halo_std ..).mpr (n.map emb.continuous.continuousAt)).trans
      (halo_iff.mpr fun r rpos => ?_)
    filter_upwards [hz, hr.ev (gt_mem_nhds (half_pos rpos))] with _ e he
    rw [Metric.mem_ball]
    linarith
  have hf := (Global.localize h c hc).1.mono nz
  apply (cd_germ hf).and

  apply Eventually.and
  · obtain ⟨D,_,hb⟩ := hf.val
    filter_upwards [hb,near_atTop.mp hm D] with _ hb hd
    apply le_trans _ hd
    simpa using hb
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
  have na : Near (𝓝 0) a := by
    refine Metric.tendsto_nhds.mpr fun r rpos => ?_
    filter_upwards [ha,hr.ev (gt_mem_nhds rpos)] with _ ha hb
    rw [Real.dist_eq,sub_zero]
    exact ha.trans_lt hb
  have m : c ∈ wickDom := by change rho c < _; rw [hc]; norm_num
  exact ((na.map Complex.continuous_ofReal.continuousAt).tendsto.prodMk_nhds
    ((halo_std ..).mp nz).tendsto).eventually
      ((background_cd (a := 0) (by norm_num) m).eventually (by decide))

lemma BoltGerms.collar {f : Hy (V 4 → CM₄)} (h : BoltGerms f) :
    ∃ α, Small α ∧ ∃ (M : ℝ) (F : Hy Tube), Ev (Good α M f F) := by
  let r (n : ℕ) := min 0.1 (1 / ((n:ℝ)+1))
  by_contra he
  obtain ⟨N,hn,hbad⟩ := overspill
    (fun n => ¬Good (r n) n f (Global.extension f))
    (fun n => ev_not.mpr fun e => he ⟨_,⟨lt_min (by norm_num) (by positivity),
      min_le_left ..⟩,_,_,e⟩)
  apply ev_not.mp hbad
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [min_eq_right (show (0:ℝ) ≤ 0.1 by norm_num)] using (tendsto_const_nhds (x := (0.1:ℝ))).min
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact good_halo h (hn.map hr) (hn.map tendsto_natCast_atTop_atTop)

/-! ### On the collar -/

def TubePoint (α : ℝ) (Z : Lib.Z 4) : Prop :=
  ∃ y, rho y ≤ α^2 ∧ dist Z (emb y) ≤ α

variable {α : ℝ} {p : V 4}

lemma tube (hs : Small α) (hp : p ∈ collar α) {z : ℂ} (hz : z ≠ 0)
    (hl : ‖z‖ ≤ α) (hd : |d p| ≤ α * ‖z‖) :
    TubePoint α (pt z p) := by
  have r := rad_unitDir (collar_pos hs hp)
  refine ⟨tx 0 (unitDir p), ?_, ?_⟩
  · simp [rho,srad,r,sq_nonneg]
  have hb : ‖(d p : ℂ)/z‖ ≤ α := by
    rw [norm_div,Complex.norm_real]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr hd
  rw [emb_tx, dist_pi_le_iff hs.1.le]
  intro i
  cases i using Fin.cases with
  | zero =>
    change dist (u z p) 0 ≤ α
    rw [dist_zero_right,u,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num,mul_one]
    linarith [norm_sub_le z ((d p : ℂ)/z)]
  | succ i =>
    change dist ((1 + v z p) * ↑(unitDir p i)) ↑(unitDir p i) ≤ α
    rw [dist_eq_norm,add_mul,one_mul,add_sub_cancel_left,norm_mul,Complex.norm_real]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ _).trans
      ((norm_le_rad _).trans r.le)))
    rw [v,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    linarith [norm_add_le z ((d p : ℂ)/z)]

lemma tube_alpha (hs : Small α) (hp : p ∈ collar α) : TubePoint α (pt α p) := by
  have n : ‖(α:ℂ)‖ = α := by simp [abs_of_pos hs.1]
  exact tube hs hp (Complex.ofReal_ne_zero.mpr hs.1.ne') n.le (by rw [n, ←sq]; exact le_of_lt hp)

variable {M a : ℝ} {f : V 4 → CM₄} {F : Tube}

def bg (a : ℝ) : Tube := background a
def full (a C : ℝ) (F : Tube) : Tube := bg a + C • F

lemma Good.at_tube (h : Good α M f F) (hs : Small α) {z : Z 4} (hz : TubePoint α z)
    (ha : |a| ≤ α) :
    ContDiffAt ℂ ω F z ∧ joint a z := by
  obtain ⟨y,m,d⟩ := hz
  obtain ⟨cf,-,cb⟩ := h.2 y m z (by linarith [hs.1])
  exact ⟨cf,cb a ha⟩

section

variable [Kerr.BLTheory]

lemma Good.fits_bg (h : Good α M f F) (hs : Small α) (ha : |a| ≤ α) :
    Fits α (model a).2 (bg a) := by
  constructor
  · intro y hy
    exact background_model (by linarith [hs.2]) (show rho y < _ by linarith [hs.bound])
  intro p hp z hz hl hd
  have hc := (h.at_tube hs (tube hs hp hz hl hd) ha).2
  unfold joint at hc
  exact hc.comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma Good.fits_full {C : ℝ} {w : V 4 → CM₄}
    (h : Good α M (C⁻¹ • (w - (model a).2)) F)
    (hs : Small α) (ha : |a| ≤ α) (hc : C ≠ 0) :
    Fits α w (full a C F) := by
  constructor
  · intro y hy
    rw [full,Pi.add_apply, (h.fits_bg hs ha).1 y hy, Pi.smul_apply, h.1 y hy,
      Pi.smul_apply, smul_inv_smul₀ hc, Pi.sub_apply, add_sub_cancel]
  intro p hp z hz hl hd
  have cf := (h.at_tube hs (tube hs hp hz hl hd) ha).1
  refine ((h.fits_bg hs ha).2 p hp z hz hl hd).add ?_
  have e : C • F = (C:ℂ) • F := by ext z : 1; exact (Complex.coe_smul ..).symm
  rw [e]
  exact (contDiffAt_const (c := (C:ℂ))).smul cf

end

lemma tube_germ {f : Hy (V 4 → CM₄)} {F : Hy Tube}
    (h : Ev (Good α M f F)) (hs : Small α)
    {z : Hy (Z 4)} (hz : Ev (TubePoint α z)) :
    HolBound z F := by
  refine holBound_iff.mpr ⟨α,hs.1,M,?_⟩
  filter_upwards [h,hz] with _ h hz
  obtain ⟨y,m,d⟩ := hz
  intro t ht
  have dt : dist t (emb y) < 2*α := by
    rw [Metric.mem_ball] at ht
    linarith [dist_triangle t z (emb y)]
  obtain ⟨cf,b,-⟩ := h.2 y m t dt
  exact ⟨cf.differentiableAt (by decide),b⟩

end

/-!
## Operator: Nonlinear analytic elliptic operator at the bolt

For analytic extension with uniform estimates we want to solve not
for the total metric but for the **normalized difference**. Thus
subtract the two reduced equations and divide by the error scale.
On the state variables this is a holomorphic operation locally,
bounded by the local Lipschitz constant of the reduced form.
-/

section

open Ax Lib Ell.Reg Ultra _root_.Filter Reduced

abbrev S := State 4 CM₄

/-! ### Holomorphic state of background -/

/-- Differentiation in Wick coordinates. -/
def diff (i : Fin 4) (f : Tube) : Tube :=
  fun z => fderiv ℂ f z (emb (Pi.single i 1))

def refState (a : ℂ) (z : Z 4) : S :=
  (background a z,
   fun i => diff i (background a) z,
   fun i j => diff i (diff j (background a)) z)

section

variable {a : ℝ} {y : V 4}

lemma diff_cd {f : ℂ → Tube} {p : ℂ × Z 4}
    (h : ContDiffAt ℂ ω (Function.uncurry f) p) (i : Fin 4) :
    ContDiffAt ℂ ω (Function.uncurry (fun a => diff i (f a))) p :=
  (ContDiffAt.fderiv (f := fun z => f z.1)
    (h.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd le_top).clm_apply contDiffAt_const

lemma ref_cd (ha : |a| < 1) (hy : y ∈ wickDom) :
    ContDiffAt ℂ ω (Function.uncurry refState) ((a:ℂ),emb y) := by
  have h := background_cd ha hy
  exact h.prodMk ((contDiffAt_pi.mpr (diff_cd h)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => diff_cd (diff_cd h j) i))

lemma diff_emb (i : Fin 4) {f : Tube} (h : ContDiffAt ℂ ω f (emb y))
    {g : V 4 → CM₄} (he : f ∘ emb =ᶠ[𝓝 y] g) :
    diff i f (emb y) = pd i g y := by
  rw [pd, ←he.fderiv_eq,
    (((h.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).comp y emb.hasFDerivAt).fderiv]
  rfl

lemma ref_emb [Kerr.BLTheory] (ha : |a| < 1) (hy : y ∈ wickDom) :
    refState a (emb y) = state (model a).2 y := by
  have e1 {y : V 4} (hy : y ∈ wickDom) (j) :
      diff j (background a) (emb y) = pd j (model a).2 y :=
    diff_emb _ ((background_cd ha hy).comp _ (contDiffAt_const.prodMk contDiffAt_id))
      ((isOpen_wickDom.eventually_mem hy).mono fun _ => background_model ha)
  exact Prod.ext (background_model ha hy) (Prod.ext (funext (e1 hy))
    (funext fun i => funext fun j => diff_emb _
      ((diff_cd (background_cd ha hy) j).comp _ (contDiffAt_const.prodMk contDiffAt_id))
      ((isOpen_wickDom.eventually_mem hy).mono fun _ h => e1 h j)))

/-! ### Normalized operator -/

def layer (a : ℝ) (z : Z 4 × S) := refState a z.1
def actual (a C : ℝ) (z : Z 4 × S) := layer a z + (C:ℂ) • z.2

def redPair (p : S × S) := redForm p.1 p.2

def op (a C Λ : ℝ) (z : Z 4 × S) :=
  let b := layer a z
  let g := actual a C z
  (C:ℂ)⁻¹ • (redForm g b - redForm b b - (Λ:ℂ) • g.1)

def symbol (m : CM₄) : BulkSym 4 CM₄ CM₄ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => -((EE.half:ℂ) • tr m⁻¹ H)
      map_add' := by intros; rw [tr_add,smul_add,neg_add]
      map_smul' := by
        intro r H
        rw [tr_smul, RingHom.id_apply, smul_neg, smul_comm] }

lemma principal_eq {z : Z 4 × S} {C Λ : ℝ}
    (hd : DifferentiableAt ℂ (op a C Λ) z) (hc : C ≠ 0) :
    linPrincipal (op a C Λ) z = symbol (actual a C z).1 := by
  apply ContinuousLinearMap.ext
  intro H
  change _ = -((EE.half:ℂ) • tr (actual a C z).1⁻¹ H)
  apply linPrincipal_of_affine (hd.restrictScalars ℝ)
  refine Eventually.of_forall fun t => ?_
  have b : layer a (z + (0,0,0,t • H)) = layer a z := by simp [layer]
  have g : actual a C (z + (0,0,0,t • H)) =
      actual a C z + (0,0,(C:ℂ) • (t • H)) := by
    rw [actual, actual,b, Prod.snd_add, smul_add, ←add_assoc]
    simp only [Prod.smul_mk,smul_zero]
  dsimp only [op]
  rw [b,g,redForm_pp,Prod.fst_add,add_zero,tr_smul,tr_smul,
    sub_right_comm (redForm _ _), sub_right_comm _ ((EE.half:ℂ) • _) _, smul_sub,
    smul_comm (EE.half:ℂ) (C:ℂ), inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc),
    smul_comm (EE.half:ℂ) t,smul_neg]
  rfl

lemma symbol_stable [RegTheory] {m : CM₄} (hm : Positive m) :
    Stable 0.01 (symbol m) := by
  obtain ⟨g,hg,e⟩ := hm.inv
  have s : SPD g :=
    ⟨by simpa [Matrix.IsSymm] using hg.isHermitian.eq,
     fun _ ne => by simpa using hg.dotProduct_mulVec_pos ne⟩
  refine BulkTest.stable (fun H _ h => ?_) s (by constructor <;> norm_num)
  change -((EE.half:ℂ) • tr m⁻¹ H) = 0 at h
  rw [neg_eq_zero,smul_eq_zero] at h
  have t := h.resolve_left (by simp [EE.half])
  rw [←e] at t
  change ∑ i, ∑ j, ((g i j : ℝ) : ℂ) • H i j = 0 at t
  simpa only [Complex.coe_smul] using t

lemma symbol_cont {m : CM₄} (h : m.det ≠ 0) : ContinuousAt symbol m := by
  have i := continuousAt_matrix_inv m (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ h)
  refine continuousAt_clm_apply.mpr fun H => ?_
  change ContinuousAt (fun q : CM₄ => -((EE.half:ℂ) • tr q⁻¹ H)) m
  unfold tr
  have c (j k : Fin 4) : ContinuousAt (fun q : CM₄ => q⁻¹ j k) m :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp i.tendsto j) k
  fun_prop

end

/-! ### Bounded holomorphic operator -/

lemma bound_of_near {E : Type} [SeminormedAddCommGroup E] {x : Hy E} {y : E}
    (h : Near (𝓝 y) x) : ‖x‖ ≲ 1 :=
  let ⟨m,l⟩ := exists_gt ‖y‖
  let e : Ev (‖x‖ ≤ m) := h.tendsto.norm.eventually (ge_mem_nhds l)
  (Bound.of_le (.of_forall (norm_nonneg x)) e).trans (.const m)

lemma near_real {a : Hy ℝ} (ha : a ≺ 1) : Near (𝓝 0) a :=
  (halo_std ..).mp (halo_zero.mpr ((Bound.refl a).abs.trans_strict ha))

structure Zoom (a C Λ : Hy ℝ) (y : V 4) (x : Hy S) : Prop where
  small : a ≺ 1
  pos : Ev (0 < C)
  cost : C ≺ 1
  cosmo : Λ ≲ C
  wick : y ∈ wickDom
  state : ‖x‖ ≲ 1

def anchor (y : V 4) := refState ↑(0:ℝ) (emb y)

namespace Zoom

variable {a C Λ : Hy ℝ} {y : V 4} {x : Hy S}
  (h : Zoom a C Λ y x)
  {z : Hy (Z 4 × S)}

include h

lemma near_pair (hz : Halo (emb y,x) z) :
    Near (𝓝 ((↑(0:ℝ):ℂ),emb y)) ((a:ℂ),z.1) := by
  have h₁ : Halo (emb y) z.1 := ((halo_prod (x := (emb y,x)) (y := z)).mp hz).1
  exact ((near_real h.small).map Complex.continuous_ofReal.continuousAt).tendsto.prodMk_nhds
      ((halo_std ..).mp h₁).tendsto

lemma near_ref (hz : Halo (emb y,x) z) : Near (𝓝 (anchor y)) (layer a z) := by
  have k := (h.near_pair hz).map (ref_cd (a := 0) (by norm_num) h.wick).continuousAt
  exact k

lemma cost_link (hz : Halo (emb y,x) z) :
    dist (actual a C z) (layer a z) ≲ C := by
  have h₂ : Halo x z.2 := ((halo_prod (x := (emb y,x)) (y := z)).mp hz).2
  have k : dist z.2 x + ‖x‖ ≲ 1 := (StrictBound.bound h₂).add h.state
  have e : Ev (‖z.2‖ ≤ dist z.2 x + ‖x‖) :=
    .of_forall (by intro; simpa using dist_triangle z.2 x 0)
  have bz : ‖z.2‖ ≲ 1 := (Bound.of_le (.of_forall (norm_nonneg z.2)) e).trans k
  simp only [actual,dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_real]
  simpa only [mul_one,Real.norm_eq_abs] using (Bound.refl C).abs.mul bz

lemma halo_actual (hz : Halo (emb y,x) z) : Halo (anchor y) (actual a C z) :=
  let e : Halo (layer a z) (actual a C z) := (h.cost_link hz).trans_strict h.cost
  ((halo_std ..).mpr (h.near_ref hz)).trans e

lemma near_metric (hz : Halo (emb y,x) z) :
    Near (𝓝 (anchor y).1) (actual a C z).1 :=
  ((halo_std ..).mp (h.halo_actual hz)).map continuous_fst.continuousAt

variable [Kerr.BLTheory] [ChartTheory]

lemma nonzero : (anchor y).1.det ≠ 0 := by
  rw [anchor,ref_emb (by norm_num) h.wick]
  exact wick_nonzero (by norm_num) h.wick

lemma red_cd : ContDiffAt ℂ ω redPair (anchor y,anchor y) :=
  contDiffAt_redForm contDiffAt_fst h.nonzero contDiffAt_snd h.nonzero

lemma cost_red (hz : Halo (emb y,x) z) :
    ‖redForm (actual a C z) (layer a z) - redForm (layer a z) (layer a z)‖ ≲ C := by
  have hol : HolBound (anchor y,anchor y) redPair :=
    HolBound.of_standard ((h.red_cd.eventually (by decide)).mono fun _ k =>
      k.differentiableAt (by decide))
  have r := (halo_std ..).mpr (h.near_ref hz)
  have p : Halo (anchor y,anchor y) (actual a C z,layer a z) :=
    halo_prod.mpr ⟨h.halo_actual hz,r⟩
  have s : Halo (anchor y,anchor y) (layer a z,layer a z) :=
    halo_prod.mpr ⟨r,r⟩
  have k := hol.lip p s
  have eq (p q : S) : dist (p,q) (q,q) = dist p q := by
    rw [Prod.dist_eq]
    dsimp
    rw [dist_self, max_eq_left dist_nonneg]
  simp only [eq] at k
  simp only [← dist_eq_norm]
  exact k.trans (h.cost_link hz)

omit h [Kerr.BLTheory] [ChartTheory] in
lemma cost_normalize {u v : Hy CM₄} (hu : ‖u‖ ≲ C) (hv : ‖v‖ ≲ 1)
    (hl : Λ ≲ C) (hc : Ev (0 < C)) :
    ‖(C:ℂ)⁻¹ • (u - (Λ:ℂ) • v)‖ ≲ 1 := by
  have l : ‖(Λ:ℂ) • v‖ ≲ C := by
    simpa only [norm_smul, Complex.norm_real,Real.norm_eq_abs,mul_one] using hl.abs.mul hv
  have d : ‖u - (Λ:ℂ) • v‖ ≲ C :=
    (Bound.of_le (.of_forall (norm_nonneg (u - (Λ:ℂ) • v)))
      (.of_forall (norm_sub_le u _))).trans (hu.add l)
  simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  have k : |C|⁻¹ * C ≲ 1 := Bound.of_ev_eq (hc.mono fun cp => by
    rw [abs_of_pos cp,inv_mul_cancel₀ cp.ne'])
  exact ((Bound.refl _).mul d).trans k

lemma value (hz : Halo (emb y,x) z) : ‖op a C Λ z‖ ≲ 1 :=
  cost_normalize (h.cost_red hz) (bound_of_near (h.near_metric hz)) h.cosmo h.pos

lemma holomorphic : HolBound (emb y,x) (op a C Λ) := by
  intro z hz
  refine ⟨?_,h.value hz⟩
  have d : ∀ᶠ m : CM₄ in 𝓝 (anchor y).1, m.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually (eventually_ne_nhds h.nonzero)
  have dl := (h.near_ref hz).map continuous_fst.continuousAt
  filter_upwards [(h.near_metric hz).ev d, dl.ev d,
    (h.near_pair hz).ev ((ref_cd (a := 0) (by norm_num) h.wick).eventually (by decide))]
    with _ da db cr
  have cb : ContDiffAt ℂ ω (layer a) z :=
    cr.comp (f := fun z : Z 4 × S => ((a:ℂ),z.1)) z (contDiffAt_const.prodMk contDiffAt_fst)
  have cg : ContDiffAt ℂ ω (actual a C) z :=
    cb.add ((contDiffAt_const (c := (C:ℂ))).smul contDiffAt_snd)
  have cop : ContDiffAt ℂ ω (op a C Λ) z :=
    (contDiffAt_const (c := (C:ℂ)⁻¹)).smul (((contDiffAt_redForm cg da cb db).sub
      (contDiffAt_redForm cb db cb db)).sub ((contDiffAt_const (c := (Λ:ℂ))).smul cg.fst))
  exact cop.differentiableAt (by decide)

lemma principal :
    Halo (symbol (anchor y).1) (linPrincipal (op a C Λ) (emb y,x)) := by
  rw [halo_std]
  have n := (h.near_metric (Halo.refl _)).map (symbol_cont h.nonzero)
  refine n.tendsto.congr' ?_
  filter_upwards [h.holomorphic.diff,h.pos] with _ d c
  exact (principal_eq d c.ne').symm

lemma stable [RegTheory] : Stable 0.01 (symbol (anchor y).1) := by
  apply symbol_stable
  rw [anchor,ref_emb (by norm_num) h.wick]
  exact ChartTheory.wick_pos h.wick

end Zoom

lemma germs_of_equation [RegTheory] [Kerr.BLTheory] [ChartTheory]
    {a C Λ : Hy ℝ} {u : Hy (V 4 → CM₄)}
    (ha : a ≺ 1) (cp : Ev (0 < C)) (hc : C ≺ 1) (hl : Λ ≲ C)
    (hu : ∀ y : V 4, rho y = 0 → HAt 0.01 2 y u)
    (he : Ev (∀ p ∈ wickDom, op a C Λ (emb p,state u p) = 0)) :
    BoltGerms u := by
  intro y hy
  have m : y ∈ wickDom := by change rho y < _; rw [hy]; norm_num
  have h : Zoom a C Λ y (state u y) :=
    ⟨ha,cp,hc,hl,m,((hu y hy).state (k := 0)).val y (Halo.refl y)⟩
  refine holomorphic_extension (by constructor <;> norm_num) h.stable h.principal
    h.holomorphic (hu y hy) (fun p hp => ?_)
  filter_upwards [he, ((halo_std ..).mp hp).ev (isOpen_wickDom.eventually_mem m)]
    with _ e mp using e p mp

end

/-!
## Sew: Extension by sewing

A deterministic argument in EF-type coordinates. Outside, the coordinate
change is prescribed by the clock; near the bolt the logarithmic rate and
angular velocity for the divergent part of this change are instead fixed
by the reference Kerr. In between we interpolate. By toric symmetry the
pullback can be computed without knowing the displacement itself.

On the inside, continue the metric analytically through radius 2.
Given the Wick field, the continuation argument identifies the expressions
on the overlap. We still need to verify signature by closeness.
-/

section
open scoped RealArith

open Ax Lib
open _root_.Filter

variable {a : ℝ} {p y : V 4}

abbrev Param := ℝ × ℝ × ℝ × ℝ

def pack (a : ℝ) (f : HarborClock) : Param := (a, f.a, f.b, f.mass)
def clock (x : Param) : HarborClock := ⟨x.2.1, x.2.2.1, x.2.2.2⟩
def zeroParam := pack 0 unitClock

def A (x : Param) := -(clock x).a
def B (x : Param) := (clock x).b * A x

def Rate (x : Param) := A x / speed x.1
def Twist (x : Param) := B x - turn x.1 * Rate x

def OK (x : Param) : Prop := |x.1| < 1 ∧ A x ≠ 0 ∧ 2 * (clock x).mass < 2.2

variable {x : Param}

lemma cd_A (x : Param) : ContDiffAt ℝ ω A x := contDiffAt_snd.fst.neg
lemma cd_B (x : Param) : ContDiffAt ℝ ω B x := contDiffAt_snd.snd.fst.mul (cd_A _)

namespace OK

lemma zero : OK zeroParam := by
  norm_num [OK,A,clock,zeroParam,pack,unitClock]

lemma isOpen : IsOpen {x | OK x} := by
  have ca : Continuous A := continuous_snd.fst.neg
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_ne_fun ca continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_snd.snd.snd) continuous_const))

lemma cd_Rate (h : OK x) : ContDiffAt ℝ ω Rate x :=
  (cd_A x).div ((cd_speed h.1).comp x contDiffAt_fst) (speed_pos h.1).ne'

lemma cd_Twist (h : OK x) : ContDiffAt ℝ ω Twist x :=
  (cd_B x).sub (((cd_turn h.1).comp x contDiffAt_fst).mul h.cd_Rate)

end OK

/-! #### Interpolation -/

def interpolate (f g : Param → ℝ) (x : Param) (r : ℝ) :=
  cut r * (-f x * efLog 1 r) + (1-cut r) * (g x * efLog (clock x).mass r)

def time := interpolate (speed ∘ Prod.fst) A
def angle := interpolate (turn ∘ Prod.fst) B

def map (x : Param) := wind (A x) (B x) (time x) (angle x)
def frameEF (x : Param) (p : V 4) :=
  coframe (A x) (B x) p (deriv (time x) (srad p)) (deriv (angle x) (srad p))

variable {r : ℝ}

lemma interpol_near (f g : Param → ℝ) (x : Param) (h : r ≤ 2.2) :
    interpolate f g x r = - f x * efLog 1 r := by
  simp [interpolate, cut_one h]

namespace OK

lemma interpol_cd (hx : OK x) {f g : Param → ℝ}
    (hf : ContDiffAt ℝ ω f x) (hg : ContDiffAt ℝ ω g x)
    (hr : 2 < r) :
    ContDiffAt ℝ ∞ (Function.uncurry (interpolate f g)) (x,r) := by
  have c := cut_cd.contDiffAt.comp (x,r) contDiffAt_snd
  have e := ((hf.comp (x,r) contDiffAt_fst).neg.of_le (show ∞ ≤ ω from le_top)).mul
    ((efLog_cd (m := 1) (by rwa [mul_one])).comp (x,r) (contDiffAt_const.prodMk contDiffAt_snd))
  rcases lt_or_ge r 2.2 with h|h
  · exact e.congr_of_eventuallyEq (by
      filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact interpol_near f g _ hy.le)
  exact (c.mul e).add ((contDiffAt_const.sub c).mul
    (((hg.comp (x,r) contDiffAt_fst).of_le le_top).mul
     ((efLog_cd (hx.2.2.trans_le h)).comp (x,r)
        (contDiffAt_fst.snd.snd.snd.prodMk contDiffAt_snd))))

lemma time_cd (hx : OK x) (hr : 2 < r) :
    ContDiffAt ℝ ∞ (Function.uncurry time) (x,r) :=
  hx.interpol_cd ((cd_speed hx.1).comp x contDiffAt_fst) (cd_A x) hr

lemma angle_cd (hx : OK x) (hr : 2 < r) :
    ContDiffAt ℝ ∞ (Function.uncurry angle) (x,r) :=
  hx.interpol_cd ((cd_turn hx.1).comp x contDiffAt_fst) (cd_B x) hr

lemma smooth (hx : OK x) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (time x) (srad p) ∧ ContDiffAt ℝ ∞ (angle x) (srad p) :=
  ⟨(hx.time_cd hp).comp _ (contDiffAt_const.prodMk contDiffAt_id),
   (hx.angle_cd hp).comp _ (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma cd_frame (hx : OK x) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (Function.uncurry frameEF) (x,p) := by
  have hr : 0 < srad p := lt_trans (by norm_num : (0:ℝ) < 2) hp
  have deriv_cd (u : Param → ℝ → ℝ) (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (x,srad p)) :
      ContDiffAt ℝ ∞ (fun y : Param × V 4 => deriv (u y.1) (srad y.2)) (x,p) :=
    (ContDiffAt.fderiv (f := fun y => u y.1)
      (hu.comp ((x,p),srad p) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      ((contDiffAt_srad hr).comp (x,p) contDiffAt_snd) (by decide)).clm_apply contDiffAt_const
  have ca := (cd_A x).comp (x,p) contDiffAt_fst
  have cb := (cd_B x).comp (x,p) contDiffAt_fst
  exact cd_coframe (ca.of_le le_top) (cb.of_le le_top) contDiffAt_snd hr
    (deriv_cd _ (hx.time_cd hp)) (deriv_cd _ (hx.angle_cd hp))

lemma interpol_deriv (f g : Param → ℝ) (x : Param) (hp : p ∈ overlap) :
    deriv (interpolate f g x) (srad p) = -(f x) * (2/d p) := by
  have e : interpolate f g x =ᶠ[𝓝 (srad p)] fun t => -f x * efLog 1 t := by
    filter_upwards [gt_mem_nhds hp.2] with t h using interpol_near f g x h.le
  rw [e.deriv_eq, ((efLog_deriv (m := 1) (by simpa using hp.1)).const_mul _).deriv, mul_one]
  rfl

lemma frame_eq (hx : OK x) (hp : p ∈ overlap) :
    frameEF x p = frame x.1 p * plane (Rate x) (Twist x) p := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [frameEF, time, angle, interpol_deriv _ _ _ hp, interpol_deriv _ _ _ hp,
    frame_overlap hp, plane, ← Matrix.mulVec_mulVec, coframe_mulVec,
    coframe_mulVec, coframe_time, coframe_mulVec]
  simp only [zero_mul, add_zero, Function.comp_apply]
  generalize (Pi.single i 1 : V 4) = w
  have h : speed x.1 * Rate x = A x := mul_div_cancel₀ _ (speed_pos hx.1).ne'
  simp only [add_assoc]
  rw [add_left_comm (_ • axis p), ←add_smul, ←add_assoc (_ • dt) (_ • dt), ←add_smul]
  congr 3
  · rarith [h * w 0]
  · rw [Twist]; rarith

end OK

lemma map_far (x : Param) (hp : 2.25 < srad p) :
    map x =ᶠ[𝓝 p] (clock x).cap := by
  rw [cap_eq]
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  simp only [map, wind, time, angle, interpolate, cut_zero hq.le, zero_mul, sub_zero,
    one_mul, zero_add]
  rfl

lemma map_zero : map zeroParam = unitClock.cap := by
  rw [cap_eq, map]
  congr 1
  · funext r
    simp [time, interpolate, A, clock, zeroParam, pack, unitClock]; rarith
  · funext r
    simp [angle, interpolate, B, clock, zeroParam, pack, unitClock]

/-! #### Sewing -/

def outer (x : Param) (g : FieldM) := Coord.pullback (map x) g

def inner (α : ℝ) (x : Param) (W : Tube) : FieldM :=
  fun p => Rank.m.re (expr W α (Rate x) (Twist x) p)

def sew (α : ℝ) (x : Param) (g : FieldM) (W : Tube) : FieldM :=
  fun p => if 2 < srad p then outer x g p else inner α x W p

variable {α : ℝ} {g : FieldM} {W : Tube}

lemma sew_outer (hp : p ∈ extDom) :
    sew α x g W =ᶠ[𝓝 p] outer x g :=
  (isOpen_extDom.eventually_mem hp).mono (fun _ h => ite_eq_left h)

/-- Data on the belt, with a little margin for differentiating. -/
structure Data (α R Λ : ℝ) (x : Param) (b g : FieldM) (W : Tube) : Prop where
  small : Small α
  big : 2.4 ≤ R
  ok : OK x
  exterior : ∀ p, srad p ∈ Set.Ioo 2 (R+0.01) →
    Coord.IsMetricAt ∞ g p ∧ ToricAt g p ∧ Coord.ricci g p = Λ • g p
  glue : ∀ p, srad p ∈ Set.Icc 2.4 R → g p = b p
  fits : ∃ w, Linked (k := .m) (center .m x.1 g,w) ∧ Fits α w W

namespace Data

variable {R Λ : ℝ} {b : FieldM}
  (h : Data α R Λ x b g W)
include h

lemma frame (hr : srad p ∈ Set.Ioo 2 (R+0.01)) :
    sew α x g W p = Rank.m.pull (frameEF x p) (g p) := by
  obtain ⟨ct,ca⟩ := h.ok.smooth hr.1
  rw [(sew_outer hr.1).eq_of_nhds]
  exact pull_wind_m _ _ (lt_trans (by norm_num) hr.1) (ct.of_le (by decide))
    (ca.of_le (by decide)) (fun q e => (h.exterior q (by rwa [e])).2.1)

lemma on_collar (hc : p ∈ collar α) :
    sew α x g W p = inner α x W p := by
  by_cases hp : 2 < srad p
  · obtain ⟨w,l,f⟩ := h.fits
    have bd := (collar_bounds h.small hc).2
    have ho : p ∈ overlap := ⟨hp,by linarith⟩
    have hr : srad p ∈ Set.Ioo 2 (R+0.01) := ⟨hp,by linarith [h.big]⟩
    have hs : StationaryAt (center .m x.1 g) p := fun t => by
      rw [center, frame_shift, (h.exterior p hr).2.1.time]; rfl
    rw [inner, expr_matches h.small l f ho hc hs, Rank.re_cast, h.frame hr, h.ok.frame_eq ho,
      Rank.pull_mul]; rfl
  exact ite_eq_right hp

lemma seam (hc : p ∈ collar α) :
    sew α x g W =ᶠ[𝓝 p] inner α x W :=
  (open_collar.eventually_mem hc).mono fun _ => h.on_collar

lemma cd (hc : p ∈ collar α) :
    ContDiffAt ℝ ω (sew α x g W) p := by
  obtain ⟨w,-,f⟩ := h.fits
  exact (Rank.m.re.contDiff.contDiffAt.comp _ (cd_expr h.small f hc _ _)).congr_of_eventuallyEq
    (h.seam hc)

lemma far (hr : srad p ∈ Set.Icc 2.4 R) :
    sew α x g W p = Coord.pullback (clock x).cap b p := by
  have e := map_far x (lt_of_lt_of_le (by norm_num) hr.1)
  have hp : 2 < srad p := lt_of_lt_of_le (by norm_num) hr.1
  have he : srad (map x p) = srad p := srad_wind ..
  rw [(sew_outer hp).eq_of_nhds, outer, Coord.pullback,
    h.glue _ (by rwa [he]), e.eq_of_nhds, e.jacmat_eq]
  rfl

lemma outer_toric (hr : srad p ∈ Set.Ioo 2 (R+0.01)) : ToricAt (sew α x g W) p := by
  refine toric_coframe (A x) (B x) (T := deriv (time x) (srad p)) (Z := deriv (angle x) (srad p))
    (h.exterior p hr).2.1 fun q e => ?_
  rw [h.frame (by rwa [e]), frameEF, e]

lemma ricci [CurvatureAPI] (hr : srad p ∈ Set.Ioo 2 (R+0.01)) :
    Coord.IsMetricAt ∞ (sew α x g W) p ∧
    Coord.ricci (sew α x g W) p = Λ • sew α x g W p := by
  obtain ⟨ct,ca⟩ := h.ok.smooth hr.1
  have he : srad (map x p) = srad p := srad_wind ..
  have hp : 0 < srad p := lt_trans (by norm_num) hr.1
  have cm : ContDiffAt ℝ ∞ (map x) p := cd_wind _ _ hp ct ca
  have hm : (jacmat (map x) p).det ≠ 0 := wind_ne _ _ h.ok.2.1 hp
    (ct.of_le (by decide)) (ca.of_le (by decide))
  obtain ⟨cg,-,hg⟩ := h.exterior _ (by rwa [he])
  constructor
  · exact (cg.pullback cm hm).congr (sew_outer hr.1)
  rw [Coord.ricci_congr (sew_outer hr.1), (sew_outer hr.1).eq_of_nhds, outer,
    (cg.of_le (by decide)).ricci_pullback (cm.of_le (by decide)) hm, Coord.pullback, hg]
  exact Rank.m.pull_smul ..

end Data

/-! #### Continue identities radially -/

def zone (α R : ℝ) : Set (V 4) :=
  {p | srad p ∈ Set.Ioo (2-α^2) (R+0.01)}

def width (α : ℝ) := α^2 / 4

lemma Small.width_mem (ha : Small α) : width α ∈ Set.Ioc (0:ℝ) 0.01 :=
  ⟨div_pos (pow_pos ha.1 _) (by norm_num), by unfold width; linarith [ha.bound]⟩

variable {R Λ : ℝ} {b : FieldM}

lemma open_zone : IsOpen (zone α R) := isOpen_Ioo.preimage continuous_srad

lemma Small.zone_pos (ha : Small α) (hp : p ∈ zone α R) : 0 < srad p := by
  linarith [ha.bound, hp.1]

lemma Small.ef_zone (ha : Small α) : efBelt (width α) R ⊆ zone α R := by
  rintro p ⟨lo,hi⟩
  unfold width at lo
  exact ⟨by linarith [pow_pos ha.1 2],by linarith⟩

namespace Data

variable (h : Data α R Λ x b g W)
include h

lemma collar_zone : collar α ⊆ zone α R := by
  intro p hp
  obtain ⟨lo,hi⟩ := abs_lt.mp (show |d p| < α^2 from hp)
  unfold d at lo hi
  exact ⟨by linarith,by linarith [h.small.bound, h.big]⟩

omit h in
lemma cases (hp : p ∈ zone α R) : p ∈ collar α ∨ srad p ∈ Set.Ioo 2 (R+0.01) := by
  rcases le_or_gt (srad p) 2 with hr|hr
  · left
    change |srad p - 2| < α^2
    rw [abs_of_nonpos (by linarith), neg_sub, sub_lt_comm]
    exact hp.1
  · exact Or.inr ⟨hr,hp.2⟩

lemma propagate (hp : p ∈ zone α R) {f k : FieldM}
    (cf : ∀ q ∈ collar α, srad p ≤ srad q → ContDiffAt ℝ ω f q)
    (ck : ∀ q ∈ collar α, srad p ≤ srad q → ContDiffAt ℝ ω k q)
    (he : ∀ q, srad q ∈ Set.Ioo 2 (R+0.01) → f q = k q) :
    f p = k p := by
  rcases lt_or_ge 2 (srad p) with hr|hr
  · exact he p ⟨hr,hp.2⟩
  have hrp := h.small.zone_pos hp
  let q (r : ℝ) := (r/srad p) • p
  let I := Set.Ico (srad p) (2+α^2)
  have rp {r} (hm : r ∈ I) : srad (q r) = r := by
    have hpos := hrp.trans_le hm.1
    rw [srad, sp_smul, rad_smul, abs_of_pos (div_pos hpos hrp)]
    exact div_mul_cancel₀ _ hrp.ne'
  have hc {r} (hm : r ∈ I) : q r ∈ collar α := by
    change |srad (q r) - 2| < α^2
    rw [rp hm, abs_lt]
    constructor <;> linarith [hm.1, hm.2, hp.1]
  have an {u : FieldM} (cu : ∀ q ∈ collar α, srad p ≤ srad q → ContDiffAt ℝ ω u q) :
      AnalyticOnNhd ℝ (u ∘ q) I :=
    fun r hm => ((cu _ (hc hm) (by rw [rp hm]; exact hm.1)).comp r
      ((contDiffAt_id.div_const _).smul contDiffAt_const)).analyticAt
  have hlt : 2 < 2+α^2 := lt_add_of_pos_right _ (pow_pos h.small.1 _)
  obtain ⟨r,lo,hi⟩ := exists_between hlt
  have hh : (f ∘ q) =ᶠ[𝓝 r] (k ∘ q) := by
    filter_upwards [Ioo_mem_nhds lo hi] with t ht
    have m : t ∈ I := ⟨le_trans hr ht.1.le,ht.2⟩
    exact he _ ⟨by rw [rp m]; exact ht.1,(h.collar_zone (hc m)).2⟩
  have e := (an cf).eqOn_of_preconnected_of_eventuallyEq (an ck) isPreconnected_Ico
    ⟨hr.trans lo.le, hi⟩ hh (show srad p ∈ I from ⟨le_rfl,lt_of_le_of_lt hr hlt⟩)
  simpa only [Function.comp_apply, q, div_self hrp.ne', one_smul] using e

lemma toric (hp : p ∈ zone α R) : ToricAt (sew α x g W) p where
  time t := by
    refine h.propagate hp (f := sew α x g W ∘ shiftT t) (fun q m _ => ?_)
      (fun _ m _ => h.cd m) (fun _ m => (h.outer_toric m).time t)
    have hm : shiftT t q ∈ collar α := by change |d _| < _; rwa [d_shift]
    exact (h.cd hm).comp q (contDiff_shiftT t).contDiffAt
  axial z := by
    refine h.propagate hp (f := sew α x g W ∘ rot z)
      (k := fun q => rotM z * sew α x g W q * (rotM z)ᵀ) (fun q m _ => ?_)
      (fun _ m _ => (contDiffAt_const.matrix_mul (h.cd m)).matrix_mul contDiffAt_const)
      (fun _ m => (h.outer_toric m).axial z)
    have hm : rot z q ∈ collar α := by change |d _| < _; rwa [d,srad_rot]
    exact (h.cd hm).comp q (contDiff_rot contDiff_const contDiff_id).contDiffAt

variable [CurvatureAPI]

lemma symm (hp : p ∈ zone α R) : (sew α x g W p).IsSymm :=
  h.propagate hp (f := fun p => (sew α x g W p)ᵀ)
    (fun _ m _ => (h.cd m).matrix_transpose) (fun _ m _ => h.cd m)
    (fun _ m => (h.ricci m).1.isSymm)

lemma smooth (hp : p ∈ zone α R) : ContDiffAt ℝ ∞ (sew α x g W) p :=
  (cases hp).elim (fun m => (h.cd m).of_le le_top) (fun m => (h.ricci m).1.contDiffAt)

lemma extended (hl : ∀ p ∈ efBelt (width α) R, Lorentz (sew α x g W p)) :
    Extended (width α) R Λ (clock x) b (sew α x g W) where
  toric _ m := h.toric (h.small.ef_zone m)
  glue _ := h.far
  vacuum p m := by
    have hp := h.small.ef_zone m
    refine ⟨h.smooth hp,hl p m,h.propagate hp (k := fun q => Λ • sew α x g W q)
      (fun q hc hq => ?_) (fun _ hc _ => (contDiffAt_const (c := Λ)).smul (h.cd hc))
      (fun _ t => (h.ricci t).2)⟩
    have em : q ∈ efBelt (width α) R :=
      ⟨le_trans m.1 hq, by linarith [(collar_bounds h.small hc).2, h.big]⟩
    have cg : Coord.IsMetricAt ω (sew α x g W) q :=
      ⟨h.cd hc,(open_zone.eventually_mem (h.collar_zone hc)).mono fun _ => h.symm,
       (hl _ em).det_ne⟩
    exact cg.ricci_contDiffAt le_top

end Data

/-! #### Model -/

lemma schw_cd (hp : 0 < srad p) : ContDiffAt ℝ ω Align.schw p := by
  have h : ContDiffAt ℝ ω (fun q : V 4 => tx 1 (-dir (sp q))) p := by
    simp only [←dt_sub_dr]
    exact contDiffAt_const.sub (contDiffAt_dr hp)
  have k : ContDiffAt ℝ ω (fun q => Matrix.vecMulVec (tx 1 (-dir (sp q))) (tx 1 (-dir (sp q)))) p :=
    contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp h i).mul (contDiffAt_pi.mp h j)
  exact (contDiffAt_const (c := eta 4)).add
    (((contDiffAt_const (c := 2)).div (contDiffAt_srad hp) hp.ne').smul k)

variable [Kerr.BLTheory] [ChartTheory] [CurvatureAPI]

lemma Data.model (hs : Small α) (ha : |a| < 1) (hw : Fits α (model a).2 W) :
    Data α 4.5 0 (pack a unitClock) (Kerr.bl a) (base a) W where
  small := hs
  big := by norm_num
  ok := ⟨ha,OK.zero.2⟩
  exterior _ h := ⟨metric_base ha h.1,(Rank.both_m.mp (both_base a h.1)).1,
    by rw [zero_smul,ricci_base ha h.1]⟩
  glue _ h := (base_far a (lt_of_lt_of_le (by norm_num) h.1)).eq_of_nhds
  fits := ⟨_,(model_valid ha).linked,hw⟩

lemma schw_eq (hs : Small α) (hw : Fits α (model 0).2 W) (hp : p ∈ zone α 4.5) :
    sew α zeroParam (base 0) W p = Align.schw p := by
  have h := Data.model hs OK.zero.1 hw
  refine h.propagate hp (fun _ m _ => h.cd m)
    (fun _ m _ => schw_cd (collar_pos hs m)) (fun q m => ?_)
  rw [(sew_outer m.1).eq_of_nhds, outer, map_zero,base_zero,pull_unitClock m.1]

end

/-!
## Polish: Estimates through the horizon

Once the holomorphic bolt germs have been obtained with error
control, use the sewing lemma. Compare expressions at two nearby
sets of parameters: actual vs model at the same spin, then that
model vs the zero spin model. Thus we also get signature, needed
in continuing the vacuum equation.
-/

section

open Ax Lib Ell.Reg Ultra _root_.Filter

variable {α R : ℝ}

/-! ### Estimate package -/

structure Estimate (α R : ℝ) (Λ C : Hy ℝ) (x : Hy Param) (b g : Hy FieldM) (W : Hy Tube) : Prop where
  param : Near (𝓝 zeroParam) x
  data : Ev (Data α R Λ x b g W)
  joint : ∀ p ∈ collar α, joint 0 (pt α p)
  exterior : ∀ δ : ℝ, 0 < δ → ∀ p : Hy (V 4), Ev (srad p ∈ Set.Icc (2+δ) R) →
    AllJetAt .base C (g - base x.1) p
  tube : ∀ z : Hy (Z 4), Ev (TubePoint α z) → AllJetAt .base C (W - bg x.1) z

def exprOut (z : (Param × V 4) × M₄) :=
  Rank.m.pull (frameEF z.1.1 z.1.2) (base z.1.1.1 z.1.2 + z.2)

def exprIn (α : ℝ) (z : (Param × V 4) × CM₄) :=
  Rank.m.re (Rank.m.pull (jac α (Rate z.1.1) (Twist z.1.1) z.1.2)
    (bg z.1.1.1 (pt α z.1.2) + z.2))

lemma cd_outside [Kerr.BLTheory] {p : V 4} (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ exprOut ((zeroParam,p),0) := by
  have cb := (cd_base_joint OK.zero.1 hp).comp ((zeroParam,p),(0:M₄))
    (contDiffAt_fst.fst.fst.prodMk contDiffAt_fst.snd)
  have cf := (OK.zero.cd_frame hp).comp ((zeroParam,p),(0:M₄)) contDiffAt_fst
  exact Rank.m.contDiffAt_pull cf
    (cb.add contDiffAt_snd)

lemma cd_inside {p : V 4} (hp : 0 < srad p) (hb : joint 0 (pt α p)) :
    ContDiffAt ℝ ∞ (exprIn α) ((zeroParam,p),0) := by
  let z := ((zeroParam,p),(0:CM₄))
  have ca := Complex.ofRealCLM.contDiff (n := ω) |>.contDiffAt.comp z contDiffAt_fst.fst.fst
  unfold joint at hb
  have cb := (hb.restrict_scalars ℝ).comp z
    (ca.prodMk ((cd_pt hp α).comp z contDiffAt_fst.snd))
  have cj := cd_jac (OK.zero.cd_Rate.comp z contDiffAt_fst.fst)
    (OK.zero.cd_Twist.comp z contDiffAt_fst.fst) contDiffAt_fst.snd hp α
  have cf := Rank.m.re.contDiff.contDiffAt.comp z (Rank.m.contDiffAt_pull cj (cb.add contDiffAt_snd))
  exact cf.of_le le_top

lemma Data.out_eq {x : Param} {Λ : ℝ} {b g : FieldM} {W : Tube}
    (h : Data α R Λ x b g W) {p : V 4} (hp : srad p ∈ Set.Ioo 2 (R+0.01)) :
    sew α x g W =ᶠ[𝓝 p] fun q => exprOut ((x,q), (g - base x.1) q) := by
  filter_upwards [continuous_srad.continuousAt.eventually (isOpen_Ioo.eventually_mem hp)]
    with q hq
  simp only [h.frame hq,exprOut,Pi.sub_apply,add_sub_cancel]

lemma Data.in_eq {x : Param} {Λ : ℝ} {b g : FieldM} {W : Tube}
    (h : Data α R Λ x b g W) {p : V 4} (hp : p ∈ collar α) :
    sew α x g W =ᶠ[𝓝 p] fun q => exprIn α ((x,q), (W - bg x.1) (pt α q)) := by
  filter_upwards [h.seam hp] with q e
  simp only [e,exprIn,Pi.sub_apply,add_sub_cancel]
  rfl

variable {x y : Hy Param} {C : Hy ℝ} {p : Hy (V 4)} {q : V 4}

/-- Compare smooth expressions with inputs
(parameters, point, field error). -/
lemma compare {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : (Param × V 4) × E → M₄} {f g : Hy (V 4 → E)}
    (hc : C ≺ 1) (hx : Near (𝓝 zeroParam) x) (hy : Near (𝓝 zeroParam) y)
    (he : ‖x-y‖ ≲ C) (hp : Near (𝓝 q) p)
    (hΦ : ContDiffAt ℝ ∞ Φ ((zeroParam,q),0))
    (hf : AllJetAt .base C f p) (hg : AllJetAt .base C g p) :
    AllJetAt .base C (fun r => Φ ((x,r),f r) - Φ ((y,r),g r)) p := by
  have jets {x : Hy Param} {f : Hy (V 4 → E)} (hx : Near (𝓝 zeroParam) x)
      (hf : AllJetAt .base C f p) :
      AllJetAt .base 1 (fun r => ((x,r),f r)) p ∧
      Near (𝓝 ((zeroParam,q),0)) ((x,p),f p) := by
    have bx := (AllJetAt.of_near (b := .base) contDiffAt_id hx).val
    have near : Near (𝓝 0) (f p) := (halo_std ..).mp
      (halo_zero.mpr ((Budget.bound_base.mp hf.val).trans_strict hc))
    exact ⟨((AllJetAt.const bx).prodMk (AllJetAt.of_near contDiffAt_id hp)).prodMk
      (hf.mono (Budget.bound_base.mpr hc.bound)),
      (hx.tendsto.prodMk_nhds hp.tendsto).prodMk_nhds near.tendsto⟩
  obtain ⟨jf,nf⟩ := jets hx hf
  obtain ⟨jg,ng⟩ := jets hy hg
  refine AllJetAt.comp_sub_of_near ?_ jf jg hΦ nf ng
  simp only [Prod.mk_sub_mk, sub_self]
  exact ((AllJetAt.const (Budget.bound_base.mpr he)).prodMk AllJetAt.zero).prodMk (hf.sub hg)

lemma belt_sub {R' : ℝ} (h : R ≤ R') :
    efBelt (width α) R ⊆ efBelt (width α) R' :=
  fun _ m => ⟨m.1,m.2.trans h⟩

lemma belt_closed : IsClosed (efBelt (width α) R) := isClosed_Icc.preimage continuous_srad

namespace Estimate

variable {R' : ℝ} {Λ Λ' : Hy ℝ} {b b' g g' : Hy FieldM} {W W' : Hy Tube}

lemma small (h : Estimate α R Λ C x b g W) : Small α :=
  ev_const.mp (h.data.mono Data.small)

lemma near_compare [Kerr.BLTheory] (hc : C ≺ 1)
    (h : Estimate α R Λ C x b g W) (h' : Estimate α R' Λ' C y b' g' W')
    (he : ‖x-y‖ ≲ C) (hr : R ≤ R') (hp : Ev (p ∈ efBelt (width α) R)) (n : Near (𝓝 q) p) :
    AllJetAt .base C (sew α x g W - sew α y g' W') p := by
  have qz := h.small.ef_zone (belt_closed.mem_of_tendsto n.tendsto hp)
  rcases Data.cases qz with m|m
  · have em := n.ev (open_collar.eventually_mem m)
    have cp := collar_pos h.small m
    have tp := AllJetAt.of_near (b := .base) ((cd_pt cp α).of_le le_top) n
    have ep := em.mono (tube_alpha h.small)
    refine (compare hc h.param h'.param he n (cd_inside cp (h.joint q m))
      (tp.comp_left (h.tube _ ep)) (tp.comp_left (h'.tube _ ep))).congr ?_
    filter_upwards [em,h.data,h'.data] with _ m h h' using (h.in_eq m).sub (h'.in_eq m)
  · obtain ⟨δ,pos,d⟩ := exists_between (sub_pos.mpr m.1)
    have ep : Ev (srad p ∈ Set.Icc (2+δ) R) := by
      have eq : 2+δ < srad q := by linarith
      filter_upwards [hp,(n.map continuous_srad.continuousAt).ev (le_mem_nhds eq)]
        with _ mp e using ⟨e,mp.2⟩
    refine (compare hc h.param h'.param he n (cd_outside m.1)
      (h.exterior δ pos p ep)
      (h'.exterior δ pos p (ep.mono fun mp => ⟨mp.1,mp.2.trans hr⟩))).congr ?_
    filter_upwards [ep,h.data,h'.data] with _ mp h h'
    have lo : 2 < srad p := by linarith [mp.1]
    exact (h.out_eq ⟨lo,by linarith [mp.2]⟩).sub (h'.out_eq ⟨lo,by linarith [mp.2]⟩)

end Estimate

lemma time_shadow (hp : Ev (p ∈ efBelt (width α) R)) :
    ∃ t : Hy ℝ, Ev (shiftT t p ∈ efBelt (width α) R) ∧
      ∃ q, Near (𝓝 q) (shiftT t p) := by
  obtain ⟨w,-,h⟩ := compact_limit (isCompact_closedBall (0:V 3) R)
    (x := sp p) (hp.mono fun m => mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans m.2))
  have c : Continuous (tx (n := 3) 0) :=
    (contDiff_const.tx (m := ω) contDiff_id).continuous
  refine ⟨-p 0,hp.mono (fun m => ?_),tx 0 w,?_⟩
  · change srad _ ∈ Set.Icc _ _
    rwa [srad_shiftT]
  · simp only [shiftT,add_neg_cancel]
    exact h.map c.continuousAt

lemma add_time (t : ℝ) (q : V 4) : tx t 0 + q = shiftT t q := by
  simpa [shiftT,add_comm t] using (tx_add t (q 0) 0 (sp q)).symm

variable {R' : ℝ} {Λ Λ' : Hy ℝ} {b b' g g' : Hy FieldM} {W W' : Hy Tube}

lemma Estimate.compare [Kerr.BLTheory] (hc : C ≺ 1)
    (h : Estimate α R Λ C x b g W) (h' : Estimate α R' Λ' C y b' g' W')
    (he : ‖x-y‖ ≲ C) (hr : R ≤ R') (hp : Ev (p ∈ efBelt (width α) R)) :
    AllJetAt .base C (sew α x g W - sew α y g' W') p := by
  obtain ⟨t,m,q,n⟩ := time_shadow hp
  have k := h.near_compare hc h' he hr m n
  refine (AllJetAt.comp_add_left (tx t 0)
    (k.congr_point (.of_forall (add_time _ _).symm))).congr ?_
  filter_upwards [hp,h.data,h'.data] with _ m h h'
  filter_upwards [open_zone.eventually_mem (h.small.ef_zone m),
    open_zone.eventually_mem (h'.small.ef_zone (belt_sub hr m))] with z hz hz'
  rw [Pi.sub_apply,Pi.sub_apply,add_time,(h.toric hz).time,(h'.toric hz').time]

lemma Estimate.finish [CurvatureAPI] [Align.EndAPI]
    (h : Estimate α R Λ C x b g W)
    (close : ∀ p : Hy (V 4), Ev (p ∈ efBelt (width α) R) →
      Halo (Align.schw p) (sew α x g W p)) :
    Ev (Extended (width α) R Λ (clock x) b (sew α x g W)) := by
  suffices Ev (∀ p ∈ efBelt (width α) R, Lorentz (sew α x g W p)) by
    filter_upwards [this,h.data] with _ l d using d.extended l
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨t,m,q,n⟩ := time_shadow hp
  have pos := h.small.zone_pos (h.small.ef_zone (belt_closed.mem_of_tendsto n.tendsto m))
  have u : Near (𝓝 (Align.schw q)) (Align.schw p) := by
    have k := n.map (schw_cd pos).continuousAt
    simpa only [Align.schw, sp_shiftT] using k
  have v := (halo_std ..).mp (((halo_std ..).mpr u).trans (close p hp))
  refine v.tendsto.eventually_lorentz (Align.EndAPI.sliced_schw pos).toLorentz ?_
  filter_upwards [hp,h.data] with _ m d using d.symm (d.small.ef_zone m)

/-! ### Jets of bounded holomorphic germs -/

lemma jets_germ {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    {z : Hy E} {f : Hy (E → F)} (h : HolBound z f) :
    AllJetAt .base 1 f z := by
  intro n
  induction n generalizing F with
  | zero =>
    exact JetAt.of_order_zero
      ((cd_germ h).mono fun k => (k.restrict_scalars ℝ).of_le le_top)
      (Budget.bound_base.mpr h.val)
  | succ n ih =>
    refine ((ih h.fderiv).map (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ)).of_hasFDerivAt
      (Budget.bound_base.mpr h.val) ?_
    filter_upwards [cd_germ h] with _ k
    filter_upwards [k.eventually (by decide)] with y hy
    exact (hy.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ

/-! ### Parameter regimes and comparisons -/

variable {a : Hy ℝ} {f : Hy HarborClock}

lemma small_param : ‖pack a unitClock - zeroParam‖ ≲ a := by
  simpa [zeroParam,pack,Prod.norm_def] using (Bound.refl a).abs

lemma clock_param (hf : TightClock C f) :
    ‖pack a f - pack a unitClock‖ ≲ C := by
  simp only [pack,unitClock,Prod.mk_sub_mk,Prod.norm_def,sub_zero,sub_self,norm_zero]
  have pair {u v : Hy ℝ} (hu : u ≲ C) (hv : v ≲ C) : max u v ≲ C := by
    rcases ev_or.mp (.of_forall (le_total u v)) with e|e
    · exact (Bound.of_ev_eq (e.mono max_eq_right)).trans hv
    · exact (Bound.of_ev_eq (e.mono max_eq_left)).trans hu
  exact pair Bound.zero (pair hf.ratio.abs (pair hf.speed.abs hf.mass.abs))

lemma halo_from {E : Type*} [NormedAddCommGroup E] {u v : Hy E}
    (hc : C ≺ 1) (he : ‖u-v‖ ≲ C) : Halo v u := by
  unfold Halo
  simp only [dist_eq_norm]
  exact he.trans_strict hc

lemma param_halo (ha : a ≺ 1) : Halo zeroParam (pack a unitClock) :=
  halo_from ha small_param

lemma collar_spin (hs : Small α) (ha : a ≺ 1) : Ev (|a| ≤ α) := by
  filter_upwards [ha.lt_mul hs.1] with _ he
  simpa using he.le

variable {M : ℝ} {F : Hy Tube} {w : Hy (V 4 → CM₄)}

lemma good_joint (hs : Small α) (h : Ev (Good α M w F))
    (p : V 4) (m : p ∈ collar α) : joint 0 (pt α p) :=
  ev_const.mp (h.mono fun k => (k.at_tube hs (tube_alpha hs m) (by simpa using hs.1.le)).2)

variable [Kerr.BLTheory]

lemma estimate_actual (ha : a ≺ 1) (hc : C ≺ 1) (hp : Ev (0 < C))
    (hw : Warm a Λ C b g w) (hf : TightClock C f) (hs : Small α)
    (h : Ev (Good α M (C⁻¹ • (w - (model a).2)) F)) :
    Estimate α 2.75 Λ C (pack a f) b g (full a C F) := by
  have n := (halo_std ..).mp
    ((param_halo ha).trans (halo_from hc (clock_param hf)))
  refine ⟨n,?_,good_joint hs h,hw.jets,?_⟩
  · filter_upwards [n.ev (OK.isOpen.eventually_mem OK.zero),h,hp,hw.inner,collar_spin hs ha]
      with _ ok k cp d l
    exact ⟨hs,by norm_num,ok,
      fun q m => d.exterior q ⟨m.1,m.2.trans (by norm_num)⟩,
      d.agree,_,d.linked, k.fits_full hs l cp.ne'⟩
  · intro z hz
    simp only [pack,full,add_sub_cancel_left]
    have k := (jets_germ (tube_germ h hs hz)).const_smul (Budget.Bound.refl C)
    simp only [mul_one] at k
    exact k

variable [ChartTheory] [CurvatureAPI]

lemma estimate_model (ha : a ≺ 1) (hs : Small α) (h : Ev (Good α M w F)) (C : Hy ℝ) :
    Estimate α 4.5 0 C (pack a unitClock) (Kerr.bl a) (base a) (bg a) := by
  refine ⟨(halo_std ..).mp (param_halo ha),?_,good_joint hs h,?_,?_⟩
  · filter_upwards [h,collar_spin hs ha] with _ k l
    exact Data.model hs (by linarith [hs.2]) (k.fits_bg hs l)
  · intro δ _ p _
    simp only [pack,sub_self]
    exact AllJetAt.zero
  · intro z _
    simp only [pack,sub_self]
    exact AllJetAt.zero

lemma compare_spin (ha : a ≺ 1) (hs : Small α) (h : Ev (Good α M w F))
    (hp : Ev (p ∈ efBelt (width α) 4.5)) :
    AllJetAt .base a (sew α (pack a unitClock) (base a) (bg a) - Align.schw) p := by
  have z : 0 ≺ 1 := Bound.zero.trans_strict ha
  refine ((estimate_model ha hs h a).compare ha (estimate_model z hs h a)
    small_param le_rfl hp).congr ?_
  filter_upwards [hp,h] with _ m k
  filter_upwards [open_zone.eventually_mem (hs.ef_zone m)] with q mq
  rw [Pi.sub_apply, Pi.sub_apply, ←schw_eq hs (k.fits_bg hs (by simpa using hs.1.le)) mq]
  rfl

lemma finish [Align.EndAPI] (ha : a ≺ 1) (hc : C ≺ 1) (hp : Ev (0 < C))
    (hw : Warm a Λ C b g w) (hf : TightClock C f)
    (hg : BoltGerms (C⁻¹ • (w - (model a).2))) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 0.01, ∃ u k : Hy FieldM, Extensions δ a Λ C f b u k := by
  obtain ⟨α,hs,M,F,h⟩ := hg.collar
  have act := estimate_actual ha hc hp hw hf hs h
  have mdl := estimate_model ha hs h C
  have r : (2.75:ℝ) ≤ 4.5 := by norm_num
  have err {p : Hy (V 4)} := act.compare hc mdl (clock_param hf) r (p := p)
  have spin {p : Hy (V 4)} := compare_spin ha hs h (p := p)
  refine ⟨_,hs.width_mem,_,_,act.finish ?_,mdl.finish ?_,fun _ => err,fun _ => spin⟩
  · exact fun p m => (halo_from ha (Budget.bound_base.mp ((spin (p := p) (m.mono (fun hm => belt_sub r hm))).val))).trans
      (halo_from hc (Budget.bound_base.mp (err m).val))
  · exact fun p m => halo_from ha (Budget.bound_base.mp (spin m).val)

end

/-!
## Wick: Extension through the bolt

Assembly: use the vacuum model to form the equation for the
normalized difference. Analytic elliptic regularity now supplies
the holomorphic bolt germs, to which we apply the Kruskal sewing
and estimates.
-/

section

open Ax Lib Ell.Reg Ultra _root_.Filter Engine EE.Spot

variable [Kerr.BLTheory] [ChartTheory] [GaugeTheory] [CurvatureAPI]

lemma equation {a C Λ : ℝ} {w : V 4 → CM₄} {b g : FieldM} {y : V 4}
    (ha : |a| < 1) (cp : 0 < C) (h : Inner a Λ b g w) (hy : y ∈ wickDom) :
    op a C Λ (emb y, state (C⁻¹ • (w - (model a).2)) y) = 0 := by
  have m := isOpen_wickDom.eventually_mem hy
  have mw : IsMetricAt w y :=
    ⟨Cal.niceM_real.mpr (m.mono fun _ => h.wick_cd _),
      m.mono (fun _ => h.wick_symm _),h.wick_det _ hy⟩
  rw [op,actual,layer]
  dsimp only
  rw [ref_emb ha hy]
  have eq (f : V 4 → CM₄) : state f y = jetTwo f y := rfl
  simp only [eq]
  rw [jetTwo_smul, Complex.coe_smul, smul_inv_smul₀ cp.ne',
    jetTwo_sub ((h.wick_cd _ hy).of_le (by decide)) ((wick_cd ha hy).of_le le_top),
    add_sub_cancel]
  change (C:ℂ)⁻¹ • (ReducedRic w (model a).2 y - ReducedRic (model a).2 (model a).2 y -
    (Λ:ℂ) • w y) = 0
  rw [reducedRic_eq mw (wick_spot ha hy), wick_reduced ha hy, h.red y hy, sub_zero,
    sub_self, smul_zero]

variable [RegTheory] [Align.EndAPI]

public theorem makeWickTheory [Respond] [WarmTheory] : WickTheory where
  extend sk hf := by
    obtain ⟨g,w,hw⟩ := WarmTheory.warm sk
    refine finish sk.a_small sk.C_small sk.C_pos hw hf
      (germs_of_equation sk.a_small sk.C_pos sk.C_small sk.cosmo hw.wick ?_)
    filter_upwards [(near_real sk.a_small).ev
        (continuous_abs.continuousAt.eventually
          (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))),
      sk.C_pos, hw.inner] with _ ha cp h
    exact fun _ => equation ha cp h

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Chart.Horizon.makeWickTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Horizon
