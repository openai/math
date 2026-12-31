module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source.Foil

/-!
# Patching near the source line

Cut off near a line with spacetime-periodic boundary conditions. When
patching sufficiently flat germs along the line we can send the radius
to zero, with convergence through a given number of derivatives. We
use this both in choosing a comparison medium and testing low modes.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open SmoothBranching

open SmoothBranching.Ultra _root_.Set _root_.Filter SmoothBranching.PDE
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances

section
open SmoothBranching.Ultra.Extensions

public structure Line where
  loc : ℝ → V 3
  smooth : ContDiff ℝ ∞ loc
  small t : ‖loc t‖ ≤ 1/5

namespace Line

variable (s : Line)

@[expose] public def off (x : V 4) := sp x - s.loc (x 0)
@[expose] public def atTime (t : ℝ) := tx t (s.loc t)

structure Bump where
  fn : V 3 → ℝ
  cd : ContDiff ℝ ∞ fn
  lo : ∀ x, ‖x‖ ≤ 1 → fn x = 1
  hi : ∀ x, 2 ≤ ‖x‖ → fn x = 0

lemma bump_exists : Nonempty Bump := by
  obtain ⟨f,hf,-,h,g⟩ := exists_contDiff_cutoff_of_isClosed (E := V 3)
    (isClosed_le continuous_norm (continuous_const (y := 1)))
    (isClosed_le (continuous_const (y := 2)) continuous_norm)
    (disjoint_left.mpr fun _ (hx : _ ≤ 1) (hy : 2 ≤ _) =>
      (by norm_num : ¬(2:ℝ)≤1) (hy.trans hx))
  exact ⟨⟨f,hf,fun _ hx => subset_of_mem_nhdsSet h hx,
    fun _ hx => subset_of_mem_nhdsSet g hx⟩⟩

def χ := bump_exists.some

def weight (r : ℝ) (x : V 4) := χ.fn (r⁻¹ • s.off x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cut (r : ℝ) (f : V 4 → E) (x : V 4) := s.weight r x • f x

public def wrap (r : ℝ) (f : V 4 → E) := periodize4 (s.cut r f)
variable {r : ℝ} {f : V 4 → E}

@[expose] public def Radius (r : ℝ) := r ∈ Ioc 0 (1/20)

public lemma spatial (r : ℝ) (f : V 4 → E) : PerOn univ (s.wrap r f) :=
  perOn_periodize4 _

public lemma periodic {P : ℝ} (hs : Function.Periodic s.loc P)
    (hf : Function.Periodic f (tx P 0)) :
    Function.Periodic (s.wrap r f) (tx P 0) := by
  have e (x : V 4) : sp (x + tx P 0) = sp x := by
    change sp x + sp (tx P 0) = _
    rw [sp_tx, add_zero]
  have t (x : V 4) : (x + tx P 0 : V 4) 0 = x 0 + P := rfl
  intro x
  have d : reduce4 (x + tx P 0) = reduce4 x + tx P 0 := by
    conv_rhs => rw [← tx_sp (reduce4 x + tx P 0)]
    rw [e, t, reduce4_time, sp_reduce4]
    rw [reduce4, e, t]
  unfold wrap periodize4 cut weight off
  rw [d, t, e, hs, hf]

lemma sp_bound (x) : ‖sp x‖ ≤ ‖s.off x‖ + 1/5 :=
  (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (s.small _))

public lemma wrap_eq (hr : Radius r) (f : V 4 → E) {x} (hx : ‖s.off x‖ ≤ r) :
    s.wrap r f x = f x := by
  rw [wrap, periodize4_eq _ (by linarith only [s.sp_bound x,hx,hr.2]), cut, weight,
    χ.lo _ (by rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.1.le,
      inv_mul_le_iff₀ hr.1,mul_one]), one_smul]
lemma cd_sp : ContDiff ℝ ∞ (sp : V 4 → V 3) :=
  (txCLE 3).symm.contDiff.snd

public lemma cd_off : ContDiff ℝ ∞ s.off :=
  cd_sp.sub (s.smooth.comp (contDiff_apply _ _ _))

lemma cd_weight (r) : ContDiff ℝ ∞ (s.weight r) :=
  χ.cd.comp ((contDiff_const (c := r⁻¹)).smul s.cd_off)

lemma cut_zero (hr : Radius r) {x} (h : 2*r ≤ ‖s.off x‖) :
    s.cut r f x = 0 := by
  rw [cut, weight, χ.hi _ (by rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.1.le,
      le_inv_mul_iff₀ hr.1,mul_comm]), zero_smul]

lemma cut_away (hr : Radius r) {x} (h : 2*r < ‖s.off x‖) :
    s.cut r f =ᶠ[𝓝 x] 0 :=
  (s.cd_off.continuous.norm.continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ hh => s.cut_zero hr hh.le

lemma cut_outer (hr : Radius r) (x) (h : 1/3 < ‖sp x‖) :
    s.cut r f x = 0 :=
  s.cut_zero hr (by linarith only [hr.2,h,s.sp_bound x])
lemma periodize {n : ℕ∞ω} {G : Hy (V 4 → E)} {g}
    (h : ∀ x, TendsCAt n uf @G g x)
    (hG : Ev (∀ x, 1/3 < ‖sp x‖ → G x = 0))
    (hg : ∀ x, 1/3 < ‖sp x‖ → g x = 0) (x) :
    TendsCAt n uf (fun _ => periodize4 G) (periodize4 g) x := by
  by_cases hx : ‖sp (reduce4 x)‖ < 1/2
  · obtain ⟨k,hk⟩ := exists_reduce4 x
    have t : ContDiffAt ℝ n reduce4 x :=
      (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
        (reduce4_eventuallyEq (n:=k) (hk ▸ hx))
    exact t.tendsCAt.andThen (h _)
  · have c : Continuous (fun x => ‖sp (reduce4 x)‖) :=
      continuous_norm_reduce.comp cd_sp.continuous
    have e := c.continuousAt.eventually
      (lt_mem_nhds (show 1/3 < ‖sp (reduce4 x)‖ by grind))
    exact (contDiffAt_const (c := (0:E))).tendsCAt.congr
      ((Eventually.prod_mk hG e).mono fun _ ⟨hn, ht⟩ => (hn _ ht).symm)
      (e.mono fun _ ht => (hg _ ht).symm)

public lemma fixed {n : ℕ∞ω} (hn : n ≤ ∞) (hr : Radius r)
    {F : Hy (V 4 → E)} (h : ∀ x, ‖s.off x‖ ≤ 2*r → TendsCAt n uf @F f x) :
    ∀ x, TendsCAt n uf (fun _ => s.wrap r F) (s.wrap r f) x := by
  refine periodize (G := s.cut r F) (fun x => ?_) (.of_forall (s.cut_outer hr)) (s.cut_outer hr)
  rcases le_or_gt ‖s.off x‖ (2*r) with hx|hx
  · exact ((((s.cd_weight r).contDiffAt.of_le hn).tendsCAt).prodMk
      (h x hx)).andThen (g := fun _ z => z.1 • z.2)
        ((contDiffAt_fst.smul contDiffAt_snd).tendsCAt)
  · exact (contDiffAt_const (c := (0:E))).tendsCAt.congr
      ((tendsto_snd.eventually (s.cd_off.continuous.norm.continuousAt.eventually
        (lt_mem_nhds hx))).mono fun _ h => (s.cut_zero hr h.le).symm)
      (s.cut_away hr hx).symm

public lemma cd_wrap {n : ℕ∞ω} (hn : n ≤ ∞) (hr : Radius r)
    (h : ∀ x, ‖s.off x‖ ≤ 2*r → ContDiffAt ℝ n f x) :
    ContDiff ℝ n (s.wrap r f) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (s.fixed hn hr (F := f) (fun y hy => (h y hy).tendsCAt) x).contDiffAt

/-! ## Shrinking the cutoff -/

variable {k : ℕ} {d : Hy ℝ} {x : Hy (V 4)} {x₀ : V 4}
lemma flat_est {x a : V 4} {C : ℝ} (hc : 0 ≤ C) (ha : ‖x - a‖ ≤ 1)
    (hf : ∀ y ∈ segment ℝ a x, ContDiffAt ℝ (↑(2*k+1 : ℕ)) f y ∧
      ‖iteratedFDeriv ℝ (2*k+1) f y‖ ≤ C)
    (hv : ∀ j < 2*k+1, iteratedFDeriv ℝ j f a = 0) :
    jnorm k f x ≤ C * ‖x - a‖ ^ (k+1) := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hf (_ + _ • _) (by
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩)
  refine jnorm_le_iff.mpr fun i hi => ?_
  have g := Taylor.norm_iterated_le_flat (f := fun z => f (a+z)) (C := C)
    (x := x - a) (n := 2*k+1) (fun t ht => (h t ht).1.comp _
      (contDiffAt_const.add contDiffAt_id)) (fun t ht => ?_) ?_
      (show i ≤ 2*k+1 by omega)
  · rw [iteratedFDeriv_comp_add_left, add_sub_cancel] at g
    exact g.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) ha (by omega)) hc))
  · rw [iteratedFDeriv_comp_add_left]
    exact (h t ht).2
  · simp only [iteratedFDeriv_comp_add_left, add_zero]
    exact hv
lemma distance (x : V 4) : ‖x - s.atTime (x 0)‖ ≤ ‖s.off x‖ := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  cases i using Fin.cases with
  | zero =>
    change ‖x 0 - x 0‖ ≤ _
    rw [sub_self,norm_zero]
    exact norm_nonneg _
  | succ i => exact norm_le_pi_norm (s.off x) i
public lemma smooth_path : ContDiff ℝ ∞ s.atTime :=
  (txCLE 3).contDiff.comp (contDiff_id.prodMk s.smooth)

@[expose] public def Flat (f : V 4 → E) (k : ℕ) :=
  ∀ t, ContDiffAt ℝ (↑(2*k+1 : ℕ)) f (s.atTime t) ∧
    ∀ j < 2*k+1, iteratedFDeriv ℝ j f (s.atTime t) = 0

lemma flatJet (hf : s.Flat f k) (hx : Near (𝓝 x₀) x)
    (hd : Near (𝓝 0) d) (hp : Ev (Radius d))
    (hw : Ev (‖s.off x‖ ≤ 2*d)) :
    JetAt .base k (d^(k+1)) f x := by
  have he : Ev (‖x - s.atTime (x 0)‖ ≤ 2*d) := hw.mono (s.distance _ |>.trans ·)
  have ha := (hx.apply 0).map_nhds s.smooth_path.continuous.continuousAt
  have eq := ((hx.sub ha).norm.le ((Near.const 2).mul hd) he)
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at eq
  have hh := (hf (x₀ 0)).1
  rw [← eq] at ha hh
  let C := ‖iteratedFDeriv ℝ (2*k+1) f x₀‖ + 1
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp
    ((hh.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _))).and
      ((hh.continuousAt_iteratedFDeriv le_rfl).norm.eventually (gt_mem_nhds (lt_add_one _))))
  have h : C * (2*d)^(k+1) ≲ d^(k+1) := .const_mul _ ((Bound.const_mul 2 .rfl).pow _)
  refine .of_bound (Budget.base.of_bound h) ?_
  have hhδ := Metric.ball_mem_nhds x₀ hδ
  filter_upwards [he,hp,hx.mem hhδ,ha.mem hhδ] with i e p xh ah
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨(hu xh).1.of_le (by exact_mod_cast show k ≤ 2*k+1 by omega),
    (flat_est hc (e.trans (by linarith only [p.2])) (fun y hy => ?_) (hf (x 0)).2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e _) hc)⟩
  exact (hu ((convex_ball _ _).segment_subset ah xh hy)).imp_right le_of_lt
lemma weightJet (k : ℕ) (hx : Near (𝓝 x₀) x)
    (hp : Ev (Radius d)) (hw : Ev (‖s.off x‖ ≤ 2*d)) :
    JetAt .base k (d⁻¹ ^ k) (s.weight d) x := by
  have h : JetAt .base k d⁻¹ (fun y => d⁻¹ • s.off y) x := by
    simpa only [mul_one] using
      (JetAt.of_near (b := .base)
        (s.cd_off.contDiffAt.of_le (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) hx).const_smul
          (Budget.Bound.refl d⁻¹)
  have g : JetAt .base k 1 χ.fn (d⁻¹ • s.off x) := by
    refine .of_compact (isCompact_closedBall (0:V 3) 2)
      (fun _ _ => χ.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ?_
    filter_upwards [hp, hw] with i p w
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg p.1.le, inv_mul_le_iff₀ p.1, mul_comm] using w
  have hd : 1 ≲[.base] d⁻¹ :=
    Budget.base.of_bound (.of_le (.of_forall zero_le_one)
      (hp.mono fun p => (one_le_inv₀ p.1).mpr (by linarith only [p.2])))
  refine .of_bound (((Budget.Bound.const (↑k.factorial)).mul_left g.bound).mul_left
      ((hd.max h.bound).pow k)) ?_
  filter_upwards [g.cd,h.cd] with i v u
  exact ⟨v.comp x u, jnorm_comp v u⟩

public lemma vanishes (hf : s.Flat f k) (hd : Near (𝓝 0) d) (hp : Ev (Radius d)) :
    ∀ x₀, TendsCAt k uf (fun _ => s.wrap d f) 0 x₀ := by
  refine periodize (g := 0) (G := s.cut d f)
    (fun x₀ => .of_nearJet fun x hx => ?_) (hp.mono fun h => s.cut_outer h) (fun _ _ => rfl)
  have h : JetAt .base k d (s.cut d f) x := by
    by_cases hw : Ev (‖s.off x‖ ≤ 2*d)
    · refine ((s.weightJet k hx hp hw).smul (s.flatJet hf hx hd hp hw) (.const _)).mono ?_
      apply Budget.base.of_bound
      refine (Bound.refl d).congr ?_ (.of_forall rfl)
      filter_upwards [hp] with i hi
      rw [pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hi.1.ne'), one_mul]
    · exact JetAt.zero.congr ((hp.and (ev_not.mpr hw)).mono
        fun pw => s.cut_away pw.1 (lt_of_not_ge pw.2))
  exact NearJet.of_jnorm hx h.cd
    (near_zero_iff.mpr ((Budget.bound_base.mp h.bound).trans_strict (near_zero_iff.mp hd)))

end Line
variable {P : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public def Time (P : ℝ) (f : V 4 → E) : Prop := Function.Periodic f (tx P 0)

public structure Bi (P : ℝ) (f : V 4 → E) : Prop where
  time : Time P f
  space : PerOn univ f

public abbrev Fam (n : ℕ∞ω) (f : V 4 → E) (F : Hy (V 4 → E)) :=
  ∀ x, TendsCAt n uf @F f x

def patch (s : Line) (r : ℝ) (f g : V 4 → E) := f + s.wrap r (g - f)

variable {s : Line} {r : ℝ} {f g : V 4 → E}

lemma patch_bi (hs : Function.Periodic s.loc P)
    (hf : Bi P f) (hg : Time P g) : Bi P (patch s r f g) where
  time := hf.time.add (s.periodic hs (hg.sub hf.time))
  space := hf.space.add (s.spatial r _)

variable {n : ℕ∞ω} {F G : Hy (V 4 → E)}

lemma Fam.add (h : Fam n f F) (k : Fam n g G) : Fam n (f+g) (F+G) :=
  fun x => ((h x).prodMk (k x)).andThen (g := fun _ z => z.1 + z.2)
    ((contDiffAt_fst.add contDiffAt_snd).tendsCAt)

lemma Fam.patch (h : Fam n f F) (hn : n ≤ ∞) (hr : Line.Radius r)
    (hg : ∀ x, ‖s.off x‖ ≤ 2*r → TendsCAt n uf @G g x) :
    Fam n (patch s r f g) (patch s r F G) :=
  h.add (s.fixed hn hr fun x hx =>
    ((hg x hx).prodMk (h x)).andThen (g := fun _ z => z.1 - z.2)
      ((contDiffAt_fst.sub contDiffAt_snd).tendsCAt))

lemma patch_cd (hn : n ≤ ∞) (hr : Line.Radius r) (h : ContDiff ℝ n f)
    (hg : ∀ x, ‖s.off x‖ ≤ 2*r → ContDiffAt ℝ n g x) :
    ContDiff ℝ n (patch s r f g) :=
  h.add (s.cd_wrap hn hr fun x hx => (hg x hx).sub h.contDiffAt)

lemma patch_eq (hr : Line.Radius r) (x) (hx : ‖s.off x‖ ≤ r) :
    patch s r f g x = g x := by
  rw [patch, Pi.add_apply, s.wrap_eq hr _ hx, Pi.sub_apply, add_sub_cancel]

@[expose] public def Robust (n : ℕ∞ω) (P : ℝ) (Good : (V 4 → E) → Prop) : Prop :=
  ∀ ⦃f⦄, Bi P f → ContDiff ℝ n f → Good f → ∀ ⦃G : Hy (V 4 → E)⦄,
    Fam 1 f G → Ev (Bi P G ∧ ContDiff ℝ n G) → Ev (Good G)

/-- Fill in a limiting field globally while maintaining a robust
predicate (for us, success of a cold estimate). -/
lemma paste {R : ℝ} (hn : n ≤ ∞) (h1 : 1 ≤ n) (hs : Function.Periodic s.loc P)
    {Good : (V 4 → E) → Prop} (h : Robust n P Good)
    (hbf : Bi P f) (hcf : ContDiff ℝ n f) (hf : Good f)
    (hg : Time P g) (ha : s.Flat (g-f) 1)
    (hR : 0 < R) (c : ∀ x, ‖s.off x‖ ≤ R → ContDiffAt ℝ ∞ g x)
    (hF : Fam 1 f F) (hsm : Ev (Bi P F ∧ ContDiff ℝ ∞ F)) :
    ∃ r, Line.Radius r ∧ 2*r ≤ R ∧
      ∃ u, Bi P u ∧ ContDiff ℝ ∞ u ∧ Good (patch s r u g) := by
  have p : ∃ r, Line.Radius r ∧ 2*r ≤ R ∧ Good (patch s r f g) := by
    obtain ⟨d, hd⟩ := exists_near (𝓝[>] (0:ℝ))
    have hd₀ := hd.of_within
    have he : Ev (Line.Radius d ∧ 2*d ≤ R) := by
      filter_upwards [hd.mem_of_within,
        hd₀.ev (gt_mem_nhds (by norm_num : (0:ℝ)<1/20)),
        hd₀.ev (gt_mem_nhds (by positivity : 0<R/2))] with _ p l b
      exact ⟨⟨p,l.le⟩,by linarith only [b]⟩
    have hf' : Fam 1 f f := fun _ => (hcf.contDiffAt.of_le h1).tendsCAt
    have hz := hf'.add (g := 0) (s.vanishes ha hd₀ (he.mono And.left))
    rw [add_zero] at hz
    have hw : Ev (Good (patch s d f g)) := h hbf hcf hf hz (he.mono fun hh =>
      ⟨patch_bi hs hbf hg, patch_cd hn hh.1 hcf
        (fun x hx => (c x (hx.trans hh.2)).of_le hn)⟩)
    obtain ⟨_,⟨a,b⟩,u⟩ := (he.and hw).exists
    exact ⟨_,a,b,u⟩
  obtain ⟨r,a,b,good⟩ := p
  have hc x (hx : ‖s.off x‖ ≤ 2*r) := (c x (hx.trans b)).of_le hn
  have wg : Ev (Good (patch s r F g)) := h (patch_bi hs hbf hg)
    (patch_cd hn a hcf hc) good
    (hF.patch (h1.trans hn) a (fun x hx => ((hc x hx).of_le h1).tendsCAt))
    (hsm.mono fun h => ⟨patch_bi hs h.1 hg, patch_cd hn a (h.2.of_le hn) hc⟩)
  obtain ⟨_,⟨j,k⟩,l⟩ := (hsm.and wg).exists
  exact ⟨r,a,b,_,j,k,l⟩

public lemma plating {R : ℝ} (hn : n ≤ ∞) (h1 : 1 ≤ n)
    (hs : Function.Periodic s.loc P)
    {Good : (V 4 → E) → Prop} (h : Robust n P Good)
    (hbf : Bi P f) (hcf : ContDiff ℝ n f) (hf : Good f)
    (approx : ∃ F : Hy (V 4 → E), Fam 1 f F ∧ Ev (Bi P F ∧ ContDiff ℝ ∞ F))
    (hg : Time P g) (ha : s.Flat (g-f) 1) (hG : Ev (Time P G))
    (hR : 0 < R) (c : ∀ x, ‖s.off x‖ ≤ R → TendsCAt ∞ uf @G g x) :
    ∃ u, Bi P u ∧ Good u ∧ ∃ U : Hy (V 4 → E), Ev (Bi P U) ∧ Fam ∞ u U ∧
      ∃ r : ℝ, 0 < r ∧ EqOn u g {x | ‖s.off x‖ ≤ r} ∧
        Ev (EqOn U G {x | ‖s.off x‖ ≤ r}) := by
  obtain ⟨F,a,b⟩ := approx
  obtain ⟨r,p,q,u,bu,cu,w⟩ := paste hn h1 hs h hbf hcf hf hg ha hR
    (fun x hx => (c x hx).contDiffAt) a b
  have v : Fam ∞ u u := fun _ => cu.contDiffAt.tendsCAt
  exact ⟨_,patch_bi hs bu hg,w,patch s r u G,hG.mono (fun k => patch_bi hs bu k),
    v.patch le_rfl p (fun x hx => c x (hx.trans q)), r,p.1,fun _ hx => patch_eq p _ hx,
    .of_forall fun hx => patch_eq p _ hx⟩

/-! ## Convergence lifted by periodicity -/

variable {k : ℕ} {x y : Hy (V 4)} {x₀ : V 4}

public abbrev Face (k : ℕ) (f : V 4 → E) (F : Hy (V 4 → E)) (x : Hy (V 4)) :=
  ∃ a, TendsJet k uf @F @x f a ∧ TendsJet k uf (fun _ => f) @x f a

lemma Face.move (h : Face k f F y) (hp : Ev (Function.Periodic F (y-x)))
    (hq : Ev (Function.Periodic f (y-x))) : Face k f F x := by
  obtain ⟨a,t,t₀⟩ := h
  exact ⟨a,(t.move @x).congr (hp.mono fun e => .of_forall e) .rfl,
    (t₀.move @x).congr (hq.mono fun e => .of_forall e) .rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma reduce_period (h : PerOn univ f) (x) : Function.Periodic f (reduce4 x - x) := by
  obtain ⟨z,hz⟩ := exists_reduce4 x
  rw [hz, add_sub_cancel_left]
  exact fun _ => h.add_latt4 trivial _

public lemma Fam.slab {T : Set ℝ} (h : Fam k f F)
    (hf : PerOn univ f) (hp : Ev (PerOn univ F))
    (hc : IsCompact T) (hx : Ev (x 0 ∈ T)) : Face k f F x := by
  refine Face.move (y := reduce4 x) ?_ (hp.mono (reduce_period · _))
    (.of_forall (reduce_period hf _))
  obtain ⟨a,_,ha⟩ := (isCompact_slabReps hc).exists_near
    (hx.mono (reduce4_mem_slabReps (x := x)))
  exact ⟨a,(h a).tendsJet ha,(h a).contDiffAt.tendsJet ha⟩

public lemma Fam.face (h : Fam k f F) (p : 0 < P)
    (hf : Bi P f) (hp : Ev (Bi P F)) (x : Hy (V 4)) :
    Face k f F x := by
  have ex : Ev (∃ i : ℤ, x 0 + i • P ∈ Icc 0 P) := by
    apply Ev.of_forall; intro _
    obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico p (x 0) 0).exists
    rw [zero_add] at hi
    exact ⟨i,Ico_subset_Icc_self hi⟩
  obtain ⟨i,hi⟩ := ev_exists.mp ex
  have hx : Ev ((x + i • tx P 0 : V 4) 0 ∈ Icc 0 P) := hi
  refine (h.slab hf.space (hp.mono Bi.space) isCompact_Icc hx).move ?_ ?_
  · simpa only [add_sub_cancel_left] using hp.mono (fun b => b.time.zsmul i)
  · simp only [add_sub_cancel_left]
    exact .of_forall (hf.time.zsmul i)
lemma jnear (h : TendsJet k uf @F @x f x₀) :
    Near (𝓝 (jnorm k f x₀)) (jnorm k F x) := by
  induction k with
  | zero =>
    simp only [jnorm_zero]
    exact Near.norm h.tendsto
  | succ k ih =>
    simp only [jnorm_succ]
    exact (ih (h.of_le k.le_succ)).max (Near.norm (h.iter _ le_rfl))

public lemma Face.small (h : Face k f F x) : jnorm k (F-f) x ≺ 1 := by
  obtain ⟨a,j,j₀⟩ := h
  have v : TendsJet k uf (fun _ => F-f) @x (f-f) a := j.sub j₀
  simpa only [near_zero_iff, sub_self, jnorm_zero_fun] using jnear v

public lemma Face.jet (h : Face k f F x) : JetAt .base k 1 F x := by
  obtain ⟨_,j,_⟩ := h
  obtain ⟨C,_,v⟩ := (jnear j).bounded
  exact .of_bound (B := C) (.const _) ((Ev.and j.eventually_cd v).mono fun p =>
    ⟨p.1,(le_abs_self _).trans p.2.le⟩)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

public lemma Fam.lower (h : Fam n f F) {j : ℕ∞ω} (hj : j ≤ n) :
    Fam j f F :=
  fun x => (h x).of_le hj

public lemma Fam.cd (h : Fam n f F) :
    ContDiff ℝ n f :=
  contDiff_iff_contDiffAt.mpr fun x => (h x).contDiffAt

public lemma Fam.cd_ev (h : Fam k f F) (p : 0 < P)
    (hf : Bi P f) (hp : Ev (Bi P F)) : Ev (ContDiff ℝ k F) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (h.face p hf hp x).jet.cd

public lemma Fam.post (h : Fam n f F) {u : E → D} (hu : ContDiff ℝ n u) :
    Fam n (u ∘ f) (u ∘ F) :=
  fun x => (h x).andThen hu.contDiffAt.tendsCAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D] in
public lemma Bi.post (h : Bi P f) (u : E → D) : Bi P (u ∘ f) :=
  ⟨fun x => congrArg u (h.time x), h.space.comp u⟩

omit [NormedSpace ℝ E] in
lemma Bi.range (h : Bi P f) (p : 0 < P) (hf : Continuous f) :
    IsCompact (Set.range f) := by
  have eq : Set.range f = f '' slabReps (Icc 0 P) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico p (x 0) 0).exists
    rw [zero_add] at hi
    let y := x + i • tx P 0
    refine ⟨reduce4 y, reduce4_mem_slabReps (Ico_subset_Icc_self hi), ?_⟩
    calc f (reduce4 y)
      _ = f y := by simpa only [add_sub_cancel] using reduce_period h.space y y
      _ = f x := h.time.zsmul i x
  exact eq.symm ▸ ((isCompact_slabReps isCompact_Icc).image hf)

lemma Fam.compact [LocallyCompactSpace E] (h : Fam k f F) (p : 0 < P)
    (hf : Bi P f) (hp : Ev (Bi P F)) {U : Set E}
    (ho : IsOpen U) (hu : ∀ x, f x ∈ U) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ Ev (∀ x, F x ∈ K) := by
  obtain ⟨K,c,s,u⟩ := exists_compact_between (hf.range p h.cd.continuous)
    ho (range_subset_iff.mpr hu)
  refine ⟨K,c,u,ev_forall.mpr fun x => ?_⟩
  obtain ⟨a,t,_⟩ := h.face p hf hp x
  exact t.tendsto (mem_interior_iff_mem_nhds.mp (s (mem_range_self a)))

end

open scoped VacuumCollapse.Extensions.Matrix

/-! ## Principal projection and wave medium -/

open Branching.WJ SmoothBranching.WJ Branching.Micro SmoothBranching.Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ∞ω} {A : Mat 4 4}

def rp (A : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then -1 else A (min i j) (max i j)

lemma rp_symm : (rp A).IsSymm := by
  ext i j
  simp only [rp, Matrix.transpose_apply, Matrix.of_apply, and_comm, min_comm, max_comm]

lemma rp_time : rp A 0 0 = -1 := by simp [rp]

lemma rp_eq (h : GoodA A) : rp A = A := by
  ext i j
  rw [rp, Matrix.of_apply]
  split
  · next e => rw [e.1,e.2,h.2]
  · rcases le_total i j with l|l
    · rw [min_eq_left l,max_eq_right l]
    · rw [min_eq_right l,max_eq_left l,h.1.isSymm.apply i j]

lemma rp_cd : ContDiff ℝ n rp := by
  refine contDiff_matrix.mpr fun i j => ?_
  simp only [rp, Matrix.of_apply]
  split
  · exact contDiff_const
  · exact contDiff_id.matrix_elem _ _

lemma rp_good : IsOpen {A | GoodA (rp A)} :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    ((rp_cd (n := ∞)).continuous.continuousAt.eventually
      h.1.eventually_symm).mono fun _ hy => ⟨hy rp_symm,rp_time⟩

variable {I : Type}

public def polish (c : LC I ℝ) : LC I ℝ := (rp c.a,c.2)

public lemma polish_eq {c : LC I ℝ} (h : c.good) : polish c = c :=
  Prod.ext (rp_eq h) rfl

public abbrev Sheet (I : Type) := V 4 → LC I ℝ
@[expose] public def sound (f : Sheet I) (t : ℝ) : WC 3 I := fun x => (f (tx t x)).toComplex

variable [Fintype I]
lemma polish_cd : ContDiff ℝ n (polish (I := I)) :=
  (rp_cd.comp contDiff_fst).prodMk contDiff_snd

def toComplexLinear : LC I ℝ →ₗ[ℝ] LC I ℂ where
  toFun := LC.toComplex
  map_add' _ _ := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i j k : 3
      exact Complex.ofReal_add _ _
    · ext i j : 2
      exact Complex.ofReal_add _ _
  map_smul' _ _ := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i j k : 3
      exact map_smul Complex.ofRealCLM _ _
    · ext i j : 2
      exact map_smul Complex.ofRealCLM _ _

lemma cd_complex : ContDiff ℝ n (LC.toComplex (I := I)) :=
  (toComplexLinear (I := I)).toContinuousLinearMap.contDiff (n := n)

variable {P : ℝ} {k : ℕ} {f : Sheet I} {F : Hy (Sheet I)}

omit [Fintype I] in
lemma un_sound (f : Sheet I) :
    Ground.uncurry (sound f) = LC.toComplex ∘ f := by
  funext x
  simp only [Ground.uncurry, sound, tx_sp]
  rfl

omit [Fintype I] in
lemma compact_hyp {K : Set (Mat 4 4)} (hc : IsCompact K)
    (hg : ∀ A ∈ K, GoodA A) :
    ∃ M, ∀ w : WC 3 I, (∀ x, w.a x ∈ K) → w.Hyp M := by
  obtain ⟨M, _, h⟩ := WC.compact_hyp hc hg
  exact ⟨M, fun _ => h⟩

omit [Fintype I] in
lemma hypo (p : 0 < P) (h : Bi P f) (c : Continuous f)
    (g : ∀ x, (f x).good) :
    ∃ M, ∀ t, (sound f t).Hyp M := by
  obtain ⟨M,hw⟩ := compact_hyp (I := I)
    ((h.post Prod.fst).range p c.fst)
    (range_subset_iff.mpr g)
  exact ⟨M,fun t => hw _ fun x => mem_range_self (tx t x)⟩

public lemma region (p : 0 < P) (h : Bi P f) (c : ContDiff ℝ k f)
    (g : ∀ x, (f x).good) :
    WC.Region univ k (sound f) := by
  obtain ⟨M,hm⟩ := hypo p h c.continuous g
  refine ⟨isOpen_univ,isPreconnected_univ,fun _ _ => ?_,
    fun {t} ht => (h.space.comp LC.toComplex t ht),fun _ => ⟨_,hm _⟩⟩
  rw [un_sound]
  exact (cd_complex.comp c).contDiffAt

lemma regular (p : 0 < P) (h : Bi P f) (c : ContDiff ℝ (↑(200000:ℕ)) f)
    (g : ∀ x, (f x).good) :
    He.Regular P (sound f) :=
  .of_region (region p h c g) (subset_univ _)

public def Safe (F : Hy (Sheet I)) : Prop :=
  ∃ K : Set (Mat 4 4), IsCompact K ∧ (∀ A ∈ K, GoodA A) ∧ Ev (∀ x, (F x).a ∈ K)

lemma safe (p : 0 < P) (h : Bi P f) (b : Ev (Bi P F))
    (g : ∀ x, (polish (f x)).good)
    (v : Fam k f F) : Safe (polish ∘ F) := by
  obtain ⟨K,c,d,e⟩ := (v.post contDiff_fst).compact p (h.post Prod.fst)
    (b.mono (Bi.post · _)) rp_good g
  refine ⟨rp '' K,c.image (rp_cd (n := ∞)).continuous,?_,
    e.mono fun h x => mem_image_of_mem _ (h x)⟩
  rintro _ ⟨a,w,rfl⟩
  exact d w

omit [Fintype I] in
public lemma Safe.good (h : Safe F) : Ev (∀ x, (F x).good) :=
  let ⟨_,_,g,e⟩ := h
  e.mono fun u x => g _ (u x)

omit [Fintype I] in
public lemma Safe.hyp (h : Safe F) :
    ∃ M, Ev (∀ t, (sound F t).Hyp M) := by
  obtain ⟨_,c,g,e⟩ := h
  obtain ⟨M,h⟩ := compact_hyp (I := I) c g
  exact ⟨M,e.mono fun w t => h _ (fun x => w (tx t x))⟩

lemma close (p : 0 < P) (h : Bi P f) (b : Ev (Bi P F))
    (v : Fam (↑(1:ℕ)) f F) :
    He.Close P (sound f) (sound F) := by
  intro t _ x
  have a (f : Sheet I) : Ground.uncurry (fun s => (sound f s).a) = Prod.fst ∘ f := by
    change Prod.fst ∘ Ground.uncurry (sound f) = _
    rw [un_sound]
    rfl
  obtain ⟨_,da,ca⟩ := (v.post contDiff_fst).face p (h.post _)
    (b.mono (Bi.post · _)) (tx t x)
  obtain ⟨_,db,cb⟩ := (v.post cd_complex.snd.fst).face p (h.post _)
    (b.mono (Bi.post · _)) (tx t x)
  have e : 0 + 1 ≤ (1:ℕ) := le_rfl
  have u := (((da.tendsto.sub ca.tendsto).norm.add
    (((da.fderiv_right e).tendsto.sub (ca.fderiv_right e).tendsto).norm)).add
      (db.tendsto.sub cb.tendsto).norm)
  simp only [sub_self,norm_zero,add_zero] at u
  simp only [He.delta,a]
  exact near_zero_iff.mp u

/-- Comparison sheet and limit, converging through all standard orders. -/
public structure Metal (P : ℝ) (f : Sheet I) (F : Hy (Sheet I)) : Prop where
  pos : 1 ≤ P
  bi : Bi P f
  good : ∀ x, (f x).good
  batch : Ev (Bi P F)
  safe : Safe F
  fam : Fam ∞ f F

namespace Metal

variable (w : Metal P f F)
include w

public lemma p : 0 < P := zero_lt_one.trans_le w.pos

public lemma smooth : ContDiff ℝ ∞ f := w.fam.cd

public lemma tends (k : ℕ) : Fam k f F :=
  w.fam.lower (WithTop.coe_le_coe.mpr le_top)

public lemma regular : He.Regular P (sound f) :=
  Foil.regular w.p w.bi (w.tends 200000).cd w.good

public lemma cd (k : ℕ) : Ev (ContDiff ℝ k F) :=
  (w.tends k).cd_ev w.p w.bi w.batch

public lemma region (k : ℕ) :
    Ev (WC.Region univ k (sound F)) := by
  filter_upwards [w.batch,w.cd k,w.safe.good] with _ h c g using Foil.region w.p h c g

public lemma limited (k : ℕ) (T : Hy (Set ℝ)) :
    WC.Limited .base T k (sound F) where
  jet _ x := by
    simp only [un_sound]
    exact (((w.tends k).post cd_complex).face w.p (w.bi.post _)
      (w.batch.mono (Bi.post · _)) _).jet
  hyp _ :=
    let ⟨M,h⟩ := w.safe.hyp
    ⟨M,.const _,h.mono (· _)⟩

public lemma prepared :
    He.Prepared .base P (sound f) (sound F) 0 0 .actual where
  medium :=
    ⟨(w.region 200000).mono (He.Regular.of_region · (subset_univ _)),
      w.limited .., .inl (close w.p w.bi w.batch (w.tends 1))⟩
  allowed := .actual fun k =>
    ⟨w.limited k _,(w.region k).mono fun h => ⟨_,subset_univ _,h⟩⟩
  base := .inl rfl

public lemma matches_seam :
    Ev (He.Match P (sound F) (sound F)) := by
  refine w.batch.mono fun b => funext fun x => ?_
  change (F (tx P x)).a = (F (tx 0 x)).a
  have e : tx P x = tx 0 x + tx P 0 := by
    change tx P x = txCLE 3 (0,x) + txCLE 3 (P,0)
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    rfl
  rw [e, b.time _]

public lemma constant : Metal P f f where
  pos := w.pos
  bi := w.bi
  good := w.good
  batch := .of_forall w.bi
  safe := ⟨_, (w.bi.range w.p w.smooth.continuous).image continuous_fst,
    by rintro _ ⟨_,⟨x,rfl⟩,rfl⟩; exact w.good x,
    .of_forall (fun x => mem_image_of_mem Prod.fst (mem_range_self x))⟩
  fam _ := w.smooth.contDiffAt.tendsCAt

end Metal

variable [DecidableEq I] [He.RenewalAPI]

def Chill (P j : ℝ) (E : Set He.Sky) (r : ℝ) (f : Sheet I) :=
  (∀ x, (polish (f x)).good) ∧ He.Cold P (sound (polish ∘ f)) j E r

lemma robust (hp : 1 ≤ P) (j E r) :
    Robust (↑(200000:ℕ)) P (Chill (I := I) P j E r) := by
  rintro f h c ⟨g,y⟩ F v w
  have p := zero_lt_one.trans_le hp
  obtain ⟨_,lt,_,_,q,a⟩ := He.RenewalAPI.persist hp
    (regular p (h.post polish) (polish_cd.comp c) g) y
  have b := w.mono And.left
  have u := (safe (k:=1) p h b g v).good
  refine (u.and (a _ (close p (h.post polish) (b.mono (Bi.post · polish)) (v.post polish_cd))
    ((w.and u).mono fun e => regular p (e.1.1.post _) (polish_cd.comp e.1.2) e.2))).mono
      fun e => ⟨e.1, ?_⟩
  exact (e.2.subset y.compact.isClosed (q.trans subset_closure)).mono lt.le

omit [DecidableEq I] [He.RenewalAPI] in
lemma smoothApprox (h : Bi P f) (c : ContDiff ℝ 1 f) :
    ∃ F : Hy (Sheet I), Fam 1 f F ∧ Ev (Bi P F ∧ ContDiff ℝ ∞ F) := by
  obtain ⟨g,b,t,p⟩ := PDE.smoothApprox (n := 1) c
  obtain ⟨i,hi⟩ := exists_near (atTop (α := ℕ))
  exact ⟨g i, fun x => (t x trivial).reindex hi.tendsto,
    .of_forall ⟨⟨p i _ h.time, .mk fun x _ n =>
      p i _ (fun _ => h.space.add_latt4 trivial n) x⟩, b i⟩⟩

/-- Plate a comparison sheet global in space and time from an exact
prescription in the tube. On good points in a smaller tube the output
agrees exactly as `polish` is then the identity. -/
public theorem plate {s : Line} {j r R : ℝ} {E : Set He.Sky}
    {g : Sheet I} {G : Hy (Sheet I)}
    (hp : 1 ≤ P) (hs : Function.Periodic s.loc P)
    (h : Bi P f) (c : ContDiff ℝ (↑(200000:ℕ)) f) (a : ∀ x, (f x).good)
    (y : He.Cold P (sound f) j E r)
    (hg : Time P g) (ha : s.Flat (g-f) 1) (hG : Ev (Time P G))
    (hR : 0 < R) (cv : ∀ x, ‖s.off x‖ ≤ R → TendsCAt ∞ uf @G g x) :
    ∃ u, ∃ U : Hy (Sheet I), Metal P u U ∧ He.Cold P (sound u) j E r ∧
      ∃ d : ℝ, 0 < d ∧ EqOn u (polish ∘ g) {x | ‖s.off x‖ ≤ d} ∧
        Ev (EqOn U (polish ∘ G) {x | ‖s.off x‖ ≤ d}) := by
  have h1 : (1:ℕ∞ω) ≤ ↑(200000:ℕ) := by exact_mod_cast (by decide : 1 ≤ (200000:ℕ))
  have w : Chill P j E r f := by
    have e : polish ∘ f = f := funext fun x => polish_eq (a x)
    change (∀ x, ((polish ∘ f) x).good) ∧ _
    rw [e]
    exact ⟨a,y⟩
  obtain ⟨u,b,⟨v,z⟩,U,bU,t,d,d₀,m,mU⟩ :=
    plating (WithTop.coe_le_coe.mpr le_top) h1 hs (robust hp j E r) h c w
      (smoothApprox h (c.of_le h1)) hg ha hG hR cv
  have t0 : Fam (↑(0:ℕ)) u U := t.lower bot_le
  exact ⟨_, polish ∘ U, ⟨hp, b.post polish, v, bU.mono (Bi.post · _),
    safe (zero_lt_one.trans_le hp) b bU v t0, t.post polish_cd⟩,
    z, d, d₀, fun _ hx => congrArg polish (m hx),
    mU.mono fun q _ hx => congrArg polish (q hx)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source.Foil
