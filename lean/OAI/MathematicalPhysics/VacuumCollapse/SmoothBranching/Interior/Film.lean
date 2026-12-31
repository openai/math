module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Response.Response
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Adapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.Reinforce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Issuer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Absolute prototype: last low pass and its estimates

We install a low-passed version of solve(0) as the finished prototype.
On InCh disk and at all live times the modification is negligible at every YY order.
The resulting field also obeys bounds at *all* orders, a convenience both for requiring
high-order slow growth and controlling nonlinear solutions of launch problems.

We show:
* regularity and estimates `tracking`, `tight`, `firm`, `residual` of this last pass.
* late growth estimates `high` even for orders beyond the CPU's regularity ledger.
* `action`: drivability and clear-sky conditions for this installation,
  once the actual camera has been aligned to Drum (references to
  the vault control the drive metric).
* `master`: Installed packet via Transmission and Drum actual alignment;
  Shine, Action, Shield and Pitch. Thus Issuer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Film

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar

section
open SmoothBranching.Extensions

open Ultra Param CPU
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable [Clock] [ClockOK] [Prototype]

def field : Hy Fld := low 2 (solve 0)

def camera (d : Hy Console) (bias : Hy (ℤ → ℝ)) : Hy Camera :=
  ⟨d, field, bias⟩

lemma smooth : Ev (ContDiff ℝ ∞ field) :=
  low_cd _ _

variable [Drum] [Formal] {x : Hy (V 4)} {k : Hy ℕ}

omit [ClockOK] in
private lemma solver : Ch 1 0 (solve 0) :=
  Formal.bound Ch.zero

variable [CbLow]

section
open scoped RealArith
variable [Scale] (hx : InCh x)
include hx

private lemma difference {a : Hy ℝ} (sk : Std YY k) (sa : Std YY a) :
    Jet k 0 a (field - solve 0) x := by
  let := hx.ok.fact
  have sn : Std YY (k + k + ⌈a⌉₊) := sk.map₂ sa (fun k a => k + k+⌈a⌉₊)
  have g := (low_at (.const 2) (.of_forall (by norm_num)) hx.alive).jet_error sn
    (.const 1) (.of_forall (by norm_num)) (fun _ m => (solver.typed (hx.mic m)).jet sn)
  refine ((g.of_le (j := k) (.of_forall (by omega))).mono_each ?_)
  exact filter_all _ => by
    intro j hj
    have hj' : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
    push_cast
    rarith [hj', Nat.le_ceil a]

lemma closeCh :
    Ev (ContDiffAt ℝ ∞ (solve 0) x ∧ ContDiffAt ℝ ∞ field x) ∧
    ∀ k : Hy ℕ, Std YY k → jnorm k (solve 0 - field) x ≺[powb] 1 := by
  let := hx.ok.fact
  refine ⟨?_, fun _ sk => hx.ok.negl_iff.mpr fun a sa => ?_⟩
  · exact filter_all _ => ⟨(¡solver.1).contDiffAt, (¡smooth).contDiffAt⟩
  · simpa only [Pi.sub_apply, neg_sub] using! (Jet.zero_iff.mp (difference hx sk sa).neg).2

omit [ClockOK] [CbLow] in
private lemma formalClose :
    Typed 1 (0.9 * A) (solve 0 - Z₀) x :=
  (Formal.close Ch.zero).typed hx

lemma prepared :
    Typed 1 (0.9 * A) (field - Z₀) x := by
  intro k sk
  let := hx.ok.fact
  have e := (difference hx sk (a := 0.9 * A) (by upar)).mono_p (q := 1)
    (.of_forall (by norm_num))
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
    e.add ((formalClose hx).jet sk)

lemma prepLow :
    Jet W 0 (A / 2) (field - Z₀) x := by
  let := hx.ok.fact
  refine ((prepared hx).jet (by upar)).mono_each ?_
  have m : Ev ((W : ℝ) ≤ 0.4 * A) := by upar
  exact filter_all _ => fun i hi => by
    have r : (i : ℝ) ≤ W := Nat.cast_le.mpr hi
    linarith only [r, ¡m]

variable [DrumOK]

lemma tracking :
    Jet W 0 (A / 2) (field - U_d) x := by
  let := hx.ok.fact
  have e := (hx.parade.error' (k := W) (by upar))
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
    (prepLow hx).add (e.mono_cost (by upar))

lemma tight (sk : Std YY k) (pk : Ev (1 ≤ k)) :
    jnorm (k + 2) field x ≺[Budget.level YY] (hh ^ k)⁻¹ := by
  let := hx.ok.fact
  have e : Jet (k + 2) 0 (0.1 - k) field x := by
    have d : Jet (k + 2) 0 (0.1 - k) (field - Z₀) x := by
      apply ((prepared hx).jet (sk.map (·+2))).mono_each
      have m : Ev (10 ≤ (A : ℝ)) := by upar
      exact filter_all _ => fun i hi => by
        linarith only [show (i : ℝ) ≤ k + 2 by exact_mod_cast hi, ¡m]
    have b : Jet (k + 2) 0 (0.1 - k) Z₀ x := by
      refine (hx.parade.typed.jet (sk.map (·+2))).mono_each ?_
      exact filter_all _ => fun i hi => by
        unfold b0
        linarith only [show (1 : ℝ) ≤ k by exact_mod_cast ¡pk,
          show (i : ℝ) ≤ k + 2 by exact_mod_cast hi]
    simpa only [Pi.sub_apply, sub_add_cancel] using! d.add b
  have bound := (Jet.zero_iff.mp e).2
  have d := (hx.ok.rpow_lt_rpow (sk.map (fun k => 0.1 - (k : ℝ)))
    (sk.map (fun k => -(k : ℝ)))).mpr (.of_forall (by intro; linarith only))
  have eq : Ev (hh ^ (-(k : ℝ)) = (hh ^ k)⁻¹) :=
    filter_all _ => by rw [Real.rpow_neg (¡hx.ok.pos).le, Real.rpow_natCast]
  ugrow [bound, d, eq, level_le_sub]

lemma firm : Firm field x := by
  let := hx.ok.fact
  exact hx.parade.firm.perturb (by upar) (by upar)
    ((prepLow hx).of_le (by upar))

private lemma solverFirm : Firm (solve 0) x := by
  let := hx.ok.fact
  refine (firm hx).perturb (.const 1) (.of_forall one_pos) ?_
  simpa only [Pi.sub_apply, neg_sub] using!
    (difference hx (.const 2) (.const 1)).neg

private lemma solverCrisp : Crisp 1 (solve 0) x :=
  Buttoned.crisp ⟨.const _, .of_forall zero_le_one, solver, fun hx => solverFirm hx⟩ hx

open WJ

private lemma j2Diff (sk : Std YY k) {n : Hy ℝ} (sn : Std YY n) :
    Jet k 0 n (j2 field - j2 (solve 0)) x :=
  letI := hx.ok.fact
  ((difference hx (sk.map (· + 2)) sn).j2_zero).congr
    (filter_all _ => (j2_sub_germ ¡(firm hx).cd ¡(solverFirm hx).cd).symm)

private lemma stateDiff (sk : Std YY k) {n : Hy ℝ} (sn : Std YY n) :
    Jet k 0 n (CPU.state field - CPU.state (solve 0)) x := by
  let := hx.ok.fact
  have e := env_lip hx.alive
    (fun _ h => (firm (h.inCh hx.alive)).prior)
    (solverCrisp hx).ready
    (fun _ h => (j2Diff (h.inCh hx.alive) sk sn).fst.val)
  exact (e.jet sk).prodMk (j2Diff hx sk sn)

lemma residual (sk : Std YY k) : jnorm k (accel field) x ≺[powb] 1 := by
  let := hx.ok.fact
  have s := solverCrisp hx
  have g : jnorm k (accel (solve 0)) x ≺[powb] 1 := by
    simpa only [sub_zero] using Formal.solved (f := 0) Ch.zero hx sk
  refine hx.ok.negl_iff.mpr fun a sa => ?_
  have p : Jet k 0 a (accel field - accel (solve 0)) x := by
    have sn := sa.map₂ sk (fun a k => 1 + |a| + k)
    have d := s.toSnug.accel_diff sk sn (.of_forall (by intro; positivity)) (s.state_typed.jet sk)
      ((stateDiff hx sk sn).mono_p (.of_forall zero_le_one))
    apply d.mono_each
    exact filter_all _ => fun i hi => by
      rarith [le_abs_self a, Nat.cast_le (α := ℝ) |>.mpr hi]
  have q : Jet k 0 a (accel (solve 0)) x :=
    Jet.zero_iff.mpr ⟨filter_all _ => (¡s.accel_cd).of_le (WithTop.coe_le_coe.mpr le_top),
      hx.ok.negl_iff.mp g a sa⟩
  simpa only [Pi.sub_apply, sub_add_cancel] using! (Jet.zero_iff.mp (p.add q)).2

end

omit [CbLow] in
lemma drive [Response.API]
    (D : Hy (Fld → Fld)) (act : Ev (D = accel)) :
    Long.Drivable (solve 0) D := by
  refine Response.API.drivable D solve (10 * S) (by upar)
    (fun _ => Formal.bound) (fun f hf => ?_) (fun _ hc _ => Formal.path hc)
  apply Scaled.mk
  intro _ x hx k sk
  have e : Ev (jnorm k (D (solve f) - f) x = jnorm k (accel (solve f) - f) x) :=
    filter_all _ => by rw [¡act]
  ugrow [Formal.solved hf hx sk, e]

lemma close : Long.Close (solve 0) field := by
  intro _ x ax rx
  exact closeCh ⟨ax, Inner.of_le (by unfold Rcpu; norm_num) rx⟩

variable [DrumOK]

lemma high :
    ∃ C : Hy (ℕ → ℝ), ∀ [Scale] (x : Hy (V 4)), InCh x →
      Ev (∀ k, jnorm k field x ≤ C k * (hc (x 0) ^ (2 * k))⁻¹) := by
  obtain ⟨C, fee⟩ := low_all_orders (V 10) (.const 2) (.of_forall (by norm_num))
  refine ⟨fun k => C k * giant 9001, ?_⟩
  intro _ x hx
  have c : MicCont 2 (solve 0) x := fun _ _ =>
    filter_all _ => (¡solver.1).continuous.continuousAt
  have b (y : Hy (V 4)) (m : Mic 2 x y) :
      Ev (‖solve 0 y‖ ≤ giant 9001) := by
    have r := (solverFirm (hx.mic m)).good.lim
    obtain ⟨D, hD, -, e⟩ := Budget.bound_level_iff.mp r
    exact filter_all _ => by
      apply le_trans _ (¡(hD.lt_giant_real (l := 9001) (by decide))).le
      simpa using ¡e
  exact filter_all _ => fun k => by
    rw [← Real.rpow_natCast]
    push_cast
    exact (¡(fee _ _ _ hx.alive c b)) k

end
open _root_.Set _root_.Filter WJ EAlg EAlg.Reduced

private lemma double {a : Mat 4 4} (ha : GoodA a) : a⁻¹⁻¹ = a :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.1.det_ne)

private lemma sliced {a : Mat 4 4} (ha : GoodA a) : Sliced a⁻¹ :=
  ⟨ha.1.inv, by rw [double ha, ha.2]; norm_num⟩

private lemma spatial (x : V 3) (v : V 4) :
    tx 0 x ⬝ᵥ v = x ⬝ᵥ sp v := by
  simp [dotProduct, Fin.sum_univ_succ, tx_succ, sp_apply]

private lemma grad_support (x : V 3) (v : V 4) (hx : x ≠ 0) :
    tx 0 x ⬝ᵥ v =
      rad x * (grad (fun y => rad (sp y)) (tx 0 x) ⬝ᵥ v) := by
  have d : DifferentiableAt ℝ rad (sp (tx 0 x)) := by
    rw [sp_tx]; exact differentiableAt_rad hx
  rw [grad_dot, fderiv_fun_comp _ d (differentiable_sp _), sp_tx,
    ContinuousLinearMap.comp_apply, fderiv_rad hx, spatial,
    ← smul_eq_mul, ← smul_dotProduct, rad_smul_dir,
    show fderiv ℝ sp (tx 0 x) v = sp v by
      rw [← spCLM_apply]
      exact congrArg (· v) (spCLM 3).hasFDerivAt.fderiv]

private lemma rim {v : Vault} (hv : v.Secure) :
    ∃ c > 0, ∀ x a, (x, a) ∈ v.rim → 0.112 ≤ rad x →
      ∀ p : V 3, p ≠ 0 → c ≤ x ⬝ᵥ Bichar.vel a⁻¹ p := by
  let K := v.rim ∩ {z | 0.112 ≤ rad z.1}
  have ok : IsCompact K :=
    hv.rim.inter_right (isClosed_le continuous_const (continuous_rad.comp continuous_fst))
  have hw (x a) (h : (x, a) ∈ K) :
      GoodA a ∧ (Cone.ofSlice a⁻¹).temporal (grad (fun y => rad (sp y)) (tx 0 x)) :=
    hv.outflow (tx 0 x) a (by rw [sp_tx]; exact h.1)
  have nz (x a) (h : (x, a) ∈ K) : x ≠ 0 :=
    rad_pos_iff.mp ((by norm_num : (0 : ℝ)<0.112).trans_le h.2)
  let f (z : V 3 × Mat 4 4) := minSpeed z.2⁻¹ (Pi.single 0 1) (tx 0 z.1)
  have d : ContinuousOn f K := by
    rintro ⟨x, a⟩ h
    have ha := (hw x a h).1
    exact ((contDiffAt_snd.matrix_inv ha.1.det_ne).minSpeed (k := 0) contDiffAt_const
      (contDiffAt_const.tx contDiffAt_fst)
      ((sliced ha).speedData_tx 0 (nz x a h))).continuousAt.continuousWithinAt
  have pos : ∀ z ∈ K, 0 < f z := by
    rintro ⟨x, a⟩ h
    have ha := hw x a h
    have s := (sliced ha.1).speedData_tx 0 (nz x a h)
    unfold f
    rw [← s.minVel_dot, grad_support x _ (nz x a h)]
    exact mul_pos (rad_pos_iff.mpr (nz x a h)) (ha.2 _ s.minVel_slice_causal s.minVel_ne_zero)
  obtain ⟨c, hc, b⟩ := ok.exists_forall_le' d pos
  refine ⟨c, hc, fun x a hx hr p hp => (b (x, a) ⟨hx, hr⟩).trans ?_⟩
  have g := sliced (hw x a ⟨hx, hr⟩).1
  have s := g.speedData_tx 0 hp
  have e := g.minSpeed_le (tx 0 x) s.minVel_slice_causal
  rw [s.minVel_zero, mul_one, spatial] at e
  exact e

def Site (w : Weather) (g : Bichar.Met) (x : V 4) : Prop :=
  (Bichar.Regular g x ∧ g x ∈ w.bounds.K ∧ jnorm 2 g x ≤ w.bounds.B) ∧
  (0.112 ≤ rad (sp x) → ∀ p : V 3, p ≠ 0 → w.speed ≤ sp x ⬝ᵥ Bichar.vel (g x) p)

private def Renders (v : Vault) (κ C : ℝ) (w : Weather) : Prop :=
  w.bounds.κ = κ ∧ w.duration = C ∧ w.proximity = 1 ∧ w.Valid ∧
  ∀ (l : Ch.Coeff) (x : V 4), rad (sp x) ≤ 0.131 →
    ContDiffAt ℝ 2 l x →
    (∀ᶠ y in 𝓝 x, ∃ s, v.Stored s l y) →
    Site w (Ch.metric l) x

private lemma aperture (l : Ch.Coeff) {x : V 4} (hx : rad (sp x) ≤ 0.131) :
    Ch.metric l =ᶠ[𝓝 x] (fun y => (l y).1⁻¹) :=
  ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (ge_mem_nhds (hx.trans_lt (by norm_num : (0.131 : ℝ)<0.1327)))).mono fun _ =>
    Ch.metric_eq l

private lemma materials {v : Vault} (hv : v.Secure) {κ C : ℝ} (hk : 0 < κ) (hC : 0 < C) :
    ∃ w, Renders v κ C w := by
  obtain ⟨c, hc, speed⟩ := rim hv
  have di : ∀ a ∈ v.symbols, ContDiffAt ℝ 2 (·⁻¹) a :=
    fun a ha => contDiffAt_matrix_inv (hv.good a ha).1.det_ne
  obtain ⟨B, hb, price⟩ := jet_comp (E := V 4) (k := 2) hv.symbols di
  let D := max 1 v.bound
  refine ⟨⟨⟨Inv.inv '' v.symbols, B * D ^ 2, κ⟩, C, c, 1⟩,
    rfl, rfl, rfl, ⟨⟨hv.symbols.image_of_continuousOn
        (fun _ ha => (di _ ha).continuousAt.continuousWithinAt), ?_, ?_, hk⟩, hC, hc, one_pos⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact sliced (hv.good a ha)
  · exact mul_pos hb (pow_pos (lt_max_of_lt_left one_pos) _)
  intro l x hx ld stock
  obtain ⟨s, hs⟩ := stock.self_of_nhds
  have e := aperture l hx
  refine ⟨⟨⟨((di _ hs.symbol).comp x ld.fst).congr_of_eventuallyEq e, ?_⟩,
    ⟨_, hs.symbol, e.eq_of_nhds.symm⟩, ?_⟩, fun r => ?_⟩
  · filter_upwards [stock, e] with y hy eq
    rw [eq]
    exact sliced (hv.good _ hy.choose_spec.symbol)
  · rw [jnorm_congr e]
    refine price ld.fst hs.symbol (le_max_left _ _) (le_max_of_le_right ?_)
    have j := (jnorm_mono (by decide : 2 ≤ 11)).trans hs.bound
    rw [jnorm_prod ld] at j
    exact le_trans (le_max_left ..) j
  · rw [e.eq_of_nhds]
    exact speed _ _ (hs.rim r) r

open High

private def vista (t h : ℝ) :=
  cyl 0.131 (t - logTime h ^ 6) (t + logTime h)

private lemma draw {c : Camera} {g : Bichar.Met} {w : Weather} {a b : ℕ}
    {h η Q : ℝ} (p : 0 < c.T) (lt : c.T ≤ logTime h)
    (wp : w.proximity = 1) (ab : Long.back b h ≤ a)
    (ht : Test (vista (b * c.T) h) g h w.bounds.κ w.duration Q η)
    (hx : ∀ x ∈ vista (b * c.T) h, Site w g x ∧
      jnorm 1 (fun y => psym (c.U y) - (g y)⁻¹) x ≤ h) :
    Short.Geometry (c.rig reset) (w.frame ∅ 0) a b h η Q := by
  have hs : Short.tube (c.rig reset) a b ⊆ vista (b * c.T) h := by
    have nb : b ≤ a + ⌊logTime h ^ 5⌋₊ := Nat.sub_le_iff_le_add.mp ab
    have lb : (b : ℝ) ≤ a + (logTime h) ^ 5 :=
      le_trans (by exact_mod_cast nb) (add_le_add le_rfl
        (Nat.floor_le (pow_nonneg (p.le.trans lt) 5)))
    have l : b * c.T - (logTime h) ^ 6 ≤ a * c.T := by
      rw [sub_le_iff_le_add, pow_succ]
      exact (mul_le_mul_of_nonneg_right lb p.le).trans
        (by rw [add_mul]; gcongr; exact pow_nonneg (p.le.trans lt) _)
    intro x sx
    refine ⟨sx.1, l.trans sx.2.1, sx.2.2.trans ?_⟩
    change ((↑(b + 1 : ℕ) : ℝ)) * c.T ≤ _
    push_cast
    rw [add_mul, one_mul]
    gcongr
  refine ⟨g, fun _ xx => (hx _ (hs xx)).1.1, ht.mono hs,
    fun _ hr x xx eq => (hx _ (hs xx)).1.2
      ((by norm_num : (0.112 : ℝ) ≤ 0.13039).trans (hr.1.trans_eq eq.symm)), ?_⟩
  intro i hi x xx
  have mem : x + c.zv i ∈ Short.tube (c.rig reset) a b := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Console.zv, sp_add, sp_tx, add_zero] using xx.1
    · exact le_add_of_nonneg_of_le xx.2.1 (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hi.1) p.le)
    · change x 0 + i * c.T ≤ ↑(b + 1 : ℕ) * c.T
      push_cast
      rw [add_mul, one_mul, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.2) p.le) xx.2.2
  rw [show (w.frame ∅ 0).ρ = 1 from wp, Real.rpow_one]
  refine le_trans ?_ (hx _ (hs mem)).2
  rw [← jnorm_comp_add_right]
  apply le_of_eq
  apply jnorm_congr
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (ge_mem_nhds <| xx.1.trans_lt (by norm_num : (0.131 : ℝ) < 0.1315))]
    with y hy
  rw [Camera.principal, Console.site, shutter_eq hy]
  rfl

variable [Clock] [Drum] [ClockOK] [DrumOK] [Prototype] [Formal] [CbLow]
variable {x : Hy (V 4)}
variable [Attic] [VaultOK] [ActualLease]

section
variable [Scale]

omit [ClockOK] [DrumOK] [Prototype] [Formal] [CbLow] [VaultOK] in
private lemma receipt (hx : InCh x) : Ev (vault.Stored (CPU.state (Z 0) x) (lc 0) x) :=
  ActualLease.stored .zero hx.alive (filter_all _ =>
    (¡hx.inner.lt).le.trans (by unfold Rcpu; norm_num)) (.inl hx)

omit [Prototype] [Formal] [VaultOK] in
private lemma witness (hx : InCh x) {w : Hy Weather} {κ C : Hy ℝ}
    (cast : Ev (Renders vault κ C w)) (rx : Ev (rad (sp x) ≤ 0.131)) :
    Ev (Site w g₀ x) := by
  let := hx.ok.fact
  have near : Ev (∀ᶠ y in 𝓝 x, ∃ s, vault.Stored s (lc 0) y) :=
    Mic.eventually (p := 0) fun _ m => filter_all _ => ⟨_, ¡(receipt (hx.mic m))⟩
  exact filter_all _ => (¡cast).2.2.2.2 _ _ ¡rx
    ((¡(ValidN.ch_lc .zero).1).contDiffAt.of_le (by decide)) ¡near

omit [ClockOK] [DrumOK] [Prototype] [Formal] [CbLow] in
private lemma apertureExact (hx : InCh x) :
    Ev ((g₀ x)⁻¹ = psym (Z₀ x)) :=
  filter_all _ => by
    have r := ¡(receipt hx)
    unfold g₀
    rw [Ch.metric_eq _ ((¡hx.inner.lt).le.trans (by unfold Rcpu; norm_num))]
    change ((lc 0 x).a)⁻¹⁻¹ = _
    rw [double ((¡VaultOK.secure).good _ r.symbol), r.lin_eq, ¡z_zero]
    rfl

private lemma align (hx : InCh x) :
    Ev (jnorm 1 (fun y => psym (field y) - (g₀ y)⁻¹) x ≤ hh) := by
  let := hx.ok.fact
  have s := Taylor.diff (hx.parade.jet.of_le (by upar)) hx.parade.firm.good
    (.const 1) (by upar) (by upar) ((prepLow hx).of_le (by upar))
    (.const psym) (.of_forall fun _ => psym_cd contDiffAt_id)
  have j : Jet 1 0 2 (fun y => psym (field y) - (g₀ y)⁻¹) x := by
    refine (s.mono_cost (by upar)).congr ?_
    exact Mic.eventuallyEq (p := 0) fun _ m =>
      filter_all _ => by rw [¡(apertureExact (hx.mic m))]
  have b := hx.ok.bound_iff.mp (Jet.zero_iff.mp j).2 _ (.const 1) (.of_forall one_pos)
  norm_num at b
  exact filter_all _ => (le_abs_self _).trans ¡b

end

variable {d : Hy Console} {bias : Hy (ℤ → ℝ)}

private lemma vistaOK {t : Hy ℝ} (late : Late t)
    {w : Hy Weather} {κ C : Hy ℝ} (cast : Ev (Renders vault κ C w)) :
    Ev (∀ x ∈ vista t (hc t), Site w g₀ x ∧
      jnorm 1 (fun y => psym (field y) - (g₀ y)⁻¹) x ≤ hc t) := by
  let : Scale := ⟨hc t⟩
  have ax := late.alive
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have lo : Ev (- L ^ 6 ≤ x 0 - t) := filter_all _ => (neg_le_sub_iff_le_add.mpr
    ((sub_le_iff_le_add).mp (¡hx).2.1))
  have hi : Ev (x 0 - t ≤ L) := filter_all _ => sub_le_iff_le_add'.mpr (¡hx).2.2
  have r : Ev (rad (sp x) ≤ 0.131) := filter_all _ => (¡hx).1
  have dx : x 0 - t ≲[powb] 1 := by ugrow [lo, hi, ax.ok.L_sub, sub_le_powb]
  have hx' : InCh x := ⟨ax.shift dx, Inner.of_le (by unfold Rcpu; norm_num) r⟩
  exact ev_and.mpr ⟨witness hx' cast r, align hx'⟩

lemma sky [TestAPI] (s : Std YY d.T) (p : Ev (0 < d.T)) :
    ∃ w, ClearSky (camera d bias) w := by
  obtain ⟨κ, C, sk, sC, pos, cal⟩ := High.TestAPI.windows
  obtain ⟨w, sw, cast⟩ := (VaultOK.std.map₂ (sk.map₂ sC Prod.mk)
    (fun v kc => Renders v kc.1 kc.2)).ev_exists.mp
      (filter_all _ => materials ¡VaultOK.secure (¡pos).1 (¡pos).2)
  refine ⟨w, sw, (filter_all _ => (¡cast).2.2.2.1), fun η se pe => ?_⟩
  obtain ⟨Q, sQ, pQ, t⟩ := cal η se pe
  refine ⟨Q, sQ, pQ, fun a b y bnd => ?_⟩
  let : Scale := ⟨hc (b * d.T)⟩
  have late : Late (b * d.T) := late_Y.mono y
  have st : Ev (d.T < L) := late.alive.ok.hugeL _ s
  exact filter_all _ => by
    refine draw (g := g₀) ¡p (¡st).le (¡cast).2.2.1 (¡bnd).1 ?_ ¡(vistaOK late cast)
    rw [(¡cast).1, (¡cast).2.1]
    exact ¡(t _ y)

lemma action [TestAPI] [Response.API] (s : Std YY d.T) (p : Ev (0 < d.T))
    (act : Ev ((camera d bias).accel = accel)) :
    Action (camera d bias) :=
  ⟨⟨_, close, drive _ act⟩, sky s p⟩

end

/-! ## Actual installation

A packet of console settings and stability parameters based on the generic
station (current Transmission). Hence YY standard. In particular:

* Rewind is available against the generic station, and stock applies,
  provided we stay near it.
* All tickets from tiny requests are sufficiently near it: here
  uniform on the whole cylinder via brightness.
* Tickets and working station share the exact same setup. This aligns
  the actual equation with our cabinet, completing compatibility.

Then the forecast: the field tracks the scheduled ticket. This gives
closeness to generic station, maintains parameters internally on our
working zones, yields the readback correction and the needed precision
after decoding on windows.
-/

section
open Ultra Param CPU Ha EAlg EAlg.Reduced Console Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Cal
open Stab hiding Console

def panel [Target] := Merger.reserve Target.r + 4000000

structure Pack where
  d : Console
  s : Stockroom
  r : ℝ
  A : ℝ
  pad : ℝ

section
variable [Target] [Bench] [Scope]

structure Equipped (tk : Station) (p : Pack) : Prop where
  period : p.d.T = Scope.P tk
  setup : p.d.setup = (Scope.scene tk).setup
  mount : p.d.Mounted
  ok : p.s.Ok
  pad : 0 < p.pad
  le : p.pad ≤ p.r
  rewind : p.d.Rewind 500000 201 (uT tk) p.r p.A
  low {x} {f : Fld} : Foot x → Hit panel x (f - uT tk) p.pad →
    f x ∈ p.s.val ∧ jnorm (Merger.reserve Target.r) f x ≤ p.s.B

private theorem equip [WardAPI] [SiegeAPI]
    {tk : Station} {θ : Turf} (ok : θ.Valid)
    (hall : HallI (Scope.scene tk).setup (Scope.u tk) panel (Scope.P tk))
    (smooth : (Scope.scene tk).setup.Smooth ⊤)
    (armor : ArmorI θ (Scope.scene tk).setup (Scope.u tk) (Scope.P tk)) :
    ∃ p, Equipped tk p := by
  obtain ⟨o, h⟩ := install hall smooth
  let d := Console.mk (Scope.scene tk).setup (Scope.P tk) o
  obtain ⟨r, pr, A, w⟩ := h.rewind hall
    (by exact_mod_cast (show 1000000 ≤ panel by unfold panel; omega)) ok armor
  have hv : d.Rest panel (uT tk) :=
    { toTiming := h.toTiming
      reg := by rw [uT, Ground.curry_uncurry]; exact hall.profile
      per_time := by rw [uT, Ground.curry_uncurry]; exact hall.periodic
      good := fun hx => hall.good _ _ hx }
  obtain ⟨K, hK, k⟩ := hv.compact (by unfold panel; omega)
  have cp := hK.compact.image continuous_fst
  obtain ⟨a, pa, safe⟩ := cp.exists_cthickening_subset_open isOpen_good
    (by rintro _ ⟨z, hz, rfl⟩; exact hK.good _ hz)
  obtain ⟨B, pB, b⟩ := hv.bounded
  let s : Stockroom := ⟨Metric.cthickening a (Prod.fst '' K), a + B⟩
  have so : s.Ok := ⟨cp.cthickening, fun _ hz => safe hz, (add_pos pa pB).le⟩
  refine ⟨⟨d, s, r, A, min a r⟩, rfl, rfl, h, so, lt_min pa pr, min_le_right .., w,
    fun {x f} hx hf => ?_⟩
  have hit : Hit panel x (f - uT tk) a := hf.mono (min_le_left ..)
  refine ⟨Metric.mem_cthickening_of_dist_le _ (uT tk x) _ _ ⟨_, k x hx, rfl⟩
    ((dist_eq_norm ..).le.trans hit.value), ?_⟩
  refine (jnorm_mono (Nat.le_add_right _ 4000000)).trans ?_
  conv_lhs => rw [← sub_add_cancel f (uT tk)]
  exact (jnorm_add hit.1 hv.cd.contDiffAt).trans (add_le_add hit.2 (b x))

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Venue] [Display]

private theorem on_air [WardAPI] [SiegeAPI] {e : Cal.Env} {tk : Station} {q : Req}
    (h : Transmitted e (view tk e.θ) q)
    (high : panel + 1 ≤ e.θ.S - 100) :
    ∃ p, Equipped tk p := by
  have on := h.air.on
  have s := on.studio
  obtain ⟨B, iso⟩ := h.air.high
  have reg := Ground.Iso_class (Ground.Iso_of_le iso high) isOpen_univ
  refine equip on.valid
    ⟨s.setup.of_le le_top, ⟨?_, fun _ => on.per _ (mem_univ _)⟩, on.period, s.good, s.out⟩
    s.setup.smooth h.duet.shielded.west
  change ContDiff ℝ panel _; exact contDiff_iff_contDiffAt.mpr fun _ => reg.at (mem_univ _)

structure Ready (tk : Station) (p : Pack) (tk' : Station) : Prop where
  period : p.d.T = Scope.P tk'
  setup : p.d.setup = (Scope.scene tk').setup
  near (x) : Hit panel x (uT tk' - uT tk) (p.pad / 2)

variable [Stab.Stage] [Gear.Climate]

private theorem stream {e : Cal.Env} {tk : Station} {q : Req}
    {L : Stream} [L.IsCountablyGenerated] (h : TransmissionAt e tk q L)
    (high : panel + 1 ≤ e.θ.S - 100) {p} (w : Equipped tk p) :
    ∀ᶠ z in L, Ready tk p z.1 := by
  rw [eventually_iff_near]
  intro z hz
  have mapped := hz.map (tendsto_map (f := viewReq e.θ))
  obtain ⟨a, ha, little⟩ := (h.close mapped).near.image
  change a ≺₀[Ultra.Budget.base] 1 at little
  have small : Ev (a ≤ p.pad / 2) := by ugrow [little, half_pos w.pad]
  filter_upwards [ha, small, mapped.ev h.fixed] with i near sm fix
  refine ⟨w.period.trans fix.period.symm, w.setup.trans
    (congrArg Ha.Scene.setup fix.scene.symm), fun x => ?_⟩
  have iso : Ground.Iso (panel + 1) univ (Scope.u z.1 - Scope.u tk) a :=
    Ground.Iso_of_le near.1 high
  exact ⟨(Ground.Iso_class iso isOpen_univ).at (mem_univ _),
    (Ground.Iso_jnorm iso isOpen_univ (mem_univ _)).trans sm⟩

end

lemma desk [Clock] [Scale] {x : Hy (V 4)} (hx : Room x) (a : Alive (x 0)) :
    InCh x :=
  ⟨a, _, .const 0.1325, .and (.of_forall (by norm_num [Rcpu])) hx⟩

lemma span [Target] : Ev (panel ≤ W) :=
  ((Std.const panel).lt_giant (show 0 < 10 by decide)).mono fun h => h.le

lemma sample [Scale] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (V 4 → G)} {x : Hy (V 4)} {k : Hy ℕ}
    (ok : Scale.Ok) (h : Jet k 0 2 f x) : Ev (Hit k x f hh) := by
  have gap : hh ^ (2 : ℝ) ≺[sub] hh := by
    simpa only [Real.rpow_one] using
      (ok.rpow_lt_rpow (.const 2) (.const 1)).mpr (.of_forall (by norm_num))
  exact h.cd.and (by ugrow [gap, ok.pos, (Jet.zero_iff.mp h).bound])

lemma hit_pair {x : V 4} {f g h : Fld} {k : ℕ} {a : ℝ}
    (l : Hit k x (f - g) (a / 2)) (r : Hit k x (g - h) (a / 2)) :
    Hit k x (f - h) a := by
  rw [← sub_add_sub_cancel f g h]
  exact ⟨l.1.add r.1,
    (jnorm_add l.1 r.1).trans ((add_le_add l.2 r.2).trans_eq (add_halves _))⟩

variable [Target] [Bench] [Scope] [Stock] [Cal.Device] [Cal.Program]

structure Premier (p : Hy Pack) : Prop where
  std : Std YY p
  eqp : Ev (Equipped generic p)
  recall {tk : Hy Station} : CleanTicket tk → Ev (Ready generic p tk)

section
variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
    [Venue] [Display] [CoreSeed] [Channel] [ChannelOK] [StockOK] [TransmissionChannel]
    [WardAPI] [SiegeAPI]

lemma premiere : ∃ p, Premier p := by
  have high_panel : Ev (panel + 1 ≤ turf.S - 100) := by
    change Ev (panel + 1 ≤ giant 2000 + 1 - 100)
    filter_upwards [(Std.const (panel + 101)).lt_giant (show 0 < 2000 by decide)]
      with i hi
    omega
  obtain ⟨p, ps, pe⟩ := (StockOK.std_generic.map Equipped).ev_exists.mp
    (show Ev (∃ p, Equipped generic p) from
      filter_all _ => on_air (¡TransmissionChannel.now).base ¡high_panel)
  refine ⟨p, ps, pe, ?_⟩
  rintro tk ⟨q, hq, eq⟩
  have broad := (ChannelOK.current_near hq).ev
    (StockOK.std_generic.map₂ ps (fun t p z => Ready t p z.1))
    (filter_all _ =>
      letI := ¡ChannelOK.current_cg
      stream ¡TransmissionChannel.now ¡high_panel ¡pe)
  exact filter_all _ => by rw [show tk = factory q from ¡eq]; exact ¡broad

end

namespace Premier

variable {p : Hy Pack} (w : Premier p)
include w

lemma d_std : Std YY p.d := w.std.map Pack.d
lemma pad_std : Std YY p.pad := w.std.map Pack.pad
lemma time_std : Std YY p.d.T := w.d_std.map Console.T

lemma work : Ev (Ready generic p working) :=
  w.recall (cleanTicket tiny_baseReq)

lemma period [DrumClean] : Ev (p.d.T = cal.P) :=
  filter_all _ => (¡w.work).period.trans ¡((cleanTicket tiny_baseReq).period)

lemma mounted : Ev p.d.Mounted := w.eqp.mono Equipped.mount
lemma positive : Ev (0 < p.d.T) := filter_all _ => (¡w.mounted).per.pos

lemma roll {tk : Hy Station} (ht : CleanTicket tk) :
    Ev (p.d.roll = rollT tk) :=
  filter_all _ => by
    have h := ¡(w.recall ht)
    rw [rollT, ← h.setup, ← h.period]; rfl

variable [Annual] [Prototype]

omit w in
def negative (p : Hy Pack) : Hy Camera := camera p.d drumBias

lemma compatible [CPU.Drum] [DrumActual] :
    Ev ((negative p).accel = accel) := by
  have deck : Ev (p.d.deck drumBias = drumScene) :=
    filter_all _ => by
      rw [Console.deck, drumScene, drumRoll,
        show p.d.roll = rollT working from ¡(w.roll (cleanTicket tiny_baseReq)),
        (¡w.work).setup]
  exact filter_all _ => by
    funext f
    rw [(¡DrumActual.accel_scene) f, ← ¡deck]
    rfl

end Premier

variable [Annual] [Prototype] [CPU.Drum] [Formal] [DrumOK] [DeviceOK] [CbLow] [DrumForecast]

section
variable [Scale] {x : Hy (V 4)} {tk : Hy Station}
    (f : Forecast tk (x 0)) (hx : Room x)
include f hx

lemma focused : Jet panel 0 2 (field - uT tk) x := by
  have := Fact.mk f.alive.ok
  have e := ((tracking (desk hx f.alive)).of_le span).mono_cost
    (show Ev (2 ≤ (A : ℝ) / 2) by upar)
  have g := f.reference_diff (filter_all _ => (¡hx).trans (by norm_num)) (.const 2)
  have l : Ev (panel ≤ health + 100) :=
    filter_all _ => (¡span).trans ¡(show Ev (W ≤ health + 100) by upar)
  exact (e.add (g.of_le l)).congr
    (.of_forall (.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm))

lemma snap : Ev (Hit panel x (field - uT tk) hh) :=
  sample f.alive.ok (focused f hx)

lemma flash [DrumClean] :
    Ev (Hit panel x ((decode ∘ field) - (decode ∘ uT tk)) hh) := by
  have := Fact.mk f.alive.ok
  have c := f.clean.atPoint (filter_all _ => (¡hx).trans (by norm_num))
  apply sample f.alive.ok
  have l : Ev (panel ≤ health + 200) :=
    filter_all _ => (¡span).trans ¡(show Ev (W ≤ health + 200) by upar)
  exact Taylor.diff (f' := field) (c.field_jet.of_le l) c.good (.const panel) (.const 2)
    (.of_forall (by norm_num)) (focused f hx) (.const decode)
    (.of_forall fun _ _ => decode_cd contDiffAt_id)

end

namespace Premier

variable {p : Hy Pack} (w : Premier p)
include w

lemma confirm {x : Hy (V 4)} (a : CPU.Late (x 0)) (hx : Room x) :
    Ev (Hit panel x (field - uT generic) p.pad) := by
  let : Scale := ⟨hc (x 0)⟩
  have al : Alive (x 0) := a.alive
  have pos : Ev (0 < p.pad) := w.eqp.mono Equipped.pad
  have gap : Ev (hh ≤ p.pad / 2) := by
    ugrow [al.ok.strict, pos, (w.pad_std.map (·⁻¹)).level_bound, level_le_sub]
  have f := Forecast.current al
  exact filter_all _ => hit_pair ((¡(snap f hx)).mono ¡gap)
    ((¡(w.recall f.clean)).near x)

lemma shield : Shield (negative p) :=
  ⟨500000, 201, uT generic, p.r, p.A, .const _, w.std.map _, w.std.map _,
    w.eqp.mono fun h => ⟨h.pad.trans_le h.le, h.rewind⟩,
    fun x a hx => filter_all _ =>
      ((¡(w.confirm a hx)).of_le (show 500000 ≤ panel by unfold panel; omega)).mono (¡w.eqp).le⟩

variable [DrumClean]

omit [Prototype] [CPU.Drum] [Formal] [DrumOK] [DeviceOK] [CbLow] [DrumForecast] in
lemma center [Scale] {i : Hy ℤ} (a : Alive (i * p.d.T)) :
    Forecast (ticket (cal.label i)) (i * p.d.T) :=
  ⟨a, i * p.d.T, by simp; ugrow [],
    filter_all _ => by
      beta_reduce
      rw [¡w.period, show cal.cycle (i * cal.P) = i from cal.cycle_time i]⟩

lemma bias (i : Hy ℤ) (a : CPU.Late (i * p.d.T)) :
    Ev (|p.d.reading drumBias field i| ≤ hc (i * p.d.T)) := by
  let tk : Hy Station := ticket (cal.label i)
  let : Scale := ⟨hc (i * p.d.T)⟩
  have f : Forecast tk (i * p.d.T) := w.center a.alive
  have tests : Ev (∀ x ∈ p.d.roll.port i, Hit panel x (field - uT tk) hh) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have little : Ev (x 0 - i * p.d.T ∈ Ico 0 p.d.T) :=
      filter_all _ => by
        obtain ⟨l, r⟩ := (cycle_eq_iff ¡w.positive).mp ((¡w.mounted).valid.period_port ¡hx)
        exact ⟨sub_nonneg.mpr l, sub_lt_iff_lt_add'.mpr r⟩
    have gap : x 0 - i * p.d.T ≲[powb] 1 := by
      ugrow [little.left, little.right, w.time_std.level_bound, level_le_powb]
    exact snap (f.shift gap) (filter_all _ => (¡hx).2.trans (by norm_num))
  exact filter_all _ => by
    change |p.d.roll.listen (Ground.curry field) i - (rollT tk).listen (Scope.u tk) i| ≤ _
    rw [← show p.d.roll = rollT tk from ¡(w.roll f.clean)]
    apply (¡w.mounted).valid.listen_sub_bound
    · intro x _; rw [Ground.uncurry_curry]; exact (¡smooth).continuous.continuousAt
    · intro x hx
      change ContinuousAt (uT tk) x
      have c := (¡smooth).continuous.continuousAt.sub ((¡tests) x hx).1.continuousAt
      rwa [sub_sub_cancel] at c
    · intro x hx; rw [Ground.uncurry_curry]; exact ((¡tests) x hx).value

lemma shine [DrumActual] : Shine (negative p) p.s 1 where
  console := w.d_std
  cabinet := w.mounted.mono Mounted.cabinet
  stock := w.std.map Pack.s
  ok := w.eqp.mono Equipped.ok
  exponent := .const _
  range := .of_forall ⟨one_pos, le_rfl⟩
  smooth := smooth
  low x a hx := filter_all _ => (¡w.eqp).low ((¡hx).trans (by norm_num)) ¡(w.confirm a hx)
  read i a := filter_all _ => by rw [Real.rpow_one]; exact ¡(w.bias i a)
  tight x a hx _ := tight (desk hx a)
  residual x a hx k sk := by
    have e : Ev (jnorm k ((negative p).accel (negative p).U) x = jnorm k (accel field) x) :=
      filter_all _ => by rw [¡w.compatible]; rfl
    ugrow [e, residual (desk hx a) sk]
  high := by
    obtain ⟨C, lease⟩ := high
    refine ⟨C, fun x a hx => ?_⟩
    let : Scale := ⟨hc (x 0)⟩
    exact lease _ (desk hx a.alive)

variable [Venue] [CoreSeed] [Fork] [ELog] [ESeal]

lemma pitch : Issuer.Pitch (negative p) where
  period := w.period
  static := filter_all _ => by
    change ELog.gauge.i = p.d.setup.localS.uncurry
    rw [(¡w.work).setup]
    exact @Stamp.gaugeI ELog.base ELog.issue ELog.gauge ELog.core ELog.pin _ _ _ _ _ _ _ ¡ESeal.ev
  pitch := by
    refine ⟨1, .of_forall one_pos, fun i a x hx => ?_⟩
    let tk : Hy Station := ticket (cal.label i)
    let t : Hy ℝ := i * p.d.T
    let : Scale := ⟨hc t⟩
    have al : Alive t := a.alive
    have f : Forecast tk t := by
      simpa only [Int.cast_natCast] using
        w.center (i := fun [_] => i) (by simpa only [Int.cast_natCast] using al)
    let y : Hy (V 4) := x + p.d.zv i
    have room : Room y := filter_all _ => by
      rw [sp_add, sp_zv, add_zero]; exact (¡hx).2.trans (by norm_num)
    have gap : y 0 - t ≲[powb] 1 := by
      have small : Ev (|y 0 - t| ≤ L) :=
        filter_all _ => by
          change |x 0 + t - t| ≤ Real.log (hc t)⁻¹
          rw [add_sub_cancel_right, Real.log_inv]; exact (¡hx).1
      ugrow [small, al.ok.L_sub, sub_le_powb]
    filter_upwards [flash (f.shift gap) room, f.clean.periodic_u,
      ESeal.ev, w.recall f.clean] with _ hit per stamp ready
    have shift : Function.Periodic (uT tk) (p.d.zv i) := by
      have h : p.d.zv i = i • tx (Scope.P tk) 0 := by
        rw [zv, ready.period]
        simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using tx_smul (n := 3) (Scope.P tk) 0 i
      rw [h]; exact per.nsmul i
    let g := (decode ∘ field - decode ∘ uT tk)
    have issue (z) : ELog.issue.i i z = decode (uT tk z) :=
      @Stamp.issueI ELog.base ELog.issue ELog.gauge ELog.core ELog.pin _ _ _ _ _ _ _ stamp i z
    have diff : Issuer.slide (negative p) i - ELog.issue.i i =
        fun z => g (z + p.d.zv i) := by
      funext z
      change _ - ELog.issue.i i z = _ - decode (uT tk (z + _))
      rw [issue, shift]
      rfl
    rw [diff, Real.rpow_one]
    refine Hit.of_le (j := Merger.reserve Target.r) (k := panel)
      ?_ (Nat.le_add_right ..)
    exact ⟨hit.1.comp x (contDiffAt_id.add contDiffAt_const),
      (jnorm_comp_add_right ..).trans_le hit.2⟩

end Premier

variable [DrumClean] [DrumActual] [Attic] [VaultOK] [ActualLease]
    [High.TestAPI] [Response.API]
    [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
    [Venue] [Display] [CoreSeed] [Channel] [ChannelOK] [StockOK] [TransmissionChannel]
    [WardAPI] [SiegeAPI] [Fork] [ELog] [ESeal]

theorem master : Issuer.Master := by
  obtain ⟨p, w⟩ := premiere
  exact ⟨_, _, _, w.shine, action w.time_std w.positive w.compatible, w.shield, w.pitch⟩

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Film.master

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Film
