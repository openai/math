module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Build
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.WPProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecayInterp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux.Energy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI

/-!
# The expanding auxiliary solver

Proof of `SolverAPI`. As in SB, we use an artificially damped equation
on a torus to solve the reduced equation near the core. Away from the
core there is no claim of solving a geometric equation; we never have to
identify independently obtained solutions near the Cauchy horizon.
We prove one solver has the desired properties.

* Produce an auxiliary chart from `BaseReady` and trials (chart-sized input
  certificates including residual bound) with arbitrarily small positive
  budget, by requiring closeness of the input fields to station. We use
  the SB auxiliary solver in a form without the gate or deep asymptotics.
* Prove synchronization of solutions from synchronization of inputs.
  We use the order-zero stability, specifically quantitative uniqueness
  for uniformly small ancient solutions (compare corrections on one
  global torus; interpolation to avoid a high-order difference energy).
* Gain additional derivatives (without any continuity claim for those)
  from higher stability, provided bounded high jets of the inputs.
* Assemble the solver. The budget field in `Row` and ray fields in `Site`
  are not needed from the user.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Gate SmoothBranching.Gate.Auxiliary SmoothBranching.PDE Set Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Gate.Auxiliary.Build SmoothBranching.Gate.Einstein

variable {k m : ℕ} {s : Site} {w : ℝ} {p : Row}

section Prepare

/-! ## Parameter jets

We compare row parameter (`par`) and station parameter (`stat`). This
includes the prototype Hessian, since we are solving a correction equation.
-/

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E}

lemma grad_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    grad (f - g) = grad f - grad g :=
  funext fun x => funext fun i => pd_sub (i := i) (hf x) (hg x)

lemma grad_bound (hf : ContDiff ℝ (k + 1 : ℕ) f) (x : X) :
    jnorm k (grad f) x ≤ jnorm (k + 1) f x := by
  have d : ContDiffAt ℝ (k + 1) f x := hf.contDiffAt.of_le (by simp)
  exact (jnorm_pi_le_iff (d.grad le_rfl) (jnorm_nonneg ..)).mpr fun i => jnorm_pd d i

lemma grad_sub_bound (hf : ContDiff ℝ (k + 1 : ℕ) f) (hg : ContDiff ℝ (k + 1 : ℕ) g)
    (x : X) : jnorm k (grad f - grad g) x ≤ jnorm (k + 1) (f - g) x := by
  rw [← grad_sub (hf.differentiable (by simp)) (hg.differentiable (by simp))]
  exact grad_bound (hf.sub hg) x

lemma grad_cd {m n : ℕ∞ω} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (grad f) :=
  (gradRead (d := 4) (F := E)).contDiff.comp (hf.fderiv_right h)

lemma ball {B : ℝ} (h : ContDiff ℝ k f) (b : ∀ x, jnorm k f x ≤ B) :
    CBall k univ f B :=
  ⟨(jnorm_nonneg ..).trans (b 0), fun _ _ => h.contDiffAt, fun x _ => b x⟩

lemma ball_of_bounds (h : ContDiff ℝ k f) (b : ∃ B, ∀ x, jnorm k f x ≤ B) :
    ∃ B, CBall k univ f B :=
  b.imp fun _ => ball h

lemma grad_ball {B : ℝ} (h : CBall (k+1) univ f B) : CBall k univ (grad f) B :=
  ball (grad_cd h.contDiff (by simp)) fun x => (grad_bound h.contDiff x).trans (h.bound x trivial)

/-- Compare a row with station, both through order k. The flag is set
for smooth rows; we can unset it to talk about just the station. -/
structure Pair (k : ℕ) (P η : ℝ) (smooth : Prop) (f g : X → E) : Prop where
  per : PerOn univ f
  high : smooth → ContDiff ℝ ∞ f
  cd : ContDiff ℝ k f
  bi : BiPer P g
  reg : ContDiff ℝ k g
  close : ∀ x, jnorm k (f - g) x ≤ η

variable {P η : ℝ} {smooth : Prop}

lemma pair_same (hη : 0 ≤ η) (bi : BiPer P g) (reg : ContDiff ℝ k g)
    (high : smooth → ContDiff ℝ ∞ g) : Pair k P η smooth g g :=
  ⟨bi.space, high, reg, bi, reg, fun _ => by rw [sub_self, jnorm_zero_fun]; exact hη⟩

lemma Pair.lower {j : ℕ} (h : Pair k P η smooth f g) (le : j ≤ k) : Pair j P η smooth f g :=
  ⟨h.per, h.high, h.cd.of_le (Nat.cast_le.mpr le), h.bi, h.reg.of_le (Nat.cast_le.mpr le),
    fun x => (jnorm_mono le).trans (h.close x)⟩

lemma Pair.prodMk {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f' g' : X → F}
    (h : Pair k P η smooth f g) (h' : Pair k P η smooth f' g') :
    Pair k P η smooth (fun x => (f x, f' x)) (fun x => (g x, g' x)) := by
  have d := h.cd.prodMk h'.cd
  have r := h.reg.prodMk h'.reg
  refine ⟨h.per.prodMk h'.per, fun s => (h.high s).prodMk (h'.high s), d, h.bi.prodMk h'.bi, r,
    fun x => ?_⟩
  refine (jnorm_prod (d.sub r).contDiffAt).trans_le ?_
  exact max_le (h.close x) (h'.close x)

lemma Pair.gradient (h : Pair (k + 1) P η smooth f g) :
    Pair k P η smooth (grad f) (grad g) :=
  ⟨(h.per.fderiv isOpen_univ).comp gradRead, fun s => grad_cd (h.high s) (by decide),
    grad_cd h.cd (by simp), h.bi.grad, grad_cd h.reg (by simp),
    fun x => (grad_sub_bound h.cd h.reg x).trans (h.close x)⟩

end

variable {η : ℝ}

lemma stationScale_cd : ContDiff ℝ ∞ stationScale :=
  contDiff_const.mul (contDiff_apply _ _ 0)

lemma scale_bi (P : ℝ) : BiPer P (grad stationScale) := by
  let L : X →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.proj 0
  have e : grad stationScale = fun _ => gradRead L := by
    funext x
    change gradRead (fderiv ℝ L x) = _
    rw [L.fderiv]
  rw [e]; exact BiPer.const _

lemma scale_cd : ContDiff ℝ (k : ℕ) (grad stationScale) :=
  (grad_cd (m := ∞) stationScale_cd le_rfl).of_le (Build.finite k)

variable (hs : BaseReady k m s)

include hs in
lemma pair_par {smooth : Prop} {χ} (hη : 0 ≤ η)
    (met : Pair (k + 6) s.P η smooth (proto p) (pack ∘ s.g))
    (sc : Pair (k + 6) s.P η smooth p.dσ (grad stationScale))
    (lam : Pair (k + 6) s.P η smooth p.lam 0)
    (bi : BiPer s.P χ) (cd : ContDiff ℝ ∞ χ) :
    Pair (k + 4) s.P η smooth (par s χ p) (stat s χ) := by
  have le : k + 4 ≤ k + 6 := Nat.le_add_right _ 2
  have low : k + 4 ≤ k + 5 := Nat.le_succ _
  have c : Pair (k + 5) s.P η smooth s.S s.S :=
    pair_same hη hs.settings_per (hs.settings_sm.of_le (Build.finite _)) fun _ => hs.settings_sm
  have mask : Pair (k + 4) s.P η smooth χ χ :=
    pair_same hη bi (cd.of_le (Build.finite _)) fun _ => cd
  have params := ((c.lower low).prodMk c.gradient).prodMk
    ((lam.lower le).prodMk ((sc.lower le).prodMk (sc.gradient.lower low)))
  exact (params.prodMk ((met.lower le).prodMk (met.gradient.lower low))).prodMk
    (met.gradient.gradient.prodMk mask)

def modelRow (s : Site) : Row :=
  ⟨stationScale, s.g, 0, 0, 0⟩

lemma model_lam : (modelRow s).lam = 0 := funext fun _ => zero_mul _

lemma par_model (χ) : par s χ (modelRow s) = stat s χ := by
  unfold par theta
  rw [model_lam]
  rfl

section
include hs

lemma rich : Rich k s := by
  intro χ bi cd
  have hη : 0 ≤ (0:ℝ) := le_rfl
  have met : Pair (k + 6) s.P 0 False (proto (modelRow s)) (pack ∘ s.g) :=
    pair_same hη (hs.per.comp pack) (pack.contDiff.comp hs.cd) False.elim
  have f := pair_par hs hη met
    (pair_same hη (scale_bi _) scale_cd False.elim)
    (by rw [model_lam]; exact pair_same hη (BiPer.const _) contDiff_const False.elim)
    bi cd
  exact ⟨f.bi, f.reg⟩

lemma regularSite : RegularSite k s :=
  ⟨hs.order, hs.period_pos, hs.per, hs.settings_per,
    hs.cd.of_le (by exact_mod_cast (show 2 ≤ k + 6 by omega)), hs.settings_sm, hs.sliced, hs.ramps⟩

lemma BaseReady.chart [NFAPI] [DampingAPI] :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ a : Chart k s w, ∀ n ≤ m+4, Stable a.target n := by
  have reg := regularSite hs
  refine tune reg (rich hs) hs.le fun bi cd n hn => hs.core n hn _ bi cd ?_
  rw [metricCoeff, mk_profile reg]
  exact fun x => ⟨rfl, rfl, lin_pure (safe_stat reg 0 x)⟩

end

include hs in
lemma inputs_pair (hη : 0 ≤ η) (h : Inputs k s η p) (a : Chart k s w) :
    Pair (k + 4) s.P η True (a.data p) (stat s a.χ) := by
  have met : Pair (k + 6) s.P η True (proto p) (pack ∘ s.g) := by
    have dp := pack.contDiff.comp h.smooth
    have d : ContDiff ℝ (k + 6 : ℕ) (proto p) := dp.of_le (Build.finite _)
    have g := pack.contDiff.comp hs.cd
    refine ⟨h.space.comp pack, fun _ => dp, d, hs.per.comp pack, g, fun x => ?_⟩
    have dc : ContDiffAt ℝ (k + 6 : ℕ) (proto p - pack ∘ s.g) x := (d.sub g).contDiffAt
    have eq : (fun y => full ((proto p - pack ∘ s.g) y)) = p.g - s.g := by
      funext y
      rw [Pi.sub_apply, Function.comp_apply, map_sub, proto_full h.symm,
        full_pack (hs.sliced y).isSymm]
      rfl
    rw [← jnorm_full dc, eq]
    exact h.close x
  refine pair_par hs hη met ?_ ?_ a.tune.per a.tune.smooth
  · have d : ContDiff ℝ ∞ p.dσ := grad_cd h.smooth_scale le_rfl
    exact ⟨h.space_dσ, fun _ => d, d.of_le (Build.finite _),
      scale_bi _, scale_cd, h.close_dσ⟩
  · refine ⟨h.space_lam, fun _ => h.smooth_lam, h.smooth_lam.of_le (Build.finite _),
      BiPer.const _, contDiff_const, fun x => ?_⟩
    rw [sub_zero]; exact h.close_lam x

/-! ## Budgeting a trial

On the open thickening, the residual operator applied to the prototype
can be written as the difference of a smooth function on row and station
data: the second term vanishes by station quietness. Thus we can make its
jets small enough for any positive constant budget in a `Trial`.
-/

def report (z : Build.Data) : M := full (-bias z)

def budget (p : Row) (δ : ℝ) : Row :=
  { p with δ := fun _ => δ }

variable [NFAPI] (a : Chart k s w)

lemma quiet_zero (hq : Quiet s w) {x} (hx : x ∈ Metric.thickening w s.K) :
    report (stat s a.χ x) = 0 := by
  have r := a.tune.station
  have cd : ContDiff ℝ 2 (proto (modelRow s)) := pack.contDiff.comp r.cd
  have sc : ContDiff ℝ 2 (modelRow s).σ := stationScale_cd.of_le (by decide)
  rw [← par_model, report,
    ← residual_proto cd.contDiffAt sc.contDiffAt _ _ (fun y => (r.sliced y).isSymm)]
  change Ein.FΛ 0 _ _ _ = 0
  rw [Ein.FΛ_zero]
  exact hq x hx

lemma report_diff (hq : Quiet s w) (h : Inputs k s η p)
    {x} (hx : x ∈ Metric.thickening w s.K) :
    p.residual s p.g =ᶠ[𝓝 x] (report ∘ a.data p - report ∘ stat s a.χ) := by
  filter_upwards [Metric.isOpen_thickening.eventually_mem hx] with y hy
  rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, quiet_zero a hq hy, sub_zero]
  have cd : ContDiff ℝ 2 (proto p) := pack.contDiff.comp (h.smooth.of_le (by decide))
  exact residual_proto cd.contDiffAt (h.smooth_scale.contDiffAt.of_le (by decide)) _ _ h.symm

include hs in
lemma BaseReady.trial (hq : Quiet s w) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∀ {p}, Inputs k s η p → Trial a δ (budget p δ) := by
  have cd : ∀ z ∈ a.K, ContDiffAt ℝ ((k + 4 : ℕ) + 1 : ℕ∞ω) report z :=
    fun z hz => full.contDiff.contDiffAt.comp z
      ((bias_smooth (a.zero hz).1).neg.of_le (by simp))
  obtain ⟨C, Cpos, est⟩ := jnorm_comp_sub (E := X) a.compact cd a.B
  let η := min (min δ a.η) (δ ^ 2 / C)
  have low : η ≤ δ ∧ η ≤ a.η := le_min_iff.mp (min_le_left ..)
  have pos : 0 < η := lt_min (lt_min hd a.pos) (div_pos (pow_pos hd _) Cpos)
  refine ⟨η, pos, ?_⟩
  intro p h
  have pair := inputs_pair hs pos.le h a
  refine ⟨h.smooth_scale, h.symm, pair.high trivial, pair.per,
    fun x => (pair.close x).trans low.1, fun _ => hd, fun _ _ _ => le_rfl, fun _ => le_rfl,
    fun x hx => ?_⟩
  change jnorm _ (p.residual s p.g) x ≤ δ ^ 2
  rw [jnorm_congr (report_diff a hq h hx)]
  have close := (pair.close x).trans low.2
  have mem : a.data p x ∈ a.K := by
    apply a.cover x
    rw [dist_eq_norm]
    exact (norm_le_jnorm _ (a.data p - stat s a.χ) x).trans close
  have target := a.cover x _ ((dist_self _).trans_le a.pos.le)
  have cf := pair.cd.contDiffAt (x := x)
  refine (est cf pair.reg.contDiffAt mem target (a.bound cf close)
    ((le_add_of_nonneg_left a.pos.le).trans (a.upper x))).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ Cpos).mp ((pair.close x).trans (min_le_right ..))

end Prepare

/-! ## Echo preservation

Exponential synchronization of two prototypes after time translation
passes to the entire correction equation's parameters and forcing by
interpolation. Comparing the solutions (corrections) using current stability
at order zero gives exponential synchronization of the solutions themselves.
-/

section Echo

/-! ### Synchronization of equation parameters -/

private abbrev clock : X → ℝ := fun x => x 0
private abbrev tail : Filter X := comap clock atBot

section
variable {T B : ℝ} {E F : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : X → E}

lemma Sync.add {u v : X → E} (h : Sync T f g) (h' : Sync T u v) :
    Sync T (fun x => f x + u x) (fun x => g x + v x) :=
  (Decay.add h h').congr (.of_forall fun _ => (add_sub_add_comm ..).symm)

lemma Sync.prodMk {u v : X → F} (h : Sync T f g) (h' : Sync T u v) :
    Sync T (fun x => (f x, u x)) (fun x => (g x, v x)) :=
  Decay.prodMk h h'

lemma sync_fixed (h : BiPer s.P f) (hT : ∃ n : ℤ, T = n * s.P) : Sync T f f := by
  obtain ⟨n, rfl⟩ := hT
  unfold Sync
  simp_rw [bi_cycle h, sub_self]
  exact Decay.zero

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Sync.clm (h : Sync T f g) (L : E →L[ℝ] F) :
    Sync T (fun x => L (f x)) (fun x => L (g x)) :=
  Decay.of_mul h ‖L‖ (.of_forall fun _ => by rw [← map_sub]; exact L.le_opNorm _)

abbrev Bound (B : ℝ) (f : X → E) := CBall 2 univ f B

lemma Bound.shift (h : Bound B f) (c) : Bound B (fun x => f (c + x)) := by
  simp_rw [add_comm c]
  exact h.comp_add_right c

lemma Sync.gradient (h : Sync T f g) (hf : Bound B f) (hg : Bound B g) :
    Sync T (grad f) (grad g) := by
  let c := tx T (0 : V 3)
  let z x := g (c + x)
  have bz : Bound B z := hg.shift c
  have eq x : grad z x = grad g (c + x) := by
    simpa only [z, add_comm _ c] using grad_translate g c x
  have b := hf.sub bz
  have d : Decay tail clock (jnorm 1 (f - z)) :=
    Decay.jnorm_bot (t := (ContinuousLinearMap.proj 0 : X →L[ℝ] ℝ)) (f := f - z) h _
      (.of_forall fun x => ⟨b.contDiff.contDiffAt, b.bound x trivial⟩)
  refine d.of_le (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (jnorm_nonneg ..), ← eq x]
  exact (norm_le_jnorm 0 (grad f - grad z) x).trans
    (grad_sub_bound (hf.contDiff.of_le (by decide)) (bz.contDiff.of_le (by decide)) x)

end

variable {a : Chart k s w} {q : Row} {T : ℝ}

lemma data_bound (h : Regular a p) : Bound a.B (a.data p) :=
  ball (h.smooth.of_le (by decide)) fun x =>
    (jnorm_mono (by omega)).trans (h.bound x)

lemma sync_data (h : Regular a p) (h' : Regular a q) (hT : ∃ n : ℤ, T = n * s.P)
    (g : Sync T p.g q.g) (d : Sync T p.dσ q.dσ) (l : Sync T p.lam q.lam) :
    Sync T (a.data p) (a.data q) := by
  have b := data_bound h
  have b' := data_bound h'
  have g₀ : Sync T (proto p) (proto q) := g.clm pack
  have g₁ := g₀.gradient b.fst.snd.fst b'.fst.snd.fst
  have g₂ := g₁.gradient b.fst.snd.snd b'.fst.snd.snd
  have d₂ := d.gradient b.fst.fst.snd.snd.fst b'.fst.fst.snd.snd.fst
  have S := a.tune.station.settings_per
  have params : Sync T (theta s p) (theta s q) :=
    (sync_fixed (S.prodMk S.grad) hT).prodMk (l.prodMk (d.prodMk d₂))
  exact (params.prodMk (g₀.prodMk g₁)).prodMk (g₂.prodMk (sync_fixed a.tune.per hT))

/-! ### Abstract quantitative stability preserves exponential decay -/

lemma decay_past {E : Type} [NormedAddCommGroup E] {e u : X → E}
    (he : Decay tail clock e) (C : ℝ)
    (h : ∀ x D, (∀ y, y 0 ≤ x 0 → ‖e y‖ ≤ D) → ‖u x‖ ^ 5 ≤ C * D ^ 2) :
    Decay tail clock u := by
  obtain ⟨c, hc, K, hK, he⟩ := he
  obtain ⟨b, hb⟩ := eventually_atBot.mp (eventually_comap.mp he)
  let A := max 1 (C * K ^ 2)
  have hA : 1 ≤ A := le_max_left ..
  have pow : A ≤ A ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ 5 by decide)
  have pay : C * K ^ 2 ≤ A ^ 5 := (le_max_right ..).trans pow
  refine Decay.mk (C := A) (show 0 < 2 * c / 5 by positivity) ?_
  have t : Tendsto clock tail atBot := tendsto_comap
  filter_upwards [t.eventually (eventually_le_atBot b), t.eventually (eventually_le_atBot 0)]
    with x hx hx0
  have d y (hy : y 0 ≤ x 0) : ‖e y‖ ≤ K * Real.exp (-c * |clock x|) := by
    refine (hb (clock y) (hy.trans hx) y rfl).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le)
    rw [abs_of_nonpos hx0]
    exact mul_le_mul_of_nonpos_left ((neg_le_neg hy).trans (neg_le_abs _)) (neg_nonpos.mpr hc.le)
  refine le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (zero_le_one.trans hA) (Real.exp_pos _).le) ((h x _ d).trans ?_)
  rw [mul_pow, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    show ((5:ℕ):ℝ) * (-(2*c/5) * |clock x|) = (2:ℕ) * (-c * |clock x|) by ring]
  exact mul_le_mul_of_nonneg_right pay (Real.exp_pos _).le

section
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma stable_sync (W : Wave P E) {K : Set P} (hK : IsCompact K)
    (hd : ∀ z ∈ K, (z, 0) ∈ W.dom)
    {c : X → Gate.Coeff E} (hc : Stable c 0) (B : ℝ) :
    ∃ ε > 0, ∀ {T} {p q : X → P} {u v : X → E},
      Bound B p → PerOn univ p → (∀ x, p x ∈ K) → (∀ x, q x ∈ K) →
      (∀ x, dist (background W (p x) (grad p x)) (c x) ≤ ε) →
      Bound ε u → Bound ε v → PerOn univ u → PerOn univ v →
      Sync T p q → Sync T (W.resid p u) (W.resid q v) → Sync T u v := by
  obtain ⟨ε, hε, dom, C, -, est⟩ := WPProof.uniqueness W hK hd hc B
  obtain ⟨L, -, lip⟩ := WPProof.resid_param W hK dom
  refine ⟨ε, hε, ?_⟩
  intro T p q u v bp pp pk qk close bu bv pu pv param res
  let d := tx T (0 : V 3)
  let z x := v (d + x)
  have bz := bv.shift d
  have pz : PerOn univ z := by
    refine PerOn.mk fun x _ n => ?_
    unfold z
    rw [← add_assoc]
    exact pv.add_latt4 trivial n
  have err : Decay tail clock (fun x => W.resid p u x - W.resid p z x) := by
    refine Decay.trans res (Decay.symm (Decay.of_mul param L (.of_forall fun x => ?_)))
    let q' x := q (d + x)
    have eq : W.resid q' z x = W.resid q v (d + x) := by
      simpa only [q', z, add_comm _ d] using W.resid_translate q v d x
    rw [← eq]
    exact lip bz.contDiff.contDiffAt (bz.bound x trivial) (pk _) (qk _)
  have low := bp.lower (show 1 ≤ 2 by decide)
  exact decay_past err C (est low.contDiff pp pk (fun x => low.bound x trivial) close
    bu.contDiff pu (fun x => bu.bound x trivial) bz.contDiff pz (fun x => bz.bound x trivial))

end

/-! ### Synchronization of certified solutions -/

lemma Sync.compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : X → E} {K : Set E} {b : E → F}
    (h : Sync T f g) (hk : IsCompact K) (hf : ∀ x, f x ∈ K) (hg : ∀ x, g x ∈ K)
    (hb : ∀ z ∈ K, ContDiffAt ℝ 1 b z) :
    Sync T (b ∘ f) (b ∘ g) := by
  have loc : LocallyLipschitzOn K b := by
    intro z hz
    obtain ⟨C, t, ht, H⟩ := (hb z hz).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, H⟩
  obtain ⟨C, lip⟩ := loc.exists_lipschitzOnWith_of_compact hk
  refine Decay.of_mul h C (.of_forall fun x => ?_)
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact lip.dist_le_mul _ (hf _) _ (hg _)

variable [NFAPI]

lemma sync_force (h : Regular a p) (h' : Regular a q) (hT : ∃ n : ℤ, T = n * s.P)
    (param : Sync T (a.data p) (a.data q)) :
    Sync T (a.force p (fun _ => 1)) (a.force q (fun _ => 1)) := by
  have d := param.compact (b := bias) a.compact h.range h'.range
    (fun _ hz => (bias_smooth (a.zero hz).1).of_le (by decide))
  obtain ⟨C, hc⟩ := per_bound a.tune.station.period_pos
    a.tune.mask_per a.tune.mask_smooth.continuous
  obtain ⟨n, rfl⟩ := hT
  refine Decay.of_mul d C (.of_forall fun x => ?_)
  rw [Chart.force, Chart.force, one_mul, one_mul, bi_cycle a.tune.mask_per,
    ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

lemma cert_bound {ε u} (h : a.Cert ε p u) : Bound ε u :=
  ball (h.final.cd.of_le a.two) fun x =>
    (jnorm_mono (a.order.trans (Nat.le_succ _))).trans
      ((h.final.bound x).trans (h.small.delta _))

lemma cert_sync (a : Chart k s w) :
    ∃ ε > 0, ∀ {T p q u v},
      a.Cert ε p u → a.Cert ε q v →
      (∃ n : ℤ, T = n * s.P) →
      Sync T p.g q.g → Sync T p.dσ q.dσ → Sync T p.lam q.lam →
      Sync T u v := by
  obtain ⟨ε, hε, solve⟩ := stable_sync (wave a.b) a.compact (fun _ => a.zero)
    (a.tune.stable 0 (Nat.zero_le _)) a.B
  refine ⟨ε, hε, fun h h' hT g d l => ?_⟩
  have r := h.final.reg
  have r' := h'.final.reg
  have par := sync_data r r' hT g d l
  refine solve (data_bound r) r.per r.range r'.range h.small.dist (cert_bound h)
    (cert_bound h') h.final.per h'.final.per par ?_
  rw [h.final.equation, h'.final.equation]
  exact sync_force r r' hT par

end Echo

/-! ## Additional regularity -/

section Extra

/-- The high jets of the prototype, scale gradient, and potential
control those of `data`. -/
lemma data_ball (a : Chart k s w) {C D E : ℝ}
    (met : CBall (m+6) univ p.g C)
    (sc : CBall (m+6) univ p.dσ D)
    (lam : CBall (m+6) univ p.lam E) :
    ∃ R, CBall (m+4) univ (a.data p) R := by
  have st := a.tune.station
  obtain ⟨_, c⟩ := ball_of_bounds (st.settings_sm.of_le (Build.finite (m+5)))
    (fixed_bound st.period_pos st.settings_per (st.settings_sm.of_le (Build.finite _)))
  obtain ⟨_, mask⟩ := ball_of_bounds (a.tune.smooth.of_le (Build.finite (m+4)))
    (fixed_bound st.period_pos a.tune.per (a.tune.smooth.of_le (Build.finite _)))
  have le : m+4 ≤ m+6 := Nat.le_add_right _ 2
  have low : m+4 ≤ m+5 := Nat.le_succ _
  have v := met.clm pack
  have params := ((c.lower low).prodMk (grad_ball c)).prodMk
    ((lam.lower le).prodMk ((sc.lower le).prodMk ((grad_ball sc).lower low)))
  exact ⟨_, (params.prodMk ((v.lower le).prodMk ((grad_ball v).lower low))).prodMk
    ((grad_ball (grad_ball v)).prodMk mask)⟩

variable [NFAPI]

lemma force_ball {a : Chart k s w} (h : Regular a p) {C : ℝ}
    (data : CBall m univ (a.data p) C) :
    ∃ D, ∀ T, CBall m univ (a.force p (taper T)) D := by
  obtain ⟨_, b⟩ := exists_cBall a.compact fun _ hz =>
    (bias_smooth (a.zero hz).1).of_le (Build.finite m)
  obtain ⟨_, mask⟩ := a.mask_bound m
  exact ⟨_, fun T => (ball (((taper_sm T).mul a.tune.mask_smooth).of_le (Build.finite _))
    (mask T)).smul' (b.comp data (fun _ _ => h.range _))⟩

lemma cert_higher [CommAPI] (a : Chart k s w) (le : k ≤ m)
    (st : ∀ n ≤ m+4, Stable a.target n) :
    ∃ ε > 0, ∀ {p v}, a.Cert ε p v →
      (∃ C, CBall (m+4) univ (a.data p) C) →
      ContDiff ℝ m v := by
  have lo : 12 ≤ k := le_trans (by decide) a.tune.station.order
  obtain ⟨ε, hε, solve⟩ := Energy.higher_limit (wave a.b) a.compact
    (fun _ => a.zero) (lo.trans le) st a.B
  refine ⟨ε, hε, ?_⟩
  intro p v cert bound
  obtain ⟨T, u, t⟩ := cert.trail
  have reg := t.final.reg
  refine solve (p := a.data p) (r := fun i => a.force p (taper (T i)))
    ⟨reg.smooth, reg.per, reg.range,
      fun x => (jnorm_mono (by omega)).trans (reg.bound x), bound,
      cert.small.dist, fun _ => reg.force_sm _, ?_,
      fun i => (t.started i).smooth, fun i => (t.started i).per,
      fun i => ⟨_, (t.started i).early⟩, ?_, fun i => (t.started i).equation⟩ t.lim
  · obtain ⟨_, data⟩ := bound
    obtain ⟨_, b⟩ := force_ball reg data
    exact ⟨_, fun i => b _⟩
  · exact fun i x => (jnorm_mono (by omega)).trans
      (((t.started i).bound x).trans (cert.small.delta _))

end Extra

/-! ## Solver

Fix a small certificate threshold independent of row. Call a correction
eligible if certified with *some* constant budget (overwrite the budget
field before certifying). Continuity implies uniqueness independent of
budget at this threshold, so our correction gets the accuracy of **any**
budget we can certify. -/

variable [NFAPI] (a : Chart k s w) {θ : ℝ}

def Eligible (θ : ℝ) (p : Row) (u : X → Sym) : Prop :=
  ∃ δ, a.Cert θ (budget p δ) u

lemma eligible_unique (cont : a.Continuity θ) {u v}
    (hu : Eligible a θ p u) (hv : Eligible a θ p v) : u = v := by
  obtain ⟨δ, hd⟩ := hu
  obtain ⟨δ', hd'⟩ := hv
  have t : TendsCOn k atTop (fun _ : ℕ => u) v univ :=
    cont (fun _ => hd) hd' (fun _ => tendsto_const_nhds)
  exact funext fun x => tendsto_nhds_unique tendsto_const_nhds
    ((t x trivial).tendsto_apply tendsto_const_nhds)

open Classical in
def correction (θ : ℝ) (p : Row) : X → Sym :=
  if h : ∃ u, Eligible a θ p u then h.choose else 0

def solver (θ : ℝ) : Solver where
  solve p x := p.g x + full (correction a θ p x)
  good p := ∃ u, Eligible a θ p u

lemma eligible_correction (h : (solver a θ).good p) : Eligible a θ p (correction a θ p) := by
  change ∃ u, Eligible a θ p u at h
  rw [correction, dite_eq_left h]
  exact h.choose_spec

lemma regular (θ : ℝ) (p : Row) :
    ContDiff ℝ k (correction a θ p) ∧ PerOn univ (correction a θ p) := by
  by_cases h : ∃ u, Eligible a θ p u
  · obtain ⟨_, cert⟩ := eligible_correction a h
    exact ⟨cert.final.cd.of_le (Nat.cast_le.mpr (Nat.le_succ k)), cert.final.per⟩
  · rw [correction, dite_eq_right h]
    exact ⟨contDiff_const, PerOn.const _⟩

lemma correction_tends (cont : a.Continuity θ) {q : ℕ → Row}
    (hq : ∀ i, (solver a θ).good (q i)) (hp : (solver a θ).good p)
    (td : ∀ x, Tendsto (fun i => a.data (q i) x) atTop (𝓝 (a.data p x))) :
    TendsCOn k atTop (fun i => correction a θ (q i)) (correction a θ p) univ := by
  choose d h using fun i => (eligible_correction a (hq i) :
    ∃ δ, a.Cert θ (budget (q i) δ) (correction a θ (q i)))
  obtain ⟨_, cert⟩ := eligible_correction a hp
  exact cont h cert td

variable [WPAPI] [CollectionAPI] [FinitePropagation]

lemma success (hs : BaseReady k m s) (hq : Quiet s w)
    (hθ : 0 < θ) (cont : a.Continuity θ)
    {b ε} (hb : BufferClock s b) (he : 0 < ε) :
    ∃ η > 0, ∀ {p}, Inputs k s η p → ExpansionSuccess k s w b ε (solver a θ) p := by
  obtain ⟨σ, hσ, sph⟩ := CollectionAPI.sphere_tolerance hs.period_pos hs.per.time
    hs.cd.continuous hs.sliced hb.radius.1 hb.temporal
  obtain ⟨r, hr, cert⟩ := a.certified hθ
  obtain ⟨δ, hd, low⟩ := exists_between (lt_min (lt_min hr he) (half_pos hσ))
  obtain ⟨d₀, dσ⟩ := lt_min_iff.mp low
  obtain ⟨dr, de⟩ := lt_min_iff.mp d₀
  obtain ⟨η, hη, trial⟩ := hs.trial a hq hd
  refine ⟨η, hη, fun {p} hp => ?_⟩
  have tr := trial hp
  obtain ⟨v, hv⟩ := cert (tr.relax dr.le)
  have good : (solver a θ).good p := ⟨v, δ, hv⟩
  have eq : correction a θ p = v :=
    eligible_unique a cont (eligible_correction a good) ⟨δ, hv⟩
  subst v
  obtain ⟨_, _, t⟩ := hv.trail
  have met : (solver a θ).solve p = metric (budget p δ) (correction a θ p) :=
    (funext (metric_eq tr.symm _)).symm
  refine ⟨good, met.symm ▸ t.final.sliced, fun x => ?_, fun x hx => ?_, ?_⟩
  · have e : (solver a θ).solve p - p.g = fun x => full (correction a θ p x) :=
      funext fun _ => add_sub_cancel_left _ _
    rw [e, jnorm_full (regular a θ p).1.contDiffAt]
    exact (jnorm_mono (Nat.le_succ k)).trans ((t.final.bound x).trans de.le)
  · rw [met]
    change (budget p δ).residual s _ _ = _
    rw [t.final.residual_closure hx, one_smul, sub_self, map_zero]
  · intro o rim x ht hx
    have buffer : Buffer a b o (budget p δ) := by
      refine ⟨hb.radius, rim, fun hu y hy =>
        sph y hy _ (hu.sliced y) ((hu.metric_dist y).trans_lt ?_)⟩
      rw [← add_halves σ]
      exact add_lt_add dσ ((tr.dist y).trans_lt dσ)
    rw [met]
    exact t.buffer buffer ht hx

omit [WPAPI] [CollectionAPI] [FinitePropagation] in
lemma relax {θ' v} (le : θ ≤ θ') (h : a.Cert θ p v) : a.Cert θ' p v :=
  ⟨h.small.relax le, h.trail⟩

variable [CommAPI]

lemma exists_solver (st : ∀ n ≤ m+4, Stable a.target n)
    (hs : BaseReady k m s) (hq : Quiet s w) :
    ∃ A, SolverOK k m s w A := by
  obtain ⟨r, hr, c⟩ := a.continuity
  obtain ⟨s', hs', sync⟩ := cert_sync a
  obtain ⟨t, ht, higher⟩ := cert_higher a hs.le st
  let θ := min r (min s' t)
  have ls : θ ≤ s' := min_le_of_right_le (min_le_left ..)
  have cont : a.Continuity θ :=
    fun hu hv => c (fun i => relax a (min_le_left ..) (hu i)) (relax a (min_le_left ..) hv)
  refine ⟨solver a θ, ?_, ?_, success a hs hq (lt_min hr (lt_min hs' ht)) cont, ?_, ?_, ?_⟩
  · exact fun h => h.add (full.contDiff.comp (regular a θ _).1)
  · exact fun h => h.add ((regular a θ _).2.comp full)
  · intro p q hp hq g d l
    have tc := correction_tends a cont hp hq
      (fun x => a.data_tends (g x trivial) (d x trivial) (l x trivial))
    exact fun x hx => (g x hx).add ((tc x hx).clm full)
  · intro p q T hT hp hq g d l
    obtain ⟨_, cp⟩ := eligible_correction a hp
    obtain ⟨_, cq⟩ := eligible_correction a hq
    have sc := sync (relax a ls cp) (relax a ls cq) hT g d l
    exact g.add (sc.clm full)
  · intro p cg cσ clam bg bd bl
    refine (cg.of_le (Build.finite _)).add (full.contDiff.comp ?_)
    by_cases h : ∃ u, Eligible a θ p u
    · obtain ⟨_, cert⟩ := eligible_correction a h
      obtain ⟨_, met⟩ := ball_of_bounds (cg.of_le (Build.finite _)) bg
      obtain ⟨_, sc⟩ := ball_of_bounds ((grad_cd (m := ∞) cσ le_rfl).of_le (Build.finite _)) bd
      obtain ⟨_, lam⟩ := ball_of_bounds (clam.of_le (Build.finite _)) bl
      exact higher (relax a (min_le_of_right_le (min_le_right ..)) cert)
        (data_ball a (p := p) met sc lam)
    rw [correction, dite_eq_right h]; exact contDiff_const

public theorem makeSolverAPI [DampingAPI] : SolverAPI where
  solver hs := by
    filter_upwards [hs.chart] with w hw
    obtain ⟨a, st⟩ := hw
    exact exists_solver a st hs

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.ExpansionAux.makeSolverAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux
