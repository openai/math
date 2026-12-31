module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Paint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Symbolic calculus for painting pulses

Proofs of the rules in `PaintAPI`. We use two scales: truncation depth N,
and then width ε → 0. For fixed N, tail terms of index j > m fade
in smoothness order m as ε → 0. This is enough for actual painting;
no growth bounds on amplitude sequences are needed.

We use the basic `Faint` algebra to manage tails throughout. Most of the
calculations are germwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Paint
open SmoothBranching.Extensions

variable {r j m n N : ℕ}

lemma high (n : ℕ) : ∀ᶠ i in pulseFilter, n ≤ i.1 :=
  outer_tendsto.eventually (eventually_ge_atTop n)

lemma width : Tendsto Prod.snd pulseFilter (𝓝[>] 0) := inner_tendsto

lemma le_inf {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

def mono (n : ℕ) (t : ℝ) := t^n / (n.factorial : ℝ)

lemma cd_mono : ContDiff ℝ ∞ (mono n) := (contDiff_id.pow _).div_const _

def bump : ContDiffBump (0 : ℝ) := default

def form (n : ℕ) (ε : ℝ) (t : ℝ) := bump (t / ε) * mono n t

lemma pulse_def {i : Step} :
    pulse r j i = iteratedDeriv (i.1 - j) (form (r+i.1) i.2) := rfl

lemma cd_iter {f : ℝ → ℝ} (cd : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right le_rfl).clm_apply contDiff_const

lemma cd_pulse {i : Step} : ContDiff ℝ ∞ (pulse r j i) :=
  cd_iter ((bump.contDiff.comp (contDiff_id.div_const _)).mul cd_mono) _

lemma pd_pulse {i : Step} (hj : j < i.1) (t : ℝ) :
    HasDerivAt (pulse r (j+1) i) (pulse r j i t) t := by
  refine (cd_pulse.differentiable (by decide) t).hasDerivAt.congr_deriv ?_
  rw [pulse_def, pulse_def, ← iteratedDeriv_succ]
  congr 2
  omega

lemma der_mono (n : ℕ) (t : ℝ) :
    HasDerivAt (mono (n+1)) (mono n t) t := by
  refine ((hasDerivAt_pow (n+1) t).div_const _).congr_deriv ?_
  rw [mono, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  rfl

lemma iter_mono (n m : ℕ) : iteratedDeriv m (mono (n+m)) = mono n := by
  induction m with
  | zero => rw [iteratedDeriv_zero, add_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ', ← add_assoc, show deriv (mono (n+m+1)) = _ from
      funext fun _ => (der_mono ..).deriv, ih]

lemma pulse_core {i : Step} (hj : j ≤ i.1) :
    pulse r j i =ᶠ[𝓝 0] mono (r+j) := by
  have h : form (r+i.1) i.2 =ᶠ[𝓝 0] mono (r+j+(i.1-j)) := by
    have t : Tendsto (fun y : ℝ => y / i.2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.tendsto (0 : ℝ)).div_const i.2
    filter_upwards [t.eventually bump.eventuallyEq_one] with y hy
    rw [form, hy, Pi.one_apply, one_mul, add_assoc, Nat.add_sub_cancel' hj]
  rw [pulse_def, ← iter_mono (r+j) (i.1-j)]
  exact h.eventuallyEq_nhds.mono fun _ e => e.iteratedDeriv_eq _

lemma pulse_off {i : Step} {t : ℝ} (pos : 0 < i.2) (far : bump.rOut * i.2 < |t|) :
    pulse r j i t = 0 := by
  have h : form (r+i.1) i.2 =ᶠ[𝓝 t] 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds far)] with y hy
    rw [form, bump.zero_of_le_dist, zero_mul, Pi.zero_apply]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos pos, le_div_iff₀ pos]
    exact hy.le
  rw [pulse_def, h.iteratedDeriv_eq, iteratedDeriv_const_zero]

/-! ### Scaling estimate -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def slim (n : ℕ) (f : ℝ → E) (ε t : ℝ) := ε^n • f (t / ε)

section

variable {f : ℝ → E}

lemma slim_low (pos : 0 < n) (c : Continuous f) (cc : HasCompactSupport f) (t : ℝ) :
    Tendsto (Function.uncurry (slim n f)) (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 0) := by
  obtain ⟨C, bound⟩ := cc.exists_bound_of_continuous c
  refine squeeze_zero_norm (a := fun z => ‖z.1^n‖ * C) (fun z => ?_) ?_
  · rw [Function.uncurry, slim, norm_smul]
    exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
  · have h : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 t) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa [zero_pow pos.ne'] using (h.pow n).norm.mul_const C

lemma slim_deriv (d : Differentiable ℝ f) {ε : ℝ} (nz : ε ≠ 0) (t : ℝ) :
    HasFDerivAt (slim (n+1) f ε) (slim n (fderiv ℝ f) ε t) t := by
  let g (y : ℝ) := y / ε
  have gd : HasFDerivAt g (ε⁻¹ • ContinuousLinearMap.id ℝ ℝ) t := by
    rw [show g = fun y => ε⁻¹ • y from funext fun _ => div_eq_inv_mul ..]
    exact (hasFDerivAt_id (𝕜 := ℝ) t).const_smul ε⁻¹
  refine (((d (g t)).hasFDerivAt.comp t gd).const_smul (ε^(n+1))).congr_fderiv ?_
  ext
  simp [g, slim, smul_smul, pow_succ, nz]

lemma slim_tends (h : m < n) (c : ContDiff ℝ ∞ f) (cc : HasCompactSupport f) (t : ℝ) :
    TendsCAt m (𝓝[>] 0) (slim n f) 0 t := by
  induction m generalizing E n with
  | zero =>
    exact .zero (slim_low h c.continuous cc t)
      (.of_forall fun _ => (continuous_const.smul
        (c.continuous.comp (continuous_id.div_const _))).continuousAt)
      (.of_forall fun _ => continuousAt_const)
  | succ m ih =>
    obtain _|n := n
    · omega
    rw [Nat.cast_succ]
    refine .succ_of_hasFDerivAt (slim_low (by omega) c.continuous cc t) ?_
      (.of_forall fun _ => hasFDerivAt_const ..)
      (ih (Nat.lt_of_succ_lt_succ h) (c.fderiv_right le_rfl) (cc.fderiv ..))
    exact (tendsto_fst.eventually self_mem_nhdsWithin).mono fun _ p =>
      slim_deriv (c.differentiable (by decide)) (ne_of_gt p) _

end

lemma form_tends (h : m < n) (t : ℝ) : TendsCAt m (𝓝[>] 0) (form n) 0 t := by
  refine (slim_tends h (bump.contDiff.mul (cd_mono (n := n)))
    bump.hasCompactSupport.mul_right t).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with z hz
  have p : 0 < z.1 := hz
  simp only [form, mono, slim, smul_eq_mul, div_pow]
  field_simp

lemma iter_tends (h : m + j < n) (t : ℝ) :
    TendsCAt m (𝓝[>] 0) (fun ε => iteratedDeriv j (form n ε)) 0 t := by
  induction j generalizing m with
  | zero => simpa using form_tends (n := n) (m := m) h t
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    have ht := (ih (m := m+1) (by omega)).fderiv_right (m := m) (by simp)
    exact (ht.clm_apply (tendsCAt_fixed (c := 1))).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => by simp)

lemma pulse_tends (h : m < j) (hj : j ≤ N) (t : ℝ) :
    TendsCAt m (𝓝[>] 0) (fun ε => pulse r j (N, ε)) 0 t :=
  iter_tends (n := r+N) (j := N-j) (by omega) t
/-- A single packet term. -/
def term (r : ℕ) (φ : V n → ℝ) (j : ℕ) (w : V n → E) (i : Step) (x : V n) :=
  pulse r j i (φ x) • w x

variable {φ ψ : V n → ℝ} {a b : ℕ → V n → E} {u v : Step → V n → E} {x : V n}

lemma through_zero (i : Step) :
    through r φ a 0 i = term r φ 0 (a 0) i := by
  funext y
  rw [through, Finset.sum_range_one]; rfl

lemma through_succ (i : Step) :
    through r φ a (j+1) i = through r φ a j i + term r φ (j+1) (a (j+1)) i := by
  funext y
  rw [through, Finset.sum_range_succ]; rfl

lemma term_tends {w : V n → E}
    (h : m < j) (hj : j ≤ N)
    (c : ContDiffAt ℝ m φ x) (d : ContDiffAt ℝ m w x) :
    TendsCAt m (𝓝[>] 0) (fun ε => term r φ j w (N, ε)) 0 x :=
  ((c.tendsCAt.andThen (pulse_tends h hj _)).smul d.tendsCAt).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => zero_smul ..)

lemma term_fades {w : V n → E}
    (c : ContDiffAt ℝ m φ x) (d : ContDiffAt ℝ m w x) :
    Faint m pulseFilter (term r φ (m+1) w) x := by
  refine faint_curry_zero ?_
  have c' := c.eventually (by simp)
  have d' := d.eventually (by simp)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (m+1)),
    tendsto_snd.eventually c', tendsto_snd.eventually d'] with z hz cz dz
  exact term_tends (by omega) hz cz dz

lemma through_tends (h : m ≤ j) (hj : j ≤ N)
    (c : ContDiffAt ℝ m φ x) (d : ∀ j, ContDiffAt ℝ m (a j) x) :
    TendsCAt m (𝓝[>] 0) (fun ε =>
      through r φ a j (N, ε) - through r φ a m (N, ε)) 0 x := by
  induction j, h using Nat.le_induction with
  | base =>
    simp only [sub_self]
    exact contDiffAt_const.tendsCAt
  | succ j h ih =>
    refine ((ih (by omega)).add
      (term_tends (r := r) (by omega) hj c (d (j+1)))).congr ?_
        (.of_forall fun _ => zero_add _)
    exact .of_forall fun z => by rw [through_succ, add_sub_right_comm]; rfl

variable {D : ℕ}

lemma cast_le {m n : ℕ} (h : m ≤ n) : (m : ℕ∞ω) ≤ n := by exact_mod_cast h

lemma renders (c : ContDiff ℝ D φ) (d : ∀ j, ContDiff ℝ D (a j)) :
    (∀ i, ContDiff ℝ D (render r φ a i)) ∧
      ∀ x, PaintAt D r φ a (render r φ a) x := by
  constructor
  · intro i
    unfold render through
    refine ContDiff.sum (fun j _ => ?_)
    exact ((cd_pulse.of_le le_inf).comp c).smul (d j)
  intro x
  refine ⟨c.contDiffAt, fun j => (d j).contDiffAt, fun m le => faint_curry_zero ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop m)] with z hz
  exact through_tends hz le_rfl (c.contDiffAt.of_le (cast_le le))
    (fun j => (d j).contDiffAt.of_le (cast_le le))

/-! ### Germ operations -/

section

variable (h : PaintAt D r φ a u x)
include h

lemma congr (e : ψ =ᶠ[𝓝 x] φ) (eq : ∀ j, b j =ᶠ[𝓝 x] a j)
    (f : Faint D pulseFilter (v-u) x) :
    PaintAt D r ψ b v x := by
  refine ⟨h.cd.congr_of_eventuallyEq e, fun j => (h.amp j).congr_of_eventuallyEq (eq j),
    fun m le => ((f.of_le le).add (h.through m le)).congr ?_⟩
  have t : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range (m+1), b j y = a j y :=
    (eventually_all_finset ..).mpr fun j _ => eq j
  filter_upwards [tendsto_snd.eventually e, tendsto_snd.eventually t] with z ez tz
  have zt : through r ψ b m z.1 z.2 = through r φ a m z.1 z.2 :=
    Finset.sum_congr rfl fun j hj => by rw [ez, tz j hj]
  simp only [Pi.add_apply, Pi.sub_apply, zt, sub_add_sub_cancel]

lemma add (h' : PaintAt D r φ b v x) : PaintAt D r φ (a+b) (u+v) x := by
  refine ⟨h.cd, fun j => (h.amp j).add (h'.amp j),
    fun m le => ((h.through m le).add (h'.through m le)).congr ?_⟩
  refine .of_forall fun z => ?_
  simp only [Pi.add_apply, Pi.sub_apply, through, smul_add, Finset.sum_add_distrib]
  abel

lemma sub (h' : PaintAt D r φ b v x) : PaintAt D r φ (a-b) (u-v) x := by
  refine ⟨h.cd, fun j => (h.amp j).sub (h'.amp j),
    fun m le => ((h.through m le).sub (h'.through m le)).congr ?_⟩
  refine .of_forall fun z => ?_
  simp only [Pi.sub_apply, through, smul_sub, Finset.sum_sub_distrib]
  abel

lemma prod {b : ℕ → V n → F} {v} (h' : PaintAt D r φ b v x) :
    PaintAt D r φ (fun j y => (a j y, b j y)) (fun i y => (u i y, v i y)) x := by
  refine ⟨h.cd, fun j => (h.amp j).prodMk (h'.amp j),
    fun m le => ((h.through m le).prodMk (h'.through m le)).congr ?_⟩
  refine .of_forall fun z => Prod.ext ?_ ?_ <;>
    simp [through, Prod.fst_sum, Prod.snd_sum]

lemma faint (z : ∀ j, j ≤ D → a j =ᶠ[𝓝 x] 0) : Faint D pulseFilter u x := by
  refine (h.through D le_rfl).congr ?_
  have t : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range (D+1), a j y = 0 :=
    (eventually_all_finset ..).mpr fun j l => z j (Nat.lt_succ_iff.mp (Finset.mem_range.mp l))
  filter_upwards [tendsto_snd.eventually t] with p tp
  have e : through r φ a D p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun j l => by rw [tp j l, smul_zero]
  simp only [Pi.sub_apply, e, sub_zero]

lemma away (ne : φ x ≠ 0) : Faint D pulseFilter u x := by
  refine (h.through D le_rfl).congr ?_
  have t : ∀ᶠ z in pulseFilter ×ˢ 𝓝 x, bump.rOut * z.1.2 < |φ z.2| :=
    (tendsto_const_nhds.mul ((width.mono_right nhdsWithin_le_nhds).comp tendsto_fst)).eventually_lt
      ((h.cd.continuousAt.tendsto.comp tendsto_snd).abs) (by simpa using abs_pos.mpr ne)
  filter_upwards [t, (width.comp tendsto_fst).eventually self_mem_nhdsWithin] with z far pos
  simp [through, pulse_off pos far]

end

lemma comp {f : V m → V n} {y} (h : PaintAt D r φ a u (f y)) (c : ContDiffAt ℝ D f y) :
    PaintAt D r (φ ∘ f) (fun j => a j ∘ f) (fun i => u i ∘ f) y :=
  ⟨h.cd.comp y c, fun j => (h.amp j).comp y c,
    fun j le => (h.through j le).comp (c.of_le (cast_le le))⟩

lemma cd_map {L : V n → E → F} (l : FiberLinearAt D L x)
    {w : V n → E} (c : ContDiffAt ℝ D w x) :
    ContDiffAt ℝ D (fun y => L y (w y)) x :=
  (l.cd (w x)).comp (f := fun y => (y, w y)) x (contDiffAt_id.prodMk c)

lemma fades_map {L : V n → E → F} (l : FiberLinearAt D L x)
    (le : m ≤ D) (f : Faint m pulseFilter u x) : Faint m pulseFilter (fun i y => L y (u i y)) x :=
  f.post ((l.cd _).of_le (cast_le le)) (l.linear.mono fun _ t => t.map_zero)

lemma post {L : V n → E → F} (h : PaintAt D r φ a u x) (l : FiberLinearAt D L x) :
    PaintAt D r φ (fun j y => L y (a j y)) (fun i y => L y (u i y)) x := by
  refine ⟨h.cd, fun j => cd_map l (h.amp j),
    fun m le => (fades_map l le (h.through m le)).congr ?_⟩
  filter_upwards [tendsto_snd.eventually l.linear] with z t
  simp only [Pi.sub_apply, through, t.map_sub]
  congr 1
  change t.mk' _ (∑ j ∈ _, _) = _
  simp [map_sum]

/-! ### Differentiation rule -/

section

variable {w w' : V n → E} {L : Rule n E F}

lemma cd_op (l : FiberLinearAt D L x) (c : ContDiffAt ℝ (D+1:ℕ) w x) :
    ContDiffAt ℝ D (op L w) x :=
  cd_map l ((c.of_le (by simp)).prodMk (contDiffAt_pi.mpr fun i => c.pd i (by simp)))

lemma cd_top (l : FiberLinearAt D L x) (c : ContDiffAt ℝ (D+1:ℕ) w x)
    (p : ContDiffAt ℝ (D+1:ℕ) φ x) : ContDiffAt ℝ D (topPart L φ w) x :=
  cd_map l (contDiffAt_const.prodMk (contDiffAt_pi.mpr fun i =>
    (p.pd i (by simp)).smul (c.of_le (by simp))))

lemma fades_op (l : FiberLinearAt D L x) (le : m ≤ D)
    (f : Faint (m+1) pulseFilter u x) :
    Faint m pulseFilter (fun i => op L (u i)) x := by
  let g (_ : V n) (d : V n →L[ℝ] E) (i) := d (Pi.single i 1)
  have c : ContDiffAt ℝ m (Function.uncurry g) (x, 0) :=
    contDiffAt_pi.mpr fun i => contDiffAt_snd.clm_apply contDiffAt_const
  exact fades_map l le ((f.of_le (show m ≤ m+1 from Nat.le_succ m)).prodMk
    (f.fderiv.post c (.of_forall fun _ => rfl)))

lemma op_add (l : IsLinearMap ℝ (L x)) (d : DifferentiableAt ℝ w x)
    (e : DifferentiableAt ℝ w' x) :
    op L (w+w') x = op L w x + op L w' x := by
  rw [op, op, op, ← l.map_add]
  exact congrArg (L x) (Prod.ext rfl (funext fun _ => pd_add d e))

lemma pd_product {f : ℝ → ℝ} {s : ℝ} (hf : HasDerivAt f s (φ x))
    (p : DifferentiableAt ℝ φ x) (d : DifferentiableAt ℝ w x) (k : Fin n) :
    pd k ((f ∘ φ) • w) x =
      s • (pd k φ x • w x) + f (φ x) • pd k w x := by
  rw [pd_smul (hf.differentiableAt.comp x p) d, pd_comp hf.differentiableAt p,
    hf.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
  rw [smul_eq_mul, mul_comm _ s]
  rfl

lemma op_term {i : Step} (l : IsLinearMap ℝ (L x))
    (p : DifferentiableAt ℝ φ x) (d : DifferentiableAt ℝ w x)
    {s : ℝ} (hf : HasDerivAt (pulse r j i) s (φ x)) :
    op L (term r φ j w i) x =
      s • topPart L φ w x + term r φ j (op L w) i x := by
  conv_rhs => rw [term]
  rw [op, op, topPart, ← l.map_smul, ← l.map_smul, ← l.map_add]
  refine congrArg (L x) (Prod.ext ?_ (funext fun k => pd_product hf p d k))
  simp [term]

lemma diff_ev {w : V n → E} (c : ContDiffAt ℝ (D+1:ℕ) w x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
  ((c.of_le (m := 1) (by simp)).eventually (by decide)).mono fun _ p =>
    p.differentiableAt (by decide)

def coeff (L : Rule n E F) (φ : V n → ℝ) (a : ℕ → V n → E) (j : ℕ) :=
  op L (a j) + topPart L φ (a (j+1))

variable (h : PaintAt (D+1) r φ a u x)
include h

lemma diff_term (m : ℕ) :
    ∀ᶠ z in pulseFilter ×ˢ 𝓝 x, DifferentiableAt ℝ (term r φ m (a m) z.1) z.2 := by
  filter_upwards [tendsto_snd.eventually (diff_ev h.cd),
    tendsto_snd.eventually (diff_ev (h.amp m))] with z p d
  exact ((cd_pulse.differentiable (by decide)).differentiableAt.comp z.2 p).smul d

lemma diff_through (m : ℕ) :
    ∀ᶠ z in pulseFilter ×ˢ 𝓝 x, DifferentiableAt ℝ (through r φ a m z.1) z.2 := by
  induction m with
  | zero => simp only [through_zero]; exact diff_term h 0
  | succ m ih =>
    filter_upwards [ih, diff_term h (m+1)] with z p d
    rw [through_succ]
    exact p.add d

variable (l : FiberLinearAt D L x)
include l

lemma op_step (m : ℕ) :
    ∀ᶠ z in pulseFilter ×ˢ 𝓝 x, op L (through r φ a (m+1) z.1) z.2 =
      op L (through r φ a m z.1) z.2 +
      term r φ m (topPart L φ (a (m+1))) z.1 z.2 +
      term r φ (m+1) (op L (a (m+1))) z.1 z.2 := by
  filter_upwards [tendsto_snd.eventually l.linear,
    tendsto_snd.eventually (diff_ev h.cd), tendsto_snd.eventually (diff_ev (h.amp (m+1))),
    tendsto_fst.eventually (high (m+1)), diff_through h m, diff_term h (m+1)] with z lin p d ge t u
  rw [through_succ, op_add lin t u, op_term lin p d (pd_pulse ge _), add_assoc]
  rfl

lemma transfer (z₀ : topPart L φ (a 0) =ᶠ[𝓝 x] 0) (m : ℕ) :
    ∀ᶠ z in pulseFilter ×ˢ 𝓝 x,
      op L (through r φ a m z.1) z.2 +
      term r φ m (topPart L φ (a (m+1))) z.1 z.2 =
        through r φ (coeff L φ a) m z.1 z.2 := by
  induction m with
  | zero =>
    filter_upwards [tendsto_snd.eventually l.linear,
      tendsto_snd.eventually (diff_ev h.cd), tendsto_snd.eventually (diff_ev (h.amp 0)),
      tendsto_snd.eventually z₀] with z lin p d zero
    rw [through_zero, through_zero, op_term lin p d (cd_pulse.differentiable
      (by decide) _).hasDerivAt, zero, Pi.zero_apply, smul_zero, zero_add]
    simp [term, coeff, smul_add]
  | succ m ih =>
    filter_upwards [ih, op_step h l m] with z eq step
    rw [step, eq, through_succ, Pi.add_apply, add_assoc]
    simp [term, coeff, smul_add]

lemma operate (z₀ : topPart L φ (a 0) =ᶠ[𝓝 x] 0) :
    PaintAt D r φ (coeff L φ a) (fun i => op L (u i)) x := by
  refine ⟨h.cd.of_le (by simp),
    fun j => (cd_op l (h.amp j)).add (cd_top l (h.amp _) h.cd), fun m le => ?_⟩
  have f := h.through (m+1) (by omega)
  refine ((fades_op l le f).add
    (term_fades (r := r) (h.cd.of_le (cast_le (Nat.le_succ_of_le le)))
      ((cd_op l (h.amp (m+1))).of_le (cast_le le)))).congr ?_
  filter_upwards [tendsto_snd.eventually l.linear, op_step h l m, transfer h l z₀ m,
    diff_through h (m+1),
    f.atPoint.eventually_contDiffAt le_rfl (by simp)] with z lin step eq dt de
  have e := op_add lin (de.differentiableAt (by simp)) dt
  rw [Pi.sub_apply, sub_add_cancel, step, eq] at e
  simp only [Pi.add_apply, Pi.sub_apply, e]
  abel

end

/-! ### Reading leading terms -/

variable {k : ℕ}

def pureTerm (r : ℕ) (φ : V n → ℝ) (w : V n → E) :=
  (mono r ∘ φ) • w

section

variable {w : V n → E}

lemma cd_pure (c : ContDiffAt ℝ D φ x) (d : ContDiffAt ℝ D w x) :
    ContDiffAt ℝ D (pureTerm r φ w) x :=
  ((cd_mono.contDiffAt.of_le le_inf).comp x c).smul d

lemma pure_lead (c : ContDiffAt ℝ k φ x) (d : ContDiffAt ℝ k w x) (z : φ x = 0)
    (l : Fin k → Fin n) (le : k ≤ r) :
    pds (List.ofFn l) (pureTerm r φ w) x =
      if k = r then (∏ i, pd (l i) φ x) • w x else 0 := by
  induction k generalizing r w with
  | zero =>
    cases r <;> simp [pureTerm, mono, z]
  | succ k ih =>
    obtain _|r := r
    · omega
    let i := l (Fin.last k)
    have e : pd i (pureTerm (r+1) φ w) =ᶠ[𝓝 x]
        pureTerm r φ (pd i φ • w) + pureTerm (r+1) φ (pd i w) := by
      filter_upwards [diff_ev c, diff_ev d] with y cy dy
      exact pd_product (der_mono ..) cy dy i
    have c₀ : ContDiffAt ℝ k φ x := c.of_le (by simp)
    have c₁ := (c.pd (m := k) i (by simp)).smul (d.of_le (by simp))
    have c₂ := d.pd (m := k) i (by simp)
    rw [List.ofFn_succ_last, pds_append, pds_cons, pds_nil,
      e.pds_eq,
      pds_add ((cd_pure c₀ c₁).of_le (by simp)) ((cd_pure c₀ c₂).of_le (by simp)),
      ih c₀ c₁ _ (by omega), ih c₀ c₂ _ (by omega)]
    rw [ite_eq_right (show k ≠ r+1 by omega), add_zero, Fin.prod_univ_castSucc]
    simp [smul_smul, i]
end

section

variable (h : PaintAt k r φ a u x)
include h

lemma cd_through (m : ℕ) (i : Step) : ContDiffAt ℝ k (through r φ a m i) x := by
  unfold through
  refine ContDiffAt.sum (fun j _ => ?_)
  exact ((cd_pulse.contDiffAt.of_le le_inf).comp x h.cd).smul (h.amp j)

lemma term_germ (z : φ x = 0) {i : Step} (le : m ≤ i.1) :
    term r φ m (a m) i =ᶠ[𝓝 x] pureTerm (r+m) φ (a m) := by
  filter_upwards [h.cd.continuousAt.eventually
    (z.symm ▸ pulse_core (r := r) le)] with y e
  exact congrArg (fun t : ℝ => t • a m y) e

lemma through_lead (z : φ x = 0) (l : Fin k → Fin n) (m : ℕ) :
    ∃ v, (∀ᶠ i in pulseFilter, pds (List.ofFn l) (through r φ a m i) x = v) ∧
      (k ≤ r → v = if k = r then (∏ i, pd (l i) φ x) • a 0 x else 0) := by
  induction m with
  | zero =>
    refine ⟨_, .of_forall (fun i => ?_), pure_lead h.cd (h.amp _) z l⟩
    rw [through_zero, (term_germ h z (Nat.zero_le _)).pds_eq, add_zero]
  | succ m ih =>
    obtain ⟨v, ev, spec⟩ := ih
    refine ⟨v + pds (List.ofFn l) (pureTerm (r+(m+1)) φ (a (m+1))) x, ?_, fun le => ?_⟩
    · filter_upwards [ev, high (m+1)] with i e hi
      rw [through_succ, ((EventuallyEq.refl ..).add (term_germ h z hi)).pds_eq,
        pds_add ((cd_through h _ _).of_le (by simp)) ((cd_pure h.cd (h.amp _)).of_le (by simp)), e]
    · rw [pure_lead h.cd (h.amp _) z l (by omega),
        ite_eq_right (show k ≠ r+(m+1) by omega), add_zero, spec le]

end

lemma pds_fading (l : Fin k → Fin n) (f : Faint k pulseFilter u x) :
    Tendsto (fun i => pds (List.ofFn l) (u i) x) pulseFilter (𝓝 0) := by
  induction k generalizing u with
  | zero =>
    simp only [List.ofFn_zero, pds_nil]
    exact f.atPoint.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  | succ k ih =>
    simp only [List.ofFn_succ_last, pds_append, pds_cons, pds_nil]
    refine ih _ ?_
    let g (_ : V n) (d : V n →L[ℝ] E) := d (Pi.single (l (Fin.last k)) 1)
    have c : ContDiffAt ℝ k (Function.uncurry g) (x, 0) :=
      contDiffAt_snd.clm_apply contDiffAt_const
    exact f.fderiv.post c (.of_forall fun _ => rfl)

lemma leading (h : PaintAt D r φ a u x) (z : φ x = 0) (l : Fin k → Fin n) (le : k ≤ D) :
    ∃ v, Tendsto (fun i => pds (List.ofFn l) (u i) x) pulseFilter (𝓝 v) ∧
      (k < r → v = 0) ∧
      (k = r → v = (∏ i, pd (l i) φ x) • a 0 x) := by
  have h := h.of_le le
  obtain ⟨v, e, spec⟩ := through_lead h z l k
  refine ⟨v, ?_, fun lt => (spec lt.le).trans (ite_eq_right lt.ne),
    fun eq => (spec eq.le).trans (ite_eq_left eq)⟩
  have f := h.through k le_rfl
  rw [← zero_add v]
  refine ((pds_fading l f).add_const v).congr' ?_
  filter_upwards [e, (tendsto_id.prodMk tendsto_const_nhds).eventually
    (f.atPoint.eventually_contDiffAt le_rfl (by simp))] with i eq c
  simp only [id_eq] at c
  rw [← eq, ← pds_add (l := List.ofFn l) (c.of_le (by simp)) ((cd_through h _ _).of_le (by simp))]
  simp

end Paint

public theorem paintAPI : PaintAPI where
  renders _ := Paint.renders
  congr := Paint.congr
  post := Paint.post
  comp := Paint.comp
  add := Paint.add
  sub := Paint.sub
  prod h h' := Paint.prod h h'
  away := Paint.away
  faint := Paint.faint
  operate := Paint.operate
  leading h z := Paint.leading h z

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.paintAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
