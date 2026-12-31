module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BoundedJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Ambient finite-order field space and shaving a small jet

Truncate to a neighborhood of all points where the full jet is small,
preserving periods and paying a small norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
open scoped FastInstances FastInstances.Normed
open Filter Topology MeasureTheory
open scoped Convolution ContDiff
noncomputable section

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma propagate {n : ℕ} {f : E → F} {B : ℝ}
    (hf : ContDiff ℝ n f) (ht : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B)
    {x : E} (hx : jnorm n f x ≤ B) :
    ∀ y ∈ Metric.closedBall x (1/2), jnorm n f y ≤ 2 * B := by
  have bn : 0 ≤ B := (norm_nonneg _).trans (ht x)
  induction n generalizing F with
  | zero =>
    intro y _
    exact (jnorm_le_iff.mpr (fun i hi => Nat.eq_zero_of_le_zero hi ▸ ht y)).trans (by linarith)
  | succ n ih =>
    rw [jnorm_succ', max_le_iff] at hx
    have hd := ih (hf.fderiv_right (by simp)) (fun y => by simpa only [norm_iteratedFDeriv_fderiv] using ht y) hx.2
    intro y hy
    rw [jnorm_succ']
    refine max_le ?_ (hd y hy)
    have h := (convex_closedBall x (1/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z)
      (fun z hz => (norm_le_jnorm ..).trans (hd z hz))
      (Metric.mem_closedBall_self (by norm_num)) hy
    have h' : ‖y - x‖ ≤ 1/2 := by simpa only [← dist_eq_norm]
    have b := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*B)
    linarith [norm_sub_norm_le (f y) (f x)]

variable [FiniteDimensional ℝ E]

private lemma conv_bdd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (n : ℕ) (L : F →L[ℝ] ℝ →L[ℝ] G)
    {φ : E → F} (hc : HasCompactSupport φ) (hd : ContDiff ℝ n φ) :
    ∃ C, ∀ g : E → ℝ, LocallyIntegrable g μ → (∀ x, ‖g x‖ ≤ 1) →
      ∀ x, jnorm n (φ ⋆[L, μ] g) x ≤ C := by
  induction n generalizing F G with
  | zero =>
    refine ⟨∫ y, ‖L‖ * ‖φ y‖ ∂μ, fun g _ h x => ?_⟩
    rw [jnorm_zero]
    refine norm_integral_le_of_norm_le
      ((hd.continuous.integrable_of_hasCompactSupport hc).norm.const_mul _) (.of_forall fun y => ?_)
    exact (L.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity) (h _))
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih L hc (hd.of_le (by simp))
    obtain ⟨D,hD⟩ := ih (L.precompL E) (hc.fderiv ℝ) (hd.fderiv_right (by simp))
    refine ⟨max C D, fun g hg h x => ?_⟩
    rw [jnorm_succ', show fderiv ℝ (φ ⋆[L, μ] g) = _ from funext fun y =>
      (hc.hasFDerivAt_convolution_left L (hd.of_le (by simp)) hg y).fderiv]
    exact max_le_max ((norm_le_jnorm ..).trans (hC g hg h x)) (hD g hg h x)

private lemma mask (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) :
    ∃ C, ∀ s : Set E, ∃ u : E → ℝ, ContDiff ℝ n u ∧ (∀ x, jnorm n u x ≤ C) ∧
      (∀ x ∈ s, u =ᶠ[𝓝 x] 1) ∧
      (∀ x, u =ᶠ[𝓝 x] 0 ∨ ∃ y ∈ s, dist x y ≤ 1/2) ∧
      (∀ a : E, (∀ x, x+a ∈ s ↔ x ∈ s) → ∀ x, u (x+a) = u x) := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0 : E) := ⟨1/32,1/16,by norm_num,by norm_num⟩
  have hc : HasCompactSupport (b.normed μ) := b.hasCompactSupport_normed
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨C,hC⟩ := conv_bdd μ n L hc b.contDiff_normed
  refine ⟨C, fun s => ?_⟩
  let t := Metric.thickening (1/4) s
  let g : E → ℝ := t.indicator fun _ => 1
  have hg : LocallyIntegrable g μ := (locallyIntegrable_const _).indicator
    Metric.isOpen_thickening.measurableSet
  have key (x : E) (c : ℝ) (h : ∀ y, dist y x < 1/4 → g y = c) :
      (b.normed μ ⋆[L, μ] g) =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1/8)] with y hy
    rw [Metric.mem_ball] at hy
    refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (b.integral_normed_smul μ c)
    change b.normed μ z * g (y-z) = b.normed μ z * c
    by_cases hz : b.normed μ z = 0
    · rw [hz, zero_mul, zero_mul]
    rw [← ne_eq, ← Function.mem_support, b.support_normed_eq, Metric.mem_ball] at hz
    change dist _ _ < 1/16 at hz
    rw [h]
    exact (dist_triangle _ y _).trans_lt (by simpa using (by linarith : dist z 0 + dist y x < 1/4))
  refine ⟨_, hc.contDiff_convolution_left L b.contDiff_normed hg,
    hC g hg (by intro x; unfold g; by_cases h : x ∈ t <;> simp [h]), ?_, ?_, ?_⟩
  · exact fun x hx => key x 1 fun y hy => Set.indicator_of_mem
      (Metric.mem_thickening_iff.mpr ⟨x, hx, hy⟩) _
  · intro x
    refine or_iff_not_imp_right.mpr fun h => key x 0 fun y hy => Set.indicator_of_notMem (fun hy' => ?_) _
    obtain ⟨z,hz,hz'⟩ := Metric.mem_thickening_iff.mp hy'
    exact h ⟨z,hz,by linarith [dist_comm x y, dist_triangle x y z]⟩
  · intro a ha x
    have gg (y : E) : g (y+a) = g y := by
      unfold g t Set.indicator
      simp only [Metric.mem_thickening_iff]
      rw [← (Equiv.addRight a).exists_congr_right]
      simp [ha]
    simp only [convolution_def, add_sub_right_comm x a, gg]

private lemma shave0 (n : ℕ) :
    ∃ C, ∀ {B : ℝ} {f : E → F}, ContDiff ℝ n f →
      (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B) →
      ∃ u : E → ℝ, ContDiff ℝ n u ∧ (∀ x, jnorm n (u • f) x ≤ C * B) ∧
        (∀ x, jnorm n f x ≤ B → u =ᶠ[𝓝 x] 1) ∧
        ∀ a, (∀ x, f (x+a) = f x) → ∀ x, u (x+a) = u x := by
  obtain ⟨C,hC⟩ := mask E n
  refine ⟨2^n*C*2, fun {B f} hd ht => ?_⟩
  obtain ⟨u,du,cu,hu,su,pu⟩ := hC {x | jnorm n f x ≤ B}
  have cb : 0 ≤ C := (jnorm_nonneg ..).trans (cu 0)
  have bb : 0 ≤ B := (norm_nonneg _).trans (ht 0)
  refine ⟨u,du,fun x => ?_,hu,fun a ha => pu a fun x => ?_⟩
  · rcases su x with h|⟨y,hy,d⟩
    · rw [jnorm_congr (f := u • f) (h.smul (EventuallyEq.refl _ f))]
      refine jnorm_le_iff.mpr fun i _ => ?_
      simpa using (show 0 ≤ 2^n*C*2*B by positivity)
    refine (jnorm_smul du.contDiffAt hd.contDiffAt).trans ?_
    rw [mul_assoc _ 2 B]
    exact mul_le_mul (by gcongr; exact cu x) (propagate hd ht hy x d)
      (jnorm_nonneg ..) (by positivity)
  · simp only [Set.mem_ofPred_eq,jnorm_le_iff,← iteratedFDeriv_comp_add_right,ha]

/-- Shave a neighborhood of the small M-jet locus. -/
private lemma shave (n : ℕ) :
    ∃ C, ∀ {B r : ℝ} {f : E → F}, 0 < r → r ≤ 1 → ContDiff ℝ (n+1) f →
      (∀ x, jnorm (n+1) f x ≤ B) →
      ∃ u : E → ℝ, ContDiff ℝ n u ∧ (∀ x, jnorm n (u • f) x ≤ C * (r * B)) ∧
        (∀ x, jnorm n f x ≤ r^(n+1) * B → u =ᶠ[𝓝 x] 1) ∧
        ∀ a, (∀ x, f (x+a) = f x) → ∀ x, u (x+a) = u x := by
  obtain ⟨C,hC⟩ := shave0 (E := E) (F := F) (n+1)
  refine ⟨C, fun {B r f} rp hr hd ht => ?_⟩
  let g := fun x => f (r • x)
  have dd : ContDiff ℝ (n.succ:ℕ) f := by simpa
  have dg : ContDiff ℝ (n.succ:ℕ) g := dd.comp (contDiff_const.smul contDiff_id)
  have tg x : ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ r^(n+1) * B := by
    unfold g
    rw [iteratedFDeriv_comp_const_smul _ dd,norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (jnorm_le_iff.mp (ht _) _ le_rfl) (by positivity)
  obtain ⟨u,du,cu,hu,pu⟩ := hC dg tg
  let v := fun x => u (r⁻¹ • x)
  refine ⟨v, (du.of_le (by simp)).comp (contDiff_const.smul contDiff_id),
    fun x => jnorm_le_iff.mpr fun i hi => ?_, fun x hx => ?_, fun a ha x => ?_⟩
  · have eq : v • f = fun x => (u • g) (r⁻¹ • x) := funext fun x => by
      simp [v,g,smul_inv_smul₀ rp.ne']
    have d : ContDiff ℝ i (u • g) := (du.smul dg).of_le (Nat.cast_le.mpr (by omega))
    rw [eq, iteratedFDeriv_comp_const_smul _ d, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (pow_le_pow_right₀ ((one_le_inv₀ rp).mpr hr) hi)
      (jnorm_le_iff.mp (cu _) _ (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ, inv_pow]
    field_simp
  · refine (hu _ ?_).comp_tendsto (tendsto_const_nhds.smul tendsto_id)
    rw [jnorm_succ]
    refine max_le ((jnorm_le_iff.mpr fun i hi => ?_).trans hx) (tg _)
    unfold g
    rw [iteratedFDeriv_comp_const_smul _ (dd.of_le (Nat.cast_le.mpr (by omega)))]
    dsimp
    rw [smul_inv_smul₀ rp.ne', norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ rp.le hr)).trans
      (jnorm_le_iff.mp le_rfl i hi)
  · unfold v
    rw [smul_add]
    exact pu _ (fun y => by simp only [g,smul_add,smul_inv_smul₀ rp.ne',ha]) _

end

open scoped Matrix.Norms.Elementwise
open Bichar Ultra

variable (P : ℝ) (M : ℕ)

public structure Shape (g : Met) : Prop where
  symm : ∀ x, (g x).IsSymm
  period : shift P g = g

public abbrev Ten := Mat 4 4
private abbrev G0 (M : ℕ) := BoundedJets M (V 4) Ten
private noncomputable def shapes : Submodule ℝ Met where
  carrier := {f | Shape P f}
  zero_mem' := ⟨fun _ => rfl, rfl⟩
  add_mem' := by
    rintro f g ⟨h,e⟩ ⟨h',e'⟩
    exact ⟨fun x => (h x).add (h' x),
      show shift P f + shift P g = f + g by rw [e,e']⟩
  smul_mem' := by
    rintro c f ⟨h,e⟩
    exact ⟨fun x => (h x).smul c,
      show c • shift P f = c • f by rw [e]⟩

private def space : Submodule ℝ (G0 M) :=
  (shapes P).comap BoundedJets.valₗ

private lemma closed_space : IsClosed (space P M : Set (G0 M)) := by
  have eq : (space P M : Set (G0 M)) =
      {f | (∀ x, (f.val x).transpose = f.val x) ∧ ∀ x, shift P f.val x = f.val x} := by
    ext f
    change Shape P (BoundedJets.valₗ f) ↔ _
    rw [BoundedJets.valₗ_apply]
    exact ⟨fun h => ⟨h.symm, congrFun h.period⟩, fun h => ⟨h.1, funext h.2⟩⟩
  have c (x : V 4) : Continuous (fun f : G0 M => f.val x) := by
    simp only [← BoundedJets.eval_apply]
    exact (BoundedJets.eval x).continuous
  rw [eq, Set.ofPred_and]
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_eq (c x).matrix_transpose (c x)).inter
    (isClosed_iInter fun x => isClosed_eq (c _) (c x))

public section
open scoped Ultra.Grow

/-- Periodic symmetric fields of bounded jets through order M. -/
def Tensor : Type := space P M

namespace Tensor

@[instance_reducible]
def group : NormedAddCommGroup (Tensor P M) :=
  inferInstanceAs (NormedAddCommGroup (space P M))

instance : NormedAddCommGroup (Tensor P M) := group P M

@[instance_reducible]
def module : NormedSpace ℝ (Tensor P M) :=
  inferInstanceAs (NormedSpace ℝ (space P M))

instance : NormedSpace ℝ (Tensor P M) := module P M

instance : CompleteSpace (Tensor P M) := (closed_space P M).completeSpace_coe

variable {P M}

def forget : Tensor P M →L[ℝ] BoundedJets M (V 4) Ten :=
  (space P M).subtypeL

def metₗ : Tensor P M →ₗ[ℝ] Met :=
  BoundedJets.valₗ.comp forget.toLinearMap

def met (f : Tensor P M) : Met :=
  (forget f).val

lemma val_forget (f : Tensor P M) : (forget f).val = f.met := Eq.refl _

@[ext] lemma ext {f g : Tensor P M} (h : f.met = g.met) : f = g :=
  show (f : space P M) = g from Subtype.ext (BoundedJets.ext h)

@[simp] lemma metₗ_apply (f : Tensor P M) : metₗ f = f.met := BoundedJets.valₗ_apply _

lemma shape (f : Tensor P M) : Shape P f.met := by
  rw [← metₗ_apply]
  exact (show space P M from f).2

lemma cd (f : Tensor P M) : ContDiff ℝ M f.met := (forget f).cd
lemma bound (f : Tensor P M) (x : V 4) : jnorm M f.met x ≤ ‖f‖ := (forget f).bound _
lemma norm_le {f : Tensor P M} {r : ℝ} : ‖f‖ ≤ r ↔ ∀ x, jnorm M f.met x ≤ r :=
  BoundedJets.norm_le (f := forget f)

@[simp] lemma met_zero : (0 : Tensor P M).met = 0 := by rw [← metₗ_apply, map_zero]
@[simp] lemma met_add (f g : Tensor P M) : (f + g).met = f.met + g.met := by
  rw [← metₗ_apply,map_add]; simp only [metₗ_apply]
@[simp] lemma met_sub (f g : Tensor P M) : (f - g).met = f.met - g.met := by
  rw [← metₗ_apply,map_sub]; simp only [metₗ_apply]
@[simp] lemma met_smul (c : ℝ) (f : Tensor P M) : (c • f).met = c • f.met := by
  rw [← metₗ_apply,map_smul]; simp only [metₗ_apply]

variable (P M)

lemma met_cd :
    ContDiff ℝ M (fun z : Tensor P M × V 4 => z.1.met z.2) :=
  BoundedJets.cd_val.comp ((forget.contDiff.comp contDiff_fst).prodMk contDiff_snd)

end Tensor

private lemma capture_ex :
    ∃ p : Met →ₗ[ℝ] Tensor P M, p.comp Tensor.metₗ = .id :=
  Tensor.metₗ.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot.mpr fun _ _ h =>
    Tensor.ext (by simpa only [Tensor.metₗ_apply] using h)

/-- Pack a field into Tensor if possible. -/
def capture : Met →ₗ[ℝ] Tensor P M := (capture_ex P M).choose

variable {P M}

@[simp] lemma capture_met (f : Tensor P M) : capture P M f.met = f := by
  rw [← Tensor.metₗ_apply]
  exact DFunLike.congr_fun (capture_ex P M).choose_spec f

lemma Shape.capture {r : ℝ} {g : Met} (h : Shape P g) (d : ContDiff ℝ M g)
    (b : ∀ x, jnorm M g x ≤ r) :
    (capture P M g).met = g ∧ ‖capture P M g‖ ≤ r := by
  have eq := BoundedJets.val_pack d b
  have hs : Shape P (BoundedJets.valₗ (BoundedJets.pack M g)) := by
    rw [BoundedJets.valₗ_apply, eq]; exact h
  let f : Tensor P M := (⟨_, hs⟩ : space P M)
  have e : f.met = g := eq
  rw [← e, capture_met]
  exact ⟨rfl,Tensor.norm_le.mpr (by rw [e]; exact b)⟩

structure Tame (P : ℝ) (M : ℕ) (f : Hy Met) : Prop where
  shape : Ev (Shape P f)
  cd : Ev (ContDiff ℝ M f)
  bound : ∀ x : Hy (V 4), jnorm M f x ≲[poly] 1

/-- Jets tiny on S. -/
@[expose]
def Faint (M : ℕ) (S : Set (V 4)) (f : Hy Met) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ S) → jnorm M f x ≺[poly] 1

variable {f : Hy Met}

lemma Tame.uniform (h : Tame P M f) :
    ∃ B : Hy ℝ, B ≲[poly] 1 ∧ Ev (1 ≤ B ∧ ∀ x, jnorm M f x ≤ B) := by
  obtain ⟨b,hb,_,q⟩ := poly.uniform (fun _ => True) (jnorm M f) (fun _ => 1) (fun x _ => h.bound x)
  simp only [abs_one,mul_one,true_implies] at q
  refine ⟨max 1 b, poly.bound_one.mpr (poly.max_ok (poly.const _) hb), ?_⟩
  filter_upwards [q] with _ q using
    ⟨le_max_left _ _, fun x => (le_abs_self _).trans ((q x).trans (le_max_right ..))⟩

lemma Faint.uniform {S : Set (V 4)} (h : Faint M S f) :
    ∃ r : Hy ℝ, r ≺[poly] 1 ∧ Ev (0 < r ∧ r ≤ 1 ∧ ∀ x ∈ S, jnorm M f x ≤ r ^ (M+1)) := by
  obtain ⟨c,hc,p,q⟩ := poly.uniform_little (· ∈ S) (jnorm M f) (fun _ => 1)
    (fun x hx => (h x hx).little)
  let r : Hy ℝ := c ^ (M.succ:ℝ)⁻¹
  have eq : Ev (r ^ (M+1) = c) := by
    filter_upwards [p] with _ p using Real.rpow_inv_natCast_pow p.le M.succ_ne_zero
  have hr : r ≺[poly] 1 := by
    intro bad
    apply hc
    simpa using (bad.pow (M+1)).trans (.of_ev_eq eq)
  refine ⟨r,hr,?_⟩
  simp only [abs_one,mul_one] at q
  filter_upwards [p,q,eq,hr.strict.lt] with _ p q eq t
  rw [abs_one] at t
  exact ⟨Real.rpow_pos_of_pos p _, (le_abs_self _).trans t.le,
    fun x hx => (le_abs_self _).trans ((q x hx).trans_eq eq.symm)⟩

lemma Tame.capture (h : Tame P M f) :
    Ev ((Generic.capture P M f).met = f) ∧ Modest (Generic.capture P M f) := by
  obtain ⟨b,hb,q⟩ := h.uniform
  constructor
  · filter_upwards [q,h.shape,h.cd] with _ q hs hd using (hs.capture hd q.2).1
  · refine .of_bound hb ?_
    filter_upwards [q,h.shape,h.cd] with _ q hs hd using (hs.capture hd q.2).2

lemma Tame.of_le (h : Tame P M f) {m} (le : m ≤ M) : Tame P m f :=
  ⟨h.shape,h.cd.mono fun d => d.of_le (Nat.cast_le.mpr le), fun x =>
    Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono le))) (h.bound x)⟩

lemma Tame.quiet {S : Set (V 4)} (h : Tame P (M+1) f) (hs : Faint M S f) :
    ∃ w : Hy (Tensor P M), Close w (Generic.capture P M f) ∧ Ev (∀ x ∈ S, w.met =ᶠ[𝓝 x] 0) := by
  obtain ⟨b,hb,q⟩ := h.uniform
  obtain ⟨r,hr,t⟩ := hs.uniform
  obtain ⟨c,hc⟩ := shave (E := V 4) (F := Ten) M
  suffices a : Ev (∃ w : Tensor P M, ‖w - Generic.capture P M f‖ ≤ c*(r*b) ∧
      ∀ x ∈ S, w.met =ᶠ[𝓝 x] 0) by
    obtain ⟨w,d⟩ := ev_exists.mp a
    obtain ⟨d1,d2⟩ := eventually_and.mp d
    exact ⟨w,.of_bound (by ugrow [hr,hb]) d1,d2⟩
  filter_upwards [h.shape,h.cd,q,t,(h.of_le (Nat.le_succ M)).capture.1]
    with _ shape cd q t eq
  obtain ⟨u,du,bu,hu,pu⟩ := hc t.1 t.2.1 (by simpa using cd) q.2
  have su : Shape P (u • f) := by
    refine ⟨fun x => (shape.symm x).smul (u x),funext fun x => ?_⟩
    change u (x + tx P 0) • f (x + tx P 0) = u x • f x
    have per := congrFun shape.period
    unfold shift at per
    rw [pu _ per, per]
  obtain ⟨e,d⟩ := su.capture (du.smul (cd.of_le (by simp))) bu
  refine ⟨Generic.capture P M f - Generic.capture P M (u • f), by simpa, fun x hx => ?_⟩
  rw [Tensor.met_sub,e,eq]
  have g := hu x ((t.2.2 x hx).trans (le_mul_of_one_le_right (pow_nonneg t.1.le _) q.1))
  filter_upwards [g] with y hy
  simp [hy]

open Finset

section Rebuild
variable {E : Type} [AddCommGroup E] [Module ℝ E] [UIdx]

@[expose]
def rebuild (a : Finset ℕ → E) [CIdx] : E :=
  csum fun t => (step^t.card) • a t

@[simp] lemma coef_rebuild (a : Finset ℕ → E) (s : Finset ℕ) :
    coef s (rebuild a) = a s := by
  simp only [coef_eq, rebuild, cdif_csum]
  exact inv_smul_smul₀ (pow_ne_zero _ step_pos.ne') _

lemma sum_coef (s : Finset ℕ) (x : Cu E) :
    ∑ t ∈ s.powerset, (step^t.card) • coef t x = vertex s x := by
  simp only [coef_eq,smul_inv_smul₀ (pow_ne_zero _ step_pos.ne'),sum_cdif]

end Rebuild

/-- A probe whose coefficients are tiny along S (and controlled everywhere). -/
structure DimField (P : ℝ) (M : ℕ) (s : Finset ℕ) (g : Met) (S : Set (V 4)) (v : HC Met) : Prop where
  root : Ev (vertex ∅ v = g)
  tame : ∀ t ⊆ s, Tame P (M+1) (coef t v)
  tiny : ∀ t ⊆ s, t.Nonempty → Faint M S (coef t v)

/-- A probe exactly fixed in a (hyper-)tube. -/
structure Tube (s : Finset ℕ) (g : Met) (S : Set (V 4)) (v : HC Met) : Prop where
  root : Ev (vertex ∅ v = g)
  agrees : Ev (OnCube s (∀ x ∈ S, v =ᶠ[𝓝 x] g))

variable {s : Finset ℕ} {g : Met} {S : Set (V 4)} {v : HC Met}

lemma Shape.coef [UIdx] {x : Cu Met} (h : OnCube s (Shape P x)) :
    Shape P (coef s x) := by
  rw [coef_eq]
  apply (shapes P).smul_mem
  exact (shapes P).sum_mem fun t ht => (shapes P).toAddSubgroup.zsmul_mem (@h ⟨t⟩ (mem_powerset.mp ht)) _

lemma coef_ext {E : Type} [AddCommGroup E] [Module ℝ E] {x y : HC E}
    (h : ∀ t ⊆ s, Ev (coef t x = coef t y)) : Ev (OnCube s (x = y)) := by
  refine ev_cube.mpr fun t ht => ?_
  have ha : Ev (∀ u ∈ t.powerset, coef u x = coef u y) :=
    (eventually_all_finset _).mpr (fun u hu => h u ((mem_powerset.mp hu).trans ht))
  filter_upwards [ha] with _ ha
  change vertex t x = vertex t y
  rw [← sum_coef,← sum_coef]
  exact sum_congr rfl fun u hu => by rw [ha u hu]

lemma coef_met [UIdx] (s : Finset ℕ) (w : Cu (Tensor P M)) :
    coef s w.met = (coef s w).met := by
  simpa only [Tensor.metₗ_apply] using coef_map s Tensor.metₗ w

lemma capture_cube (h : ∀ t ⊆ s, Tame P M (coef t v)) :
    Ev (OnCube s ((capture P M v).met = v)) ∧ Regular s (capture P M v) := by
  constructor
  · exact coef_ext fun t ht => by simp only [coef_met,coef_map]; exact (h t ht).capture.1
  · exact fun t ht => by simp only [coef_map]; exact (h t ht).capture.2

lemma Tube.of_coef (root : Ev (vertex ∅ v = g))
    (quiet : ∀ t ⊆ s, t.Nonempty → Ev (∀ x ∈ S, coef t v =ᶠ[𝓝 x] 0)) :
    Tube s g S v := by
  refine ⟨root, ev_cube.mpr fun t ht => ?_⟩
  have ha : Ev (∀ u ∈ t.powerset, ∀ x ∈ S, coef u v =ᶠ[𝓝 x] coef u g) := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    rcases u.eq_empty_or_nonempty with rfl|ne
    · simp only [coef_empty]
      exact root.mono fun h _ _ => EventuallyEq.of_eq h
    · filter_upwards [quiet u ((mem_powerset.mp hu).trans ht) ne] with _ q
      rw [coef_const ne]; exact q
  filter_upwards [ha] with _ ha
  intro x hx
  change vertex t v =ᶠ[𝓝 x] vertex t g
  rw [← sum_coef, ← sum_coef]
  filter_upwards [(eventually_all_finset _).mpr fun u hu => ha u hu x hx] with y hy
  rw [Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun u hu => congrArg ((step ^ u.card) • ·) (hy u hu)

namespace DimField
lemma regular (h : DimField P M s g S v) : Regular s (capture P M v) :=
  (capture_cube fun t ht => (h.tame t ht).of_le (Nat.le_succ M)).2
lemma captured (h : DimField P M s g S v) :
    Ev (OnCube s ((capture P M v).met = v)) :=
  (capture_cube fun t ht => (h.tame t ht).of_le (Nat.le_succ M)).1

lemma cut (h : DimField P M s g S v) :
    ∃ w : HC (Tensor P M), Match s w (capture P M v) ∧ Regular s w ∧ Tube s g S w.met := by
  have ex (t : Finset ℕ) : ∃ a : Hy (Tensor P M), t ⊆ s →
      Close a (capture P M (coef t v)) ∧
      (t = ∅ → Ev (a.met = g)) ∧
      (t.Nonempty → Ev (∀ x ∈ S, a.met =ᶠ[𝓝 x] 0)) := by
    by_cases hs : t ⊆ s
    · rcases t.eq_empty_or_nonempty with rfl|nt
      · refine ⟨_,fun _ => ⟨.rfl, fun _ => ?_, by simp⟩⟩
        filter_upwards [((h.tame _ hs).of_le (Nat.le_succ M)).capture.1,h.root] with _ q r
        rw [q, coef_empty,r]
      · obtain ⟨a,e,q⟩ := (h.tame _ hs).quiet (h.tiny _ hs nt)
        exact ⟨a,fun _ => ⟨e,fun h => (nt.ne_empty h).elim, fun _ => q⟩⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose a ha using ex
  let w : HC (Tensor P M) := rebuild fun t => a t
  have e : Match s w (capture P M v) := fun t ht => by
    simpa only [w,coef_rebuild,coef_map] using (ha t ht).1
  refine ⟨w,e,e.regular h.regular,Tube.of_coef ?_ ?_⟩
  · simp only [← coef_empty,coef_met,w,coef_rebuild]
    exact (ha ∅ (empty_subset _)).2.1 rfl
  · intro t ht nt
    simp only [coef_met,w,coef_rebuild]
    exact (ha t ht).2.2 nt

end DimField

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
