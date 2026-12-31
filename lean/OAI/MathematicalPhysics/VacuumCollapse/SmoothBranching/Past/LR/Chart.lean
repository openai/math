module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.EnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Interior conormal charts

* We work on `Inside` (`t` and `Q` positive), the open future light cone.
* `chart p` is the conormal chart centered at `p`; `coord p` is the inverse.
  They cover the whole cone. They are adapted to the foliation by time slices:
  the time depends only on the zeroth chart coordinate.
* The vector fields `Z` (scaling and boosts) form a basis. In chart coordinates
  the basis change is particularly simple.
* `J`, a jet bound in this chart, is equivalent to bounds for words
  in these fields (and regularity). We give calculus rules.

More precisely:

* `Good p` says that the nonstandard point `p` is inside. `J k a f p` asks
  that `f` in the chart be `C^k` at zero with jet norm there bounded by
  constant times `|a|`. For good points this is equivalent (`J.reg`,
  `J.word`, `J.of_word`) to `Reg k f p` and bounds
  `‖Zpow I f p‖ ≲ a` for all words of length at most `k`.
* `J.X` lowers order by one and charges inverse time for a good derivative;
  `J.pd` charges `(Q p)⁻¹` for an ordinary coordinate partial derivative.
  When `Q p` is bounded below, `J.ordinary` gives the ordinary jet bound.
* `J.jet_comp` shows how to transport such a bound to another chart by
  composition, just requiring estimates on the chart map and its
  composition with `Q`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

open scoped _root_.ContDiff

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k l : ℕ}

section
open scoped RealArith

variable {p q z : V 4} {m : ℕ∞ω}

/-! ## Cone geometry -/

@[simp]
lemma t_tx (r : ℝ) (x : V 3) : t (tx r x) = r := tx_zero _ _

@[simp]
lemma t_zero : t 0 = 0 := rfl

lemma t_sp_ext (ht : t p = t q) (hs : sp p = sp q) : p = q :=
  calc p = tx (t p) (sp p) := (tx_sp _).symm
       _ = tx (t q) (sp q) := by rw [ht, hs]
       _ = q := tx_sp _

lemma smul_n (h : t p ≠ 0) : t p • n p = sp p :=
  smul_inv_smul₀ h _

lemma mul_n (h : t p ≠ 0) (i : Fin 3) : t p * n p i = sp p i := congrFun (smul_n h) i

lemma t_mul_θ (p : V 4) : t p * θ p = Q p := by
  unfold θ n Q
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  by_cases h : t p = 0
  · simp [h]
  · field_simp

lemma θ_le (p : V 4) : θ p ≤ 1 := by
  rw [θ, ← rad_sq]
  exact sub_le_self _ (sq_nonneg _)

lemma t_mul_Q (h : t p ≠ 0) :
    t p * Q p = (t p - rad (sp p)) * (t p + rad (sp p)) := by
  rw [Q, ← rad_sq]
  field_simp
  rarith

lemma cd_t : ContDiffAt ℝ m t p := (contDiff_apply ℝ ℝ 0).contDiffAt

/-- The open future light cone. -/
def Inside (p : V 4) : Prop := rad (sp p) < t p

namespace Inside

lemma t_pos (hp : Inside p) : 0 < t p := lt_of_le_of_lt (rad_nonneg _) hp

lemma Q_pos (hp : Inside p) : 0 < Q p := by
  rw [← mul_pos_iff_of_pos_left hp.t_pos, t_mul_Q hp.t_pos.ne']
  exact mul_pos (sub_pos.mpr hp) (add_pos_of_pos_of_nonneg hp.t_pos (rad_nonneg _))

lemma θ_pos (hp : Inside p) : 0 < θ p := by
  rw [← mul_pos_iff_of_pos_left hp.t_pos, t_mul_θ]
  exact hp.Q_pos

lemma of_Q (ht : 0 < t p) (hq : 0 < Q p) : Inside p := by
  have h := mul_pos ht hq
  rw [t_mul_Q ht.ne', mul_pos_iff_of_pos_right (add_pos_of_pos_of_nonneg ht (rad_nonneg _))] at h
  exact sub_pos.mp h

lemma of_θ (ht : 0 < t p) (hq : 0 < θ p) : Inside p :=
  of_Q ht (t_mul_θ p ▸ mul_pos ht hq)

lemma Q_le (hp : Inside p) : Q p ≤ t p := by
  rw [← t_mul_θ]
  exact mul_le_of_le_one_right hp.t_pos.le (θ_le _)

lemma sub_le_Q (hp : Inside p) : t p - rad (sp p) ≤ Q p := by
  rw [← mul_le_mul_iff_right₀ hp.t_pos, t_mul_Q hp.t_pos.ne']
  rarith [sub_pos.mpr hp * rad_nonneg (sp p)]

lemma Q_le_twice (hp : Inside p) : Q p ≤ 2 * (t p - rad (sp p)) := by
  rw [← mul_le_mul_iff_right₀ hp.t_pos, t_mul_Q hp.t_pos.ne']
  rarith [sq_nonneg (t p - rad (sp p))]

lemma rad_n (hp : Inside p) : rad (n p) < 1 := by
  rw [← sq_lt_sq₀ (rad_nonneg _) zero_le_one, rad_sq, one_pow]
  exact sub_pos.mp hp.θ_pos

lemma norm_n (hp : Inside p) : ‖n p‖ < 1 :=
  lt_of_le_of_lt (norm_le_rad _) hp.rad_n

lemma cd_n (hp : Inside p) : ContDiffAt ℝ m n p :=
  (cd_t.inv hp.t_pos.ne').smul contDiff_sp.contDiffAt

lemma cd_θ (hp : Inside p) : ContDiffAt ℝ m θ p :=
  contDiffAt_const.sub (hp.cd_n.dotProduct hp.cd_n)

lemma cd_Q (hp : Inside p) : ContDiffAt ℝ m Q p :=
  cd_t.sub ((contDiff_sp.contDiffAt.dotProduct contDiff_sp.contDiffAt).div cd_t hp.t_pos.ne')

lemma eventually (hp : Inside p) : ∀ᶠ q in 𝓝 p, Inside q :=
  Filter.Tendsto.eventually_lt (continuous_rad.comp continuous_sp).continuousAt
    (cd_t (m := 0)).continuousAt hp

end Inside

lemma region.inside {a b : ℝ} (hp : region a b p) : Inside p :=
  lt_of_le_of_lt hp.2 (sub_lt_self _ zero_lt_one)

lemma region.one_le_Q {a b : ℝ} (hp : region a b p) : 1 ≤ Q p :=
  (le_sub_comm.mpr hp.2).trans hp.inside.sub_le_Q

/-! ## Charts -/

lemma den_zero (p : V 4) : den p 0 = 1 := by
  simp [den, θ]

lemma t_chart (p z : V 4) : t (chart p z) = t p * (1 + t z) := t_tx _ _

lemma sp_chart (p z : V 4) :
    sp (chart p z) = (t (chart p z) / den p z) • (n p + sp z) :=
  sp_tx _ _

/-- The inverse chart map. -/
def coord (p q : V 4) : V 4 :=
  tx (t q / t p - 1) (√(θ p / θ q) • n q - n p)

lemma t_coord (p q : V 4) : t (coord p q) = t q / t p - 1 := t_tx _ _

lemma sp_coord (p q : V 4) :
    sp (coord p q) = √(θ p / θ q) • n q - n p := sp_tx _ _

lemma cd_shift : ContDiffAt ℝ m (fun z => 1 + t z) z :=
  contDiffAt_const.add cd_t

lemma eventually_shift : ∀ᶠ z in 𝓝 (0 : V 4), 0 < 1 + t z :=
  (cd_shift (m := 0)).continuousAt.eventually (lt_mem_nhds (by simp))

namespace Inside

lemma chart_zero (hp : Inside p) : chart p 0 = p := by
  apply t_sp_ext
  · simp only [t_chart, t_zero, add_zero, mul_one]
  · rw [sp_chart, t_chart, t_zero, sp_zero, add_zero, add_zero, den_zero,
      mul_one, div_one, smul_n hp.t_pos.ne']

lemma den_arg (hp : Inside p) (w : V 3) : 0 < θ p + (w ⬝ᵥ w) := by
  rw [← rad_sq]
  exact add_pos_of_pos_of_nonneg hp.θ_pos (sq_nonneg _)

lemma den_pos (hp : Inside p) (z : V 4) : 0 < den p z :=
  Real.sqrt_pos_of_pos (hp.den_arg _)

lemma den_sq (hp : Inside p) (z : V 4) :
    den p z ^ 2 = θ p + ((n p + sp z) ⬝ᵥ (n p + sp z)) :=
  Real.sq_sqrt (hp.den_arg _).le

lemma t_chart_pos (hp : Inside p) (hz : 0 < 1 + t z) : 0 < t (chart p z) := by
  rw [t_chart]
  exact mul_pos hp.t_pos hz

lemma n_chart (hp : Inside p) (hz : 0 < 1 + t z) :
    n (chart p z) = (den p z)⁻¹ • (n p + sp z) := by
  rw [n, sp_chart, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ (hp.t_chart_pos hz).ne']

lemma θ_chart (hp : Inside p) (hz : 0 < 1 + t z) :
    θ (chart p z) = θ p / den p z ^ 2 := by
  rw [θ, hp.n_chart hz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have := hp.den_pos z
  field_simp
  rarith [hp.den_sq z]

lemma Q_chart (hp : Inside p) (hz : 0 < 1 + t z) :
    Q (chart p z) = Q p * (1 + t z) / den p z ^ 2 := by
  rw [← t_mul_θ, hp.θ_chart hz, t_chart, ← t_mul_θ]
  rarith

lemma chart_inside (hp : Inside p) (hz : 0 < 1 + t z) : Inside (chart p z) := by
  apply of_θ (hp.t_chart_pos hz)
  rw [hp.θ_chart hz]
  exact div_pos hp.θ_pos (pow_pos (hp.den_pos _) 2)

lemma coord_chart (hp : Inside p) (hz : 0 < 1 + t z) :
    coord p (chart p z) = z := by
  apply t_sp_ext
  · rw [t_coord, t_chart, mul_div_cancel_left₀ _ hp.t_pos.ne', add_sub_cancel_left]
  · rw [sp_coord, hp.n_chart hz, hp.θ_chart hz, div_div_cancel₀ hp.θ_pos.ne',
      Real.sqrt_sq (hp.den_pos _).le, smul_inv_smul₀ (hp.den_pos _).ne', add_sub_cancel_left]

lemma coord_self (hp : Inside p) : coord p p = 0 := by
  simpa only [hp.chart_zero] using hp.coord_chart (z := 0) (by simp)

lemma coord_pos (hp : Inside p) (hq : Inside q) : 0 < 1 + t (coord p q) := by
  rw [t_coord, add_sub_cancel]
  exact div_pos hq.t_pos hp.t_pos

lemma den_coord (hp : Inside p) (hq : Inside q) :
    den p (coord p q) = √(θ p / θ q) := by
  rw [den, sp_coord, add_sub_cancel, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (div_pos hp.θ_pos hq.θ_pos).le]
  congr 1
  have := hq.θ_pos
  field_simp
  unfold θ
  rarith

lemma chart_coord (hp : Inside p) (hq : Inside q) :
    chart p (coord p q) = q := by
  have ht : t (chart p (coord p q)) = t q := by
    rw [t_chart, t_coord, add_sub_cancel, mul_div_cancel₀ _ hp.t_pos.ne']
  apply t_sp_ext ht
  rw [sp_chart, ht, sp_coord, add_sub_cancel, ← hp.den_coord hq,
    smul_smul, div_mul_cancel₀ _ (hp.den_pos _).ne', smul_n hq.t_pos.ne']

lemma cd_den (hp : Inside p) : ContDiffAt ℝ m (den p) z := by
  have h : ContDiffAt ℝ m (fun w => n p + sp w) z :=
    contDiffAt_const.add contDiff_sp.contDiffAt
  exact (contDiffAt_const.add (h.dotProduct h)).sqrt (hp.den_arg _).ne'

lemma cd_chart (hp : Inside p) : ContDiffAt ℝ m (chart p) z := by
  have h : ContDiffAt ℝ m (fun w => t p * (1 + t w)) z :=
    contDiffAt_const.mul cd_shift
  exact h.tx ((h.div hp.cd_den (hp.den_pos _).ne').smul
    (contDiffAt_const.add contDiff_sp.contDiffAt))

lemma tendsto_chart (hp : Inside p) : Tendsto (chart p) (𝓝 0) (𝓝 p) := by
  simpa only [hp.chart_zero] using (hp.cd_chart (m := 0) (z := 0)).continuousAt.tendsto

lemma cd_coord (hp : Inside p) (hq : Inside q) : ContDiffAt ℝ m (coord p) q :=
  ((cd_t.div_const _).sub contDiffAt_const).tx
    ((((contDiffAt_const.div hq.cd_θ hq.θ_pos.ne').sqrt (div_pos hp.θ_pos hq.θ_pos).ne').smul
      hq.cd_n).sub contDiffAt_const)

end Inside

lemma Inside.coord_change (hp : Inside p) (hq : Inside q) (hz : 0 < 1 + t z) :
    coord p (chart q z) = coord p q + tx (t q / t p * t z) (√(θ p / θ q) • sp z) := by
  apply t_sp_ext
  · rw [show ∀ x y, t (x + y) = t x + t y from fun _ _ => rfl, t_tx,
      t_coord, t_chart, t_coord]
    rarith
  · rw [sp_add, sp_coord, hq.n_chart hz, hq.θ_chart hz, div_div_eq_mul_div,
      mul_div_right_comm, Real.sqrt_mul (div_pos hp.θ_pos hq.θ_pos).le,
      Real.sqrt_sq (hq.den_pos _).le, mul_smul, smul_inv_smul₀ (hq.den_pos _).ne',
      sp_coord, sp_tx, smul_add, add_sub_right_comm]

/-! ### Chart derivatives -/

lemma field_zero (p : V 4) : field 0 p = p := Fin.cases_zero

lemma field_succ (p : V 4) (i : Fin 3) :
    field i.succ p = tx (sp p i) (Pi.single i (t p)) :=
  Fin.cases_succ _

lemma smul_tangent (hp : t p ≠ 0) (i : Fin 3) :
    t p • tangent i p = field i.succ p := by
  rw [tangent, field_succ, ← tx_smul, mul_n hp, ← Pi.single_smul, smul_eq_mul, mul_one]

lemma pd_t (i : Fin 4) (p : V 4) : pd i t p = if 0 = i then 1 else 0 :=
  pd_proj 0

namespace Inside

lemma diff_chart (hp : Inside p) : DifferentiableAt ℝ (chart p) z :=
  hp.cd_chart.differentiableAt one_ne_zero

lemma pd_den (hp : Inside p) (hz : 0 < 1 + t z) (i : Fin 4) :
    pd i (den p) z = sp (Pi.single i 1) ⬝ᵥ n (chart p z) := by
  apply (mul_right_inj' (hp.den_pos z).ne').mp
  rw [hp.n_chart hz, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ (hp.den_pos _).ne']
  have eq : (fun w => den p w * den p w) =
      (fun w => θ p + ((n p + sp w) ⬝ᵥ (n p + sp w))) :=
    funext fun w => by rw [← sq, hp.den_sq]
  replace eq := congrArg (fun f => pd i f z) eq
  have hd := (hp.cd_den (z := z)).differentiableAt one_ne_zero
  have he : DifferentiableAt ℝ (fun w => n p + sp w) z :=
    (differentiableAt_const _).add (differentiable_sp _)
  rw [pd_fun_mul hd hd, pd_const_add, pd_dotProduct he he,
    pd_const_add, pd_sp, dotProduct_comm (n p + _)] at eq
  rarith [eq]

lemma den_smul (hp : Inside p) (z : V 4) :
    den p z • chart p z = (t p * (1 + t z)) • tx (den p z) (n p + sp z) := by
  dsimp only [chart]
  rw [← tx_smul, ← tx_smul, smul_smul, mul_div_cancel₀ _ (hp.den_pos _).ne',
    mul_comm (den p z)]

private lemma pd_den_smul (hp : Inside p) (i : Fin 4) (z : V 4) :
    pd i (den p) z • chart p z + den p z • pd i (chart p) z =
      (t p * (if 0 = i then 1 else 0)) • tx (den p z) (n p + sp z) +
      (t p * (1 + t z)) • tx (pd i (den p) z) (sp (Pi.single i 1)) := by
  have hd := (hp.cd_den (z := z)).differentiableAt one_ne_zero
  have he : DifferentiableAt ℝ (fun w => n p + sp w) z :=
    (differentiableAt_const _).add (differentiable_sp _)
  have ht : DifferentiableAt ℝ (fun w => t p * (1 + t w)) z :=
    (differentiableAt_const _).mul (cd_shift.differentiableAt one_ne_zero)
  rw [← pd_fun_smul hd hp.diff_chart, funext hp.den_smul,
    pd_fun_smul ht (hd.tx he), pd_tx hd he, pd_const_mul, pd_const_add,
    pd_t, pd_const_add, pd_sp]

lemma scale_chart (hp : Inside p) (hz : 0 < 1 + t z) :
    field 0 (chart p z) = (1 + t z) • pd 0 (chart p) z := by
  have h := hp.pd_den_smul 0 z
  rw [hp.pd_den hz, sp_single_zero, zero_dotProduct, tx_zero_zero, smul_zero,
    add_zero, zero_smul, zero_add, ite_eq_left rfl, mul_one] at h
  apply (smul_right_inj (hp.den_pos z).ne').mp
  rw [field_zero, hp.den_smul, smul_comm (den p z), h, smul_smul, mul_comm]

lemma boost_chart (hp : Inside p) (hz : 0 < 1 + t z) (i : Fin 3) :
    field i.succ (chart p z) =
      n (chart p z) i • field 0 (chart p z) + den p z • pd i.succ (chart p) z := by
  have h := hp.pd_den_smul i.succ z
  rw [hp.pd_den hz, sp_single_succ, single_dotProduct, one_mul,
    ite_eq_right (Ne.symm i.succ_ne_zero), mul_zero, zero_smul, zero_add] at h
  rw [field_zero, h, ← t_chart]
  exact (smul_tangent (hp.t_chart_pos hz).ne' i).symm

variable {f : V 4 → E}

lemma Z_zero_chart (hp : Inside p) (hz : 0 < 1 + t z)
    (hf : DifferentiableAt ℝ f (chart p z)) :
    Z 0 f (chart p z) = (1 + t z) • pd 0 (fun w => f (chart p w)) z := by
  rw [Z, hp.scale_chart hz, map_smul, pd_fun_comp hf hp.diff_chart]

lemma Z_succ_chart (hp : Inside p) (hz : 0 < 1 + t z)
    (hf : DifferentiableAt ℝ f (chart p z)) (i : Fin 3) :
    Z i.succ f (chart p z) = n (chart p z) i • Z 0 f (chart p z) +
      den p z • pd i.succ (fun w => f (chart p w)) z := by
  rw [Z, hp.boost_chart hz, map_add, map_smul, map_smul,
    pd_fun_comp hf hp.diff_chart, Z]

lemma pd_zero_chart (hp : Inside p) (hz : 0 < 1 + t z)
    (hf : DifferentiableAt ℝ f (chart p z)) :
    pd 0 (fun w => f (chart p w)) z = (1 + t z)⁻¹ • Z 0 f (chart p z) := by
  rw [hp.Z_zero_chart hz hf, inv_smul_smul₀ hz.ne']

lemma pd_succ_chart (hp : Inside p) (hz : 0 < 1 + t z)
    (hf : DifferentiableAt ℝ f (chart p z)) (i : Fin 3) :
    pd i.succ (fun w => f (chart p w)) z = (den p z)⁻¹ •
      (Z i.succ f (chart p z) - n (chart p z) i • Z 0 f (chart p z)) := by
  rw [hp.Z_succ_chart hz hf, add_sub_cancel_left, inv_smul_smul₀ (hp.den_pos _).ne']

lemma cd_iff (hp : Inside p) :
    ContDiffAt ℝ m (fun z => f (chart p z)) 0 ↔ ContDiffAt ℝ m f p := by
  constructor
  · intro h
    rw [← hp.coord_self] at h
    apply (h.comp p (hp.cd_coord hp)).congr_of_eventuallyEq
    exact hp.eventually.mono fun q hq => congrArg f (hp.chart_coord hq).symm
  · intro h
    have h' : ContDiffAt ℝ m f (chart p 0) := by rwa [hp.chart_zero]
    exact h'.comp 0 hp.cd_chart

end Inside

/-! ## Ordinary coordinates -/

lemma diff_t : DifferentiableAt ℝ t p :=
  cd_t.differentiableAt one_ne_zero

lemma fderiv_t (p v : V 4) : fderiv ℝ t p v = t v := by
  let T : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact congrArg (fun d : V 4 →L[ℝ] ℝ => d v) (T.fderiv (x := p))

lemma fderiv_sp (p v : V 4) : fderiv ℝ sp p v = sp v :=
  congrArg (fun d : V 4 →L[ℝ] V 3 => d v) ((spCLM 3).fderiv (x := p))

namespace Inside

lemma diff_n (hp : Inside p) : DifferentiableAt ℝ n p :=
  hp.cd_n.differentiableAt one_ne_zero

lemma fderiv_n (hp : Inside p) (v : V 4) :
    fderiv ℝ n p v = (t p)⁻¹ • (sp v - t v • n p) := by
  have e : (fun q => t q • n q) =ᶠ[𝓝 p] sp :=
    hp.eventually.mono fun q hq => smul_n hq.t_pos.ne'
  apply (smul_right_inj hp.t_pos.ne').mp
  rw [smul_inv_smul₀ hp.t_pos.ne', ← fderiv_sp p v, ← e.fderiv_eq,
    fderiv_fun_smul diff_t hp.diff_n, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_t, add_sub_cancel_right]
  rfl

lemma scale_n (hp : Inside p) : Z 0 n p = 0 := by
  rw [Z, hp.fderiv_n, field_zero, smul_n hp.t_pos.ne', sub_self, smul_zero]

lemma t_mul_Q' (hp : Inside p) : t p * Q p = t p * t p - (sp p ⬝ᵥ sp p) := by
  rw [Q, mul_sub, mul_div_cancel₀ _ hp.t_pos.ne']

lemma pd_Q (hp : Inside p) (i : Fin 4) :
    pd i Q p = -2 * η p i - θ p * pd i t p := by
  have e : (fun q => t q * Q q) =ᶠ[𝓝 p] (fun q => t q * t q - (sp q ⬝ᵥ sp q)) :=
    hp.eventually.mono fun q hq => hq.t_mul_Q'
  have dt : DifferentiableAt ℝ t p := diff_t
  have ds := differentiable_sp p
  have eq := e.pd_eq (i := i)
  rw [pd_fun_mul dt (hp.cd_Q.differentiableAt one_ne_zero),
    pd_fun_sub (dt.fun_mul dt) (ds.dotProduct ds), pd_fun_mul dt dt, pd_dotProduct ds ds, pd_sp,
    ← t_mul_θ, pd_t] at eq
  rw [η, pd_t]
  apply (mul_right_inj' hp.t_pos.ne').mp
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl] at eq ⊢
    rw [tx_zero]
    rw [sp_single_zero, zero_dotProduct, dotProduct_zero] at eq
    rarith [eq]
  | succ i =>
    rw [ite_eq_right (Ne.symm i.succ_ne_zero)] at eq ⊢
    rw [tx_succ]
    rw [sp_single_succ, single_dotProduct, dotProduct_single] at eq
    rarith [eq, mul_n hp.t_pos.ne' i]

end Inside

lemma tangent_eq (i : Fin 3) (p : V 4) :
    tangent i p = Pi.single i.succ 1 + n p i • Pi.single 0 1 := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one, ← tx_single_zero, ← tx_single_succ,
    ← tx_add, zero_add, add_zero, tangent]

lemma X_eq (i : Fin 3) (f : V 4 → E) (p : V 4) :
    X i f p = fderiv ℝ f p (tangent i p) := by
  rw [tangent_eq, map_add, map_smul]
  rfl

lemma Inside.X_Z (hp : Inside p) (i : Fin 3) (f : V 4 → E) :
    X i f p = (t p)⁻¹ • Z i.succ f p := by
  rw [Z, ← smul_tangent hp.t_pos.ne', map_smul, inv_smul_smul₀ hp.t_pos.ne', X_eq]

lemma basis_time (hp : t p ≠ 0) :
    Q p • Pi.single (0 : Fin 4) (1 : ℝ) = field 0 p - ∑ i : Fin 3, n p i • field i.succ p := by
  rw [field_zero]
  funext i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, field_succ]
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.single_eq_same, mul_one, tx_zero]
    change Q p = t p - (n p ⬝ᵥ sp p)
    rw [Q, n, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  | succ i =>
    simp only [tx_succ, Pi.single_apply, ite_eq_right i.succ_ne_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_comm, mul_n hp]
    exact (sub_self _).symm

lemma Inside.pd_zero (hp : Inside p) (f : V 4 → E) :
    pd 0 f p = (Q p)⁻¹ • (Z 0 f p - ∑ i : Fin 3, n p i • Z i.succ f p) := by
  apply (smul_right_inj hp.Q_pos.ne').mp
  rw [smul_inv_smul₀ hp.Q_pos.ne', pd, ← map_smul, basis_time hp.t_pos.ne', map_sub, map_sum]
  simp only [map_smul, Z]

lemma pd_succ (f : V 4 → E) (p : V 4) (i : Fin 3) :
    pd i.succ f p = X i f p - n p i • pd 0 f p :=
  (add_sub_cancel_right _ _).symm

lemma Zpow_append (I J : List (Fin 4)) (f : V 4 → E) :
    Zpow (I ++ J) f = Zpow I (Zpow J f) := by
  induction I with
  | nil => rfl
  | cons i I ih => exact congrArg (Z i) ih

lemma Zpow_snoc (I : List (Fin 4)) (i : Fin 4) (f : V 4 → E) :
    Zpow (I ++ [i]) f = Zpow I (Z i f) :=
  Zpow_append I _ f

def fieldCLM (i : Fin 4) : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := field i
    map_add' x y := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [field_succ, field_succ, field_succ, ← tx_add, ← Pi.single_add]
        rfl
    map_smul' r x := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [field_succ, field_succ, ← tx_smul, ← Pi.single_smul]
        rfl
  }

lemma pd_field (i j : Fin 4) (p : V 4) :
    pd j (field i) p = field i (Pi.single j 1) :=
  pd_clm (fieldCLM i)

lemma cd_field (i : Fin 4) : ContDiffAt ℝ m (field i) p :=
  (fieldCLM i).contDiff.contDiffAt

lemma cd_Z {f : V 4 → E} (hf : ContDiffAt ℝ k f p) (i : Fin 4) (hl : l + 1 ≤ k) :
    ContDiffAt ℝ l (Z i f) p :=
  (hf.fderiv_right (by exact_mod_cast hl)).clm_apply (cd_field i)

lemma cd_Zpow {f : V 4 → E} (hf : ContDiffAt ℝ k f p)
    (I : List (Fin 4)) (hl : l + I.length ≤ k) :
    ContDiffAt ℝ l (Zpow I f) p := by
  induction I generalizing l with
  | nil =>
    rw [List.length_nil, Nat.add_zero] at hl
    exact hf.of_le (by exact_mod_cast hl)
  | cons i I ih =>
    rw [List.length_cons] at hl
    exact cd_Z (ih (l := l + 1) (by omega)) i le_rfl

end

/-! ## Nonstandard bounds -/

/-- Inside the open cone. -/
def Good (p : Hy (V 4)) : Prop := Ev (Inside p)

variable {p q : Hy (V 4)} {a b : Hy ℝ}
variable {f g : Hy (V 4 → E)}

lemma Good.ev (hp : Good p) : Ev (Inside p) := hp

lemma Good.t_pos (hp : Good p) : Ev (0 < t p) := hp.ev.mono fun h => h.t_pos

lemma Good.Q_pos (hp : Good p) : Ev (0 < Q p) := hp.ev.mono fun h => h.Q_pos

lemma Good.θ_pos (hp : Good p) : Ev (0 < θ p) := hp.ev.mono fun h => h.θ_pos

/-- Finite regularity, as in J but without bounds. -/
def Reg (k : ℕ) (f : Hy (V 4 → E)) (p : Hy (V 4)) : Prop :=
  Ev (ContDiffAt ℝ k f p)

lemma Reg.ev (h : Reg k f p) : Ev (ContDiffAt ℝ k f p) := h

lemma Reg.of_le (h : Reg k f p) (hle : l ≤ k) : Reg l f p :=
  h.ev.mono fun hc => hc.of_le (by exact_mod_cast hle)

lemma Reg.eventually (h : Reg k f p) : Ev (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k f q) :=
  h.ev.mono fun hc => hc.eventually (by simp)

lemma Reg.diff (h : Reg k f p) (hk : 1 ≤ k) :
    Ev (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q) :=
  (h.of_le hk).eventually.mono fun he => he.mono fun _ hc => hc.differentiableAt (by simp)

protected lemma Reg.Z (h : Reg k f p) (i : Fin 4) (hl : l + 1 ≤ k) :
    Reg l (Z i f) p :=
  h.ev.mono fun hc => cd_Z hc i hl

protected lemma Reg.Zpow (h : Reg k f p) (I : List (Fin 4)) (hl : l + I.length ≤ k) :
    Reg l (Zpow I f) p :=
  h.ev.mono fun hc => cd_Zpow hc I hl

protected lemma Reg.pd (h : Reg k f p) (i : Fin 4) (hl : l + 1 ≤ k) :
    Reg l (pd i f) p :=
  h.ev.mono fun hc => hc.pd i (by exact_mod_cast hl)

/-! ### Basic calculus of jet bounds -/

namespace J

lemma jet (hf : J k a f p) : JetAt .base k a (fun z => f (chart p z)) 0 := hf

lemma reg (hf : J k a f p) (hp : Good p) : Reg k f p :=
  (hp.ev.and hf.jet.cd).mono fun h => h.1.cd_iff.mp h.2

lemma val (hf : J k a f p) (hp : Good p) : ‖f p‖ ≲ a :=
  .trans (.of_ev_eq (hp.ev.mono fun h => congrArg (fun z => ‖f z‖) h.chart_zero.symm))
    (Budget.bound_base.mp hf.jet.val)

lemma real {f : Hy (V 4 → ℝ)} (hf : J k a f p) (hp : Good p) : f p ≲ a :=
  (abs_same _).2.trans (hf.val hp)

lemma mono (hf : J k a f p) (ha : a ≲ b) : J k b f p :=
  hf.jet.mono (Budget.bound_base.mpr ha)

lemma of_le (hf : J k a f p) (hl : l ≤ k) : J l a f p :=
  hf.jet.of_le (ev_const.mpr hl)

lemma congr (hf : J k a f p) (hp : Good p) (he : Ev (g =ᶠ[𝓝 p] f)) : J k a g p :=
  hf.jet.congr ((hp.ev.and he).mono fun h => h.2.comp_tendsto h.1.tendsto_chart)

lemma congr_inside (hf : J k a f p) (hp : Good p)
    (he : ∀ [UIdx] (q : V 4), Inside q → g q = f q) : J k a g p :=
  hf.congr hp (hp.ev.mono fun h => h.eventually.mono he)

lemma congr_all (hf : J k a f p) (he : ∀ [UIdx] (q : V 4), g q = f q) :
    J k a g p :=
  hf.jet.congr (.of_forall fun {_} => .of_forall fun _ => he _)

lemma const {c : Hy E} (hc : ‖c‖ ≲ a) : J k a (fun _ => c) p :=
  JetAt.const (Budget.bound_base.mpr hc)

lemma const_real {c : Hy ℝ} (hc : c ≲ a) : J k a (fun _ => c) p :=
  const hc.abs

lemma std (x : E) : J k 1 (fun _ => x) p := const (.const _)

lemma zero : J k a (fun _ => (0 : E)) p := JetAt.zero

lemma add (hf : J k a f p) (hg : J k a g p) : J k a (fun q => f q + g q) p :=
  hf.jet.add hg.jet

lemma neg (hf : J k a f p) : J k a (fun q => -f q) p :=
  hf.jet.neg

lemma sub (hf : J k a f p) (hg : J k a g p) : J k a (fun q => f q - g q) p :=
  hf.jet.sub hg.jet

lemma sum {ι : Type*} [Fintype ι] {f : Hy (ι → V 4 → E)}
    (h : ∀ i, J k a (f i) p) : J k a (fun q => ∑ i, f i q) p :=
  JetAt.sum (f := fun i z => f i (chart p z)) fun i _ => (h i).jet

lemma prodMk {g : Hy (V 4 → F)} (hf : J k a f p) (hg : J k a g p) :
    J k a (fun q => (f q, g q)) p :=
  hf.jet.prodMk hg.jet

lemma map (L : E →L[ℝ] F) (hf : J k a f p) : J k a (fun q => L (f q)) p :=
  hf.jet.map L

section

variable {ι : Type*} [Fintype ι] {f : Hy (V 4 → ι → E)}

lemma pi (h : ∀ i, J k a (fun q => f q i) p) : J k a f p :=
  JetAt.pi fun i => (h i).jet

lemma apply (hf : J k a f p) (i : ι) : J k a (fun q => f q i) p :=
  hf.jet.apply i

end

lemma bilinear {g : Hy (V 4 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : J k a f p) (hg : J k b g p) :
    J k (a * b) (fun q => L (f q) (g q)) p :=
  hf.jet.bilinear L hg.jet (.const k)

lemma smul {c : Hy (V 4 → ℝ)} (hc : J k a c p) (hf : J k b f p) :
    J k (a * b) (fun q => c q • f q) p :=
  hc.jet.smul hf.jet (.const k)

lemma mul {f g : Hy (V 4 → ℝ)} (hf : J k a f p) (hg : J k b g p) :
    J k (a * b) (fun q => f q * g q) p :=
  hf.smul hg

lemma smul_one_left {c : Hy (V 4 → ℝ)} (hc : J k 1 c p) (hf : J k a f p) :
    J k a (fun q => c q • f q) p := by
  simpa only [one_mul] using hc.smul hf

lemma smul_one_right {c : Hy (V 4 → ℝ)} (hc : J k a c p) (hf : J k 1 f p) :
    J k a (fun q => c q • f q) p := by
  simpa only [mul_one] using hc.smul hf

lemma map_jet {g : Hy (E → F)} (hp : Good p)
    (hf : J k 1 f p) (hg : JetAt .base k a g (f p)) : J k a (fun q => g (f q)) p :=
  hf.jet.comp_left
    (hg.congr_point (hp.ev.mono fun h => congrArg _ h.chart_zero.symm)) (.const k)

/-- Using a conormal bound in another chart. The chart's transition
map into ours should have unit-size jet. -/
lemma pullback {x : Hy F} {g : Hy (F → V 4)} (hf : J k a f p) (hp : Good p)
    (hx : Ev (g x = p)) (hg : Ev (ContinuousAt g x))
    (hj : JetAt .base k 1 (fun y => coord p (g y)) x) :
    JetAt .base k a (fun y => f (g y)) x := by
  have e : Ev (0 = coord p (g x)) :=
    (hx.and hp.ev).mono fun h => by rw [h.1, h.2.coord_self]
  apply (hj.comp_left (hf.jet.congr_point e) (.const k)).congr
  refine ((hx.and hp.ev).and hg).mono ?_
  rintro u ⟨⟨he, hi⟩, hc⟩
  have h : Tendsto g (𝓝 x) (𝓝 p) := he ▸ hc.tendsto
  exact (h.eventually hi.eventually).mono fun y hy => congrArg f (hi.chart_coord hy).symm

end J

section

variable {r s : ℕ} {f : Hy (V 4 → Mat r s)}

lemma J.entry (hf : J k a f p) (i : Fin r) (j : Fin s) :
    J k a (fun q => f q i j) p :=
  let h : J k a (fun q i j => f q i j) p := hf
  (h.apply i).apply j

lemma J.matrix (h : ∀ i j, J k a (fun q => f q i j) p) : J k a f p :=
  let h' : J k a (fun q i j => f q i j) p := .pi fun i => .pi (h i)
  h'

end

/-- A chart-independent lemma on taking homogeneous functions of positive fields.
Here we normalize by the exact value at the point, so the scalar jet calculation
just uses regularity at one. -/
lemma jet_homogeneous {x : Hy E} {f : Hy (E → ℝ)} {g : ℝ → ℝ}
    (hf : JetAt .base k a f x) (hx : Ev (0 < a)) (ha : Ev (f x = a)) (hg : ContDiffAt ℝ k g 1)
    (hmul : ∀ a b : ℝ, 0 < a → g (a * b) = g a * g b) :
    JetAt .base k (g a) (fun y => g (f y)) x := by
  have he : Ev (a⁻¹ * a = 1) := hx.mono fun h => inv_mul_cancel₀ h.ne'
  have h1 : JetAt .base k 1 (fun y => a⁻¹ * f y) x :=
    (hf.const_smul (.refl _)).mono (Budget.bound_base.mpr (.of_ev_eq he))
  have h2 : JetAt .base k 1 g (a⁻¹ * f x) :=
    (JetAt.of_near hg (x := 1) tendsto_const_nhds).congr_point
      ((ha.and he).mono fun h => by rw [h.1, h.2])
  have h3 : JetAt .base k (g a) (fun y => g a * g (a⁻¹ * f y)) x := by
    simpa only [smul_eq_mul, mul_one] using
      (h1.comp_left h2 (.const k)).const_smul (.refl (g a))
  apply h3.congr
  exact hx.mono fun h => .of_forall fun y => by
    dsimp only
    rw [← hmul _ _ h, mul_inv_cancel_left₀ h.ne']

lemma jet_inv {x : Hy E} {f : Hy (E → ℝ)}
    (hf : JetAt .base k a f x) (hx : Ev (0 < a)) (ha : Ev (f x = a)) :
    JetAt .base k a⁻¹ (fun y => (f y)⁻¹) x :=
  jet_homogeneous (g := fun z => z⁻¹) hf hx ha
    (contDiffAt_id.inv one_ne_zero) (fun _ _ _ => mul_inv _ _)

lemma jet_sqrt {x : Hy E} {f : Hy (E → ℝ)}
    (hf : JetAt .base k a f x) (hx : Ev (0 < a)) (ha : Ev (f x = a)) :
    JetAt .base k (√a) (fun y => √(f y)) x :=
  jet_homogeneous (g := Real.sqrt) hf hx ha
    (contDiffAt_id.sqrt one_ne_zero) (fun _ _ h => Real.sqrt_mul h.le _)

lemma J.inv {f : Hy (V 4 → ℝ)} (hf : J k (f p) f p) (hp : Good p)
    (hx : Ev (0 < f p)) : J k (f p)⁻¹ (fun q => (f q)⁻¹) p :=
  jet_inv hf.jet hx (hp.ev.mono fun h => congrArg _ h.chart_zero)

lemma J.sqrt {f : Hy (V 4 → ℝ)} (hf : J k (f p) f p) (hp : Good p)
    (hx : Ev (0 < f p)) : J k (√(f p)) (fun q => √(f q)) p :=
  jet_sqrt hf.jet hx (hp.ev.mono fun h => congrArg _ h.chart_zero)

/-! ### Geometric quantities -/

private lemma unit_smul {x : Hy E} {f : Hy (E → ℝ)} {g : Hy (E → F)}
    (hf : JetAt .base k 1 f x) (hg : JetAt .base k a g x) :
    JetAt .base k a (fun y => f y • g y) x := by
  simpa only [one_mul] using hf.smul hg (.const k)

lemma jet_shift : JetAt .base k 1 (fun z => 1 + t z) 0 :=
  JetAt.of_near cd_shift tendsto_const_nhds

lemma jet_shift_inv : JetAt .base k 1 (fun z => (1 + t z)⁻¹) 0 :=
  JetAt.of_near (cd_shift.inv (by simp)) tendsto_const_nhds

lemma j_t (p : Hy (V 4)) : J k (t p) t p := by
  unfold J
  simpa only [t_chart, smul_eq_mul, mul_one] using (jet_shift (k := k)).const_smul (.refl (t p))

namespace Good

lemma n_bound (hp : Good p) : ‖n p‖ ≲ 1 :=
  .of_le (.of_forall fun {_} => norm_nonneg _) (hp.ev.mono fun h => h.norm_n.le)

lemma θ_bound (hp : Good p) : θ p ≲ 1 :=
  .of_le (hp.ev.mono fun h => h.θ_pos.le) (.of_forall fun {_} => θ_le _)

lemma Q_bound (hp : Good p) : Q p ≲ t p :=
  .of_le (hp.ev.mono fun h => h.Q_pos.le) (hp.ev.mono fun h => h.Q_le)

private lemma jet_add_sp (hp : Good p) : JetAt .base k 1 (fun z : V 4 => n p + sp z) 0 :=
  (JetAt.const (Budget.bound_base.mpr hp.n_bound)).add
    (JetAt.of_near contDiff_sp.contDiffAt tendsto_const_nhds)

lemma jet_den (hp : Good p) : JetAt .base k 1 (den p) 0 := by
  have h : JetAt .base k 1 (fun z : V 4 => θ p + ((n p + sp z) ⬝ᵥ (n p + sp z))) 0 :=
    (JetAt.const (Budget.bound_base.mpr hp.θ_bound.abs)).add
      (JetAt.sum fun i _ => unit_smul (hp.jet_add_sp.apply i) (hp.jet_add_sp.apply i))
  unfold den
  simpa only [Real.sqrt_one] using jet_sqrt h (ev_const.mpr zero_lt_one)
    (.of_forall fun {_} => by simp [θ])

lemma jet_den_inv (hp : Good p) : JetAt .base k 1 (fun z => (den p z)⁻¹) 0 := by
  simpa only [inv_one] using jet_inv (hp.jet_den (k := k))
    (ev_const.mpr zero_lt_one) (.of_forall fun {_} => den_zero _)

lemma j_n (hp : Good p) : J k 1 n p :=
  (unit_smul hp.jet_den_inv hp.jet_add_sp).congr
    (hp.ev.mono fun h => eventually_shift.mono fun _ => h.n_chart)

lemma j_θ (hp : Good p) : J k (θ p) θ p := by
  have hc : JetAt .base k (θ p) (fun _ : V 4 => θ p) 0 :=
    JetAt.const (Budget.bound_base.mpr (Bound.rfl.abs))
  apply (unit_smul hp.jet_den_inv (unit_smul hp.jet_den_inv hc)).congr
  exact hp.ev.mono fun h => eventually_shift.mono fun z hz => by
    simp only [h.θ_chart hz, smul_eq_mul, div_eq_inv_mul, mul_inv, sq, mul_assoc]

lemma j_Q (hp : Good p) : J k (Q p) Q p := by
  simpa only [t_mul_θ] using (j_t p).mul (hp.j_θ (k := k))

lemma j_t_inv (hp : Good p) : J k (t p)⁻¹ (fun q => (t q)⁻¹) p :=
  (j_t p).inv hp hp.t_pos

lemma j_Q_inv (hp : Good p) : J k (Q p)⁻¹ (fun q => (Q q)⁻¹) p :=
  hp.j_Q.inv hp hp.Q_pos

end Good

protected lemma J.tx {s : Hy (V 4 → ℝ)} {x : Hy (V 4 → V 3)}
    (hs : J k a s p) (hx : J k a x p) : J k a (fun q => tx (s q) (x q)) p :=
  (hs.prodMk hx).map (txCLE 3).toContinuousLinearMap

lemma Good.j_η (hp : Good p) : J k 1 η p :=
  (J.std (-1 : ℝ)).tx hp.j_n

lemma Good.j_L (hp : Good p) : J k 1 L p :=
  (J.std (1 : ℝ)).tx hp.j_n

lemma Good.j_tangent (hp : Good p) (i : Fin 3) : J k 1 (tangent i) p :=
  (hp.j_n.apply i).tx (J.std _)

lemma Good.j_sp (hp : Good p) : J k (t p) sp p :=
  ((j_t p).smul_one_right hp.j_n).congr_inside hp fun _ h => (smul_n h.t_pos.ne').symm

lemma Good.j_id (hp : Good p) : J k (t p) (fun q => q) p :=
  ((j_t p).tx hp.j_sp).congr_all fun q => (tx_sp q).symm

/-! ### Equivalence with iterated fields

Compose `f` with the chart centered at the point `p`. A coordinate partial on
the chart side gives a combination of `Z i f` pulled back, and conversely
each `Z i f` pulls back to a combination of coordinate partials. The coefficients
are built out of quantities with bounded jets (`1 + t`, `den`, their inverses,
and `n` pulled back). Thus conormal jets on `Z i f` and ordinary jets on the
coordinate partials of the pullback control each other. This gives `J.Z` to
reduce order by one, and `J.of_Z` to increase it; now iterate.
-/

lemma jet_of_pd (hd : Ev (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q))
    (hv : ‖f p‖ ≲ a)
    (hj : ∀ i, JetAt .base k a (pd i f) p) :
    JetAt .base (k + 1) a f p := by
  let R (i : Fin 4) := ContinuousLinearMap.smulRightL ℝ (V 4) E (ContinuousLinearMap.proj i)
  have h : JetAt .base k a (fun q => ∑ i, R i (pd i f q)) p :=
    JetAt.sum fun i _ => (hj i).map (R i)
  apply h.of_hasFDerivAt (Budget.bound_base.mpr hv)
  exact hd.mono fun he => he.mono fun q hq => by
    have eq : fderiv ℝ f q = ∑ i, R i (pd i f q) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [fderiv_apply_eq_sum_pd, _root_.sum_apply]
      rfl
    rw [← eq]
    exact hq.hasFDerivAt

namespace J

private lemma ev_chart (hp : Good p) (hd : Ev (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)) :
    Ev (∀ᶠ z in 𝓝 (0 : V 4),
      Inside p ∧ 0 < 1 + t z ∧ DifferentiableAt ℝ f (chart p z)) :=
  (hp.ev.and hd).mono fun h =>
    (eventually_shift.and (h.1.tendsto_chart.eventually h.2)).mono fun _ hx => ⟨h.1, hx⟩

protected lemma Z (hf : J (k + 1) a f p) (hp : Good p) (i : Fin 4) :
    J k a (Z i f) p := by
  have he := ev_chart hp ((hf.reg hp).diff (Nat.succ_pos _))
  have h0 : J k a (Z 0 f) p :=
    (unit_smul jet_shift (hf.jet.pd 0)).congr
      (he.mono fun h => h.mono fun _ hz => hz.1.Z_zero_chart hz.2.1 hz.2.2)
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have h₁ := ((hp.j_n.apply i).smul_one_left h0).jet
    have h₂ := unit_smul hp.jet_den (hf.jet.pd i.succ)
    exact (h₁.add h₂).congr
      (he.mono fun h => h.mono fun _ hz => hz.1.Z_succ_chart hz.2.1 hz.2.2 i)

omit [NormedSpace ℝ E] in
private lemma bound_chart_zero (hp : Good p) (hv : ‖f p‖ ≲ a) :
    ‖f (chart p 0)‖ ≲ a :=
  .trans (.of_ev_eq (hp.ev.mono fun h => congrArg (fun q => ‖f q‖) h.chart_zero)) hv

lemma of_order_zero (hp : Good p) (hd : Reg 0 f p) (hv : ‖f p‖ ≲ a) :
    J 0 a f p :=
  JetAt.of_order_zero ((hp.ev.and hd.ev).mono fun h => h.1.cd_iff.mpr h.2)
    (Budget.bound_base.mpr (bound_chart_zero hp hv))

lemma of_Z (hp : Good p) (hd : Ev (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q))
    (hv : ‖f p‖ ≲ a) (hj : ∀ i, J k a (Z i f) p) : J (k + 1) a f p := by
  have he := ev_chart hp hd
  apply jet_of_pd (f := fun z => f (chart p z)) _ (bound_chart_zero hp hv)
  · intro i
    cases i using Fin.cases with
    | zero =>
      exact (unit_smul jet_shift_inv (hj 0).jet).congr
        (he.mono fun h => h.mono fun _ hz => hz.1.pd_zero_chart hz.2.1 hz.2.2)
    | succ i =>
      have h := (hj i.succ).sub ((hp.j_n.apply i).smul_one_left (hj 0))
      exact (unit_smul hp.jet_den_inv h.jet).congr
        (he.mono fun g => g.mono fun _ hz => hz.1.pd_succ_chart hz.2.1 hz.2.2 i)
  · exact he.mono fun h => h.mono fun _ hz => hz.2.2.comp _ hz.1.diff_chart

protected lemma Zpow (hf : J k a f p) (hp : Good p)
    (I : List (Fin 4)) (hl : l + I.length ≤ k) :
    J l a (Zpow I f) p := by
  induction I generalizing l with
  | nil => exact hf.of_le hl
  | cons i I ih =>
    rw [List.length_cons] at hl
    exact (ih (l := l + 1) (by omega)).Z hp i

lemma word (hf : J k a f p) (hp : Good p) (I : List (Fin 4))
    (hl : I.length ≤ k) : ‖Zpow I f p‖ ≲ a :=
  (hf.Zpow hp I (l := 0) (by rwa [zero_add])).val hp

lemma of_word (hp : Good p) (hd : Reg k f p)
    (h : ∀ I : List (Fin 4), I.length ≤ k → ‖Zpow I f p‖ ≲ a) :
    J k a f p := by
  induction k generalizing f with
  | zero => exact of_order_zero hp hd (h [] le_rfl)
  | succ k ih =>
    apply of_Z hp (hd.diff (Nat.succ_pos _)) (h [] (Nat.zero_le _))
    intro i
    apply ih (hd.Z i le_rfl)
    intro I hl
    have he : (I ++ [i]).length ≤ k + 1 := by simpa
    simpa only [Zpow_snoc] using h (I ++ [i]) he

/-! ### Ordinary and good derivatives -/

protected lemma X (hf : J (k + 1) a f p) (hp : Good p) (i : Fin 3) :
    J k ((t p)⁻¹ * a) (X i f) p :=
  (hp.j_t_inv.smul (hf.Z hp i.succ)).congr_inside hp fun _ h => h.X_Z _ _

protected lemma pd (hf : J (k + 1) a f p) (hp : Good p) (i : Fin 4) :
    J k ((Q p)⁻¹ * a) (pd i f) p := by
  have hs : J k a (fun q => ∑ j : Fin 3, n q j • Z j.succ f q) p :=
    .sum fun j => (hp.j_n.apply j).smul_one_left (hf.Z hp j.succ)
  have h0 : J k ((Q p)⁻¹ * a) (pd 0 f) p :=
    (hp.j_Q_inv.smul ((hf.Z hp 0).sub hs)).congr_inside hp fun _ h => h.pd_zero _
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have hb : (t p)⁻¹ ≲ (Q p)⁻¹ := hp.Q_bound.inv_rev (hp.Q_pos.mono fun h => h.ne')
    have hx := (hf.X hp i).mono (hb.mul .rfl)
    exact (hx.sub ((hp.j_n.apply i).smul_one_left h0)).congr_all fun q => pd_succ f q i

protected lemma grad (hf : J (k + 1) a f p) (hp : Good p) :
    J k ((Q p)⁻¹ * a) (grad f) p :=
  .pi fun i => hf.pd hp i

lemma pd_same (hf : J (k + 1) a f p) (hp : Good p) (hq : 1 ≲ Q p) (i : Fin 4) :
    J k a (pd i f) p := by
  have h := hq.inv_rev (ev_const.mpr one_ne_zero)
  apply (hf.pd hp i).mono
  simpa only [inv_one, one_mul] using h.mul (Bound.refl a)

/-- In the region of interest, `Q` is bounded below. Then a conormal bound
implies the same ordinary jet bound. -/
lemma ordinary (hf : J k a f p) (hp : Good p) (hq : 1 ≲ Q p) :
    JetAt .base k a f p := by
  induction k generalizing f with
  | zero =>
    exact JetAt.of_order_zero (hf.reg hp).ev (Budget.bound_base.mpr (hf.val hp))
  | succ k ih =>
    exact jet_of_pd ((hf.reg hp).diff (Nat.succ_pos _)) (hf.val hp)
      (fun i => ih (hf.pd_same hp hq i))

lemma jnorm_bound (hf : J k a f p) (hp : Good p) (hq : 1 ≲ Q p) :
    jnorm k f p ≲ a :=
  Budget.bound_base.mp (hf.ordinary hp hq).bound

end J

/-! ### Composition principle

Say we parameterize points `g y` in the cone near a given parameter `x`,
with two bounds:

* unit conormal length scale in the regularized cone distance:
  a jet bound on `Q (g y)` at the scale of its value;
* a jet bound on `g` at the time scale.

Then conormal jet bounds transport to ordinary jet bounds for the composition.
-/

lemma jet_normalize {x : Hy E} {f : Hy (E → F)}
    (hf : JetAt .base k a f x) :
    JetAt .base k 1 (fun y => a⁻¹ • f y) x := by
  have h : a⁻¹ * a ≲ 1 := by
    apply Bound.of_abs_le
    refine .of_forall ?_
    intro u
    by_cases h : a = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  exact (hf.const_smul (.refl _)).mono (Budget.bound_base.mpr h)

section

variable {g : Hy (F → V 4)} {x : Hy F}

lemma jet_coord_of_parts (hp : Good p) (hx : Ev (g x = p))
    (ht : JetAt .base k (t p) (fun y => t (g y)) x)
    (hn : JetAt .base k 1 (fun y => n (g y)) x)
    (hθ : JetAt .base k (θ p) (fun y => θ (g y)) x) :
    JetAt .base k 1 (fun y => coord p (g y)) x := by
  have ht' : JetAt .base k 1 (fun y => t (g y) / t p - 1) x := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using (jet_normalize ht).sub
      (.const (Budget.bound_base.mpr ((Bound.const 1).abs)))
  have hr : JetAt .base k 1 (fun y => θ p / θ (g y)) x := by
    have hi := jet_inv hθ hp.θ_pos (hx.mono fun h => congrArg _ h)
    simpa only [smul_eq_mul, inv_inv, div_eq_mul_inv] using jet_normalize hi
  have hs : JetAt .base k 1 (fun y => √(θ p / θ (g y))) x := by
    simpa only [Real.sqrt_one] using jet_sqrt hr (ev_const.mpr zero_lt_one)
      ((hx.and hp.θ_pos).mono fun h => by rw [h.1, div_self h.2.ne'])
  exact (ht'.prodMk ((unit_smul hs hn).sub (.const (Budget.bound_base.mpr hp.n_bound)))).map
    (txCLE 3).toContinuousLinearMap

lemma jet_coord (hp : Good p) (hx : Ev (g x = p))
    (hg : JetAt .base k (t p) g x)
    (hq : JetAt .base k (Q p) (fun y => Q (g y)) x) :
    JetAt .base k 1 (fun y => coord p (g y)) x := by
  have ht : JetAt .base k (t p) (fun y => t (g y)) x := hg.apply 0
  have hi := jet_inv ht hp.t_pos (hx.mono fun h => congrArg _ h)
  apply jet_coord_of_parts hp hx ht
  · exact (hi.smul (hg.map (spCLM 3)) (.const k)).mono
      (Budget.bound_base.mpr (.of_ev_eq (hp.t_pos.mono fun h => inv_mul_cancel₀ h.ne')))
  · have h : Ev (θ p = (t p)⁻¹ * Q p) :=
      hp.t_pos.mono fun ht => by rw [← t_mul_θ, inv_mul_cancel_left₀ ht.ne']
    apply ((hi.mul hq (.const k)).mono
      (Budget.bound_base.mpr (SameOrder.of_ev_eq h).2)).congr
    refine ((hx.and hp.t_pos).and ht.cd).mono ?_
    rintro u ⟨⟨he, ht⟩, hc⟩
    have hp' : 0 < t (g x) := he.symm ▸ ht
    exact (hc.continuousAt.eventually (lt_mem_nhds hp')).mono fun y hy => by
      dsimp only
      rw [← t_mul_θ, inv_mul_cancel_left₀ hy.ne']

lemma J.jet_comp (hf : J k a f p) (hp : Good p) (hx : Ev (g x = p))
    (hg : JetAt .base k (t p) g x)
    (hq : JetAt .base k (Q p) (fun y => Q (g y)) x) :
    JetAt .base k a (fun y => f (g y)) x :=
  hf.pullback hp hx (hg.cd.mono fun h => h.continuousAt) (jet_coord hp hx hg hq)

end

lemma J.comp {g : Hy (V 4 → V 4)} (hf : J k a f p) (hp : Good p) (hq : Good q)
    (hx : Ev (g q = p)) (hg : J k (t p) g q)
    (hr : J k (Q p) (fun y => Q (g y)) q) :
    J k a (fun y => f (g y)) q :=
  hf.jet_comp hp (g := fun z => g (chart q z))
    ((hq.ev.and hx).mono fun h => by rw [h.1.chart_zero, h.2]) hg.jet hr.jet

lemma Inside.coord_shift {p z w : V 4} (hp : Inside p)
    (hz : 0 < 1 + t z) (hw : 0 < 1 + t w) :
    coord (chart p z) (chart p w) =
      tx ((1 + t z)⁻¹ * t (w - z)) ((den p z)⁻¹ • sp (w - z)) := by
  have h := hp.chart_inside hz
  rw [← sub_zero (coord _ (chart p w)), ← h.coord_self,
    h.coord_change hp hw, h.coord_change hp hz, add_sub_add_left_eq_sub, ← tx_sub,
    ← mul_sub, ← smul_sub, ← sp_sub, t_chart, ← div_div, div_self hp.t_pos.ne', one_div]
  have e : √(θ (chart p z) / θ p) = (den p z)⁻¹ := by
    rw [hp.θ_chart hz, div_right_comm, div_self hp.θ_pos.ne', one_div, Real.sqrt_inv,
      Real.sqrt_sq (hp.den_pos _).le]
  rw [e]
  rfl

lemma jet_sub_center (x : Hy E) : JetAt .base k 1 (fun y => y - x) x := by
  have h : JetAt .base k 1 (fun y => y) (-x + x) := by
    simp only [neg_add_cancel]
    exact JetAt.of_near contDiffAt_id tendsto_const_nhds
  have h' := JetAt.comp_add_left (x := x) (f := fun y => y) (-x) h
  simpa only [neg_add_eq_sub] using h'

/-- Recenter a conormal bound to a common chart for a patch. -/
lemma J.shift {z : Hy (V 4)} (hf : J k a f (chart p z)) (hp : Good p)
    (hz : Ev (0 < 1 + t z))
    (ht : (1 + t z)⁻¹ ≲ 1) (hd : (den p z)⁻¹ ≲ 1) :
    JetAt .base k a (fun w => f (chart p w)) z := by
  have hb : Good (chart p z) :=
    (hp.ev.and hz).mono fun h => h.1.chart_inside h.2
  have hc : Ev (ContinuousAt (chart p) z) :=
    hp.ev.mono fun h => (h.cd_chart (m := 0)).continuousAt
  apply hf.pullback hb (.of_forall fun {_} => rfl) hc
  have h1 : JetAt .base k 1 (fun w => (1 + t z)⁻¹ * t (w - z)) z :=
    unit_smul (.const (Budget.bound_base.mpr ht.abs)) ((jet_sub_center z).apply 0)
  have h2 : JetAt .base k 1 (fun w => (den p z)⁻¹ • sp (w - z)) z :=
    unit_smul (.const (Budget.bound_base.mpr hd.abs)) ((jet_sub_center z).map (spCLM 3))
  apply ((h1.prodMk h2).map (txCLE 3).toContinuousLinearMap).congr
  exact (hp.ev.and hz).mono fun h =>
    ((cd_shift (m := 0)).continuousAt.eventually (lt_mem_nhds h.2)).mono
      fun _ hw => h.1.coord_shift h.2 hw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
