module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Tail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Static tail chart through Scri

This constructs the gauge on the Schwarzschild end, far out in the wedge.
Cf. PRS V.A.2 (the exact time change there) and VI.A.1 (the cylinder).

Unbent coordinates `p=(Y,x)`. We work via the model retarded time
`-W=T-r`; it extends smoothly through Scri, where indeed it's `ret`.
Its implicit definition involves a logarithmic lag off Scri but is
well-behaved under scaling down to mass zero.

Use `W` for the two small angles determining the cylinder time and
radius (`S`, `Z`). By first order asymptotics under scaling they have
the desired signs of radial derivatives. Then we establish the further
causal and slicing properties and verify the PRS formulas and matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.TailProof

set_option autoImplicit false

noncomputable section

open Set Filter Static Real
open scoped ContDiff Topology FastInstances

open SmoothBranching.Extensions
open scoped RealArith

/-! ### Inverting the logarithmic lag -/

-- w + lag * q(w/r) = N. Here we set v=w/r. The sign of the lag buys
-- invertibility; dividing by r makes the equation scale-independent.

namespace Lag

def q (v : ℝ) : ℝ := 1 - flatCut (v - 1)
def root (p : ℝ × ℝ) := Classical.epsilon fun v => v + p.1 * q v = p.2

variable {a b v : ℝ}

lemma q_cd : ContDiff ℝ ∞ q :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const))

lemma q_mono : Monotone q :=
  fun _ _ h => sub_le_sub_left (smoothTransition.monotone (by rarith [h])) _

lemma q_nn : 0 ≤ q v := sub_nonneg.mpr (smoothTransition.le_one _)

lemma q_zero (h : v ≤ 3 / 10) : q v = 0 :=
  sub_eq_zero.mpr (smoothTransition.one_of_one_le (by rarith [h])).symm

lemma q_one (h : 1 / 2 ≤ v) : q v = 1 := by
  rw [q, flatCut, smoothTransition.zero_of_nonpos (by rarith [h]), sub_zero]

lemma bound (a v : ℝ) : |a * q v| ≤ |a| := by
  rw [abs_mul, abs_of_nonneg q_nn]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (smoothTransition.nonneg _))

lemma eqn (a b : ℝ) : root (a, b) + a * q (root (a, b)) = b := by
  have hc : Continuous fun v => v + a * q v :=
    continuous_id.add (continuous_const.mul q_cd.continuous)
  have hab : b - |a| ≤ b + |a| := by rarith [abs_nonneg a]
  obtain ⟨v, -, hv⟩ := intermediate_value_Icc hab hc.continuousOn
    (show b ∈ _ from ⟨by rarith [(abs_le.mp (bound a (b - |a|))).2],
      by rarith [(abs_le.mp (bound a (b + |a|))).1]⟩)
  exact Classical.epsilon_spec (p := fun v => v + a * q v = b) ⟨v, hv⟩

lemma unique (ha : 0 ≤ a) (h : v + a * q v = b) : root (a, b) = v := by
  have hs : StrictMono fun v => v + a * q v :=
    fun _ _ h => add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (q_mono h.le) ha)
  exact hs.injective ((eqn a b).trans h.symm)

lemma root_cont (ha : 0 ≤ a) : ContinuousAt root (a, b) := by
  have hs {v w : ℝ} : |v - w| ≤ |(v + a * q v) - (w + a * q w)| := by
    rcases le_total v w with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact le_trans (by rarith [mul_le_mul_of_nonneg_left (q_mono h) ha]) (neg_le_abs _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans (by rarith [mul_le_mul_of_nonneg_left (q_mono h) ha]) (le_abs_self _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun p => |p.2 - b| + |a - p.1|) ?_ ?_
  · rintro ⟨c, d⟩
    rw [Real.dist_eq]
    apply hs.trans
    rw [eqn, show root (c, d) + _ - b = d - b + (a - c) * q (root (c, d)) by rarith [eqn c d]]
    exact (abs_add_le ..).trans (add_le_add le_rfl (bound ..))
  · have hc : Continuous fun p : ℝ × ℝ => |p.2 - b| + |a - p.1| := by fun_prop
    simpa using hc.tendsto (a, b)

lemma root_cd (ha : 0 ≤ a) : ContDiffAt ℝ ∞ root (a, b) := by
  let R (t : (ℝ × ℝ) × ℝ) := t.2 + t.1.1 * q t.2 - t.1.2
  have hc : ContDiff ℝ ∞ R :=
    (contDiff_snd.add (contDiff_fst.fst.mul (q_cd.comp contDiff_snd))).sub contDiff_fst.snd
  have eq (p : ℝ × ℝ) : R (p, root p) = 0 := sub_eq_zero.mpr (eqn ..)
  -- Implicit function theorem; here the family in TendsCAt.implicit is constant.
  suffices TendsCAt ∞ (⊤ : Filter Unit) (fun _ => root) root (a, b) from this.contDiffAt
  refine hc.contDiffAt.tendsCAt.implicit (by simp) ?_ ((root_cont ha).tendsto.comp tendsto_snd)
    (root_cont ha) (.of_forall fun _ => eq _) (.of_forall eq)
  let v := root (a, b)
  have hd := ((hasDerivAt_id' v).add
    ((q_cd.differentiable (by simp) v).hasDerivAt.const_mul a)).sub_const b
  change HasDerivAt (fun w => R ((a, b), w)) _ _ at hd
  rw [hd.hasFDerivAt.fderiv]
  have hp := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg ha (q_mono.deriv_nonneg (x := v)))
  exact ⟨.unitsEquivAut ℝ (.mk0 _ hp.ne'), rfl⟩

end Lag

/-! ### Radial signs -/

variable {x : V 3} {m R : ℝ} {p : V 4}

-- For the radial spatial output z • dir x: the angular derivative is
-- already positive-definite; we only need a strict sign on the radial part.

lemma dot_pos (hx : x ≠ 0) {v : V 3} (hv : v ≠ 0) {z z' : ℝ} (hz : 0 < z)
    (h : dir x ⬝ᵥ v ≠ 0 → 0 < z' * (dir x ⬝ᵥ v)) :
    0 < v ⬝ᵥ (z • fderiv ℝ dir x v + z' • dir x) := by
  have hp := inv_pos.mpr (rad_pos_iff.mpr hx)
  rw [fderiv_dir hx]
  simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [← rad_sq, dotProduct_comm v, ← sq]
  by_cases e : dir x ⬝ᵥ v = 0
  · simpa [e] using mul_pos hz (mul_pos hp (pow_pos (rad_pos_iff.mpr hv) 2))
  apply add_pos_of_nonneg_of_pos _ (h e)
  have hcs : |dir x ⬝ᵥ v| ≤ rad v := by
    simpa [rad_dir hx] using abs_dotProduct_le (dir x) v
  exact mul_nonneg hz.le (mul_nonneg hp.le (sub_nonneg.mpr
    (sq_le_sq.mpr (hcs.trans (le_abs_self _)))))

lemma rad_ray (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) : rad (z • dir x) = z := by
  rw [rad_smul, abs_of_pos hz, rad_dir hx, mul_one]

/-! ### Reversible seam chart

On an input consisting of Killing time and isotropic position.
Use the cylinder transformation (without log correction), with a
radially monotone interpolation to identity inside. -/

namespace Seam

def η (s : ℝ) := smoothTransition (4 * s - 3)
def mix (s a b : ℝ) := (1 - η s) * a + η s * b
def j (s : ℝ) := arctan (Raw.areal 1 s) + arctan (Raw.areal 1 s)
def J (s : ℝ) := mix s s (j s)
def Plus (s t : ℝ) := arctan (Raw.areal 1 s + t)
def A (p : V 4) : V 4 :=
  let s := rad (sp p)
  let t := p 0
  let a := Plus s t
  let b := Plus s (-t)
  tx (mix s t (a - b)) (mix s s (a + b) • dir (sp p))
def f (x : V 3) : V 3 := J (rad x) • dir x

variable {s : ℝ}

lemma η_cd : ContDiff ℝ ∞ η :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma η_zero (hs : s ≤ 3 / 4) : η s = 0 := smoothTransition.zero_of_nonpos (by rarith [hs])
lemma η_one (hs : 1 ≤ s) : η s = 1 := smoothTransition.one_of_one_le (by rarith [hs])

lemma mix_zero (hs : s ≤ 3 / 4) (a b : ℝ) : mix s a b = a := by simp [mix, η_zero hs]
lemma mix_one (hs : 1 ≤ s) (a b : ℝ) : mix s a b = b := by simp [mix, η_one hs]

lemma mix_mem {I : Set ℝ} {a b : ℝ} (hi : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I) : mix s a b ∈ I := by
  have hlo : 0 ≤ η s := smoothTransition.nonneg _
  have hhi : η s ≤ 1 := smoothTransition.le_one _
  exact hi ha hb (sub_nonneg.mpr hhi) hlo (sub_add_cancel ..)

lemma areal_eq (hs : 0 < s) : Raw.areal 1 s = s + 1 + s⁻¹ / 4 := by
  unfold Raw.areal
  field_simp
  rarith

lemma j_mem (hs : 0 < s) : j s ∈ Ioo 1 π := by
  have h : 1 < Raw.areal 1 s := by rw [areal_eq hs]; rarith [hs, inv_pos.mpr hs]
  have ha := arctan_strictMono h
  rw [arctan_one] at ha
  constructor
  · unfold j; rarith [ha, two_le_pi]
  · unfold j; rarith [arctan_lt_pi_div_two (Raw.areal 1 s)]

lemma J_mem (hs : 0 < s) : J s ∈ Ioo 0 π := by
  have hj : j s ∈ Ioo 0 π := Ioo_subset_Ioo zero_le_one le_rfl (j_mem hs)
  rcases le_total s 1 with h | h
  · exact mix_mem (convex_Ioo ..) ⟨hs, by rarith [h, two_le_pi]⟩ hj
  · rwa [J, mix_one h]

lemma j_deriv (hs : 3 / 4 ≤ s) : ∃ d, 0 < d ∧ HasDerivAt j d s := by
  have hp : 0 < s := by rarith [hs]
  have hr : HasDerivAt (Raw.areal 1) (1 + - (s ^ 2)⁻¹ / 4) s := by
    refine (((hasDerivAt_id' s).add_const 1).add
      ((hasDerivAt_inv hp.ne').div_const 4)).congr_of_eventuallyEq ?_
    exact (eventually_gt_nhds hp).mono fun _ => areal_eq
  refine ⟨_, ?_, hr.arctan.add hr.arctan⟩
  have : (s ^ 2)⁻¹ < 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    rarith [hs, hs * hs]
  have : 0 < 1 + - (s ^ 2)⁻¹ / 4 := by rarith [this]
  positivity

lemma J_deriv (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt J d s := by
  rcases lt_or_ge s (3 / 4) with hs | hs
  · refine ⟨1, one_pos, (hasDerivAt_id' s).congr_of_eventuallyEq ?_⟩
    exact (eventually_lt_nhds hs).mono fun _ h => mix_zero h.le _ _
  obtain ⟨d, hd, hj⟩ := j_deriv hs
  rcases lt_or_ge 1 s with h | h
  · exact ⟨_, hd, hj.congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun _ h => mix_one h.le _ _)⟩
  have he := (η_cd.differentiable (by simp) s).hasDerivAt
  refine ⟨_, ?_, ((he.const_sub 1).mul (hasDerivAt_id' s)).add (he.mul hj)⟩
  have hm : Monotone η := fun _ _ h => smoothTransition.monotone (by rarith [h])
  have hjs := h.trans (j_mem (by rarith [hs] : 0 < s)).1.le
  have hm' := mul_le_mul_of_nonneg_left hjs (hm.deriv_nonneg (x := s))
  have hp : 0 < mix s 1 d := mix_mem (convex_Ioi _) (show (0 : ℝ) < 1 from one_pos) hd
  unfold mix at hp
  rarith [hm', hp]

lemma near (h : rad (sp p) < 3 / 4) : A =ᶠ[𝓝 p] id := by
  filter_upwards [((continuous_rad.comp continuous_sp).continuousAt
    (x := p)).eventually (eventually_lt_nhds h)] with p hp
  change rad (sp p) < 3 / 4 at hp
  simp [A, mix_zero hp.le]

lemma A_cd : ContDiff ℝ ∞ A := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hx : sp p = 0
  · exact contDiffAt_id.congr_of_eventuallyEq (near (by rw [hx]; norm_num))
  have hs : ContDiffAt ℝ ∞ (fun q => rad (sp q)) p :=
    (contDiffAt_rad hx).comp _ contDiff_sp.contDiffAt
  have he := η_cd.comp_contDiffAt p hs
  have hr : ContDiffAt ℝ ∞ (fun q => Raw.areal 1 (rad (sp q))) p :=
    hs.mul ((contDiffAt_const.add (contDiffAt_const.div (contDiffAt_const.mul hs)
      (mul_pos (by norm_num) (rad_pos_iff.mpr hx)).ne')).pow 2)
  have ht : ContDiffAt ℝ ∞ (fun q => q 0) p := (contDiff_apply ..).contDiffAt
  have ha := (hr.add ht).arctan
  have hb := (hr.add ht.neg).arctan
  exact (((contDiffAt_const.sub he).mul ht).add (he.mul (ha.sub hb))).tx
    ((((contDiffAt_const.sub he).mul hs).add (he.mul (ha.add hb))).smul
      ((contDiffAt_dir hx).comp p contDiff_sp.contDiffAt))

lemma flip (t : ℝ) (x : V 3) :
    A (tx (-t) x) = tx (-(A (tx t x) 0)) (sp (A (tx t x))) := by
  simp only [A, tx_zero, sp_tx, neg_neg]
  rw [add_comm (Plus _ (-t))]
  congr 1
  unfold mix
  rarith

lemma base (x : V 3) : A (tx 0 x) = tx 0 (f x) := by
  simp [A, Plus, f, J, j, mix]

lemma f_cd : ContDiff ℝ ∞ f := by
  have : f = fun x => sp (A (tx 0 x)) := by ext; simp [base]
  rw [this]
  exact (A_cd.comp (contDiff_const.tx contDiff_id)).sp

lemma f_rad (hx : x ≠ 0) : rad (f x) ∈ Ioo 0 π := by
  have h := J_mem (rad_pos_iff.mpr hx)
  rw [f, rad_ray hx h.1]
  exact h

lemma f_pos (x : V 3) {v : V 3} (hv : v ≠ 0) : 0 < v ⬝ᵥ fderiv ℝ f x v := by
  by_cases hx : x = 0
  · have : f =ᶠ[𝓝 x] id := by
      filter_upwards [(continuous_rad.continuousAt (x := x)).eventually
        (eventually_lt_nhds (show rad x < 3 / 4 by rw [hx]; norm_num))] with x h
      rw [f, J, mix_zero h.le, rad_smul_dir, id_eq]
    rw [this.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, ← rad_sq]
    exact pow_pos (rad_pos_iff.mpr hv) _
  obtain ⟨d, hd, hj⟩ := J_deriv (rad x)
  have hf := hj.hasFDerivAt.comp x (differentiableAt_rad hx).hasFDerivAt
  rw [show f = (J ∘ rad (n := 3)) • dir (n := 3) from rfl, fderiv_smul hf.differentiableAt
    (differentiableAt_dir hx), hf.fderiv]
  apply dot_pos hx hv (J_mem (rad_pos_iff.mpr hx)).1
  intro h
  change 0 < (fderiv ℝ rad x v * d) * _
  rw [fderiv_rad hx]
  rw [mul_comm _ d, mul_assoc, ← sq]
  exact mul_pos hd (sq_pos_of_ne_zero h)

lemma time_deriv (x : V 3) :
    ∃ c, 0 < c ∧ HasDerivAt (fun t => (A (tx t x)) 0) c 0 := by
  simp only [A, sp_tx, tx_zero]
  let r := Raw.areal 1 (rad x)
  have ha := ((hasDerivAt_id' (0 : ℝ)).const_add r).arctan
  have hb := ((hasDerivAt_id' (0 : ℝ)).neg.const_add r).arctan
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - η (rad x))).add
    ((ha.sub hb).const_mul (η (rad x)))
  refine ⟨_, ?_, hd⟩
  apply mix_mem (convex_Ioi (0 : ℝ)) <;> rw [mem_Ioi]
  · exact one_pos
  · apply sub_pos.mpr
    apply lt_trans (b := 0)
    · exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
    · positivity

lemma time (x : V 3) :
    ∃ c, 0 < c ∧ ∀ h, (fderiv ℝ A (tx 0 x) h) 0 = c * h 0 := by
  obtain ⟨c, hc, hd⟩ := time_deriv x
  let P : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let i : V 3 →L[ℝ] V 4 :=
    (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 3))
  have ha := P.hasFDerivAt.comp _ (A_cd.differentiable (by simp) (tx 0 x)).hasFDerivAt
  let D := P.comp (fderiv ℝ A (tx 0 x))
  have ha' : HasFDerivAt (P ∘ A) D ((fun t => tx t x) 0) := ha
  have ht' := ha'.comp_hasDerivAt 0 (hasDerivAt_tx_left' 0 x)
  have ht := ht'.unique hd
  have hs := (show HasFDerivAt (P ∘ A) D (i x) from ha).comp x i.hasFDerivAt
  rw [show (P ∘ A) ∘ i = fun _ => 0 from funext fun y =>
    show A (tx 0 y) 0 = 0 by rw [base, tx_zero]] at hs
  refine ⟨c, hc, fun h => ?_⟩
  have hv : D (i (sp h)) = 0 := DFunLike.congr_fun (hs.unique (hasFDerivAt_const ..)) (sp h)
  have e : h 0 • Pi.single 0 1 + i (sp h) = h := by
    change _ + tx 0 _ = h
    rw [← tx_single_zero, ← tx_smul, ← tx_add]; simp
  change D h = _
  nth_rw 1 [← e]
  rw [map_add, map_smul, ht, hv, add_zero, smul_eq_mul, mul_comm]

end Seam

/-! ### Outgoing time -/

def N (m : ℝ) (p : V 4) := -ret m (sp p)
def lag (m : ℝ) (p : V 4) := Raw.star m (r m p) - r m p

/-- `r - T`, where `T` solves the implicit lag equation. -/
def W (m : ℝ) (p : V 4) :=
  if 0 < p 0 then
    r m p * Lag.root (lag m p / r m p, N m p / r m p)
  else N m p

lemma exp_t (hx : sp p ≠ 0) : exp (Far.t p) = (rad (sp p))⁻¹ := by
  rw [← Far.exp_neg_t hx, exp_neg, inv_inv]

lemma y_eq (hx : sp p ≠ 0) : Far.y p = p 0 / rad (sp p) := by
  rw [Far.y, exp_t hx, mul_comm, div_eq_mul_inv]

lemma star_eq {s : ℝ} (hs : 2 * m < s) :
    Raw.star m s = s + 2 * m * log ((s - 2 * m) / (2 * m)) := by
  by_cases h : 2 * m = 0
  · simp [Raw.star, Raw.entropy, h]
  · rw [Raw.star, Raw.entropy, Real.log_div (sub_pos.mpr hs).ne' h]
    rarith

lemma N_flat : N 0 p = rad (sp p) := by
  simp [N, ret, Raw.star, Raw.entropy, Raw.areal]

lemma star_smul {c s : ℝ} (hc : 0 < c) (hs : 2 * m < s) :
    Raw.star (c * m) (c * s) = c * Raw.star m s := by
  rw [star_eq hs, star_eq (by rw [mul_left_comm]; exact mul_lt_mul_of_pos_left hs hc),
    mul_left_comm 2 c, ← mul_sub, mul_div_mul_left _ _ hc.ne']
  rarith

lemma N_dil {c : ℝ} (hc : 0 < c) (hp : Zone m p) :
    N (c * m) (dil c p) = c * N m p := by
  have hmr := hp.outer.rad_pos
  have hma := hp.outer.1
  have ha : 2 * m < Raw.areal m (rad (sp p)) := by
    unfold Raw.areal
    exact lt_of_lt_of_le (by rarith [hma, hp.outer.2] : 2 * m < rad (sp p))
      (le_mul_of_one_le_right hmr.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  simp only [N, ret, sp_dil, rad_smul, abs_of_pos hc, neg_neg]
  rw [← star_smul hc ha]
  simp only [Raw.areal, mul_left_comm (2 : ℝ) c, mul_div_mul_left _ _ hc.ne', mul_assoc]

lemma y_dil {c : ℝ} (hc : 0 < c) (hx : sp p ≠ 0) :
    Far.y (dil c p) = Far.y p / c := by
  rw [y_eq hx, y_eq (by rw [sp_dil]; exact smul_ne_zero hc.ne' hx), dil_zero,
    sp_dil, rad_smul, abs_of_pos hc]
  simp [div_eq_mul_inv, mul_assoc]

variable [Static.API]

lemma W_dil {c : ℝ} (hc : 0 < c) (hp : Zone m p) :
    W (c * m) (dil c p) = c * W m p := by
  unfold W
  rw [dil_zero, N_dil hc hp]
  split
  · rename_i hy
    have hr : r (c * m) (dil c p) = c * r m p := by
      rw [r, r, L_dil hc, y_dil hc hp.sp_ne, div_div_eq_mul_div, mul_comm _ c, mul_div_assoc]
    rw [lag, lag, hr, star_smul hc (hp.interiorFacts hy).r_lower, ← mul_sub,
      mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne', mul_assoc]
  · rfl

lemma L_pos (hp : Zone m p) : 0 < L m p :=
  lt_trans (by norm_num) hp.zoneFacts.L_lower

lemma r_pos (hp : Zone m p) (hy : 0 < p 0) : 0 < r m p :=
  div_pos (L_pos hp) (Far.y_pos.mpr hy)

lemma lag_nn (hp : Zone m p) (hy : 0 < p 0) : 0 ≤ lag m p := by
  rw [lag, star_eq (hp.interiorFacts hy).r_lower, add_sub_cancel_left]
  rcases hp.outer.1.eq_or_lt with hm | hm
  · rw [← hm]; norm_num
  have hr : 4 * m ≤ r m p := by
    rw [r, le_div_iff₀ (Far.y_pos.mpr hy), y_eq hp.sp_ne, ← mul_div_assoc,
      div_le_iff₀ hp.outer.rad_pos]
    rarith [hp.outer.2, hp.2.2 * hm, hp.zoneFacts.L_lower * hp.outer.rad_pos, hm]
  exact mul_nonneg (by positivity) (Real.log_nonneg
    ((le_div_iff₀ (by positivity)).mpr (by rarith [hr])))

lemma W_eq (hp : Zone m p) (hy : 0 < p 0) (v : ℝ) :
    W m p = v ↔ v + lag m p * Lag.q (v / r m p) = N m p := by
  have hr := r_pos hp hy
  rw [W, ite_eq_left hy, mul_comm, ← eq_div_iff hr.ne']
  rw [← div_left_inj' hr.ne' (a := v + _) (b := N m p), add_div, mul_div_right_comm]
  exact ⟨fun h => h ▸ Lag.eqn .., Lag.unique (div_nonneg (lag_nn hp hy) hr.le)⟩

lemma W_eq_N (hp : Zone m p) (hb : N m p * Far.y p / L m p ≤ 3 / 10) : W m p = N m p := by
  by_cases hy : 0 < p 0
  · rw [W_eq hp hy, r, div_div_eq_mul_div, Lag.q_zero hb, mul_zero, add_zero]
  · exact ite_eq_right hy

lemma W_flat (hp : Zone 0 p) : W 0 p = rad (sp p) := by
  by_cases hy : 0 < p 0
  · rw [W_eq hp hy, N_flat]; simp [lag, Raw.star, Raw.entropy]
  · rw [W, ite_eq_right hy, N_flat]

lemma W_bottom (hx : Outer m x) : W m (bottom m x) = r m (bottom m x) := by
  have hy : 0 < bottom m x 0 := lt_trans (by norm_num) hx.outerFacts.F_lower
  have hp := hx.outerFacts.bottom_zone
  rw [W_eq hp hy, div_self (r_pos hp hy).ne', Lag.q_one (by norm_num), lag,
    mul_one, add_sub_cancel, hx.bottomFacts.r_bottom, N, ret, sp_bottom, neg_neg]

/-! ### Smoothness through the flat limit -/

abbrev Regular (f : ℝ → V 4 → ℝ) (m : ℝ) (p : V 4) :=
  TendsCAt ∞ (𝓝[≥] m) f (f m) p

omit [Static.API] in
lemma regular_congr {f g : ℝ → V 4 → ℝ} (hf : Regular f m p)
    (he : ∀ᶠ z in (𝓝[≥] m) ×ˢ 𝓝 p, f z.1 z.2 = g z.1 z.2) : Regular g m p := by
  have hm : Tendsto (fun _ => m) (𝓝 p) (𝓝[≥] m) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_const_nhds
      (.of_forall fun _ => mem_Ici.mpr le_rfl)
  exact hf.congr he ((hm.prodMk tendsto_id).eventually he)

omit [Static.API] in
lemma eventually_zone (hp : Zone m p) :
    ∀ᶠ z in (𝓝[≥] m) ×ˢ 𝓝 p, Zone z.1 z.2 := by
  have ht : Tendsto (fun z => z.1) ((𝓝[≥] m) ×ˢ 𝓝 p) (𝓝 m) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hx := (continuous_rad.comp continuous_sp).tendsto p
  filter_upwards [tendsto_fst.eventually (eventually_mem_nhdsWithin),
    (tendsto_const_nhds.mul ht).eventually_lt (hx.comp tendsto_snd) hp.outer.2,
    tendsto_snd.eventually hp.eventually] with z hz hx hy
  exact ⟨⟨hp.outer.1.trans hz, hx⟩, hy.2⟩

lemma L_reg (hp : Zone m p) : Regular L m p :=
  hp.zoneFacts.L_smooth.tends.filter_mono nhdsWithin_le_nhds

lemma N_reg (hp : Zone m p) : Regular N m p :=
  ((contDiff_sp.contDiffAt.tendsCAt.andThen hp.outer.outerFacts.ret_smooth.tends).neg).filter_mono
    nhdsWithin_le_nhds

-- At Y=0 we use that W=N on an entire (relative) neighborhood; for Y>0
-- use implicit smoothness even at zero lag.

lemma W_reg (hp : Zone m p) : Regular W m p := by
  have hn := N_reg hp
  have hy₀ := (continuous_apply 0).tendsto p
  rcases lt_trichotomy (p 0) 0 with hy | hy | hy
  · apply regular_congr hn
    filter_upwards [tendsto_snd.eventually (hy₀.eventually (eventually_lt_nhds hy))] with z h
    rw [W, ite_eq_right h.not_gt]
  · have hb := ((hn.mul (Far.contDiffAt_y hp.sp_ne).tendsCAt).div (L_reg hp)
      (L_pos hp).ne').tendsto
    have hb₀ : N m p * Far.y p / L m p < 3 / 10 := by
      rw [Far.y_eq_zero.mpr hy]
      norm_num
    apply regular_congr hn
    filter_upwards [eventually_zone hp, hb.eventually (eventually_lt_nhds hb₀)] with z hz hb
    exact (W_eq_N hz hb.le).symm
  · have hi := hp.interiorFacts hy
    have hr : Regular r m p := hi.r_smooth.tends.filter_mono nhdsWithin_le_nhds
    have hm : Tendsto id (𝓝[≥] m) (𝓝 m) := tendsto_id.mono_right nhdsWithin_le_nhds
    have h₂ : Regular (fun m _ => 2 * m) m p :=
      tendsCAt_const (tendsto_const_nhds.mul hm)
    have he : Regular (fun m _ => Raw.entropy (2 * m)) m p :=
      tendsCAt_const ((Static.API.massPar_continuous.snd.tendsto m).comp hm)
    have hlog := (hr.sub h₂).post (Real.contDiffAt_log.mpr (sub_pos.mpr hi.r_lower).ne')
    have hl : Regular lag m p := ((hr.add (h₂.mul hlog)).add he).sub hr
    have hr₀ := r_pos hp hy
    have ha := (hl.div hr hr₀.ne').prodMk (hn.div hr hr₀.ne')
    apply regular_congr (hr.mul (ha.post (Lag.root_cd (div_nonneg (lag_nn hp hy) hr₀.le))))
    filter_upwards [tendsto_snd.eventually (hy₀.eventually (eventually_gt_nhds hy))] with z h
    rw [W, ite_eq_left h]

/-! ### The two small angles

Defined with the mass as scale (positive mass; the target scale
and mass are both 1). In our physical region at unit mass we have
a=1/(r−T), b=1/(r+T); b=0 on Scri.
The arctangents give coordinates, invariant under rescaling; W and D,
the key denominators of these formulas, are controlled in the flat limit.
-/

def D (m : ℝ) (p : V 4) := 2 * L m p - Far.y p * W m p
def a (m : ℝ) (p : V 4) := (W m p)⁻¹
def b (m : ℝ) (p : V 4) := Far.y p / D m p
def angle (f : ℝ → V 4 → ℝ) (m : ℝ) (p : V 4) := arctan (m * f m p)

/-- Cylinder time and radius in unbent coordinates. -/
def S (m : ℝ) (p : V 4) := angle a m p - angle b m p
def Z (m : ℝ) (p : V 4) := π - (angle a m p + angle b m p)

lemma D_reg (hp : Zone m p) : Regular D m p :=
  (tendsCAt_fixed.mul (L_reg hp)).sub
    ((Far.contDiffAt_y hp.sp_ne).tendsCAt.mul (W_reg hp))

lemma D_dil {c : ℝ} (hc : 0 < c) (hp : Zone m p) :
    D (c * m) (dil c p) = D m p := by
  rw [D, D, L_dil hc, y_dil hc hp.sp_ne, W_dil hc hp,
    ← mul_assoc, div_mul_cancel₀ _ hc.ne']

lemma D_flat (hp : Zone 0 p) : D 0 p = 2 := by
  rw [D, Static.API.L_flat hp, y_eq hp.sp_ne, W_flat hp,
    div_mul_cancel₀ _ hp.outer.rad_pos.ne']
  rarith

structure Safe (m : ℝ) (p : V 4) : Prop where
  zone : Zone m p
  w : 0 < W m p
  d : 0 < D m p

lemma safe_flat (hp : Zone 0 p) : Safe 0 p :=
  ⟨hp, by rw [W_flat hp]; exact hp.outer.rad_pos, by rw [D_flat hp]; norm_num⟩

lemma Safe.dilates (hp : Safe m p) {c : ℝ} (hc : 0 < c) :
    Safe (c * m) (dil c p) :=
  ⟨(zone_dil hc).mpr hp.zone, by rw [W_dil hc hp.zone]; exact mul_pos hc hp.w,
    by rw [D_dil hc hp.zone]; exact hp.d⟩

lemma Safe.near (hp : Safe m p) : ∀ᶠ q in 𝓝 p, Safe m q := by
  filter_upwards [hp.zone.eventually,
    (W_reg hp.zone).contDiffAt.continuousAt.eventually (eventually_gt_nhds hp.w),
    (D_reg hp.zone).contDiffAt.continuousAt.eventually (eventually_gt_nhds hp.d)]
    with q h hw hd using ⟨h, hw, hd⟩

lemma Safe.reg_a (hp : Safe m p) : Regular a m p :=
  (W_reg hp.zone).inv hp.w.ne'

lemma Safe.reg_b (hp : Safe m p) : Regular b m p :=
  (Far.contDiffAt_y hp.zone.sp_ne).tendsCAt.div (D_reg hp.zone) hp.d.ne'

omit [Static.API] in
lemma angle_reg {f : ℝ → V 4 → ℝ} (hf : Regular f m p) :
    Regular (angle f) m p :=
  ((tendsCAt_const (tendsto_id.mono_right nhdsWithin_le_nhds)).mul hf).post
    contDiff_arctan.contDiffAt

lemma Safe.reg_S (hp : Safe m p) : Regular S m p :=
  (angle_reg hp.reg_a).sub (angle_reg hp.reg_b)

lemma Safe.reg_Z (hp : Safe m p) : Regular Z m p :=
  tendsCAt_fixed.sub ((angle_reg hp.reg_a).add (angle_reg hp.reg_b))

lemma Safe.diff_S (hp : Safe m p) : DifferentiableAt ℝ (S m) p :=
  hp.reg_S.contDiffAt.differentiableAt (by simp)

lemma Safe.diff_Z (hp : Safe m p) : DifferentiableAt ℝ (Z m) p :=
  hp.reg_Z.contDiffAt.differentiableAt (by simp)

lemma angles_dil {c : ℝ} (hc : 0 < c) (hp : Zone m p) :
    S (c * m) (dil c p) = S m p ∧ Z (c * m) (dil c p) = Z m p := by
  have ha : angle a (c * m) (dil c p) = angle a m p := by
    unfold angle a
    rw [W_dil hc hp, ← div_eq_mul_inv, mul_div_mul_left _ _ hc.ne', div_eq_mul_inv]
  have hb : angle b (c * m) (dil c p) = angle b m p := by
    unfold angle b
    rw [D_dil hc hp, y_dil hc hp.sp_ne, div_right_comm, mul_comm c, mul_assoc,
      mul_div_cancel₀ _ hc.ne']
  rw [S, S, Z, Z, ha, hb]
  exact ⟨rfl, rfl⟩

/-! ### The radial derivative tests, by scaling -/

def e₀ : V 4 := Pi.single 0 1

structure Good (m : ℝ) (p : V 4) : Prop extends Safe m p where
  zpos : 0 < Z m p
  Sp : fderiv ℝ (S m) p p < 0
  Se : fderiv ℝ (S m) p e₀ < 0
  Zp : 0 < fderiv ℝ (Z m) p p
  Ze : fderiv ℝ (Z m) p e₀ < 0

lemma Good.dilates (hp : Good m p) {c : ℝ} (hc : 0 < c) :
    Good (c * m) (dil c p) := by
  have hs := hp.toSafe.dilates hc
  have hd : ∃ L : V 4 →L[ℝ] V 4, ⇑L = dil c :=
    ⟨(txCLE 3).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj 0).prod (c • spCLM 3)), rfl⟩
  obtain ⟨d, hd⟩ := hd
  have hd' : HasFDerivAt (dil c) d p := hd ▸ d.hasFDerivAt
  have he : dil c e₀ = e₀ := by simp [dil, e₀, sp_single_zero, tx_single_zero]
  have hev := hp.zone.eventually.mono fun _ => angles_dil hc
  have tr (f : ℝ → V 4 → ℝ) (hf : DifferentiableAt ℝ (f (c * m)) (dil c p))
      (heq : f (c * m) ∘ dil c =ᶠ[𝓝 p] f m) (v : V 4) :
      fderiv ℝ (f (c * m)) (dil c p) (dil c v) = fderiv ℝ (f m) p v := by
    rw [← heq.fderiv_eq, (hf.hasFDerivAt.comp p hd').fderiv,
      ContinuousLinearMap.comp_apply, hd]
  have s := tr S hs.diff_S (hev.mono fun _ h => h.1)
  have z := tr Z hs.diff_Z (hev.mono fun _ h => h.2)
  exact ⟨hs, (angles_dil hc hp.zone).2.symm ▸ hp.zpos,
    by rw [s]; exact hp.Sp,
    by rw [← he, s]; exact hp.Se,
    by rw [z]; exact hp.Zp,
    by rw [← he, z]; exact hp.Ze⟩

-- Angle derivative divided by mass, with limit given by the flat
-- derivative of the corresponding a or b.

def slope (f : ℝ → V 4 → ℝ) (m : ℝ) (p v : V 4) :=
  (1 + (m * f m p) ^ 2)⁻¹ * fderiv ℝ (f m) p v

omit [Static.API] in
lemma slope_tends {f : ℝ → V 4 → ℝ} (hf : Regular f 0 p) {v : V 4 → V 4}
    (hv : ContDiff ℝ ∞ v) :
    Tendsto (fun z => slope f z.1 z.2 (v z.2)) ((𝓝[≥] 0) ×ˢ 𝓝 p)
      (𝓝 (fderiv ℝ (f 0) p (v p))) := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).clm_apply hv.contDiffAt.tendsCAt).tendsto
  have hm := (tendsto_fst.mono_right nhdsWithin_le_nhds).mul hf.tendsto
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).add (hm.pow 2)).inv₀ (by positivity)
  simpa only [zero_mul, sq, add_zero, inv_one, one_mul, slope, Function.comp_def]
    using hs.mul hd

omit [Static.API] in
lemma angle_slope {f : ℝ → V 4 → ℝ} (hf : Regular f m p) (v : V 4) :
    fderiv ℝ (angle f m) p v = m * slope f m p v := by
  have hd := ((hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.const_mul m).arctan
  unfold angle slope
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, one_div]
  rarith

lemma good_of_slope (hp : Safe m p) (hm : 0 < m) (hz : 0 < Z m p)
    (hn : |slope b m p p| < -slope a m p p)
    (he : |slope a m p e₀| < slope b m p e₀) : Good m p := by
  have da := (angle_reg hp.reg_a).contDiffAt.differentiableAt (by simp)
  have db := (angle_reg hp.reg_b).contDiffAt.differentiableAt (by simp)
  have s (v) : fderiv ℝ (S m) p v = m * (slope a m p v - slope b m p v) := by
    unfold S
    rw [fderiv_fun_sub da db, sub_apply, angle_slope hp.reg_a,
      angle_slope hp.reg_b, mul_sub]
  have z (v) : fderiv ℝ (Z m) p v = -(m * (slope a m p v + slope b m p v)) := by
    unfold Z
    rw [fderiv_const_sub, fderiv_fun_add da db, neg_apply,
      add_apply, angle_slope hp.reg_a, angle_slope hp.reg_b, mul_add]
  have hn' := abs_lt.mp hn
  have he' := abs_lt.mp he
  refine ⟨hp, hz, ?_, ?_, ?_, ?_⟩
  · rw [s]; exact mul_neg_of_pos_of_neg hm (by rarith [hn'.1])
  · rw [s]; exact mul_neg_of_pos_of_neg hm (by rarith [he'.2])
  · rw [z, neg_pos]; exact mul_neg_of_pos_of_neg hm (by rarith [hn'.2])
  · rw [z, neg_neg_iff_pos]; exact mul_pos hm (by rarith [he'.1])

lemma slope_flat (hp : Zone 0 p) :
    |fderiv ℝ (b 0) p p| < -(fderiv ℝ (a 0) p p) ∧
      |fderiv ℝ (a 0) p e₀| < fderiv ℝ (b 0) p e₀ := by
  have da (v) : fderiv ℝ (a 0) p v = exp (Far.t p) * (Far.dt p ⬝ᵥ v) := by
    have he : a 0 =ᶠ[𝓝 p] fun q => exp (Far.t q) :=
      hp.eventually.mono fun _ h => by rw [a, W_flat h, ← exp_t h.sp_ne]
    rw [he.fderiv_eq, (Far.differentiableAt_t hp.sp_ne).hasFDerivAt.exp.fderiv,
      smul_apply, Far.fderiv_t, smul_eq_mul]
  have db (v) : fderiv ℝ (b 0) p v = (Far.dy p ⬝ᵥ v) / 2 := by
    have he : b 0 =ᶠ[𝓝 p] fun q => (2 : ℝ)⁻¹ * Far.y q :=
      hp.eventually.mono fun _ h => by rw [b, D_flat h, div_eq_mul_inv, mul_comm]
    rw [he.fderiv_eq,
      ((Far.differentiableAt_y hp.sp_ne).hasFDerivAt.const_mul _).fderiv,
      smul_apply, Far.fderiv_y, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have dn : Far.dt p ⬝ᵥ p = -1 := by
    rw [Far.dt_dot hp.sp_ne, ← rad_sq, neg_div,
      div_self (pow_ne_zero _ hp.outer.rad_pos.ne')]
  simp [da, db, e₀, Far.dy_dot hp.sp_ne, dn, Far.dt_zero hp.sp_ne,
    exp_pos]

lemma good_near (hp : Zone 0 p) {z : ℝ} (hz : z < π) :
    ∀ᶠ x in (𝓝[≥] 0) ×ˢ 𝓝 p, 0 < x.1 → Good x.1 x.2 ∧ z < Z x.1 x.2 := by
  have hs := safe_flat hp
  have hZ : max z 0 < Z 0 p := by simpa [Z, angle] using max_lt hz pi_pos
  have hn := (slope_tends hs.reg_b contDiff_id).abs.eventually_lt
    (slope_tends hs.reg_a contDiff_id).neg (slope_flat hp).1
  have he := (slope_tends hs.reg_a contDiff_const).abs.eventually_lt
    (slope_tends hs.reg_b contDiff_const) (slope_flat hp).2
  filter_upwards [eventually_zone hp,
    (W_reg hp).tendsto.eventually (eventually_gt_nhds hs.w),
    (D_reg hp).tendsto.eventually (eventually_gt_nhds hs.d),
    hs.reg_Z.tendsto.eventually (eventually_gt_nhds hZ), hn, he]
    with x hp hw hd hz hn he hm
  obtain ⟨hz, hz0⟩ := max_lt_iff.mp hz
  exact ⟨good_of_slope ⟨hp, hw, hd⟩ hm hz0 hn he, hz⟩

-- `Good` for small positive mass and rad x = 1, uniformly by compactness,
-- hence for unit mass and large rad x.

lemma good_tail {z : ℝ} (hz : z < π) (r₀ : ℝ) :
    ∃ M > r₀, ∀ p : V 4, M ≤ rad (sp p) → p 0 ∈ Icc 0 (21 / 10) →
      Good 1 p ∧ z < Z 1 p := by
  let K := txCLE 3 '' (Icc 0 (21 / 10) ×ˢ {x | rad x = 1})
  have hk : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_eq _)).image (txCLE 3).continuous
  have hk' : ∀ p ∈ K, Zone 0 p := by
    rintro _ ⟨⟨t, x⟩, ⟨⟨ht, ht'⟩, hx⟩, rfl⟩
    change Zone 0 (tx t x)
    change rad x = 1 at hx
    constructor
    · rw [sp_tx]
      exact ⟨le_rfl, by rw [hx]; norm_num⟩
    · rw [tx_zero]
      constructor <;> rarith [ht, ht']
  have hl : ∀ᶠ x in (𝓝[≥] 0) ×ˢ 𝓝ˢ K, 0 < x.1 → Good x.1 x.2 ∧ z < Z x.1 x.2 :=
    hk.mem_prod_nhdsSet_of_forall fun p hp => good_near (hk' p hp) hz
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝[≥] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (((eventually_gt_atTop r₀).and (eventually_gt_atTop 0)).and (hi.eventually hl.curry))
  refine ⟨M, (hM M le_rfl).1.1, fun p hp hy => ?_⟩
  let c := rad (sp p)
  obtain ⟨⟨-, hc⟩, hl⟩ := hM c hp
  have hpk : dil c⁻¹ p ∈ K := by
    refine ⟨(p 0, c⁻¹ • sp p), ⟨hy, ?_⟩, rfl⟩
    change rad (c⁻¹ • sp p) = 1
    rw [rad_smul, abs_of_pos (inv_pos.mpr hc)]
    exact inv_mul_cancel₀ hc.ne'
  obtain ⟨hg, hz⟩ := hl.self_of_nhdsSet _ hpk (inv_pos.mpr hc)
  have ht := And.intro (hg.dilates hc)
    (hz.trans_eq (angles_dil hc hg.zone).2.symm)
  have he : dil c (dil c⁻¹ p) = p := by
    rw [dil, sp_dil, dil_zero, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, tx_sp]
  exact (by simpa only [mul_inv_cancel₀ hc.ne', he] using ht)

/-! ### Radial symmetry and causal signs -/

section
omit [Static.API]

lemma d_tx {t : V 4 → ℝ} {x : V 4 → V 3}
    (ht : DifferentiableAt ℝ t p) (hx : DifferentiableAt ℝ x p) (v : V 4) :
    fderiv ℝ (fun q => tx (t q) (x q)) p v =
      tx (fderiv ℝ t p v) (fderiv ℝ x p v) := by
  have hd := (txCLE 3).hasFDerivAt.comp p (ht.hasFDerivAt.prodMk hx.hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv v

-- Coefficients on the radial basis p and e₀ (along angular directions);
-- causal rays require same-sign coefficients by the double-null metric.

def α (p v : V 4) := -(Far.dt p ⬝ᵥ v)
def β (p v : V 4) := rad (sp p) * (Far.dy p ⬝ᵥ v)

lemma α_eq (hx : sp p ≠ 0) (v : V 4) :
    α p v = (dir (sp p) ⬝ᵥ sp v) / rad (sp p) := by
  rw [α, Far.dt_dot hx, dir, smul_dotProduct, smul_eq_mul]
  rw [neg_div, neg_neg, sq, div_mul_eq_div_div, div_eq_mul_inv (sp _ ⬝ᵥ _), mul_comm (sp _ ⬝ᵥ _)]

lemma β_eq (hx : sp p ≠ 0) (v : V 4) : β p v = v 0 - α p v * p 0 := by
  rw [β, Far.dy_dot hx, exp_t hx, mul_inv_cancel_left₀ (rad_pos_iff.mpr hx).ne', α]
  rarith

def proj (p q : V 4) := tx (q 0) (rad (sp q) • dir (sp p))

lemma proj_self : proj p p = p := by simp [proj]

lemma d_radial (hx : sp p ≠ 0) {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f p)
    (hr : ∀ q, f (proj p q) = f q) (v : V 4) :
    fderiv ℝ f p v = α p v * fderiv ℝ f p p + β p v * fderiv ℝ f p e₀ := by
  let i := (ContinuousLinearMap.id ℝ ℝ).smulRight (dir (sp p))
  have hd := (txCLE 3).hasFDerivAt.comp p ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).prodMk
    (i.hasFDerivAt.comp p ((differentiableAt_rad hx).hasFDerivAt.comp p (spCLM 3).hasFDerivAt)))
  change HasFDerivAt (proj p) _ p at hd
  have hf' : HasFDerivAt f (fderiv ℝ f p) (proj p p) := proj_self.symm ▸ hf.hasFDerivAt
  have hc := hf'.comp p hd
  rw [show f ∘ proj p = f from funext hr] at hc
  refine (DFunLike.congr_fun hc.fderiv v).trans ?_
  change fderiv ℝ f p (tx (v 0) (fderiv ℝ rad (sp p) (sp v) • dir (sp p))) = _
  have he : tx (v 0) ((dir (sp p) ⬝ᵥ sp v) • dir (sp p)) = α p v • p + β p v • e₀ := by
    conv_rhs =>
      lhs; rhs; rw [← tx_sp p]
    rw [e₀, ← tx_single_zero, ← tx_smul, ← tx_smul, ← tx_add, β_eq hx,
      mul_one, add_sub_cancel, smul_zero, add_zero, α_eq hx, dir, smul_smul, div_eq_mul_inv]
  rw [fderiv_rad hx, he, map_add, map_smul, map_smul]
  rfl

lemma SZ_proj (hx : sp p ≠ 0) (m : ℝ) (q : V 4) :
    S m (proj p q) = S m q ∧ Z m (proj p q) = Z m q := by
  have ht : proj p q 0 = q 0 := rfl
  have hr : rad (sp (proj p q)) = rad (sp q) := by
    rw [proj, sp_tx, rad_smul, rad_dir hx, mul_one, abs_of_nonneg (rad_nonneg _)]
  have hy : Far.y (proj p q) = Far.y q := by simp only [Far.y, Far.t, hr, ht]
  have hl : L m (proj p q) = L m q := by simp only [L, z, hr, ht]
  have hw : W m (proj p q) = W m q := by simp only [W, lag, N, ret, r, hl, hy, ht, hr]
  simp only [S, Z, angle, a, b, D, hw, hy, hl, and_self]

end

lemma Safe.d_S (hp : Safe m p) (v : V 4) :
    fderiv ℝ (S m) p v =
      α p v * fderiv ℝ (S m) p p + β p v * fderiv ℝ (S m) p e₀ :=
  d_radial hp.zone.sp_ne hp.diff_S (fun q => (SZ_proj hp.zone.sp_ne m q).1) v

lemma Safe.d_Z (hp : Safe m p) (v : V 4) :
    fderiv ℝ (Z m) p v =
      α p v * fderiv ℝ (Z m) p p + β p v * fderiv ℝ (Z m) p e₀ :=
  d_radial hp.zone.sp_ne hp.diff_Z (fun q => (SZ_proj hp.zone.sp_ne m q).2) v

lemma causal_sign (hp : Zone m p) (v : V 4) (hv : bil (h m p) v v ≤ 0) :
    0 ≤ α p v * β p v := by
  rw [hp.zoneFacts.bil_h, ← rad_sq] at hv
  have hv' := le_trans (le_add_of_nonneg_right (by positivity)) hv
  have hl := mul_pos (lt_trans (by norm_num) hp.zoneFacts.lap_lower) hp.outer.rad_pos
  rw [← not_lt, mul_pos_iff_of_pos_left hl, not_lt] at hv'
  unfold α β
  rw [mul_left_comm]
  exact mul_nonneg hp.outer.rad_pos.le (by rarith [hv'])

lemma Good.forward (hp : Good m p) (v : V 4) {k : ℝ} (hk : 0 < k)
    (hv : 0 ≤ α p v * β p v) (ht : 0 < -(k * α p v) - β p v) :
    0 < fderiv ℝ (S m) p v := by
  rw [hp.toSafe.d_S]
  rcases mul_nonneg_iff.mp hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rarith [ht, hb, mul_nonneg hk.le ha]
  rcases ha.eq_or_lt with he | ha
  · rw [he, zero_mul, zero_add]
    rw [he] at ht
    exact mul_pos_of_neg_of_neg (by rarith [ht]) hp.Se
  · exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg ha hp.Sp)
      (mul_nonneg_of_nonpos_of_nonpos hb hp.Se.le)

def outerMap (m : ℝ) (p : V 4) := tx (S m p) (Z m p • dir (sp p))

lemma Safe.cd (hp : Safe m p) : ContDiffAt ℝ ∞ (outerMap m) p :=
  hp.reg_S.contDiffAt.tx (hp.reg_Z.contDiffAt.smul
    ((contDiffAt_dir hp.zone.sp_ne).comp p contDiff_sp.contDiffAt))

lemma Safe.d_map (hp : Safe m p) (v : V 4) :
    fderiv ℝ (outerMap m) p v = tx (fderiv ℝ (S m) p v)
      (Z m p • fderiv ℝ dir (sp p) (sp v) + fderiv ℝ (Z m) p v • dir (sp p)) := by
  have hx := (differentiableAt_dir hp.zone.sp_ne).hasFDerivAt.comp p (spCLM 3).hasFDerivAt
  refine (d_tx hp.diff_S (hp.diff_Z.smul hx.differentiableAt) v).trans ?_
  rw [fderiv_smul hp.diff_Z hx.differentiableAt, hx.fderiv]
  rfl

omit [Static.API] in
lemma det_sign {A B s t u v : ℝ} (hs : s < 0) (ht : t < 0) (hu : 0 < u) (hv : v < 0)
    (he : A * s + B * t = 0) (ha : A ≠ 0) : 0 < (A * u + B * v) * A := by
  apply (mul_pos_iff_of_pos_right (neg_pos.mpr ht)).mp
  have hd := sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg hu ht) (mul_pos_of_neg_of_neg hs hv))
  convert mul_pos hd (sq_pos_of_ne_zero ha) using 1
  rarith [he * (v * A)]

-- For a tangent to a slice (dS = 0), dZ has same sign as α.

lemma Good.slice (hp : Good m p) {v : V 4} (hv : v ≠ 0)
    (hs : (fderiv ℝ (outerMap m) p v) 0 = 0) :
    0 < sp v ⬝ᵥ sp (fderiv ℝ (outerMap m) p v) := by
  have hx := hp.zone.sp_ne
  rw [hp.toSafe.d_map, tx_zero, hp.toSafe.d_S] at hs
  have hxv : sp v ≠ 0 := by
    intro he
    have ha : α p v = 0 := by rw [α_eq hx, he]; simp
    rw [β_eq hx, ha, zero_mul, zero_mul, sub_zero, zero_add] at hs
    have ht := (mul_eq_zero.mp hs).resolve_right hp.Se.ne
    apply hv
    rw [← tx_sp v, ht, he, tx_zero_zero]
  rw [hp.toSafe.d_map, sp_tx]
  apply dot_pos hx hxv hp.zpos
  intro h
  have hr := hp.zone.outer.rad_pos
  have ha : α p v ≠ 0 := by rw [α_eq hx]; exact div_ne_zero h hr.ne'
  have ht := det_sign hp.Sp hp.Se hp.Zp hp.Ze hs ha
  rw [← hp.toSafe.d_Z, α_eq hx, ← mul_div_assoc] at ht
  exact (div_pos_iff_of_pos_right hr).mp ht

/-! ### Exact cylinder formulas -/

/-- PRS `T` for the future wing (and time-reversed `T` for the past),
at physical points. -/
def T (p : V 4) := r 1 p - W 1 p

section
omit [Static.API]

lemma Safe.interior (hp : Safe 1 p) (hy : 0 < p 0) :
    S 1 p = arctan (r 1 p + T p) - arctan (r 1 p - T p) ∧
    Z 1 p = arctan (r 1 p + T p) + arctan (r 1 p - T p) := by
  have hyp := Far.y_pos.mpr hy
  have hm : r 1 p - T p = W 1 p := sub_sub_cancel ..
  have hpl : r 1 p + T p = D 1 p / Far.y p := by
    unfold T D r
    field_simp
    rarith
  have hb : b 1 p = (D 1 p / Far.y p)⁻¹ := (inv_div ..).symm
  simp only [S, Z, angle, a, one_mul, hm, hpl, hb,
    arctan_inv_of_pos hp.w, arctan_inv_of_pos (div_pos hp.d hyp)]
  constructor <;> rarith

lemma Safe.scri (hp : Safe 1 p) (hy : p 0 = 0) :
    S 1 p - Z 1 p = 2 * arctan (ret 1 (sp p)) := by
  have ha : ret 1 (sp p) = -W 1 p := by
    rw [W, ite_eq_right (by rarith [hy]), N, neg_neg]
  rw [S, Z, ha, arctan_neg, angle, one_mul, a, arctan_inv_of_pos hp.w]
  rarith

lemma Safe.fit (hp : Safe 1 p) (hy : 0 ≤ p 0) :
    S 1 p + Z 1 p ≤ π ∧ Z 1 p < π ∧ (S 1 p + Z 1 p = π ↔ p 0 = 0) := by
  have ha : 0 < angle a 1 p :=
    arctan_pos.mpr (mul_pos one_pos (inv_pos.mpr hp.w))
  unfold S Z
  rcases hy.eq_or_lt with hy | hy
  · have hb : angle b 1 p = 0 := by simp [angle, b, Far.y_eq_zero.mpr hy.symm]
    exact ⟨by rarith [ha, hb], by rarith [ha, hb], iff_of_true (by rarith [ha, hb]) hy.symm⟩
  · have hb : 0 < angle b 1 p :=
      arctan_pos.mpr (mul_pos one_pos (div_pos (Far.y_pos.mpr hy) hp.d))
    exact ⟨by rarith [ha, hb], by rarith [ha, hb], iff_of_false (by rarith [ha, hb]) hy.ne'⟩

lemma Good.rad (hp : Good m p) :
    SmoothBranching.rad (sp (outerMap m p)) = Z m p := by
  rw [outerMap, sp_tx, rad_ray hp.zone.sp_ne hp.zpos]

end

lemma T_eq (hp : Zone 1 p) (hy : 0 < p 0) :
    T p = Ξ 1 p 0 - flatCut (-T p / r 1 p) * lag 1 p := by
  have he := (W_eq hp hy (W 1 p)).mp rfl
  have ht : -T p / r 1 p = W 1 p / r 1 p - 1 := by
    rw [T, neg_sub, sub_div, div_self (r_pos hp hy).ne']
  rw [ht, Ξ, tx_zero, T]
  unfold Lag.q N at he
  unfold lag at *
  rarith [he]

lemma T_exact (hp : Safe 1 p) (hy : 0 < p 0) (hs : 0 ≤ S 1 p) :
    T p = Ξ 1 p 0 + flatCut (T p / r 1 p) * lag 1 p -
      flatCut (-T p / r 1 p) * lag 1 p := by
  rw [(hp.interior hy).1, sub_nonneg, arctan_le_arctan_iff] at hs
  have ht : 0 ≤ T p / r 1 p := div_nonneg (by rarith [hs]) (r_pos hp.zone hy).le
  have : flatCut (T p / r 1 p) = 0 := smoothTransition.zero_of_nonpos (by rarith [ht])
  rw [this, zero_mul, add_zero]
  exact T_eq hp.zone hy

lemma T_bottom (hx : Outer 1 x) : T (bottom 1 x) = 0 := by
  rw [T, W_bottom hx, sub_self]

lemma S_sign (hx : Outer 1 x) (hg : ∀ y ∈ Icc 0 (F 1 x), Good 1 (tx y x))
    {y : ℝ} (hy : y ∈ Icc 0 (F 1 x)) :
    0 ≤ S 1 (tx y x) ∧ (S 1 (tx y x) = 0 ↔ y = F 1 x) := by
  have hs : StrictAntiOn (fun t => S 1 (tx t x)) (Icc 0 (F 1 x)) := by
    have hd t ht := hasDerivAt_tx_left (hg t ht).toSafe.diff_S
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have hu := interior_subset ht
    rw [(hd t hu).deriv]
    exact (hg t hu).Se
  have hf : 0 < F 1 x := lt_trans (by norm_num) hx.outerFacts.F_lower
  have hu : F 1 x ∈ Icc 0 (F 1 x) := right_mem_Icc.mpr hf.le
  have hb : Safe 1 (bottom 1 x) := (hg _ hu).toSafe
  have he : S 1 (tx (F 1 x) x) = 0 := by
    change S 1 (bottom 1 x) = 0
    rw [(hb.interior hf).1, T_bottom hx, add_zero, sub_zero, sub_self]
  rw [← he]
  exact ⟨hs.antitoneOn hy hu hy.2, (hs.injOn.eq_iff hy hu)⟩

omit [Static.API] in
lemma iso_radius {s : ℝ} (hs : 2 * 1 < s) :
    0 < isoRadius 1 s ∧ Raw.areal 1 (isoRadius 1 s) = s := by
  let h := (1 + √(1 - 2 * 1 / s)) / 2
  have hp : 0 < s := by rarith [hs]
  have hh : 0 < h := by unfold h; positivity
  have e : 1 / (2 * s) = h * (1 - h) := by
    unfold h
    rw [div_mul_eq_div_div]
    rarith [sq_sqrt (sub_nonneg.mpr ((div_lt_one hp).mpr hs).le)]
  refine ⟨mul_pos hp (sq_pos_of_pos hh), ?_⟩
  change s * h ^ 2 * _ = s
  rw [show isoRadius 1 s = s * h ^ 2 from rfl,
    ← mul_assoc, div_mul_eq_div_div, e]
  field_simp
  rarith

-- Near the bottom we agree with the seam chart via Ξ: T is exactly
-- Killing time as the log correction vanishes here.

lemma seam_point (hp : Safe 1 p) (hy : 0 < p 0)
    (ht : T p / r 1 p < 1 / 2) (hx : 1 ≤ rad (sp (Ξ 1 p))) :
    outerMap 1 p = Seam.A (Ξ 1 p) := by
  have hc : flatCut (-T p / r 1 p) = 0 := by
    rw [neg_div]
    exact smoothTransition.zero_of_nonpos (by rarith [ht])
  have he : Ξ 1 p 0 = T p := by rw [T_eq hp.zone hy, hc, zero_mul, sub_zero]
  obtain ⟨hr, ha⟩ := iso_radius (hp.zone.interiorFacts hy).r_lower
  have he' : sp (Ξ 1 p) = _ := sp_tx ..
  change sp (Ξ 1 p) = isoRadius 1 (r 1 p) • dir (sp p) at he'
  obtain ⟨hs, hz⟩ := hp.interior hy
  simp only [outerMap, hs, hz, Seam.A, Seam.mix_one hx, Seam.Plus, he]
  rw [he', rad_ray hp.zone.sp_ne hr, dir_smul hr, dir_dir, ha, sub_eq_add_neg (r 1 p)]

lemma seam_germ (hp : Safe 1 (bottom 1 x)) :
    outerMap 1 =ᶠ[𝓝 (bottom 1 x)] Seam.A ∘ Ξ 1 := by
  let p := bottom 1 x
  have hx : Outer 1 x := by simpa using hp.zone.outer
  have hy : 0 < p 0 := lt_trans (by norm_num) hx.outerFacts.F_lower
  have hi := hp.zone.interiorFacts hy
  have hr := hi.r_smooth.cd.continuousAt
  have ht : ContinuousAt (fun p => T p / r 1 p) p :=
    (hr.sub (W_reg hp.zone).contDiffAt.continuousAt).div hr (r_pos hp.zone hy).ne'
  have ha : ContinuousAt (fun p => rad (sp (Ξ 1 p))) p :=
    continuous_rad.continuousAt.comp hi.Ξ_smooth.cd.continuousAt.sp
  have ht₀ : T p / r 1 p < 1 / 2 := by rw [T_bottom hx, zero_div]; norm_num
  have ha₀ : 1 < rad (sp (Ξ 1 p)) := by
    rw [hx.bottomFacts.Ξ_bottom, sp_tx]
    rarith [hx.2]
  filter_upwards [hp.near, ((continuous_apply _).tendsto p).eventually (eventually_gt_nhds hy),
    ht.eventually (eventually_lt_nhds ht₀), ha.eventually (eventually_gt_nhds ha₀)]
    with q hp hy ht ha using seam_point hp hy ht ha.le

/-! ### On a wing in bent coordinates -/

open CapWing

def cyl (R : ℝ) := outerMap 1 ∘ bend 1 R

local notation "e" => bend 1
def db (R : ℝ) (p : V 4) := fderiv ℝ (e R) p

structure Strip (R : ℝ) (p : V 4) : Prop where
  big : 20000 < R
  far : 10 * R ≤ rad (sp p)
  y : e R p 0 ∈ Icc 0 (F 1 (sp p))

namespace Strip

section
omit [Static.API]

lemma pos (hp : Strip R p) : 0 < R := by rarith [hp.big]

lemma outer (hp : Strip R p) : Outer 1 (sp p) :=
  ⟨zero_le_one, by rarith [hp.big, hp.far]⟩

lemma depth_eq (h : R ≤ rad (sp p)) :
    depth R p = F 1 (sp p) - e R p 0 := by
  rw [depth, height, ite_eq_left h, bend_zero]
  rarith

lemma of_wedge (hR : 20000 < R) (hp : p ∈ wedge R) (hx : 10 * R ≤ rad (sp p)) :
    Strip R p :=
  ⟨hR, hx, hp.2.2.2, sub_nonneg.mp (depth_eq hp.1 ▸ hp.2.2.1)⟩

end

lemma band (hp : Strip R p) : e R p 0 ∈ Icc 0 (21 / 10) :=
  ⟨hp.y.1, hp.y.2.trans hp.outer.outerFacts.F_upper.le⟩

lemma zone (hp : Strip R p) : Zone 1 (e R p) :=
  ⟨by rw [sp_bend]; exact hp.outer, by rarith [hp.band.1], by rarith [hp.band.2]⟩

lemma diff (hp : Strip R p) : DifferentiableAt ℝ (e R) p :=
  (Static.API.bend_cd R hp.outer).differentiableAt (by simp)

lemma space (hp : Strip R p) (v : V 4) : sp (db R p v) = sp v := by
  have hd := (spCLM 3).hasFDerivAt.comp p hp.diff.hasFDerivAt
  rw [show (spCLM 3) ∘ (e R) = (spCLM 3) from funext (sp_bend 1 R)] at hd
  exact DFunLike.congr_fun (hd.unique (spCLM 3).hasFDerivAt) v

lemma undo (hp : Strip R p) (v : V 4) :
    fderiv ℝ (e R) (e R p) (db R p v) = v := by
  have hd := ((Static.API.bend_cd R hp.zone.outer).differentiableAt
    (by simp)).hasFDerivAt.comp p hp.diff.hasFDerivAt
  rw [show (e R) ∘ (e R) = id from funext (bend_bend 1 R)] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id _)) v

-- Time component computed from radial components after unbending.

lemma time (hp : Strip R p) (v : V 4) :
    ∃ k > 0, v 0 = -(k * α (e R p) (db R p v)) - β (e R p) (db R p v) := by
  have hb : B 1 R (sp (e R p)) ≤ 0 := by
    rw [sp_bend, ← not_lt, hp.outer.outerFacts.B_pos]
    exact hp.far.not_gt
  obtain ⟨k, hk, h⟩ := Static.API.d_bend hp.zone.outer hp.pos hp.y.1 (hb.trans hp.y.1)
  refine ⟨k, hk, ?_⟩
  conv_lhs => rw [← hp.undo v, ← jacmat_mulVec]
  change jacmat (e R) _ 0 ⬝ᵥ _ = _
  rw [h, sub_dotProduct, smul_dotProduct, smul_dotProduct, α, β, mul_neg, neg_neg]
  rfl

lemma weight_eq (hp : Strip R p) :
    ∀ᶠ q in 𝓝 p, Quiet.edgeWeight R (Far.y (e R q)) = R := by
  have hc : ContinuousAt (fun q => R * Far.y (e R q)) p :=
    continuousAt_const.mul ((Far.differentiableAt_y hp.zone.sp_ne).continuousAt.comp
      hp.diff.continuousAt)
  have hb : R * Far.y (e R p) < 1 / 4 := by
    rw [y_eq hp.zone.sp_ne, sp_bend, ← mul_div_assoc, div_lt_iff₀ hp.outer.rad_pos]
    rarith [mul_le_mul_of_nonneg_left hp.band.2 hp.pos.le, hp.pos, hp.far]
  filter_upwards [hc.eventually (eventually_lt_nhds hb)] with q h
  have he : smoothTransition (4 * (R * Far.y (e R q)) - 1) = 0 :=
    smoothTransition.zero_of_nonpos (by rarith [h])
  simp [Quiet.edgeWeight, he]

lemma causal (hp : Strip R p) (v : V 4)
    (hv : bil ((Quiet.edge 1 R).g p) v v ≤ 0) :
    0 ≤ α (e R p) (db R p v) * β (e R p) (db R p v) := by
  change bil (Quiet.edgeMetric _ _ _) v v ≤ 0 at hv
  rw [Quiet.edgeMetric, hp.weight_eq.self_of_nhds, smul_bil, Coord.pullback, bil_pull,
    jacmat_mulVec, ← not_lt, mul_pos_iff_of_pos_left (pow_pos hp.pos 2), not_lt] at hv
  exact causal_sign hp.zone _ hv

lemma face (hp : Strip R p) : (Quiet.edge 1 R).Ω p = 0 ↔ e R p 0 = 0 := by
  change Quiet.edgeWeight R _ * _ = 0 ↔ _
  rw [hp.weight_eq.self_of_nhds, mul_eq_zero_iff_left hp.pos.ne', Far.y_eq_zero]

lemma β_nonneg (hp : Strip R p) (v : V 4)
    (hv : 0 ≤ fderiv ℝ (Quiet.edge 1 R).Ω p v) :
    0 ≤ β (e R p) (db R p v) := by
  have he : (Quiet.edge 1 R).Ω =ᶠ[𝓝 p] fun q => R * (Far.y ∘ (e R)) q :=
    hp.weight_eq.mono fun q h => congrArg (· * Far.y (e R q)) h
  have hd := (Far.differentiableAt_y hp.zone.sp_ne).hasFDerivAt.comp p hp.diff.hasFDerivAt
  rw [he.fderiv_eq, (hd.const_mul R).fderiv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Far.fderiv_y,
    mul_nonneg_iff_of_pos_left hp.pos] at hv
  exact mul_nonneg hp.zone.outer.rad_pos.le hv

lemma d_cyl (hp : Strip R p) (hg : Good 1 (e R p)) (v : V 4) :
    fderiv ℝ (cyl R) p v = fderiv ℝ (outerMap 1) (e R p) (db R p v) :=
  DFunLike.congr_fun (fderiv_comp p
    (hg.toSafe.cd.differentiableAt (by simp)) hp.diff) v

lemma forward (hp : Strip R p) (hg : Good 1 (e R p)) (v : V 4)
    (ht : 0 < v 0) (hv : 0 ≤ α (e R p) (db R p v) * β (e R p) (db R p v)) :
    0 < (fderiv ℝ (cyl R) p v) 0 := by
  obtain ⟨k, hk, he⟩ := hp.time v
  rw [hp.d_cyl hg, hg.toSafe.d_map]
  exact hg.forward _ hk hv (ht.trans_eq he)

lemma early (hp : Strip R p) (v : V 4) (hx : 0 < sp p ⬝ᵥ sp v)
    (hv : 0 ≤ fderiv ℝ (Quiet.edge 1 R).Ω p v) :
    v 0 < 0 ∧ (Good 1 (e R p) → (fderiv ℝ (cyl R) p v) 0 < 0) := by
  have ha : 0 < α (e R p) (db R p v) := by
    rw [α, Far.dt_dot hp.zone.sp_ne, sp_bend, hp.space, neg_div, neg_neg]
    exact div_pos hx (pow_pos hp.outer.rad_pos _)
  have hb := hp.β_nonneg v hv
  constructor
  · obtain ⟨k, hk, he⟩ := hp.time v
    rarith [he, hb, mul_pos hk ha]
  · intro hg
    rw [hp.d_cyl hg, hg.toSafe.d_map, tx_zero, hg.toSafe.d_S]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hg.Sp)
      (mul_nonpos_of_nonneg_of_nonpos hb hg.Se.le)

lemma chart (hp : Strip R p) (hg : Good 1 (e R p)) (hs : 0 ≤ S 1 (e R p)) :
    EndChart R p (outerMap 1 (e R p)) := by
  have ht : outerMap 1 (e R p) 0 = S 1 (e R p) := rfl
  simp only [EndChart, ht, hg.rad]
  constructor
  · rw [outerMap, sp_tx, dir_smul hg.zpos, dir_dir, sp_bend]
  rcases hp.y.1.eq_or_lt with hy | hy
  · rw [ite_eq_left hy.symm, hg.toSafe.scri hy.symm, sp_bend]
  · rw [ite_eq_right hy.ne']
    refine ⟨_, T_exact hg.toSafe hy hs, ?_⟩
    obtain ⟨hs', hz⟩ := hg.toSafe.interior hy
    rw [hs', hz, add_comm (T _), ← neg_sub (r 1 _) (T _), arctan_neg]
    constructor <;> rarith

lemma tailAt (hp : Strip R p)
    (hl : ∀ y ∈ Icc 0 (F 1 (sp p)), Good 1 (tx y (sp p))) : TailAt R (cyl R) p := by
  have hg : Good 1 (e R p) := hl _ hp.y
  obtain ⟨hs, he⟩ := S_sign hp.outer hl hp.y
  obtain ⟨hfit, hlt, hface⟩ := hg.toSafe.fit hp.y.1
  have hr : rad (sp (cyl R p)) = _ := hg.rad
  refine {
    smooth := ?_
    speed := ?_
    temporal := fun {v} ht hv => hp.forward hg v ht (hp.causal _ hv)
    slice := ?_
    radial := ?_
    base := ?_
    fit := ⟨hs, by rw [hr]; exact hfit, by rw [hr]; exact hlt⟩
    face := by rw [hr, hp.face]; exact hface
    exact_end := hp.chart hg hs
  }
  · filter_upwards [hp.diff.continuousAt.eventually hg.toSafe.near,
      continuous_sp.continuousAt.eventually hp.outer.eventually]
      with q h hx using h.cd.comp q (Static.API.bend_cd R hx)
  · apply hp.forward hg _ (by simp)
    rw [α_eq hp.zone.sp_ne, hp.space, sp_single_zero]
    simp
  · intro v hv hd
    rw [hp.d_cyl hg] at hd ⊢
    rw [← hp.space v]
    exact hg.slice (fun h => hv (by rw [← hp.undo v, h, map_zero])) hd
  · refine ⟨_, mul_pos hg.zpos (inv_pos.mpr hp.outer.rad_pos), ?_⟩
    rw [cyl, Function.comp_apply, outerMap, sp_tx, sp_bend, dir, smul_smul]
  · rw [depth_eq (by rarith [hp.far, hp.pos]), sub_eq_zero, eq_comm (a := F _ _)]
    exact he

end Strip

/-! ### Assembly -/

theorem makeTail (hR : 20000 < R) : Nonempty (Tail R) := by
  obtain ⟨M, hM, hg⟩ := good_tail pi_pos (10 * R)
  have hl (x : V 3) (ho : Outer 1 x) (hx : M ≤ rad x) (y : ℝ) (hy : y ∈ Icc 0 (F 1 x)) :
      Good 1 (tx y x) :=
    (hg _ (by rwa [sp_tx]) ⟨hy.1, hy.2.trans ho.outerFacts.F_upper.le⟩).1
  have hzero : Seam.f 0 = 0 := by simp [Seam.f]
  refine ⟨{
    M := M
    large := hM
    L := cyl R
    onTail := ?_
    shrinks := ?_
    early := ?_
    A := Seam.A
    f := Seam.f
    smooth := Seam.A_cd
    core := Seam.near (by simp)
    flip := ?_
    base := Seam.base
    time := Seam.time
    f_smooth := Seam.f_cd
    f_pos := Seam.f_pos
    f_zero := ?_
    f_fit := ?_
    germ := ?_
  }⟩
  · intro p hp hx
    have hs := Strip.of_wedge hR hp (hM.le.trans hx)
    exact hs.tailAt (hl _ hs.outer hx)
  · intro ε hε
    obtain ⟨N, hN, hn⟩ := good_tail (sub_lt_self π hε) (10 * R)
    refine ⟨N, fun p hp hx => ?_⟩
    have hs := Strip.of_wedge hR hp (hN.le.trans hx)
    obtain ⟨hg, hz⟩ := hn (e R p) (by rwa [sp_bend]) hs.band
    exact hz.trans_eq hg.rad.symm
  · intro p v hx hp hv hd
    have ho : Outer 1 (sp p) := ⟨zero_le_one, by rarith [hR, hx]⟩
    have hs : Strip R p := by
      refine ⟨hR, hx, ?_⟩
      rw [bend_zero, hp, sub_self]
      exact left_mem_Icc.mpr (by rarith [ho.outerFacts.F_lower])
    obtain ⟨ht, hu⟩ := hs.early _ hv hd
    exact ⟨ht, fun h => hu (hl _ ho h _ hs.y)⟩
  · intro p
    simpa [orient, sign] using Seam.flip (p 0) (sp p)
  · intro x
    by_cases hx : x = 0
    · simp [hx, hzero]
    · exact iff_of_false (rad_pos_iff.mp (Seam.f_rad hx).1) hx
  · intro x
    by_cases hx : x = 0
    · simpa [hx, hzero] using pi_pos
    · exact (Seam.f_rad hx).2
  · intro x hx
    have ho : Outer 1 x := ⟨zero_le_one, by rarith [hR, hM, hx]⟩
    have hy : 0 ≤ F 1 x := by rarith [ho.outerFacts.F_lower]
    have hb := hl x ho hx _ (right_mem_Icc.mpr hy)
    have hx' : R ≤ rad x := by rarith [hR, hM, hx]
    have he : e R (base R x) = bottom 1 x := by
      simp [bend, base, height, ite_eq_left hx', bottom]
    have hc := Static.API.bend_cd R (p := base R x) (by simpa [base] using ho)
    exact hc.continuousAt.eventually (he.symm ▸ seam_germ hb.toSafe)

public theorem provider : TailAPI := ⟨makeTail⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.TailProof.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.TailProof
