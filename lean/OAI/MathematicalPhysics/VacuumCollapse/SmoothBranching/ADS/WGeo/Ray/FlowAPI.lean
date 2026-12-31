module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# Fixed-section ray flow

Two contracts on good metrics (globally C², not necessarily higher:
in particular, we can work directly through the wall).

* `[FlowTheory]`: existence, completeness, regular dependence.
  We also give a number of consequences, in particular preservation of
  the tautological form (`Good.taut_liftFlow`) and its exterior derivative
  (`Good.dtaut_liftFlow`). Most API uses dot notation with a `Good` hypothesis.
* `[GaugeTheory]`: equivariance, including general conformal coordinate
  changes, mapping only a tube/neighborhood of the ray segment.

Used throughout the construction and reversal. See e.g. ADS ysetup, xray.
Here these are real-variable exact statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Joint argument for `liftFlow`, both endpoint times and initial phase point. -/
abbrev Args := ℝ × ℝ × Space

def joint (g : Metric) (s : Sense) (x : Args) : Space := liftFlow g s x.1 x.2.1 x.2.2

class FlowTheory : Prop where
  flow_self {g : Metric} (h : Good g) (s : Sense) (a : ℝ) {p : Point}
    (hp : p.2 ≠ 0) : flow g s a a p = p
  flow_ne {g : Metric} (h : Good g) (s : Sense) (a b : ℝ) {p : Point}
    (hp : p.2 ≠ 0) : (flow g s a b p).2 ≠ 0
  flow_deriv {g : Metric} (h : Good g) (s : Sense) (a b : ℝ) {p : Point}
    (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => pack (flow g s a t p)) (field g s b (pack (flow g s a b p))) b
  flow_of_deriv {g : Metric} (h : Good g) (s : Sense) {a b : ℝ} {p : ℝ → Point}
    (hne : ∀ t ∈ uIcc a b, (p t).2 ≠ 0)
    (hd : ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun u => pack (p u)) (field g s t (pack (p t))) (uIcc a b) t) :
    flow g s a b (p a) = p b
  cd_joint_param {m : ℝ → Metric} (s : Sense) {k : ℕ∞ω} {ε : ℝ}
    (hk : 1 ≤ k) (hk' : k ≠ ω) (hm : ∀ᶠ δ in 𝓝 ε, Good (m δ))
    (hd : ∀ x : ℝ × V 4, x.2 ≠ 0 →
      ContDiffAt ℝ (k+1) (fun p : ℝ × (ℝ × V 4) => lift (m p.1) p.2) (ε, x))
    (a b : ℝ) {x : Space} (hx : x ∈ valid) :
    ContDiffAt ℝ k (fun p : ℝ × Args => joint (m p.1) s p.2) (ε, a, b, x)
  variation {g : Metric} (h : Good g) (s : Sense) (a b : ℝ)
    {x : Space} (hx : x ∈ valid) (v : Space) :
    HasDerivAt (fun t => fderiv ℝ (liftFlow g s a t) x v)
      (fderiv ℝ (field g s b) (liftFlow g s a b x) (fderiv ℝ (liftFlow g s a b) x v)) b

export FlowTheory (cd_joint_param)

lemma liftFlow_eq (g : Metric) (s : Sense) (a b : ℝ) (x : Space) :
    liftFlow g s a b x = pack (flow g s a b (unpack x)) := rfl

lemma liftFlow_pack (g : Metric) (s : Sense) (a b : ℝ) (p : Point) :
    liftFlow g s a b (pack p) = pack (flow g s a b p) := by rw [liftFlow_eq, unpack_pack]

lemma liftFlow_normalize (g : Metric) (s : Sense) (a b : ℝ) (x : Space) :
    liftFlow g s a b (normalize x) = liftFlow g s a b x := liftFlow_pack ..

namespace Good

export FlowTheory (flow_self flow_ne flow_deriv flow_of_deriv variation)

variable [FlowTheory] {g : Metric} (h : Good g) (s : Sense) (a b c : ℝ)
  {p : Point} {x : Space}
include h

lemma liftFlow_valid (hx : x.2 ≠ 0) : liftFlow g s a b x ∈ valid :=
  pack_valid (h.flow_ne s a b hx)

lemma liftFlow_self (hx : x.2 ≠ 0) : liftFlow g s a a x = normalize x := by
  rw [liftFlow_eq, h.flow_self s a hx]
  rfl

lemma flow_comp (hp : p.2 ≠ 0) :
    flow g s b c (flow g s a b p) = flow g s a c p :=
  h.flow_of_deriv s (p := fun t => flow g s a t p)
    (fun t _ => h.flow_ne s a t hp)
    (fun t _ => (h.flow_deriv s a t hp).hasDerivWithinAt)

lemma flow_cancel (hp : p.2 ≠ 0) :
    flow g s b a (flow g s a b p) = p := by
  rw [h.flow_comp s a b a hp, h.flow_self s a hp]

lemma liftFlow_comp (hx : x.2 ≠ 0) :
    liftFlow g s b c (liftFlow g s a b x) = liftFlow g s a c x := by
  rw [liftFlow_eq _ _ a b, liftFlow_pack, h.flow_comp s a b c hx, liftFlow_eq]

lemma liftFlow_deriv (hx : x.2 ≠ 0) :
    HasDerivAt (fun t => liftFlow g s a t x) (field g s b (liftFlow g s a b x)) b :=
  h.flow_deriv s a b hx

lemma cd_joint_of {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd : ∀ x : ℝ × V 4, x.2 ≠ 0 → ContDiffAt ℝ (k+1) (lift g) x)
    (hx : x ∈ valid) :
    ContDiffAt ℝ k (joint g s) (a,b,x) :=
  (cd_joint_param (m := fun _ => g) s hk hk' (ε := 0) (Eventually.of_forall fun _ => h)
    (fun y hy => without_expected_type (hd y hy).comp ((0 : ℝ), y) contDiffAt_snd)
    a b hx).comp (f := fun y => (0,y)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma cd_joint (hx : x ∈ valid) : ContDiffAt ℝ 1 (joint g s) (a,b,x) :=
  h.cd_joint_of s a b le_rfl (by norm_num) h.cd hx

lemma cd_liftFlow (hx : x ∈ valid) :
    ContDiffAt ℝ 1 (liftFlow g s a b) x :=
  (h.cd_joint s a b hx).comp (f := fun y => (a,b,y)) x
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma diff_liftFlow (hx : x ∈ valid) :
    DifferentiableAt ℝ (liftFlow g s a b) x :=
  (h.cd_liftFlow s a b hx).differentiableAt one_ne_zero

/-! ### Symplectic return -/

end Good

/-- Infinitesimal preservation of `taut`: differentiate `taut(X) = H`
and combine with `ι_X dtaut = -dH`. -/
lemma inf_taut {X : Space → Space} {H : Space → ℝ} {x : Space}
    (hx : x.1 ≠ 0) (hX : DifferentiableAt ℝ X x) (hH : DifferentiableAt ℝ H x)
    (he : ∀ᶠ y in 𝓝 x, taut y (X y) = H y)
    (hd : ∀ v, dtaut x v (X x) = fderiv ℝ H x v) (v : Space) :
    fderiv ℝ tautL x (X x) v + taut x (fderiv ℝ X x v) = 0 := by
  have hr := tan_eq (v := v)
    ((HasTan.of_diff (diff_taut hx)).clm_apply (.of_diff hX)) (.of_diff hH) he
  rw [tautL_apply, ← hd, ← alt_taut hx, alt_apply] at hr
  rarith [hr]

namespace Good

variable {g : Metric} (h : Good g) (s : Sense) (a b : ℝ)
  {p : Point} {x : Space}
include h

lemma diff_field (hx : x ∈ valid) : DifferentiableAt ℝ (field g s a) x :=
  ((h.cd_field s a hx).differentiableAt one_ne_zero).comp (f := fun y => (a,y)) x
    ((differentiableAt_const a).prodMk differentiableAt_id)

variable [FlowTheory]

lemma taut_liftFlow (hx : x ∈ valid) (v : Space) :
    taut (liftFlow g s a b x) (fderiv ℝ (liftFlow g s a b) x v) = taut x v := by
  let f := fun t => taut (liftFlow g s a t x) (fderiv ℝ (liftFlow g s a t) x v)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hy := h.liftFlow_valid s a t hx.2
    rw [← inf_taut hy.1 (h.diff_field s t hy) (h.diff_symbol s t hy)
      (eventually_of_mem (valid_open.mem_nhds hy) fun _ hz => h.taut_field s t hz)
      (h.dtaut_field s t hy) (fderiv ℝ (liftFlow g s a t) x v)]
    exact (((diff_taut hy.1).hasFDerivAt.comp_hasDerivAt t
      (h.liftFlow_deriv s a t hx.2)).clm_apply (h.variation s a t hx v))
  have e : liftFlow g s a a =ᶠ[𝓝 x] normalize :=
    eventually_of_mem (valid_open.mem_nhds hx) fun _ hy => h.liftFlow_self s a hy.2
  change f b = _
  rw [is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) b a]
  unfold f
  rw [e.eq_of_nhds, e.fderiv_eq, taut_normalize hx.1]

lemma dtaut_liftFlow (hx : x ∈ valid) (v w : Space) :
    dtaut (liftFlow g s a b x) (fderiv ℝ (liftFlow g s a b) x v)
      (fderiv ℝ (liftFlow g s a b) x w) = dtaut x v w :=
  dtaut_pull (h.cd_liftFlow s a b hx) hx.1 (h.liftFlow_valid s a b hx.2).1
    (eventually_of_mem (valid_open.mem_nhds hx) fun _ hy => h.taut_liftFlow s a b hy) v w

/-! ### Homogeneity -/

lemma flow_fst_deriv (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => (flow g s a t p).1.1) (field g s b (pack (flow g s a b p))).1 b :=
  (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt b
    (h.flow_deriv s a b hp)

lemma flow_snd_deriv (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => (flow g s a t p).2) (field g s b (pack (flow g s a b p))).2 b :=
  (ContinuousLinearMap.snd ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt b
    (h.flow_deriv s a b hp)

lemma flow_eq_of_deriv (q : ℝ → Point)
    (he : q a = p) (hne : ∀ t ∈ uIcc a b, (q t).2 ≠ 0)
    (hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u => pack (q u)) (field g s t (pack (q t))) t) :
    flow g s a b p = q b :=
  he ▸ h.flow_of_deriv s hne (fun t ht => (hd t ht).hasDerivWithinAt)

lemma flow_smul (hp : p.2 ≠ 0) {r : ℝ} (hr : 0 < r) :
    flow g s a b (p.1, r • p.2) = ((flow g s a b p).1, r • (flow g s a b p).2) := by
  refine h.flow_eq_of_deriv s a b
    (fun t => ((flow g s a t p).1, r • (flow g s a t p).2))
    (by rw [h.flow_self s a hp]) (fun t _ => smul_ne_zero hr.ne' (h.flow_ne s a t hp)) ?_
  intro t _
  change HasDerivAt _ (field g s t ((pack (flow g s a t p)).1,
    r • (pack (flow g s a t p)).2)) _
  rw [h.field_smul s t (pack_valid (h.flow_ne s a t hp)) hr]
  exact (h.flow_fst_deriv s a t hp).prodMk ((h.flow_snd_deriv s a t hp).const_smul r)

lemma flow_neg (hp : p.2 ≠ 0) :
    flow g (-s) a b (p.1, -p.2) = ((flow g s a b p).1, -(flow g s a b p).2) := by
  refine h.flow_eq_of_deriv (-s) a b
    (fun t => ((flow g s a t p).1, -(flow g s a t p).2))
    (by rw [h.flow_self s a hp]) (fun t _ => neg_ne_zero.mpr (h.flow_ne s a t hp)) ?_
  intro t _
  change HasDerivAt _ (field g (-s) t ((pack (flow g s a t p)).1,
    -(pack (flow g s a t p)).2)) _
  rw [h.field_neg s t (pack_valid (h.flow_ne s a t hp))]
  exact (h.flow_fst_deriv s a t hp).prodMk (h.flow_snd_deriv s a t hp).neg

end Good

/-! ### Locality -/

/-- Inclusion into the ambient cylinder coordinates. -/
def incl (x : ESU) : ℝ × V 4 := (x.1,x.2.1)

lemma lift_incl {E : Type*} (f : ESU → E) (x : ESU) : lift f (incl x) = f x := by
  simp only [lift, incl, unit_of_sphere]

def JetEq (f g : Metric) (x : ESU) : Prop :=
  f x = g x ∧ fderiv ℝ (lift f) (incl x) = fderiv ℝ (lift g) (incl x)

lemma field_congr {g g' : Metric} (s : Sense) {t t' : ℝ}
    (he : ∀ q : S3, g (t,q) = g' (t',q)) :
    field g s t = field g' s t' := by
  rw [field_eq, field_eq]
  congr 1
  funext x
  rw [symbol_eq, symbol_eq]
  simp only [lift, he]

namespace Good

variable {g g' : Metric} (h : Good g) (h' : Good g') (s : Sense) (a b : ℝ)
  {p : Point}
include h h'

lemma field_congr_jet (t : ℝ) (hp : p.2 ≠ 0) (he : JetEq g g' (t,p.1)) :
    field g s t (pack p) = field g' s t (pack p) := by
  rw [field_eq, field_eq, vector_eq, vector_eq]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  have e₀ : lift g (t,(pack p).1) = lift g' (t,(pack p).1) :=
    (lift_incl g (t,p.1)).trans (he.1.trans (lift_incl ..).symm)
  have e₁ : fderiv ℝ (lift g) (t,(pack p).1) = fderiv ℝ (lift g') (t,(pack p).1) := he.2
  rw [h.fderiv_symbol s t (pack_valid hp), h'.fderiv_symbol s t (pack_valid hp),
    e₀, e₁]

variable [FlowTheory]

lemma flow_congr_field (hp : p.2 ≠ 0)
    (he : ∀ t ∈ uIcc a b,
      field g s t (pack (flow g s a t p)) = field g' s t (pack (flow g s a t p))) :
    flow g s a b p = flow g' s a b p :=
  (h'.flow_eq_of_deriv s a b (fun t => flow g s a t p)
    (h.flow_self s a hp) (fun t _ => h.flow_ne s a t hp)
    (fun t ht => he t ht ▸ h.flow_deriv s a t hp)).symm

lemma flow_congr (hp : p.2 ≠ 0) (he : ∀ t ∈ uIcc a b, ∀ q : S3, g (t,q) = g' (t,q)) :
    flow g s a b p = flow g' s a b p :=
  h.flow_congr_field h' s a b hp fun t ht => congrFun (field_congr s (he t ht)) _

lemma flow_congr_jet (hp : p.2 ≠ 0)
    (he : ∀ t ∈ uIcc a b, JetEq g g' (t,(flow g s a t p).1)) :
    flow g s a b p = flow g' s a b p :=
  h.flow_congr_field h' s a b hp fun t ht =>
    h.field_congr_jet h' s t (h.flow_ne s a t hp) (he t ht)

lemma flow_shift (c : ℝ) (hp : p.2 ≠ 0)
    (he : ∀ t ∈ uIcc a b, ∀ q : S3, g (t,q) = g' (t+c,q)) :
    flow g s a b p = flow g' s (a+c) (b+c) p := by
  refine h.flow_eq_of_deriv s a b (fun t => flow g' s (a+c) (t+c) p)
    (h'.flow_self s (a+c) hp) (fun t _ => h'.flow_ne s _ _ hp) ?_
  intro t ht
  rw [field_congr s (he t ht)]
  exact (h'.flow_deriv s (a+c) (t+c) hp).comp_add_const t c

end Good

/-! ### Empty flow -/

lemma frame_twice (q : V 4) {v : V 3} (hv : rad v = 1) :
    frame (frame q v) v = -q := by
  have he : mulQ (packQ v 0) (packQ v 0) = -oneQ := by
    apply Qext
    · rw [mulQ_im, reQ_packQ, zero_smul, add_zero, zero_add, cross3_self,
        imQ_neg, oneQ, imQ_packQ, neg_zero]
    · rw [mulQ_re, reQ_packQ, imQ_packQ, rad_eq_one.mp hv, zero_mul, zero_sub,
        reQ_neg, oneQ, reQ_packQ]
  rw [frame, frame, ← mulQ_assoc, he, neg_mulQ, one_mulQ]

lemma exp_polar (t : ℝ) (n : S2) : S3.exp (t • n.1) = S3.polar t n := by
  have hv := rad_eq_one.mpr n.2
  have hs : Real.sinc |t| = Real.sinc t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sinc_neg]
  apply S3.ext_xyz_z
  · rw [S3.xyz_exp, S3.xyz_polar, rad_smul, hv, mul_one, hs, smul_smul, sinc_mul_self]
  · rw [S3.z_exp, S3.z_polar, rad_smul, hv, mul_one, Real.cos_abs]

lemma val_exp_mul (q : S3) (t : ℝ) {v : V 3} (hv : rad v = 1) :
    (S3.exp (t • v) * q).1 = Real.cos t • q.1 + Real.sin t • frame q.1 v := by
  rw [exp_polar t ⟨v, rad_eq_one.mp hv⟩]
  change mulQ (packQ (Real.sin t • v) (Real.cos t)) q.1 = _
  have he : packQ (Real.sin t • v) (Real.cos t) =
      Real.cos t • oneQ + Real.sin t • packQ v 0 := by
    rw [oneQ, ← packQ_smul, ← packQ_smul, ← packQ_add, smul_zero, zero_add, mul_zero,
      add_zero, mul_one]
  rw [he, add_mulQ, smul_mulQ, smul_mulQ, one_mulQ, frame]

lemma deriv_exp_mul (q : S3) (t : ℝ) {v : V 3} (hv : rad v = 1) :
    HasDerivAt (fun u => (S3.exp (u • v) * q).1)
      (frame (S3.exp (t • v) * q).1 v) t := by
  have he (q r : V 4) : frame (q+r) v = frame q v + frame r v := mulQ_add ..
  simp only [val_exp_mul q _ hv]
  rw [he, smul_frame, smul_frame, frame_twice _ hv, smul_neg, add_comm _ (-_), ← neg_smul]
  exact ((Real.hasDerivAt_cos t).smul_const q.1).add
    ((Real.hasDerivAt_sin t).smul_const (frame q.1 v))

lemma rad_s_dir (s : Sense) {ξ : V 3} (hx : ξ ≠ 0) :
    rad (s.val • dir ξ) = 1 := by rw [rad_smul, Sense.abs_val, rad_dir hx, one_mul]

lemma pack_injective : Function.Injective pack :=
  Function.LeftInverse.injective unpack_pack

section Empty

variable [FlowTheory] (s : Sense) {p : Point}

lemma flow_empty (a b : ℝ) (hp : p.2 ≠ 0) :
    flow empty s a b p = (S3.exp ((b-a) • s.val • dir p.2) * p.1, p.2) := by
  let q : ℝ → Point := fun t => (S3.exp ((t-a) • s.val • dir p.2) * p.1, p.2)
  refine empty_good.flow_eq_of_deriv s a b q ?_ (fun _ _ => hp) ?_
  · unfold q
    rw [sub_self, zero_smul, S3.exp_zero, one_mul]
  intro t _
  rw [field_empty s t (pack_valid (p := q t) hp)]
  exact ((deriv_exp_mul p.1 (t-a) (rad_s_dir s hp)).comp_sub_const t a).prodMk
    (hasDerivAt_const t p.2)

lemma pack_flow_empty (a b : ℝ) (hp : p.2 ≠ 0) :
    pack (flow empty s a b p) =
      (Real.cos (b-a) • p.1.1 + Real.sin (b-a) • frame p.1.1 (s.val • dir p.2), p.2) := by
  rw [flow_empty s a b hp, ← val_exp_mul _ _ (rad_s_dir s hp)]
  rfl

lemma flow_empty_pi (a : ℝ) (hp : p.2 ≠ 0) :
    flow empty s a (a + π) p = (-p.1, p.2) := by
  apply pack_injective
  rw [pack_flow_empty s _ _ hp, add_sub_cancel_left, Real.cos_pi, Real.sin_pi,
    neg_one_smul, zero_smul, add_zero]
  rfl

lemma flow_empty_two_pi (a : ℝ) (hp : p.2 ≠ 0) :
    flow empty s a (a + 2*π) p = p := by
  apply pack_injective
  rw [pack_flow_empty s _ _ hp, add_sub_cancel_left, Real.cos_two_pi, Real.sin_two_pi,
    one_smul, zero_smul, add_zero]
  rfl

lemma flow_empty_period (a b : ℝ) (hp : p.2 ≠ 0) :
    flow empty s a (b + 2*π) p = flow empty s a b p := by
  rw [← empty_good.flow_comp s a b _ hp, flow_empty_two_pi s b (empty_good.flow_ne s a b hp)]

end Empty

/-! ### Momentum in left-invariant frame -/

def leftMomentum (p : Point) : V 3 := S3.rotate p.1⁻¹ *ᵥ p.2

lemma conj_frame (q : V 4) (v : V 3) :
    conjQ (frame q v) = -mulQ (conjQ q) (packQ v 0) := by
  apply Qext
  · rw [conjQ, imQ_packQ, frame, imQ_neg, mulQ_im, mulQ_im, reQ_packQ, imQ_packQ, conjQ,
      reQ_packQ, imQ_packQ, zero_smul, zero_smul, zero_add, add_zero, neg_cross3,
      cross3_swap v]
  · rw [conjQ, reQ_packQ, frame, reQ_neg, mulQ_re, mulQ_re, reQ_packQ, imQ_packQ, conjQ,
      reQ_packQ, imQ_packQ, zero_mul, mul_zero, neg_dotProduct, dotProduct_comm]
    abel

lemma packQ_comm (v w : V 3) :
    mulQ (packQ v 0) (packQ w 0) =
      mulQ (packQ w 0) (packQ v 0) + packQ ((2:ℝ) • cross3 v w) 0 := by
  rw [mulQ_mul_pure, mulQ_mul_pure, ← packQ_add, add_zero, dotProduct_comm, two_smul,
    cross3_swap w, neg_add_cancel_left]

lemma deriv_mulQ {f g : ℝ → V 4} {v w : V 4} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun u => mulQ (f u) (g u)) (mulQ (f t) w + mulQ v (g t)) t :=
  (mulQ_bilin.hasFDerivAt _).comp_hasDerivAt t (hf.prodMk hg)

lemma leftMomentum_eq (p : Point) :
    leftMomentum p = imQ (mulQ (conjQ p.1.1) (frame p.1.1 p.2)) := by
  rw [leftMomentum, S3.rotate_mulVec, S3.adj, inv_inv, mulQ_assoc]
  rfl

lemma deriv_leftMomentum {t : ℝ} {p : ℝ → Point} {v z : V 3}
    (hq : HasDerivAt (fun u => (p u).1.1) (frame (p t).1.1 v) t)
    (hp : HasDerivAt (fun u => (p u).2) ((2:ℝ) • cross3 v (p t).2 + z) t) :
    HasDerivAt (fun u => leftMomentum (p u)) (S3.rotate (p t).1⁻¹ *ᵥ z) t := by
  let q := (p t).1.1
  let w := (p t).2
  have hc : HasDerivAt (fun u => conjQ (p u).1.1) (conjQ (frame q v)) t :=
    conjQL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hq
  have hw : HasDerivAt (fun u => packQ (p u).2 0) (packQ ((2:ℝ) • cross3 v w + z) 0) t :=
    packL.hasFDerivAt.comp_hasDerivAt t (hp.prodMk (hasDerivAt_const t 0))
  have hd : HasDerivAt (fun u => frame (p u).1.1 (p u).2)
      (frame (frame q w) v + frame q z) t := by
    have he : frame (frame q w) v + frame q z =
        frame (frame q v) w + frame q ((2:ℝ) • cross3 v w + z) := by
      rw [frame_add, ← add_assoc]
      simp only [frame]
      rw [← mulQ_assoc, packQ_comm, add_mulQ, mulQ_assoc]
    rw [he]
    exact deriv_mulQ hw hq
  have hf : HasDerivAt (fun u => mulQ (conjQ (p u).1.1) (frame (p u).1.1 (p u).2))
      (mulQ (conjQ q) (frame q z)) t := by
    have he : mulQ (conjQ q) (frame q z) =
        mulQ (conjQ q) (frame (frame q w) v + frame q z) +
          mulQ (conjQ (frame q v)) (frame q w) := by
      rw [mulQ_add, conj_frame, neg_mulQ, mulQ_assoc]
      simp only [frame]
      abel
    rw [he]
    exact deriv_mulQ hc hd
  change HasDerivAt _ (leftMomentum ((p t).1,z)) t
  simp only [leftMomentum_eq]
  exact imL.hasFDerivAt.comp_hasDerivAt t hf

lemma Good.leftMomentum_deriv [FlowTheory] {g : Metric} (h : Good g)
    (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    HasDerivAt (fun u => leftMomentum (flow g s a u p))
      (let q := flow g s a b p;
       -(S3.rotate q.1⁻¹ *ᵥ gradQ (symbol g s b) (pack q))) b := by
  dsimp only
  rw [← mulVec_neg]
  refine deriv_leftMomentum (v := gradP (symbol g s b) (pack (flow g s a b p)))
    (h.flow_fst_deriv s a b hp) ?_
  rw [← sub_eq_add_neg]
  exact h.flow_snd_deriv s a b hp

/-! ## Metric pencils

For the delay coefficients we use a pencil with **periodic** perturbations,
`Coeff`, through C² order (including across any mirrors). For the auxiliary
smooth chord calculation, not necessarily periodic, one may use
`Metric.Smooth` and compact support in time.
-/

/-- A symmetric compact-frame tensor of regularity `k`. -/
structure Metric.Regular (f : Metric) (k : ℕ∞ω) : Prop where
  symm : ∀ x, (f x)ᵀ = f x
  cd : ∀ x : ℝ × V 4, x.2 ≠ 0 → ContDiffAt ℝ k (lift f) x

abbrev Metric.Smooth (f : Metric) := f.Regular ∞

/-- A periodic compact-frame coefficient for the delay expansion. -/
structure Coeff (f : Metric) : Prop extends Metric.Regular f 2 where
  per : ∀ t q, f (t+2*π,q) = f (t,q)

/-- The order-two pencil. -/
def pencil (f h : Metric) (ε : ℝ) : Metric :=
  fun x => ESU.eta + ε • f x + ε ^ 2 • h x

lemma pencil_zero (f h : Metric) : pencil f h 0 = empty := by
  ext x
  simp only [pencil, zero_smul, sq, zero_mul, add_zero, empty]

lemma continuous_incl : Continuous incl :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

lemma incl_ne (x : ESU) : (incl x).2 ≠ 0 := by
  refine rad_eq_zero.not.mp ?_
  change rad x.2.1 ≠ 0
  rw [rad_eq_one.mpr x.2.2]
  exact one_ne_zero

section Pencil

variable {k : ℕ∞ω} {f h : Metric}

lemma Good.regular (hg : Good f) : f.Regular 2 :=
  ⟨fun x => (hg.reg x).symm, hg.cd⟩

namespace Metric.Regular

lemma of_le (hf : f.Regular k) {m : ℕ∞ω} (hm : m ≤ k) : f.Regular m :=
  ⟨hf.symm, fun x hx => (hf.cd x hx).of_le hm⟩

lemma continuous (hf : f.Regular k) : Continuous f := by
  rw [show f = lift f ∘ incl from (funext (lift_incl f)).symm]
  exact continuous_iff_continuousAt.mpr fun x =>
    (hf.cd (incl x) (incl_ne x)).continuousAt.comp continuous_incl.continuousAt

lemma pencil_regular (hf : f.Regular k) (hh : h.Regular k) (ε : ℝ) :
    (pencil f h ε).Regular k where
  symm x := by
    rw [pencil, transpose_add, transpose_add, transpose_smul, transpose_smul, eta_reg.symm,
      hf.symm, hh.symm]
  cd x hx := without_expected_type ((contDiffAt_const (c := ESU.eta)).add
    ((contDiffAt_const (c := ε)).smul (hf.cd x hx))).add
      ((contDiffAt_const (c := ε^2)).smul (hh.cd x hx))

lemma cd_pencil (hf : f.Regular k) (hh : h.Regular k)
    (ε : ℝ) (x : ℝ × V 4) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ k (fun p : ℝ × (ℝ × V 4) => lift (pencil f h p.1) p.2) (ε, x) :=
  without_expected_type
    ((contDiffAt_const (c := ESU.eta)).add
      (contDiffAt_fst.smul ((hf.cd x hx).comp (ε,x) contDiffAt_snd))).add
      ((contDiffAt_fst.pow 2).smul ((hh.cd x hx).comp (ε,x) contDiffAt_snd))

lemma bounded_of_support (hf : f.Regular k)
    (B : ℝ) (hB : ∀ x : ESU, B < |x.1| → f x = 0) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  have hK : IsCompact ((Icc (-B) B ×ˢ univ) : Set ESU) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  rcases le_or_gt |x.1| B with hx|hx
  · exact (hc x ⟨abs_le.mp hx, trivial⟩).trans (le_max_left ..)
  · rw [hB x hx, norm_zero]
    exact le_max_right ..

end Metric.Regular

lemma bounded_periodic {E : Type*} [NormedAddCommGroup E]
    {f : ESU → E} (hf : Continuous f) {L : ℝ} (hL : 0 < L)
    (hp : ∀ t q, f (t+L,q) = f (t,q)) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  have hK : IsCompact ((Icc 0 (0+L) ×ˢ univ) : Set ESU) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, ?_⟩
  rintro ⟨t,q⟩
  let g := fun t => f (t,q)
  have hg : Function.Periodic g L := fun t => hp t q
  obtain ⟨u, hu, he⟩ := (hg.image_Icc hL 0).symm.subset (mem_range_self t)
  change ‖g t‖ ≤ _
  rw [← he]
  exact hc _ ⟨hu, trivial⟩

lemma Coeff.bounded (hf : Coeff f) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C :=
  bounded_periodic hf.toRegular.continuous Real.two_pi_pos hf.per

lemma near_empty_good : ∃ r : ℝ, 0 < r ∧ ∀ g : Metric, g.Regular 2 →
    (∀ x, ‖g x - ESU.eta‖ < r) → Good g := by
  obtain ⟨r, hr, hb⟩ := _root_.Metric.eventually_nhds_iff.mp eta_reg.eventually
  refine ⟨r, hr, fun g hg he => ⟨fun x => ?_, hg.cd⟩⟩
  exact hb (by rw [dist_eq_norm]; exact he x) (hg.symm x)

lemma Metric.Regular.good_pencil (hf : f.Regular 2) (hh : h.Regular 2)
    (bf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (bh : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Good (pencil f h ε) := by
  obtain ⟨r, hr, hgood⟩ := near_empty_good
  obtain ⟨A, hA⟩ := bf
  obtain ⟨B, hB⟩ := bh
  have hc : ContinuousAt (fun ε : ℝ => |ε| * A + |ε^2| * B) 0 :=
    (continuousAt_id.abs.mul continuousAt_const).add
      ((continuousAt_id.pow 2).abs.mul continuousAt_const)
  have he := hc.eventually (gt_mem_nhds (a := r)
    (by simp only [sq, mul_zero, abs_zero, zero_mul, add_zero]; exact hr))
  filter_upwards [he] with ε hε
  refine hgood _ (hf.pencil_regular hh ε) fun x => ?_
  rw [pencil, add_assoc, add_sub_cancel_left]
  refine (norm_add_le ..).trans_lt (lt_of_le_of_lt ?_ hε)
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))

lemma good_pencil_bdd (hf : f.Smooth) (hh : h.Smooth)
    (bf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (bh : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Good (pencil f h ε) :=
  let hk : 2 ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  (hf.of_le hk).good_pencil (hh.of_le hk) bf bh

lemma Coeff.good_pencil (hf : Coeff f) (hh : Coeff h) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Good (pencil f h ε) :=
  hf.toRegular.good_pencil hh.toRegular hf.bounded hh.bounded

lemma smooth_joint_pencil [FlowTheory] (hf : f.Smooth) (hh : h.Smooth)
    (s : Sense) {ε : ℝ} (hg : ∀ᶠ δ in 𝓝 ε, Good (pencil f h δ))
    (a b : ℝ) {x : Space} (hx : x ∈ valid) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Args => joint (pencil f h p.1) s p.2) (ε, a, b, x) := by
  refine cd_joint_param s (WithTop.coe_le_coe.mpr le_top) (by simp) hg ?_ a b hx
  exact hf.cd_pencil hh ε

end Pencil

/-! ## Coordinate maps for gauges -/

def project (y : ℝ × V 4) : ESU := (y.1, unit y.2)

lemma project_incl (x : ESU) : project (incl x) = x :=
  Prod.ext rfl (unit_of_sphere _)

def liftMap (ψ : ESU → ESU) : ℝ × V 4 → ℝ × V 4 := lift (incl ∘ ψ)

section

variable {k : ℕ∞ω}

lemma cd_project {y : ℝ × V 4} (hy : y.2 ≠ 0) :
    CdAt (line ×ᵐ flat 4) ESU k project y := by
  have hu : CdAt (flat 4) S3 k unit y.2 :=
    sph.cdAt_iff_incl.mpr (cdAt_flat_iff.mpr (cd_unit contDiffAt_id hy))
  exact CdAt.prodMap (M := line) (N := flat 4) y reg_line.id.cdAt hu

lemma cm_incl (x : ESU) : CmAt ESU k incl x := by
  have hi : CdAt ESU (line ×ᵐ flat 4) k incl x :=
    CdAt.prodMap x reg_line.id.cdAt (sph.cd_incl k _)
  exact hi.cmAt

lemma cd_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {y : ℝ × V 4} (hf : CmAt ESU k f (project y)) (hy : y.2 ≠ 0) :
    ContDiffAt ℝ k (lift f) y :=
  (cmAt_iff_contDiffAt (line ×ᵐ flat 4)).mp
    (hf.comp (M := line ×ᵐ flat 4) (p := project) y (cd_project hy))

lemma cd_lift_incl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {x : ESU} (hf : CmAt ESU k f x) :
    ContDiffAt ℝ k (lift f) (incl x) :=
  cd_lift (by rwa [project_incl]) (incl_ne x)

lemma cd_liftMap {ψ : ESU → ESU} {x : ESU} (h : CdAt ESU ESU k ψ x) :
    ContDiffAt ℝ k (liftMap ψ) (incl x) :=
  cd_lift_incl ((cm_incl (ψ x)).comp x h)

end

/-- Space-time frame. -/
def boxFrame (x : ESU) (v : V 4) : ℝ × V 4 :=
  (v 0, frame x.2.1 (space v))

def boxCo (x : ESU) (w : ℝ × V 4) : V 4 := vecT w.1 (coframe x.2.1 w.2)

/-- Jacobian matrix in the frame (constructed here via ambient lift).
See `frameJac_eq` for the relation to manifold Jacobians. -/
def frameJac (ψ : ESU → ESU) (x : ESU) : Mat 4 4 :=
  Matrix.of fun i j => boxCo (ψ x)
    (fderiv ℝ (liftMap ψ) (incl x) (boxFrame x (Pi.single j 1))) i

lemma boxCo_boxFrame (x : ESU) (v : V 4) : boxCo x (boxFrame x v) = v := by
  simp only [boxFrame, boxCo]
  rw [coframe_frame, vecT_space]
  exact incl_ne x

lemma boxFrame_add (x : ESU) (v w : V 4) :
    boxFrame x (v+w) = boxFrame x v + boxFrame x w :=
  Prod.ext rfl (frame_add ..)

lemma boxFrame_smul (x : ESU) (r : ℝ) (v : V 4) :
    boxFrame x (r • v) = r • boxFrame x v :=
  Prod.ext rfl (frame_smul ..)

lemma boxCo_add (x : ESU) (v w : ℝ × V 4) :
    boxCo x (v+w) = boxCo x v + boxCo x w := by
  rw [boxCo, Prod.fst_add, Prod.snd_add, coframe_add, vecT_add]
  rfl

lemma boxCo_smul (x : ESU) (r : ℝ) (v : ℝ × V 4) :
    boxCo x (r • v) = r • boxCo x v := by
  rw [boxCo, Prod.smul_fst, Prod.smul_snd, coframe_smul, smul_eq_mul, vecT_smul]
  rfl

lemma frameJac_mulVec (ψ : ESU → ESU) (x : ESU) (v : V 4) :
    frameJac ψ x *ᵥ v =
      boxCo (ψ x) (fderiv ℝ (liftMap ψ) (incl x) (boxFrame x v)) := by
  apply mulVec_of_cols (fun w => boxCo (ψ x) (fderiv ℝ (liftMap ψ) (incl x) (boxFrame x w)))
  · intro a b
    rw [boxFrame_add, map_add, boxCo_add]
  · intro r a
    rw [boxFrame_smul, map_smul, boxCo_smul]

lemma mderiv_lift_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {x : ESU} (hf : DifferentiableAt ℝ (lift f) (incl x)) (v : V 4) :
    fderiv ℝ (lift f) (incl x) (mderiv ESU incl x v) = mderiv ESU f x v := by
  let c := ESU.chart x
  have hi : DifferentiableAt ℝ (incl ∘ c.symm) (c x) :=
    ((cm_incl (k := 1) x).chart_at (ESU.mem x)).differentiableAt one_ne_zero
  have he : (incl ∘ c.symm) (c x) = incl x := congrArg incl (c.left_inv (ESU.mem x))
  rw [← he] at hf ⊢
  have e : lift f ∘ (incl ∘ c.symm) = f ∘ c.symm := funext fun _ => lift_incl ..
  have hd := fderiv_comp (c x) hf hi
  rw [e] at hd
  rw [mderiv, mderiv]
  exact DFunLike.congr_fun hd.symm v

/-! ## Change of metric chart: the fiber calculation -/

/-- A frame coordinate change, source metric `G`, target `H`, differential `A`. -/
structure Change (G H A : Mat 4 4) (r : ℝ) : Prop where
  src : RootReg G
  tgt : RootReg H
  pos : 0 < r
  eqn : G = r • (Aᵀ * H * A)

/-- Image of a covector. -/
def cotCov (A : Mat 4 4) (p : V 4) : V 4 := A⁻¹ᵀ *ᵥ p

/-- Image spatial covector. -/
def cot (G A : Mat 4 4) (s : Sense) (ξ : V 3) : V 3 :=
  space (cotCov A (rootCov G s ξ))

/-- Rate of change of target time with respect to source time. -/
def rate (G A : Mat 4 4) (s : Sense) (ξ : V 3) : ℝ :=
  (A *ᵥ rootRay G s ξ) 0

namespace Change

variable {G H A : Mat 4 4} {r : ℝ} (h : Change G H A r)
include h

lemma det_ne : A.det ≠ 0 := by
  intro e
  apply h.src.det_ne
  rw [h.eqn, det_smul, det_mul, e, mul_zero, mul_zero]

lemma cot_pair (p v : V 4) :
    cotCov A p ⬝ᵥ (A *ᵥ v) = p ⬝ᵥ v := by
  rw [cotCov, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h.det_ne), one_mulVec]

lemma cot_raised (s : Sense) (ξ : V 3) :
    H⁻¹ *ᵥ cotCov A (rootCov G s ξ) = r • (A *ᵥ rootVec G s ξ) := by
  have hg := h.src.base.lower_rootVec s ξ
  have he : A⁻¹ᵀ * Aᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne), transpose_one]
  conv at hg => lhs; lhs; rw [h.eqn]
  rw [cotCov, ← hg, smul_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec _ _ (_ * A),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul, mulVec_mulVec,
    ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.tgt.det_ne), Matrix.one_mul]

lemma cot_null (s : Sense) (ξ : V 3) :
    cotCov A (rootCov G s ξ) ⬝ᵥ (H⁻¹ *ᵥ cotCov A (rootCov G s ξ)) = 0 := by
  rw [h.cot_raised, dotProduct_smul, h.cot_pair, h.src.null, smul_zero]

lemma cot_ne (s : Sense) {ξ : V 3} (hx : ξ ≠ 0) : cot G A s ξ ≠ 0 := by
  refine h.tgt.space_ne (h.cot_null ..) ?_
  intro e
  have hz := h.cot_pair (rootCov G s ξ) (vecT 0 ξ)
  rw [e, zero_dotProduct, rootCov, dot_vecT, vecT_zero, mul_zero, zero_add, space_vecT,
    ← rad_sq] at hz
  exact pow_ne_zero 2 (rad_pos_iff.mpr hx).ne' hz.symm

lemma rate_mul (s : Sense) {ξ : V 3} (hx : ξ ≠ 0) :
    rate G A s ξ * rootVec G s ξ 0 = (A *ᵥ rootVec G s ξ) 0 := by
  rw [rate, rootRay_eq, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm (_⁻¹),
    inv_mul_cancel_right₀ (h.src.base.time_ne s hx)]

variable {s s' : Sense} {ξ : V 3} (hx : ξ ≠ 0)
  (hs : 0 < s.val * s'.val * rate G A s ξ)
include hx hs

lemma cov :
    rootCov H s' (cot G A s ξ) = cotCov A (rootCov G s ξ) := by
  refine (h.tgt.rootCov_of_velocity s' (h.cot_null ..) ?_).symm
  rw [h.cot_raised, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← h.rate_mul s hx]
  refine mul_pos h.pos ?_
  rarith [hs * h.src.base.time_mul_pos s hx,
    val_sq s * (s'.val * rate G A s ξ * rootVec G s ξ 0)]

lemma vec :
    rootVec H s' (cot G A s ξ) = r • (A *ᵥ rootVec G s ξ) := by
  rw [rootVec, h.cov hx hs, h.cot_raised]

lemma time :
    rootVec H s' (cot G A s ξ) 0 = r * (rate G A s ξ * rootVec G s ξ 0) := by
  rw [h.vec hx hs, h.rate_mul s hx]
  rfl

lemma ray :
    A *ᵥ rootRay G s ξ = rate G A s ξ • rootRay H s' (cot G A s ξ) := by
  rw [rootRay_eq, rootRay_eq, mulVec_smul, h.time hx hs, h.vec hx hs,
    smul_smul, smul_smul, mul_inv, mul_inv]
  congr 1
  have hn := right_ne_zero_of_mul hs.ne'
  field_simp [h.pos.ne', hn]

lemma read (J : Mat 4 4) :
    readReal G s ξ (r • (Aᵀ * J * A)) =
      rate G A s ξ * readReal H s' (cot G A s ξ) J := by
  unfold readReal
  dsimp only
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, h.time hx hs, h.vec hx hs, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hn := right_ne_zero_of_mul hs.ne'
  field_simp [h.pos.ne', hn]

end Change

/-! ## Change of gauge: flow equivariance -/

/-- Conformal pullback near an event. `ψ` takes source to target.
We don't need any extensions to a global diffeomorphism. -/
structure GaugeAt (g h : Metric) (ψ : ESU → ESU) (x : ESU) : Prop where
  cd : ContDiffAt ℝ 2 (liftMap ψ) (incl x)
  pull : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, 0 < r ∧
    g y = r • ((frameJac ψ y)ᵀ * h (ψ y) * frameJac ψ y)

/-- Transformed phase point (at the new time). -/
def gaugePt (g : Metric) (s : Sense) (ψ : ESU → ESU) (t : ℝ) (p : Point) : Point :=
  let x := (t,p.1)
  ((ψ x).2, cot (g x) (frameJac ψ x) s p.2)

def gaugeTime (ψ : ESU → ESU) (t : ℝ) (p : Point) : ℝ := (ψ (t,p.1)).1

def gaugeRate (g : Metric) (s : Sense) (ψ : ESU → ESU) (t : ℝ) (p : Point) : ℝ :=
  rate (g (t,p.1)) (frameJac ψ (t,p.1)) s p.2

lemma GaugeAt.change {g h : Metric} (hg : Good g) (hh : Good h)
    {ψ : ESU → ESU} {x : ESU} (he : GaugeAt g h ψ x) :
    ∃ r, Change (g x) (h (ψ x)) (frameJac ψ x) r := by
  obtain ⟨r, hr, hp⟩ := he.pull.self_of_nhds
  exact ⟨r, hg.reg x, hh.reg _, hr, hp⟩

lemma Good.flow_base_deriv [FlowTheory] {g : Metric} (hg : Good g)
    (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => incl (t,(flow g s a t p).1))
      (let q := flow g s a b p
       boxFrame (b,q.1) (rootRay (g (b,q.1)) s q.2)) b := by
  let q := flow g s a b p
  dsimp only
  have hq : q.2 ≠ 0 := hg.flow_ne s a b hp
  have he : boxFrame (b,q.1) (rootRay (g (b,q.1)) s q.2) =
      (1, (field g s b (pack q)).1) := by
    rw [boxFrame, (hg.reg _).base.time_rootRay s hq, hg.field_velocity s b (pack_valid hq)]
    simp only [lift, pack, unit_of_sphere]
  rw [he]
  exact (hasDerivAt_id _).prodMk (hg.flow_fst_deriv s a b hp)

lemma Good.gaugeTime_deriv [FlowTheory] {g : Metric} (hg : Good g)
    (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0)
    {ψ : ESU → ESU}
    (hψ : DifferentiableAt ℝ (liftMap ψ) (incl (b,(flow g s a b p).1))) :
    HasDerivAt (fun t => gaugeTime ψ t (flow g s a t p))
      (gaugeRate g s ψ b (flow g s a b p)) b := by
  rw [gaugeRate, rate, frameJac_mulVec]
  have hd := hψ.hasFDerivAt.comp_hasDerivAt b (hg.flow_base_deriv s a b hp)
  have he (t) : gaugeTime ψ t (flow g s a t p) =
      (liftMap ψ (incl (t,(flow g s a t p).1))).1 := by
    rw [liftMap, lift_incl]
    rfl
  simp only [he]
  exact (ContinuousLinearMap.fst ℝ ℝ (V 4)).hasFDerivAt.comp_hasDerivAt b hd

/-- Mirror action on phase points. -/
def mirror (p : Point) : Point :=
  (S3.mirror p.1, (-S3.rotate p.1⁻¹) *ᵥ p.2)

def inversion (p : Point) : Point :=
  (p.1⁻¹, (-S3.rotate p.1⁻¹) *ᵥ p.2)

def opposite (p : Point) : Point := (-p.1,p.2)

/-- A space-only isometry, its frame Jacobian and its action on phase points. -/
structure SpatialSym (ψ : ESU → ESU) (A : ESU → Mat 4 4) (φ : Point → Point) : Prop where
  cd (x) : ContDiffAt ℝ 2 (liftMap ψ) (incl x)
  jac (x) : frameJac ψ x = A x
  orth (x) : (A x)ᵀ * A x = 1
  time (x) : (ψ x).1 = x.1
  dt (x v) : (A x *ᵥ v) 0 = v 0
  action (x v) : φ (x.2,space v) = ((ψ x).2,space (A x *ᵥ v))

class GaugeTheory : Prop where
  incl_frame (x : ESU) (v : V 4) :
    mderiv ESU incl x (ESU.frame x *ᵥ v) = boxFrame x v
  frameJac_eq {ψ : ESU → ESU} {x : ESU} (h : CdAt ESU ESU 1 ψ x) :
    frameJac ψ x = ESU.coframe (ψ x) * jac ESU ESU ψ x * ESU.frame x
  mirrorSym : SpatialSym ESU.mirror ESU.mirrorRot mirror
  inversionSym : SpatialSym ESU.inversion ESU.mirrorRot inversion
  oppositeSym : SpatialSym ESU.opposite (fun _ => 1) opposite
  /-- Equivariance under a conformal coordinate change.
  The sign hypothesis tracks which energy shell maps to which. -/
  flow_gauge {g h : Metric} (hg : Good g) (hh : Good h) (ψ : ESU → ESU)
    (s s' : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0)
    (he : ∀ t ∈ uIcc a b, GaugeAt g h ψ (t,(flow g s a t p).1))
    (hs : ∀ t ∈ uIcc a b, 0 < s.val * s'.val * gaugeRate g s ψ t (flow g s a t p)) :
    flow h s' (gaugeTime ψ a p) (gaugeTime ψ b (flow g s a b p)) (gaugePt g s ψ a p) =
      gaugePt g s ψ b (flow g s a b p)

export GaugeTheory (incl_frame frameJac_eq mirrorSym inversionSym oppositeSym)

namespace Good
export GaugeTheory (flow_gauge)
end Good

lemma mderiv_lift [GaugeTheory] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {x : ESU} (hf : DifferentiableAt ℝ (lift f) (incl x)) (v : V 4) :
    fderiv ℝ (lift f) (incl x) (boxFrame x v) = mderiv ESU f x (ESU.frame x *ᵥ v) := by
  rw [← incl_frame, mderiv_lift_aux hf]

lemma lift_Ederiv [GaugeTheory] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {x : ESU} (hf : DifferentiableAt ℝ (lift f) (incl x)) (i : Fin 4) :
    fderiv ℝ (lift f) (incl x) (boxFrame x (Pi.single i 1)) = Ederiv i f x := by
  rw [mderiv_lift hf, mulVec_single, MulOpposite.op_one, one_smul]
  rfl

/-! ### Spatial symmetries -/

namespace SpatialSym

variable {ψ : ESU → ESU} {A : ESU → Mat 4 4} {φ : Point → Point} (ha : SpatialSym ψ A φ)
  {g h : Metric} (hg : Good g) (hh : Good h)
  (he : ∀ x, (A x)ᵀ * h (ψ x) * A x = g x)

include ha

lemma gaugeTime_eq (t : ℝ) (p : Point) : gaugeTime ψ t p = t := ha.time _

lemma cotCov_eq (x : ESU) (v : V 4) : cotCov (A x) v = A x *ᵥ v := by
  rw [cotCov, inv_eq_left_inv (ha.orth x), transpose_transpose]

lemma action_cot (G : Mat 4 4) (s : Sense) (t : ℝ) (p : Point) :
    φ p = ((ψ (t,p.1)).2, cot G (A (t,p.1)) s p.2) := by
  rw [cot, ha.cotCov_eq, ← ha.action, space_rootCov]

lemma gaugePt_eq (g : Metric) (s : Sense) (t : ℝ) (p : Point) :
    gaugePt g s ψ t p = φ p := by
  unfold gaugePt
  simp only [ha.jac]
  exact (ha.action_cot ..).symm

lemma rate_eq {G : Mat 4 4} (hr : RootReg G) (x : ESU) (s : Sense) {ξ : V 3} (hx : ξ ≠ 0) :
    rate G (A x) s ξ = 1 := by
  rw [rate, ha.dt, hr.base.time_rootRay s hx]

include he

lemma gaugeAt (x : ESU) : GaugeAt g h ψ x where
  cd := ha.cd x
  pull := Eventually.of_forall fun _ => ⟨1, zero_lt_one, by rw [one_smul, ha.jac, he]⟩

include hg hh

lemma flow_eq [GaugeTheory] [FlowTheory] (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    flow h s a b (φ p) = φ (flow g s a b p) := by
  have hr (t) : 0 < s.val * s.val * gaugeRate g s ψ t (flow g s a t p) := by
    rw [gaugeRate, ha.jac, ha.rate_eq (hg.reg _) _ _ (hg.flow_ne s a t hp), ← sq,
      val_sq, one_mul]
    exact zero_lt_one
  simpa only [ha.gaugeTime_eq, ha.gaugePt_eq] using
    hg.flow_gauge hh ψ s s a b hp (fun _ _ => ha.gaugeAt he _) (fun t _ => hr t)

lemma read_eq (s : Sense) (x : ESU) {ξ : V 3} (hx : ξ ≠ 0) (J : Mat 4 4) :
    readReal (h (ψ x)) s (cot (g x) (A x) s ξ) J =
      readReal (g x) s ξ ((A x)ᵀ * J * A x) := by
  have hc : Change (g x) (h (ψ x)) (A x) 1 :=
    ⟨hg.reg x, hh.reg _, zero_lt_one, by rw [one_smul, he]⟩
  have hr := ha.rate_eq (hg.reg x) x s hx
  have hs : 0 < s.val * s.val * rate (g x) (A x) s ξ := by
    rw [hr, ← sq, val_sq, one_mul]
    exact zero_lt_one
  simpa only [one_smul, hr, one_mul] using (hc.read hx hs J).symm

end SpatialSym

namespace Good

variable [FlowTheory] [GaugeTheory] {g h : Metric} (hg : Good g) (hh : Good h)
include hg hh

lemma flow_mirror
    (he : ∀ x, (ESU.mirrorRot x)ᵀ * h (ESU.mirror x) * ESU.mirrorRot x = g x)
    (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    flow h s a b (mirror p) = mirror (flow g s a b p) :=
  mirrorSym.flow_eq hg hh he s a b hp

lemma flow_inversion
    (he : ∀ x, (ESU.mirrorRot x)ᵀ * h (ESU.inversion x) * ESU.mirrorRot x = g x)
    (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    flow h s a b (inversion p) = inversion (flow g s a b p) :=
  inversionSym.flow_eq hg hh he s a b hp

lemma flow_opposite (he : ∀ x, h (ESU.opposite x) = g x)
    (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    flow h s a b (opposite p) = opposite (flow g s a b p) :=
  oppositeSym.flow_eq hg hh
    (fun x => by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, he]) s a b hp

end Good

/-! ## Optical window for real perturbations -/

lemma readReal_smul_tensor (G : Mat 4 4) (s : Sense) (ξ : V 3) (a : ℝ) (J : Mat 4 4) :
    readReal G s ξ (a • J) = a * readReal G s ξ J := by
  simp only [readReal, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]

lemma readRoot_ofReal (G : Mat 4 4) (s : Sense) (ξ : V 3) (J : Mat 4 4) :
    readRoot G s ξ (J.map Complex.ofReal) = readReal G s ξ J := by
  apply Complex.ext
  · rw [readRoot_re, Complex.ofReal_re]
    rfl
  · rw [readRoot_im, Complex.ofReal_im]
    exact readReal_zero ..

/-- Point integrand along the marked ray, before window factor. -/
def sample (g J : Metric) (n : S2) (u : ℝ) : ℝ :=
  let p := flow g .pos 0 u (1, n.1)
  readReal (g (u,p.1)) .pos p.2 (J (u,p.1))

def opReal (g : Metric) (w : ℝ → ℝ) (J : Metric) (t : ℝ) (n : S2) : ℝ :=
  ∫ u : ℝ, w (u-t) * sample g J n u

lemma opWin_ofReal (g : Metric) (w : ℝ → ℝ) (J : Metric) (t : ℝ) (n : S2) :
    opWin g w (fun x => (J x).map Complex.ofReal) t n = opReal g w J t n := by
  rw [opWin, opReal, ← integral_complex_ofReal]
  simp only [readRoot_ofReal, sample, Complex.ofReal_mul]
  rfl

lemma inversion_one (ξ : V 3) : inversion (1,ξ) = (1,-ξ) := by
  simp only [inversion, inv_one, S3.rotate_one, neg_mulVec, one_mulVec]

section Inversion

variable [FlowTheory] [GaugeTheory] {g J : Metric} {τ : ℝ} (hg : Good g)
  (he : ∀ x, (ESU.mirrorRot x)ᵀ * g (ESU.inversion x) * ESU.mirrorRot x = g x)
  (hj : ∀ x, (ESU.mirrorRot x)ᵀ * J (ESU.inversion x) * ESU.mirrorRot x = τ • J x)
include hg he hj

lemma sample_inversion (n : S2) (u : ℝ) :
    sample g J (-n) u = τ * sample g J n u := by
  let p : Point := (1,n.1)
  have hp : p.2 ≠ 0 := sph.incl_ne_zero n
  have e : (1,(-n).1) = inversion p := (inversion_one _).symm
  let q := flow g .pos 0 u p
  have hq : q.2 ≠ 0 := hg.flow_ne .pos 0 u hp
  rw [sample, e, hg.flow_inversion hg he .pos 0 u hp, sample]
  let x := (u,q.1)
  change readReal (g (ESU.inversion x)) .pos (inversion q).2 (J (ESU.inversion x)) = _
  rw [inversionSym.action_cot (g x) .pos u q]
  change readReal _ _ (cot (g x) (ESU.mirrorRot x) .pos q.2) _ = _
  rw [inversionSym.read_eq hg hg he .pos x hq, hj, readReal_smul_tensor]

lemma opReal_inversion (w : ℝ → ℝ) (t : ℝ) (n : S2) :
    opReal g w J t (-n) = τ * opReal g w J t n := by
  rw [opReal, opReal, ← MeasureTheory.integral_const_mul]
  simp only [sample_inversion hg he hj, mul_left_comm _ τ]

lemma opWin_inversion (w : ℝ → ℝ) (t : ℝ) (n : S2) :
    opWin g w (fun x => (J x).map Complex.ofReal) t (-n) =
      (τ : ℂ) * opWin g w (fun x => (J x).map Complex.ofReal) t n := by
  rw [opWin_ofReal, opWin_ofReal, opReal_inversion hg he hj, Complex.ofReal_mul]

end Inversion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
