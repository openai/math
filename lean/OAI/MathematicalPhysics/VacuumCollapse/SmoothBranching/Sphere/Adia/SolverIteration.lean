module

import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereAdiaFrozen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Flow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Iteration on radially differentiable fields

Used for the radial solver (cf. CLK S4–5). The contraction will be
zeroth-order, but we use trials one derivative smoother radially,
including when there are no good uniform bounds of higher order.
We give the Picard argument and extension operators here.

The key hypothesis for completeness: on compact substrips the slope
of the **updated** field is Lipschitz in the radial direction, with a
constant uniform over the trial class (no need for this constant to be
appreciable or limited). The resulting quadratic Taylor estimate
passes to limits.

`iterate` is the nonstandard version we want to use. The trial class
there is *external*, requiring infinitesimal zeroth-order closeness to
a model, with an ordinary first derivative bound. For the actual
Picard iteration we cut down to an internal ball of infinitesimal radius.

We then give the key contraction estimate `Row.compare`. In each row
of a radial update, integrate a source
`b + c σ μ_n` from the anchor. This is enough for `n = 1`. For `n = 0`
we integrate once more; in applications we have `b = 0` in this case.
`b` and `c` are regular coefficients; `c` is uniformly positive.
`σ` is just a function of time, not depending on the trial.

Comparison for two different trials:
* For the contribution of `Δb` and `Δc` we gain, by integration
  or double integration, a large parameter from the exponential
  weight. For `n = 0` we need double integration since that moment
  is only controlled in `L¹`, after scaling by `σ`. In fact a
  previously established slope bound on the updates suffices here.
* For the contribution of `Δμ_n` we need smallness in the weak metric
  of `Comparison` (see `Adia/Gas.lean`), again reflecting the double
  integration at zero moment. We need spatial Lipschitz bounds on
  the coefficients, not their differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open SmoothBranching.Extensions
open scoped RealArith
open Ultra

@[expose] public section

namespace Box

def dom (D : Box) : Set (ℝ × ℝ) := {t | t.2 ∈ D.seg t.1}

def cut (D : Box) (t : ℝ × ℝ) : ℝ := max (D.left t.1) (min (D.right t.1) t.2)

namespace Regular
variable {D : Box} {t : ℝ × ℝ}

lemma unique (h : D.Regular) (s : ℝ) : UniqueDiffOn ℝ (D.seg s) :=
  uniqueDiffOn_Icc (h.lt s)

lemma width_pos (h : D.Regular) (s : ℝ) : 0 < D.width s :=
  sub_pos.mpr (h.lt s)

lemma cont_cut (h : D.Regular) : Continuous D.cut :=
  (h.left.comp continuous_fst).max ((h.right.comp continuous_fst).min continuous_snd)

lemma cut_left (_ : D.Regular) (ht : t.2 ≤ D.left t.1) : D.cut t = D.left t.1 :=
  max_eq_left ((min_le_right ..).trans ht)

lemma cut_right (h : D.Regular) (ht : D.right t.1 ≤ t.2) : D.cut t = D.right t.1 := by
  rw [cut, min_eq_left ht, max_eq_right (h.lt _).le]

lemma cut_eq (_ : D.Regular) (ht : t ∈ D.dom) : D.cut t = t.2 := by
  rw [cut, min_eq_right ht.2, max_eq_right ht.1]

lemma cut_mem (h : D.Regular) (t : ℝ × ℝ) : (t.1, D.cut t) ∈ D.dom :=
  ⟨le_max_left .., max_le (h.lt _).le (min_le_left ..)⟩

lemma cut_lip (_ : D.Regular) (s x y : ℝ) :
    |D.cut (s,x) - D.cut (s,y)| ≤ |x-y| := by
  simp only [cut]
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)

end Regular

section
variable {E : Type} [TopologicalSpace E] {D : Box}

lemma continuousOn {f : ℝ × ℝ → E}
    (h : ∀ t ∈ D.dom, ContinuousAt f t) : ContinuousOn f D.dom :=
  fun t ht => (h t ht).continuousWithinAt

lemma slice {f : ℝ × ℝ → E} (h : ContinuousOn f D.dom) (s : ℝ) :
    ContinuousOn (fun y => f (s,y)) (D.seg s) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => hy)

end
end Box

namespace Solver

/-- Radial first jet: slope in y, joint continuity, no time derivatives. -/
structure Jet (E : Type) where
  val : ℝ × ℝ → E
  slope : ℝ × ℝ → E
deriving Inhabited

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Jet

structure Valid (X : Jet E) (D : Box) : Prop where
  cont : ContinuousOn X.val D.dom
  cont_slope : ContinuousOn X.slope D.dom
  deriv {s y} : y ∈ D.seg s →
    HasDerivWithinAt (fun r => X.val (s,r)) (X.slope (s,y)) (D.seg s) y

def Lip (X : Jet E) (D : Box) (T C : ℝ) : Prop :=
  ∀ s, |s| ≤ T → ∀ x ∈ D.seg s, ∀ y ∈ D.seg s,
    ‖X.slope (s,x) - X.slope (s,y)‖ ≤ C * |x-y|

structure Same (X Y : Jet E) (D : Box) : Prop where
  val : EqOn X.val Y.val D.dom
  slope : EqOn X.slope Y.slope D.dom

variable {X Y : Jet E} {D : Box}

lemma Valid.derivAt (h : X.Valid D) {s y : ℝ} (hy : y ∈ D.inside s) :
    HasDerivAt (fun r => X.val (s,r)) (X.slope (s,y)) y :=
  (h.deriv (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)

lemma Valid.same (hx : X.Valid D) (hy : Y.Valid D) (hD : D.Regular)
    (he : EqOn X.val Y.val D.dom) : X.Same Y D :=
  ⟨he, fun ⟨_,_⟩ ht => (hD.unique _ _ ht).eq_deriv _ (hx.deriv ht)
    ((hy.deriv ht).congr (fun _ hr => he hr) (he ht))⟩

lemma Valid.lip (hx : X.Valid D) {C s x y : ℝ} (h : ∀ r ∈ D.seg s, ‖X.slope (s,r)‖ ≤ C)
    (hx' : x ∈ D.seg s) (hy : y ∈ D.seg s) :
    ‖X.val (s,x) - X.val (s,y)‖ ≤ C * |x-y| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun _ => hx.deriv) h
    (convex_Icc ..) hy hx'

end Jet

/-- Neighborhood of the model in which we look for the fixed point. -/
structure Basin (E : Type) where
  box : Box
  model : Jet E
  wedge : Set (ℝ × ℝ)

namespace Basin

structure Member (b : Basin E) (M : ℝ) (X : Jet E) : Prop extends X.Valid b.box where
  bound : ∀ t ∈ b.box.dom, ‖X.val t‖ ≤ M
  bound_slope : ∀ t ∈ b.box.dom, ‖X.slope t‖ ≤ M
  exact : ∀ t ∈ b.box.dom, t ∈ b.wedge → X.val t = b.model.val t

def Close (b : Basin E) (L r : ℝ) (X Y : Jet E) : Prop :=
  ∀ t ∈ b.box.dom, ‖X.val t - Y.val t‖ ≤ r * b.box.weight L t.1 t.2

structure Trial (b : Hy (Basin E)) (M : ℝ) (X : Hy (Jet E)) : Prop where
  member : Ev (b.Member M X)
  near : ∀ {t : Hy (ℝ × ℝ)}, Ev (t ∈ b.box.dom) → Near (𝓝 0) (X.val t - b.model.val t)

lemma trial_model {b : Hy (Basin E)} {M : ℝ} (h : Ev (b.Member M b.model)) :
    Trial b M b.model := ⟨h, fun _ => (Near.const 0).congr (.of_forall (sub_self _).symm)⟩

end Basin
end Solver
end

namespace Solver
open scoped FilterAll
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Completeness ingredient -/

namespace Jet

private def Taylor (g : ℝ × ℝ → E) (D : Box) (C : ℝ) (t : ℝ × ℝ) (d : E) : Prop :=
  ∀ y ∈ D.seg t.1, ‖g (t.1,y) - g t - (y-t.2) • d‖ ≤ C * |y-t.2|^2

variable {X : Jet E} {D : Box} {T C : ℝ}

private lemma taylor (hx : X.Valid D) (hl : X.Lip D T C) (hc : 0 ≤ C)
    {s x : ℝ} (hs : |s| ≤ T) (h : x ∈ D.seg s) :
    Taylor X.val D C (s,x) (X.slope (s,x)) := by
  intro y hy
  have sub := ordConnected_Icc.uIcc_subset h hy
  let d := X.slope (s,x)
  let f r := X.val (s,r) - (r-x) • d
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun r => X.slope (s,r) - d) (C := C * |y-x|) ?_ ?_
    (by exact convex_Icc ..) (left_mem_uIcc (a := x) (b := y)) right_mem_uIcc
  · rw [sq, ← mul_assoc, sub_right_comm]
    simpa only [f, sub_self, zero_smul, sub_zero, Real.norm_eq_abs] using m
  · intro r hr
    have dd := ((hasDerivAt_id' r).sub_const x).smul_const d
    rw [one_smul] at dd
    exact ((hx.deriv (sub hr)).mono sub).sub dd.hasDerivWithinAt
  · exact fun r hr => (hl s hs r (sub hr) x h).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hc)

private lemma Taylor.deriv {g : ℝ × ℝ → E} {s x : ℝ} {d : E} (h : Taylor g D C (s,x) d) :
    HasDerivWithinAt (fun y => g (s,y)) d (D.seg s) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have : ∀ᶠ y in 𝓝 x, C * |y-x| < c :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs)
      (Iio_mem_nhds (by simpa))
  filter_upwards [self_mem_nhdsWithin, this.filter_mono nhdsWithin_le_nhds] with y hy he
  apply (h y hy).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

variable [FiniteDimensional ℝ E]

-- Even slope continuity follows from Taylor and value continuity: every
-- limit of slopes has to be the slope, as the estimate passes to the limit.

private lemma valid_of_taylor (hD : D.Regular) {M : ℝ}
    (hc : ContinuousOn X.val D.dom)
    (hm : ∀ t ∈ D.dom, ‖X.slope t‖ ≤ M)
    (h : ∀ T : ℝ, ∃ C, ∀ t ∈ D.dom, |t.1| ≤ T → Taylor X.val D C t (X.slope t)) :
    X.Valid D := by
  have deriv {s x} (hx : x ∈ D.seg s) :=
    ((h |s|).choose_spec (s,x) hx le_rfl).deriv
  refine ⟨hc, ?_, deriv⟩
  rintro ⟨s,x⟩ hx
  refine tendsto_iff_near.mpr fun t ht => ?_
  obtain ⟨d, hd⟩ := exists_near_of_norm_le
    (filter_all _ => hm t ¡ht.mem_of_within)
  obtain ⟨C, hC⟩ := h (|s| + 1)
  suffices h' : Taylor X.val D C (s,x) d by
    have he := (hD.unique _ _ hx).eq_deriv _ (deriv hx) h'.deriv
    exact he.symm ▸ hd
  intro y hy
  have hs := ht.of_within.fst
  have hcut := (hs.prodMk (.const y)).map_nhds hD.cont_cut.continuousAt
  rw [hD.cut_eq (t := (s,y)) hy] at hcut
  have hv := ((hs.prodMk hcut).within (.of_forall (hD.cut_mem (t.1,y)))).map (hc (s,y) hy)
  have hΔ := hcut.sub ht.of_within.snd
  exact ((hv.sub (ht.map (hc _ hx))).sub (hΔ.smul hd)).norm.le
    ((Near.const _).mul (hΔ.absR.pow 2)) (filter_all _ =>
      hC t ¡ht.mem_of_within (¡(hs.absR.ev_lt (.const _) (lt_add_one _))).le _
        (hD.cut_mem (t.1,y)))

end Jet

/-! ## Picard lemma -/

namespace Basin
variable {b : Basin E} {X Y Z : Jet E} {L d e : ℝ}
section
omit [NormedSpace ℝ E]

private lemma Close.add (h : b.Close L d X Y) (h' : b.Close L e Y Z) :
    b.Close L (d+e) X Z := by
  intro t ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (h t ht) (h' t ht))

private lemma Close.mono (h : b.Close L d X Y) (hle : d ≤ e) : b.Close L e X Y :=
  fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right hle (Box.weight_pos ..).le)

private lemma close_refl (hx : 0 ≤ d) : b.Close L d X X := by
  intro t _
  rw [sub_self, norm_zero]
  exact mul_nonneg hx (Box.weight_pos ..).le

end

private def Ball (b : Basin E) (M L r : ℝ) (X : Jet E) : Prop :=
  b.Member M X ∧ b.Close L r X b.model

private def Contracts (b : Basin E) (L : ℝ) (F : Jet E → Jet E) (X Y : Jet E) : Prop :=
  ∀ d, 0 ≤ d → b.Close L d X Y → b.Close L (d/2) (F X) (F Y)

private theorem fixed [FiniteDimensional ℝ E] {r M W : ℝ}
    (hD : b.box.Regular) (hw : ∀ t ∈ b.box.dom, b.box.weight L t.1 t.2 ≤ W)
    (hr : 0 ≤ r) (hm : b.Member M b.model) (F : Jet E → Jet E)
    (hsmall : b.Close L (r/2) (F b.model) b.model)
    (hmem : ∀ X, b.Ball M L r X → b.Member M (F X))
    (hlip : ∀ T, ∃ C, 0 ≤ C ∧ ∀ X, b.Ball M L r X → (F X).Lip b.box T C)
    (hcon : ∀ X Y, b.Ball M L r X → b.Ball M L r Y → b.Contracts L F X Y) :
    ∃ X, b.Ball M L r X ∧ X.Same (F X) b.box := by
  let z (n : ℕ) := F^[n] b.model
  have zs n : z (n+1) = F (z n) := Function.iterate_succ_apply' ..
  have zero : b.Ball M L r b.model := ⟨hm, close_refl hr⟩
  have ball n : b.Ball M L r (z n) := by
    induction n with
    | zero => exact zero
    | succ n hn =>
      rw [zs]
      exact ⟨hmem _ hn, ((hcon _ _ hn zero r hr hn.2).add hsmall).mono (by rarith)⟩
  let D (n : ℕ) := r * (1/2 : ℝ)^n
  have dn n : 0 ≤ D n := by unfold D; positivity
  have tail n m (h : n ≤ m) : b.Close L (D n) (z m) (z n) := by
    induction n generalizing m with
    | zero =>
      have eq : D 0 = r := by simp [D]
      rw [eq]
      exact (ball m).2
    | succ n ih =>
      obtain _|m := m
      · omega
      rw [zs, zs]
      have eq : D (n+1) = D n / 2 := by simp only [D, pow_succ]; rarith
      rw [eq]
      exact hcon _ _ (ball _) (ball _) _ (dn _) (ih m (by omega))

  -- Pointwise shadow of the jets
  obtain ⟨N, hN⟩ := exists_near (atTop (α := ℕ))
  let Y : Hy (Jet E) := z (N+1)
  let shadow (f : Hy E) := limUnder (ultra : Filter UIdx) (@f)
  let X : Jet E := ⟨fun t => shadow (Y.val t), fun t => shadow (Y.slope t)⟩
  have hv {t} (ht : t ∈ b.box.dom) : Near (𝓝 (X.val t)) (Y.val t) :=
    tendsto_nhds_limUnder (exists_near_of_norm_le (.of_forall ((ball _).1.bound t ht)))
  have hs {t} (ht : t ∈ b.box.dom) : Near (𝓝 (X.slope t)) (Y.slope t) :=
    tendsto_nhds_limUnder (exists_near_of_norm_le (.of_forall ((ball _).1.bound_slope t ht)))

  have close n : b.Close L (D n) X (z n) := by
    intro t ht
    exact ((hv ht).sub (.const _)).norm.le (.const _) (filter_all _ =>
      tail n (N+1) (Nat.le_succ_of_le ¡(hN.ev (eventually_ge_atTop n))) t ht)
  have td : Tendsto (fun n => D n * W) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [mul_zero, zero_mul] using (this.const_mul r).mul_const W
  have tu : TendstoUniformlyOn (fun n => (z n).val) X.val atTop b.box.dom := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [td.eventually (gt_mem_nhds he)] with n hn t ht
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((close n t ht).trans (mul_le_mul_of_nonneg_left (hw t ht) (dn n))) hn

  have bx : b.Ball M L r X := by
    have bm : ∀ t ∈ b.box.dom, ‖X.slope t‖ ≤ M := fun t ht =>
      (hs ht).norm.le (.const _) (.of_forall ((ball _).1.bound_slope _ ht))
    have valid : X.Valid b.box := by
      refine Jet.valid_of_taylor hD
        (tu.continuousOn (Eventually.of_forall (fun n => (ball n).1.cont)).frequently) bm ?_
      intro T
      obtain ⟨C, hp, hl⟩ := hlip T
      refine ⟨C, fun t ht hsT y hy => ?_⟩
      refine (((hv (t := (t.1,y)) hy).sub (hv ht)).sub ((Near.const _).smul
        (hs ht))).norm.le (.const _) (.of_forall ?_)
      intro _
      apply Jet.taylor (ball (N+1)).1.toValid _ hp hsT ht y hy
      rw [zs]
      exact hl _ (ball _)
    exact ⟨⟨valid, fun _ ht => (hv ht).norm.le (.const _) (.of_forall ((ball _).1.bound _ ht)),
      bm, fun _ ht hw => (hv ht).unique ((Near.const _).congr
        (.of_forall ((ball _).1.exact _ ht hw).symm))⟩,
      fun _ ht => ((hv ht).sub (.const _)).norm.le (.const _) (.of_forall ((ball _).2 _ ht))⟩

  refine ⟨X, bx, bx.1.toValid.same (hmem X bx).toValid hD fun t ht => ?_⟩
  refine tendsto_nhds_unique ((tu.tendsto_at ht).comp (tendsto_add_atTop_nat 1)) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) td
  rw [Function.comp_apply, zs, norm_sub_rev]
  exact ((hcon X _ bx (ball n) _ (dn n) (close n)).mono
    (show D n/2 ≤ D n by rarith [dn n]) t ht).trans
      (mul_le_mul_of_nonneg_left (hw t ht) (dn n))

end Basin

/-- Overspill to an infinitesimal radius. -/
public lemma tiny_radius (p : Hy (ℝ → Prop)) (h : ∀ r : ℝ, 0 < r → Ev (p r)) :
    ∃ r : Hy ℝ, Near (𝓝 0) r ∧ Ev (0 < r) ∧ Ev (p r) := by
  by_contra! hc
  obtain ⟨s, hs, he⟩ := exists_set_of_near (l := 𝓝[>] (0 : ℝ)) (fun r => ¬ p r)
    (fun r hr => ev_not.mpr (hc r hr.of_within hr.mem_of_within))
  obtain ⟨r, hr, hp⟩ := Filter.nonempty_of_mem (inter_mem hs self_mem_nhdsWithin)
  exact ev_not.mp (filter_all _ => (¡he) r hr) (h r hp)

namespace Basin

variable [FiniteDimensional ℝ E] {b : Hy (Basin E)} {M L : ℝ}

/-- Contraction on infinitesimal trials. -/
public theorem iterate
    (hL : 0 ≤ L)
    (hD : Ev (b.box.Regular)) (hw : Ev (∀ s, b.box.width s ≤ M))
    (hm : Ev (b.Member M b.model)) (F : Hy (Jet E → Jet E))
    (hstep : ∀ X : Hy (Jet E), Trial b M X → Trial b M (F X))
    (hlip : ∀ T : Hy ℝ, ∃ C : Hy ℝ, Ev (0 ≤ C) ∧ ∀ X : Hy (Jet E),
      Trial b M X → Ev ((F X).Lip b.box T C))
    (hcon : ∀ X Y : Hy (Jet E), Trial b M X → Trial b M Y → ∀ d : Hy ℝ,
      Ev (0 ≤ d) → Ev (b.Close L d X Y) → Ev (b.Close L (d/2) (F X) (F Y))) :
    ∃ X : Hy (Jet E), Trial b M X ∧ Ev (X.Same (F X) b.box) := by
  obtain ⟨r, hr, hp, hsmall⟩ := tiny_radius
    (fun r => b.Close L (r/2) (F b.model) b.model) (fun r hr =>
      ev_forall.mpr fun t => ev_imp.mpr fun ht => by
        have hn := ((hstep _ (trial_model hm)).near ht).norm.ev_lt (.const (r/2))
          (by rw [norm_zero]; positivity)
        exact filter_all _ => (¡hn).le.trans
          (le_mul_of_one_le_right (by positivity) (Box.one_le_weight _ hL _ _)))
  let W := Real.exp (L*M)
  have hw' : Ev (∀ t ∈ b.box.dom, b.box.weight L t.1 t.2 ≤ W) :=
    filter_all _ => fun t ht => ((¡hD).weight_le hL ht).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((¡hw) _) hL))
  have trial {X : Hy (Jet E)} (h : Ev (b.Ball M L r X)) : Trial b M X := by
    refine ⟨(ev_and.mp h).1, fun {t} ht => ?_⟩
    have : Near (𝓝 0) (r * W) := by simpa only [zero_mul] using hr.mul (.const W)
    exact squeeze_zero_norm' (filter_all _ =>
      ((¡h).2 t ¡ht).trans (mul_le_mul_of_nonneg_left ((¡hw') _ ¡ht) (¡hp).le)) this.tendsto

  have hm' : Ev (∀ X, b.Ball M L r X → b.Member M (F X)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => (hstep _ (trial h)).member
  have hl' : Ev (∀ T, ∃ C, 0 ≤ C ∧ ∀ X, b.Ball M L r X → (F X).Lip b.box T C) := by
    refine ev_forall.mpr fun T => ?_
    obtain ⟨C, hc, hl⟩ := hlip T
    exact ev_exists.mpr ⟨C, ev_and.mpr ⟨hc, ev_forall.mpr fun _ =>
      ev_imp.mpr fun h => hl _ (trial h)⟩⟩
  have hcon' : Ev (∀ X Y, b.Ball M L r X → b.Ball M L r Y → b.Contracts L F X Y) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr fun hy =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hd => ev_imp.mpr (hcon _ _ (trial hx) (trial hy) _ hd)

  obtain ⟨X, hx⟩ := ev_exists.mp (filter_all _ =>
    fixed ¡hD ¡hw' (¡hp).le ¡hm F ¡hsmall ¡hm' ¡hl' ¡hcon')
  exact ⟨X, trial (ev_and.mp hx).1, (ev_and.mp hx).2⟩

end Basin
end Solver

/-! ## Primitives from an anchor -/

@[expose] public section
namespace Box

def prim (D : Box) (f : Data) : Data :=
  fun t => ∫ r in D.a t.1..t.2, f (t.1,r)

lemma prim_a (D : Box) (f : Data) (s : ℝ) : D.prim f (s,D.a s) = 0 :=
  intervalIntegral.integral_same

variable {D : Box} {f : Data}

lemma cd_prim {n : ℕ} {t : ℝ × ℝ} (ha : ContDiffAt ℝ n D.a t.1)
    (h : ∀ r ∈ uIcc (D.a t.1) t.2, ContDiffAt ℝ n f (t.1,r)) :
    ContDiffAt ℝ n (D.prim f) t :=
  ContDiffAt.integral (r₀ := fun p : (ℝ × ℝ) × ℝ => f (p.1.1,p.2)) (ha.comp t contDiffAt_fst)
    contDiffAt_snd (fun r hr => (h r hr).comp (t,r) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    (by simp)

lemma cont_prim (ha : Continuous D.a) (hf : Continuous f) : Continuous (D.prim f) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (cd_prim (n := 0) ((contDiff_zero.mpr ha).contDiffAt)
      (fun _ _ => (contDiff_zero.mpr hf).contDiffAt)).continuousAt

lemma deriv_prim (D : Box) (hf : Continuous f) (s y : ℝ) :
    HasDerivAt (fun r => D.prim f (s,r)) (f (s,y)) y := by
  have c : Continuous (fun r => f (s,r)) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (D.a s) y)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt

namespace Regular

lemma prim_congr (h : D.Regular) {g : Data} (he : EqOn f g D.dom) :
    EqOn (D.prim f) (D.prim g) D.dom :=
  fun ⟨s,_⟩ ht => intervalIntegral.integral_congr fun r hr =>
    he (show (s,r) ∈ D.dom from h.subset ht hr)

lemma extend_cont (h : D.Regular) (hf : ContinuousOn f D.dom) :
    ∃ g, Continuous g ∧ EqOn f g D.dom :=
  ⟨_, hf.comp_continuous (continuous_fst.prodMk h.cont_cut) h.cut_mem, fun _ ht =>
    congrArg f (Prod.ext rfl (h.cut_eq ht).symm)⟩

lemma contOn_prim (h : D.Regular) (hf : ContinuousOn f D.dom) :
    ContinuousOn (D.prim f) D.dom := by
  obtain ⟨_, cg, he⟩ := h.extend_cont hf
  exact (cont_prim h.cont cg).continuousOn.congr (h.prim_congr he)

lemma derivWithin_prim (h : D.Regular) (hf : ContinuousOn f D.dom)
    {s y : ℝ} (hy : y ∈ D.seg s) :
    HasDerivWithinAt (fun r => D.prim f (s,r)) (f (s,y)) (D.seg s) y := by
  obtain ⟨g, cg, he⟩ := h.extend_cont hf
  rw [he (show (s,y) ∈ D.dom from hy)]
  exact (D.deriv_prim cg s y).hasDerivWithinAt.congr
    (fun r hr => h.prim_congr he (show (s,r) ∈ D.dom from hr)) (h.prim_congr he hy)

lemma prim_prim (h : D.Regular) (hf : ContinuousOn f D.dom)
    {s y : ℝ} (hy : y ∈ D.seg s) :
    D.prim (D.prim f) (s,y) = ∫ r in D.a s..y, (y-r) * f (s,r) := by
  obtain ⟨g, cg, he⟩ := h.extend_cont hf
  rw [h.prim_congr (h.prim_congr he) (show (s,y) ∈ D.dom from hy)]
  let F r := D.prim (D.prim g) (s,r) + (y-r) * D.prim g (s,r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp [F, prim_a]
  · intro r hr
    apply ((D.deriv_prim (cont_prim h.cont cg) s r).add
      (((hasDerivAt_id' r).const_sub y).mul (D.deriv_prim cg s r))).congr_deriv
    rw [he (show (s,r) ∈ D.dom from h.subset hy hr)]
    rarith
  · exact ((continuousOn_const.sub continuousOn_id).mul
      ((slice hf s).mono (h.subset hy))).intervalIntegrable

end Regular
end Box
end

/-! ## Radial extension for potentials

Odd reflection of differences, smoothly bending the reflected ray back
into the interval. If `z` clamps `y` to the interval of width `w`, we use

  `2 f(z) − f(z − (y−z)/(1 + |y−z|/w))`.

Thus the extension is bounded by three times a bound on `f`, and the
derivative by a bound on the derivative.
-/

namespace Solver
namespace Jet

private def damping (D : Box) (t : ℝ × ℝ) : ℝ :=
  D.width t.1 / (D.width t.1 + |t.2 - D.cut t|)

private def mirror (D : Box) (t : ℝ × ℝ) : ℝ :=
  D.cut t - damping D t * (t.2 - D.cut t)

private def extend (X : Jet ℝ) (D : Box) : Jet ℝ where
  val t := 2 * X.val (t.1, D.cut t) - X.val (t.1, mirror D t)
  slope t := damping D t ^ 2 * X.slope (t.1, mirror D t)

variable {X : Jet ℝ} {D : Box} {t : ℝ × ℝ}

private lemma damping_range (h : D.Regular) (t : ℝ × ℝ) :
    damping D t ∈ Icc 0 1 := by
  have hw := h.width_pos t.1
  unfold damping
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact le_add_of_nonneg_right (abs_nonneg _)

private lemma damping_one (h : D.Regular) (ht : t ∈ D.dom) : damping D t = 1 := by
  rw [damping, h.cut_eq ht, sub_self, abs_zero, add_zero, div_self (h.width_pos _).ne']

private lemma mirror_eq (h : D.Regular) (ht : t ∈ D.dom) : mirror D t = t.2 := by
  simp [mirror, h.cut_eq ht]

private lemma mirror_mem (h : D.Regular) (t : ℝ × ℝ) :
    mirror D t ∈ D.seg t.1 := by
  have hp := (damping_range h t).1
  have hb : |damping D t * (t.2 - D.cut t)| ≤ D.width t.1 := by
    have hw := h.width_pos t.1
    rw [abs_mul, abs_of_nonneg hp, damping, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    rarith [sq_nonneg (D.width t.1)]
  rw [abs_le, Box.width] at hb
  rcases le_total t.2 (D.left t.1) with hl|hl
  · unfold mirror
    rw [h.cut_left hl] at hb ⊢
    constructor <;> rarith [hb, hp * hl]
  rcases le_total (D.right t.1) t.2 with hr|hr
  · unfold mirror
    rw [h.cut_right hr] at hb ⊢
    constructor <;> rarith [hb, hp * hr]
  · have ht : t ∈ D.dom := ⟨hl, hr⟩
    rw [mirror_eq h ht]
    exact ht

private lemma cont_damping (h : D.Regular) : Continuous (damping D) := by
  have cw := (h.right.sub h.left).comp (continuous_fst (Y := ℝ))
  change Continuous (fun t : ℝ × ℝ => D.width t.1) at cw
  exact cw.div (cw.add (continuous_snd.sub h.cont_cut).abs) fun t =>
    (add_pos_of_pos_of_nonneg (h.width_pos t.1) (abs_nonneg _)).ne'

private lemma cont_mirror (h : D.Regular) : Continuous (mirror D) :=
  h.cont_cut.sub ((cont_damping h).mul (continuous_snd.sub h.cont_cut))

-- On a half-line beyond either endpoint b, including that endpoint.

private lemma deriv_mirror (h : D.Regular) {S : Set ℝ} {s y : ℝ} (hy : y ∈ S)
    (b d : ℝ)
    (hb : ∀ r ∈ S, D.cut (s,r) = b)
    (hd : ∀ r ∈ S, |r-b| = d * (r-b)) :
    HasDerivWithinAt (fun r => mirror D (s,r)) (-(damping D (s,y)^2)) S y := by
  let w := D.width s
  let f r := b - w / (w + d * (r-b)) * (r-b)
  have hw : w + d * (y-b) ≠ 0 := by
    rw [← hd _ hy]
    exact (add_pos_of_pos_of_nonneg (h.width_pos s) (abs_nonneg _)).ne'
  have hf : HasDerivAt f (-(damping D (s,y)^2)) y := by
    have g := (hasDerivAt_id' y).sub_const b
    have gd := ((hasDerivAt_const y w).div ((g.const_mul d).const_add w) hw).mul g
    apply (gd.const_sub b).congr_deriv
    simp only [damping, hb y hy, hd y hy, Pi.div_apply]
    change _ = -((w / (w + _)) ^ 2)
    field_simp
    rarith
  have he r (hr : r ∈ S) : mirror D (s,r) = f r := by
    simp only [mirror, damping, hb r hr, hd r hr, f, w]
  exact hf.hasDerivWithinAt.congr he (he _ hy)

private lemma extend_same (h : D.Regular) (X : Jet ℝ) :
    (X.extend D).Same X D where
  val _ ht := by
    simp only [extend, h.cut_eq ht, mirror_eq h ht, Prod.mk.eta]
    rarith
  slope _ ht := by
    simp only [extend, mirror_eq h ht, damping_one h ht, one_pow, one_mul]

private lemma deriv_closed {S : Set ℝ} (hS : IsClosed S) {f : ℝ → ℝ} {d y : ℝ}
    (h : y ∈ S → HasDerivWithinAt f d S y) : HasDerivWithinAt f d S y := by
  by_cases hy : y ∈ S
  · exact h hy
  have he : 𝓝[S] y = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hS.closure_eq])
  rw [hasDerivWithinAt_iff_isLittleO, he, Asymptotics.isLittleO_iff]
  exact fun _ _ => eventually_bot

private lemma extend_deriv (h : D.Regular) (hx : X.Valid D) (s y : ℝ) :
    HasDerivAt (fun r => (X.extend D).val (s,r)) ((X.extend D).slope (s,y)) y := by
  have out {S : Set ℝ} (hS : IsClosed S) (b d : ℝ)
      (hb : ∀ r ∈ S, D.cut (s,r) = b)
      (hd : ∀ r ∈ S, |r-b| = d * (r-b)) :
      HasDerivWithinAt (fun r => (X.extend D).val (s,r)) ((X.extend D).slope (s,y)) S y := by
    apply deriv_closed hS
    intro hy
    have dm := deriv_mirror h hy b d hb hd
    have dv := (hx.deriv (mirror_mem h (s,y))).scomp y dm (fun r _ => mirror_mem h (s,r))
    have g := dv.const_sub (2 * X.val (s,b))
    simp only [smul_eq_mul, neg_mul, neg_neg] at g
    have he r (hr : r ∈ S) :
        (X.extend D).val (s,r) = 2 * X.val (s,b) - X.val (s,mirror D (s,r)) := by
      simp only [extend, hb r hr]
    exact g.congr he (he _ hy)
  have hunion : D.seg s ∪ Iic (D.left s) ∪ Ici (D.right s) = univ := by
    rw [union_comm (D.seg _), Box.seg, Iic_union_Icc_eq_Iic (h.lt s).le, Iic_union_Ici]
  rw [← hasDerivWithinAt_univ, ← hunion]
  refine HasDerivWithinAt.union (.union ?_ ?_) ?_
  · refine deriv_closed isClosed_Icc fun hy => ?_
    have he := extend_same h X
    rw [he.slope (show (s,y) ∈ D.dom from hy)]
    exact (hx.deriv hy).congr (fun r hr => he.val (show (s,r) ∈ D.dom from hr)) (he.val hy)
  · refine out isClosed_Iic (D.left s) (-1) (fun _ hr => h.cut_left hr) fun _ hr => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_one_mul]
  · refine out isClosed_Ici (D.right s) 1 (fun _ hr => h.cut_right hr) fun _ hr => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hr), one_mul]

private lemma extend_cont (h : D.Regular) (hx : X.Valid D) :
    Continuous (X.extend D).val ∧ Continuous (X.extend D).slope := by
  have cc := continuous_fst.prodMk h.cont_cut
  have cm := continuous_fst.prodMk (cont_mirror h)
  exact ⟨(continuous_const.mul (hx.cont.comp_continuous cc h.cut_mem)).sub
    (hx.cont.comp_continuous cm (mirror_mem h)),
    ((cont_damping h).pow 2).mul (hx.cont_slope.comp_continuous cm (mirror_mem h))⟩

/-- Potential obtained by extension of the k jet and integration. -/
public def pot (X : Jet ℝ) (D : Box) (q : ℝ → ℝ) : Pot where
  k := (X.extend D).val
  ky := (X.extend D).slope
  q t := q t.1 - D.prim (X.extend D).val t

public lemma pot_q (X : Jet ℝ) (D : Box) (q : ℝ → ℝ) (s : ℝ) :
    (X.pot D q).q (s,D.a s) = q s := by
  simp [pot, Box.prim_a]

public lemma pot_k (h : D.Regular) (X : Jet ℝ) (q : ℝ → ℝ) (ht : t ∈ D.dom) :
    (X.pot D q).k t = X.val t :=
  (extend_same h X).val ht

public lemma pot_ky (h : D.Regular) (X : Jet ℝ) (q : ℝ → ℝ) (ht : t ∈ D.dom) :
    (X.pot D q).ky t = X.slope t :=
  (extend_same h X).slope ht

public lemma Valid.pot (h : D.Regular) (hx : X.Valid D) {q : ℝ → ℝ} (hq : Continuous q)
    {M : ℝ} (hb : ∀ t ∈ D.dom, |X.val t| ≤ M) (hs : ∀ t ∈ D.dom, |X.slope t| ≤ M) :
    (X.pot D q).Good (3*M) := by
  obtain ⟨cc,cs⟩ := extend_cont h hx
  refine ⟨?_, cc, cs, ?_, extend_deriv h hx, ?_, ?_⟩
  · exact (hq.comp continuous_fst).sub (Box.cont_prim h.cont cc)
  · exact fun s y => (D.deriv_prim cc s y).const_sub (q s)
  · intro t
    change |2 * X.val (t.1, D.cut t) - X.val (t.1, mirror D t)| ≤ _
    rw [abs_le]
    constructor <;> rarith [abs_le.mp (hb _ (h.cut_mem t)),
      abs_le.mp (hb (t.1,mirror D t) (mirror_mem h t))]
  · intro t
    change |damping D t ^ 2 * X.slope (t.1,mirror D t)| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (le_trans (pow_le_one₀ (damping_range h t).1 (damping_range h t).2)
      (by norm_num)) (hs _ (mirror_mem h t)) (abs_nonneg _) (by norm_num)

public lemma pot_pair (h : D.Regular) (q : ℝ → ℝ) {Y : Jet ℝ} {d L : ℝ} (hd : 0 ≤ d)
    (hL : 0 ≤ L)
    (he : ∀ t ∈ D.dom, |X.val t - Y.val t| ≤ d * D.weight L t.1 t.2) :
    Paired D L d (X.pot D q) (Y.pot D q) where
  nonneg := hd
  anchor _ := by rw [pot_q, pot_q]
  weighted s y hy := by
    have ht : (s,y) ∈ D.dom := hy
    rw [pot_k h _ _ ht, pot_k h _ _ ht]
    exact he _ ht
  outside s y := by
    have e r (hr : r ∈ D.seg s) :
        |X.val (s,r) - Y.val (s,r)| ≤ d * Real.exp (L * D.width s) :=
      (he _ hr).trans (mul_le_mul_of_nonneg_left (h.weight_le hL hr) hd)
    simp only [pot, extend, abs_le]
    constructor <;> rarith [abs_le.mp (e _ (h.cut_mem (s,y))),
      abs_le.mp (e _ (mirror_mem h (s,y)))]

public lemma pot_q_eq (h : D.Regular) (X : Jet ℝ) (q : ℝ → ℝ) (ht : t ∈ D.dom) :
    (X.pot D q).q t = q t.1 - D.prim X.val t :=
  congrArg (q t.1 - ·) (h.prim_congr (extend_same h X).val ht)

end Jet
end Solver

/-! ## One row of the radial iteration -/

namespace Solver

@[expose] public section

/-- One or two radial integrations. We use two in the row with n=0. -/
def anti (D : Box) (n : ℕ) (a d : ℝ → ℝ) (f : Data) : Jet ℝ where
  val t := a t.1 +
    if n = 0 then (t.2-D.a t.1) * d t.1 + D.prim (D.prim f) t else D.prim f t
  slope t := if n = 0 then d t.1 + D.prim f t else f t

section
variable {D : Box} {a d : ℝ → ℝ} {f : Data}

lemma valid_anti (h : D.Regular) (n : ℕ) (ha : Continuous a) (hd : Continuous d)
    (hf : ContinuousOn f D.dom) : (anti D n a d f).Valid D := by
  have hc := h.contOn_prim hf
  have ca := (ha.comp continuous_fst).continuousOn (s := D.dom)
  have cd := (hd.comp continuous_fst).continuousOn (s := D.dom)
  by_cases hn : n = 0
  · simp only [anti, hn, ↓reduceIte]
    have g := continuousOn_snd.sub (h.cont.comp continuous_fst).continuousOn (s := D.dom)
    refine ⟨ca.add ((g.mul cd).add (h.contOn_prim hc)), cd.add hc, ?_⟩
    intro s y hy
    have dd := ((hasDerivAt_id' y).sub_const (D.a s)).mul_const (d s)
    rw [one_mul] at dd
    exact (dd.hasDerivWithinAt.add (h.derivWithin_prim hc hy)).const_add (a s)
  · simp only [anti, hn, ↓reduceIte]
    exact ⟨ca.add hc, hf, fun {s} _ hy => (h.derivWithin_prim hf hy).const_add (a s)⟩

lemma anti_val (h : D.Regular) (n : ℕ) (a d : ℝ → ℝ)
    (hf : ContinuousOn f D.dom) {s y : ℝ} (hy : y ∈ D.seg s) :
    (anti D n a d f).val (s,y) =
      (a s + (if n = 0 then (y-D.a s) * d s else 0)) +
      ∫ r in D.a s..y, (y-r) ^ (1-n) * f (s,r) := by
  cases n with
  | zero => simp [anti, h.prim_prim hf hy, add_assoc]
  | succ n =>
    have : 1 - n.succ = 0 := by omega
    simp [anti, this, Box.prim]

end

def moment (g : Gas) (n : ℕ) : Data :=
  fun t => μ g n t.1 t.2

lemma moment_zero_nonneg (g : Gas) (t : ℝ × ℝ) : 0 ≤ moment g 0 t := by
  simp only [moment, μ, Pulse.moment, pow_zero, one_mul]
  exact div_nonneg (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)

structure Material (D : Box) (g : Gas) (Z : ℝ) : Prop where
  nonneg : 0 ≤ Z
  cd : ∀ t ∈ D.dom, ∀ u, ContDiffAt ℝ 1 g (t,u)
  support : ∀ t ∈ D.dom, ∀ u, g (t,u) ≠ 0 → u ∈ Ioo 0 Z

def Grade (D : Box) (g : Gas) (T B : ℝ) : Prop :=
  ∀ t ∈ D.dom, |t.1| ≤ T → ∀ u,
    |g (t,u)| ≤ B ∧ ‖fderiv ℝ g (t,u)‖ ≤ B

lemma Material.cont {D : Box} {g : Gas} {Z : ℝ} (h : Material D g Z) (n : ℕ) :
    ContinuousOn (moment g n) D.dom := by
  have c : ContinuousOn (fun t => (∫ u in (0:ℝ)..Z, u^n * g (t,u)^2) / 2) D.dom := by
    apply Box.continuousOn
    intro t ht
    apply ContinuousAt.div_const
    refine (ContDiffAt.integral (n := 1) (r₀ := fun p => p.2^n * g p^2)
      contDiffAt_const contDiffAt_const (fun u _ => ?_) (by decide)).continuousAt
    exact (contDiffAt_snd.pow _).mul ((h.cd t ht u).pow _)
  exact c.congr (fun _ ht => Pulse.moment_eq_interval _ _ h.nonneg (h.support _ ht))

structure SectionBound (D : Box) (s : ℝ) (f : Data) (C : ℝ) : Prop where
  bound : ∀ y ∈ D.seg s, |f (s,y)| ≤ C
  lip : ∀ x ∈ D.seg s, ∀ y ∈ D.seg s, |f (s,x)-f (s,y)| ≤ C * |x-y|

namespace SectionBound
variable {D : Box} {s C K : ℝ} {f g : Data}

lemma mono (h : SectionBound D s f C) (hc : C ≤ K) : SectionBound D s f K :=
  ⟨fun _ hy => (h.bound _ hy).trans hc, fun _ hx _ hy =>
    (h.lip _ hx _ hy).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩

lemma add (h : SectionBound D s f C) (h' : SectionBound D s g K) :
    SectionBound D s (fun t => f t + g t) (C + K) := by
  refine ⟨fun _ hy => (abs_add_le ..).trans (add_le_add (h.bound _ hy) (h'.bound _ hy)), ?_⟩
  intro x hx y hy
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h.lip _ hx _ hy) (h'.lip _ hx _ hy))

private lemma product {x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ K) : |x*y| ≤ C*K := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma mul (h : SectionBound D s f C) (h' : SectionBound D s g K) :
    SectionBound D s (fun t => f t * g t) (C*K + C*K) := by
  constructor
  · intro y hy
    have e := product (h.bound _ hy) (h'.bound _ hy)
    exact e.trans (le_add_of_nonneg_right ((abs_nonneg _).trans e))
  · intro x hx y hy
    rw [← sub_add_sub_cancel (f _ * _) (f (s,x) * g (s,y)) _, ← mul_sub, ← sub_mul]
    refine (abs_add_le ..).trans ((add_le_add (product (h.bound _ hx) (h'.lip _ hx _ hy))
      (product (h.lip _ hx _ hy) (h'.bound _ hy))).trans ?_)
    rarith

lemma time (k : ℝ → ℝ) (hk : |k s| ≤ K) :
    SectionBound D s (fun t => k t.1) K := by
  refine ⟨fun _ _ => hk, fun _ _ _ _ => ?_⟩
  rw [sub_self, abs_zero]
  exact mul_nonneg ((abs_nonneg _).trans hk) (abs_nonneg _)

end SectionBound

lemma Grade.moment_bound {D : Box} {g : Gas} {T B Z s : ℝ}
    (hg : Grade D g T B) (hm : Material D g Z) (hs : |s| ≤ T) (n : ℕ) :
    SectionBound D s (moment g n) (Z^n * Z * B * B) := by
  have density y (hy : y ∈ D.seg s) : Density (fun u => g ((s,y),u)) Z B :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hm.cd (s,y) hy u).continuousAt.comp (f := fun u => ((s,y),u))
        (continuousAt_const.prodMk continuousAt_id),
      hm.support (s,y) hy, fun u => (hg (s,y) hy hs u).1⟩
  refine ⟨fun _ hy => (density _ hy).abs_le hm.nonneg n, fun x hx y hy => ?_⟩
  rw [mul_assoc]
  refine (density x hx).lip (density y hy) hm.nonneg (fun u => ?_) n
  apply mvt_abs (f := fun r => g ((s,r),u))
    (fun r => fderiv ℝ g ((s,r),u) ((0,1),0))
  · intro r hr
    exact ((hm.cd (s,r) (ordConnected_Icc.uIcc_subset hy hx hr) u).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_const r s).prodMk (hasDerivAt_id' r)).prodMk (hasDerivAt_const r u))
  · intro r hr
    refine LE.le.trans ((fderiv ℝ g _).le_opNorm _) ?_
    simpa [Prod.norm_def] using (hg (s,r) (ordConnected_Icc.uIcc_subset hy hx hr) hs u).2

/-- Source of one component: `b + c σ μ_n`, σ constant along each section. -/
structure Row where
  b : Data
  c : Data
  σ : ℝ → ℝ

namespace Row

def src (R : Row) (n : ℕ) (g : Gas) : Data :=
  fun t => R.b t + R.c t * (R.σ t.1 * moment g n t)

/-- Bounds for one row on one trial, with b=0 for the n=0 row. -/
structure Good (R : Row) (D : Box) (n : ℕ) (C : ℝ) : Prop where
  le : n ≤ 1
  cont_b : ContinuousOn R.b D.dom
  cont_c : ContinuousOn R.c D.dom
  cont_σ : Continuous R.σ
  zero : n = 0 → ∀ t, R.b t = 0
  b : ∀ s, SectionBound D s R.b C
  c : ∀ s, SectionBound D s R.c C
  low : ∀ t ∈ D.dom, 1 ≤ C * R.c t
  σ : ∀ s, |R.σ s| ≤ C

variable {R : Row} {D : Box} {n : ℕ} {g : Gas} {C Z : ℝ}

lemma Good.cont (h : R.Good D n C) (hg : Material D g Z) :
    ContinuousOn (R.src n g) D.dom :=
  h.cont_b.add (h.cont_c.mul ((h.cont_σ.comp continuous_fst).continuousOn.mul (hg.cont n)))

/-- One bound for the local slope Lipschitz constant, independent of the trial. -/
lemma lip_anti (n : ℕ) (C Z B : ℝ) : ∃ K : ℝ,
    ∀ D : Box, D.Regular → ∀ R : Row, R.Good D n C → ∀ g, Material D g Z →
      ∀ T, Grade D g T B → ∀ a d, (anti D n a d (R.src n g)).Lip D T K := by
  let M := Z^n * Z * B * B
  let E := C*M + C*M
  let K := C + (C*E + C*E)
  refine ⟨K, fun D hD R h g hm T hg a d s hs x hx y hy => ?_⟩
  have sec : SectionBound D s (R.src n g) K :=
    (h.b s).add ((h.c s).mul ((SectionBound.time _ (h.σ s)).mul
      (hg.moment_bound hm hs n)))
  by_cases hn : n = 0
  · subst n
    simp only [anti, ↓reduceIte, add_sub_add_left_eq_sub]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ => hD.derivWithin_prim (h.cont hm)) sec.bound (convex_Icc ..) hy hx
  · simp only [anti, hn, ↓reduceIte]
    exact sec.lip x hx y hy

/-- Two rows being compared in a d-ball; same σ. -/
structure Pair (D : Box) (C L d : ℝ) (R S : Row) : Prop where
  σ : R.σ = S.σ
  b : ∀ t ∈ D.dom, |R.b t - S.b t| ≤ C*d * D.weight L t.1 t.2
  c : ∀ t ∈ D.dom, |R.c t - S.c t| ≤ C*d * D.weight L t.1 t.2

end Row
end

/-! ## Contraction estimate for one row -/

namespace Row

variable {D : Box} {R S : Row} {n : ℕ} {g h : Gas}
variable {C η Z L d : ℝ} {a v : ℝ → ℝ}

private lemma anti_diff {f k : Data} (hD : D.Regular)
    (hf : ContinuousOn f D.dom) (hk : ContinuousOn k D.dom)
    {s y : ℝ} (hy : y ∈ D.seg s) :
    (anti D n a v f).val (s,y) - (anti D n a v k).val (s,y) =
      ∫ r in D.a s..y, (y-r)^(1-n) * (f (s,r) - k (s,r)) := by
  rw [anti_val hD n a v hf hy, anti_val hD n a v hk hy, add_sub_add_left_eq_sub]
  simp only [mul_sub _ (f _)]
  rw [intervalIntegral.integral_sub]
  · exact (((continuousOn_const.sub continuousOn_id).pow _).mul
      ((Box.slice hf s).mono (hD.subset hy))).intervalIntegrable
  · exact (((continuousOn_const.sub continuousOn_id).pow _).mul
      ((Box.slice hk s).mono (hD.subset hy))).intervalIntegrable

private lemma gas_diff (hD : D.Regular) (hs : S.Good D n C)
    (hc : 0 < C)
    (hg : Material D g Z) (hh : Material D h Z) (hcpr : Comparison D L η (C*d) g h)
    {s y : ℝ} (hy : y ∈ D.seg s) :
    |(anti D n a v (S.src n g)).val (s,y) - (anti D n a v (S.src n h)).val (s,y)| ≤
      (C^3 * η) * d * D.weight L s y := by
  let f r := S.c (s,D.cut (s,r)) / C
  have test : Test f := by
    constructor
    · intro r
      unfold f
      rw [abs_div, abs_of_pos hc, div_le_one hc]
      exact (hs.c s).bound _ (hD.cut_mem (s,r))
    · intro r t
      unfold f
      rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀' hc]
      exact ((hs.c s).lip _ (hD.cut_mem (s,r)) _ (hD.cut_mem (s,t))).trans
        (mul_le_mul_of_nonneg_left (hD.cut_lip ..) hc.le)

  rw [anti_diff hD (hs.cont hg) (hs.cont hh) hy]
  have eq r (hr : r ∈ uIcc (D.a s) y) :
      (y-r)^(1-n) * (S.src n g (s,r) - S.src n h (s,r)) =
        S.σ s * C * (f r * (y-r)^(1-n) * (μ g n s r - μ h n s r)) := by
    have cut := hD.cut_eq (t := (s,r)) (hD.subset hy hr)
    simp only [src, moment, f, cut]
    field_simp
    rarith
  rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_const_mul, abs_mul, abs_mul,
    abs_of_pos hc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hs.σ s) hc.le)
    (hcpr _ _ hy _ test _ hs.le) (abs_nonneg _) (by positivity)).trans (by rarith)

private lemma base_diff (hr : R.Good D n C) (hc : 0 < C)
    (hp : Pair D C L d R S) {t} (ht : t ∈ D.dom) :
    |(R.src n g t - R.b t) - (S.src n g t - S.b t)| ≤
      C*d * D.weight L t.1 t.2 * (C * |R.src n g t - R.b t|) := by
  simp only [src, add_sub_cancel_left, hp.σ]
  rw [← sub_mul, abs_mul]
  refine mul_le_mul (hp.c t ht) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hp.c t ht))
  rw [abs_mul (R.c t), ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _)
    ((hr.low t ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le))

private lemma total_zero (hD : D.Regular) (hr : R.Good D 0 C) (hc : 0 < C)
    (hslope : ∀ t ∈ D.dom, |(anti D 0 a v (R.src 0 g)).slope t| ≤ C)
    {s y : ℝ} (hy : y ∈ D.seg s) :
    |∫ r in D.a s..y, (|R.src 0 g (s,r)|)| ≤ C + C := by
  have hb : |∫ r in D.a s..y, R.src 0 g (s,r)| ≤ C + C := by
    have h1 := hslope (s,y) hy
    have h2 := hslope (s,_) (hD.anchor s)
    simp only [anti, ↓reduceIte, Box.prim_a] at h1 h2
    change |D.prim (R.src 0 g) (s,y)| ≤ _
    rw [abs_le]
    constructor <;> rarith [abs_le.mp h1, abs_le.mp h2]
  have e r : R.src 0 g (s,r) = R.c (s,r) * (R.σ s * moment g 0 (s,r)) := by
    simp only [src, hr.zero rfl, zero_add]
  have cp r (hr' : r ∈ uIcc (D.a s) y) : 0 ≤ R.c (s,r) := by
    by_contra! h
    rarith [hc * h, hr.low (s,r) (hD.subset hy hr')]
  rcases le_total 0 (R.σ s) with ht|ht
  · have he r (hr' : r ∈ uIcc (D.a s) y) : |R.src 0 g (s,r)| = R.src 0 g (s,r) := by
      rw [e]
      exact abs_of_nonneg (mul_nonneg (cp r hr') (mul_nonneg ht (moment_zero_nonneg ..)))
    rwa [intervalIntegral.integral_congr he]
  · have he r (hr' : r ∈ uIcc (D.a s) y) : |R.src 0 g (s,r)| = -R.src 0 g (s,r) := by
      rw [e]
      exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (cp r hr')
        (mul_nonpos_of_nonpos_of_nonneg ht (moment_zero_nonneg ..)))
    rwa [intervalIntegral.integral_congr he, intervalIntegral.integral_neg, abs_neg]

private lemma coeff_diff (hD : D.Regular) (hr : R.Good D n C) (hs : S.Good D n C)
    (hc : 0 < C) (hl : 0 < L) (hd : 0 ≤ d) (hp : Pair D C L d R S)
    (hg : Material D g Z)
    (hslope : ∀ t ∈ D.dom, |(anti D n a v (R.src n g)).slope t| ≤ C)
    {s y : ℝ} (hy : y ∈ D.seg s) :
    |(anti D n a v (R.src n g)).val (s,y) - (anti D n a v (S.src n g)).val (s,y)| ≤
      (C + 2*C^3) * d * (D.weight L s y / L) := by
  rw [anti_diff hD (hr.cont hg) (hs.cont hg) hy]
  by_cases hn : n = 0
  · -- Double integration: trade distance for a gain from the exponential weight;
    -- for the remaining integral it suffices to bound the total.
    subst n
    simp only [Nat.sub_zero, pow_one]
    let K := C^2 * d * (D.weight L s y / L)
    have w := D.weight_pos L s y
    have hk : 0 ≤ K := by unfold K; positivity
    refine (abs_integral_le (g := fun r => K * |R.src 0 g (s,r)|)
      (continuousOn_const.mul
        (((Box.slice (hr.cont hg) s).mono (hD.subset hy)).abs)).intervalIntegrable ?_).trans ?_
    · intro r h
      have e := base_diff (g := g) hr hc hp (t := (s,r)) (hD.subset hy h)
      simp only [hr.zero rfl, hs.zero rfl, sub_zero] at e
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans ?_
      unfold K
      have z : 0 ≤ C^2*d * |R.src 0 g (s,r)| := by positivity
      rarith [z * Box.dist_mul_weight hl h]
    · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hk]
      refine (mul_le_mul_of_nonneg_left (total_zero hD hr hc hslope hy) hk).trans ?_
      unfold K
      rarith [show 0 ≤ C*d*(D.weight L s y / L) by positivity]
  · -- Single integration: now the output derivative directly controls the source.
    simp only [show 1-n=0 by omega, pow_zero, one_mul]
    refine Box.abs_integral_le_weight hl (by positivity) (fun r h => ?_)
    have ht : (s,r) ∈ D.dom := hD.subset hy h
    have hb := hslope _ ht
    simp only [anti, hn, ↓reduceIte] at hb
    have w := D.weight_pos L s r
    have e := (base_diff (g := g) hr hc hp ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
        (add_le_add hb ((hr.b _).bound _ ht))) hc.le)
      (by change 0 ≤ C*d * D.weight L s r; positivity))
    rw [abs_le]
    constructor <;> rarith [abs_le.mp e, abs_le.mp (hp.b _ ht)]

@[expose] public section

/-- Scalar choices for comparison tolerance and weight. -/
structure Rate (C η L : ℝ) : Prop where
  pos : 0 < L
  small : C^3 * η ≤ 1/4
  big : C + 2*C^3 ≤ L/4

lemma rates (hc : 0 < C) : ∃ η > 0, ∃ L₀ > 0, ∀ L ≥ L₀, Rate C η L :=
  ⟨1/4/C^3, by positivity, 4*(C+2*C^3), by positivity, fun _ h =>
    ⟨lt_of_lt_of_le (by positivity) h, (mul_div_cancel₀ _ (by positivity)).le,
      by rarith [h]⟩⟩

/-- Contraction contribution of an update row. We assume bounds for
the coefficients and their differences, a bound for the slope of the
**output** on the first trial, and the weak comparison for the gases. -/
lemma compare (hD : D.Regular) (hr : R.Good D n C) (hs : S.Good D n C)
    (hc : 0 < C) (hd : 0 ≤ d) (rate : Rate C η L) (hp : Pair D C L d R S)
    (hg : Material D g Z) (hh : Material D h Z)
    (hslope : ∀ t ∈ D.dom, |(anti D n a v (R.src n g)).slope t| ≤ C)
    (hcpr : Comparison D L η (C*d) g h) {t} (ht : t ∈ D.dom) :
    |(anti D n a v (R.src n g)).val t - (anti D n a v (S.src n h)).val t| ≤
      d/2 * D.weight L t.1 t.2 := by
  obtain ⟨s,y⟩ := t
  refine (abs_sub_le ..).trans ((add_le_add
    (coeff_diff hD hr hs hc rate.pos hd hp hg hslope ht)
    (gas_diff hD hs hc hg hh hcpr ht)).trans ?_)
  have hl := rate.pos
  have hw := (D.weight_pos L s y).le
  dsimp only
  rarith [hd * (div_nonneg hw hl.le) * rate.big, hd * hw * rate.small,
    congrArg (d * ·) (mul_div_cancel₀ (D.weight L s y) hl.ne')]

end
end Row
end Solver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia
