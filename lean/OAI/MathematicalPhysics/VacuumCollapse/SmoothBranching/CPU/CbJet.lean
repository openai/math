module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Weighted jet calculus

The `Jet` and `Typed` bounds of `CPU.Cb.Defs` measure the cost of a
field and its derivatives when each derivative can lose some fixed power.
They work well for compositions and zooming. Here we collect a
basic API for them. We also give some properties of microscopic
neighborhoods, in preparation for the field calculus.

In particular:
* `Jet.zoom`, `Jet.of_zoom` : equivalence with ordinary jet bounds
  `Ultra.JetAt` after rescaling;
* `Jet.comp`, `Jet.comp_centered` : composition;
* `jet_of_top`, `typed_sharpen` : improved bounds just from
  improving the values locally;
* `jet_negl` : negligibility in k-jets from negligible values and
  polynomial control through k+1 derivatives;
* `Warm` : convenient for working with a function smooth on some
  open subset;
* `Taylor.diff`, `Taylor.second` : first and second difference rules
  for composing jets into a smooth function. We factor the error
  through first derivatives integrated along segments;
* properties of `Mic`, `Zone`, `InCh`.

For local estimates at a chosen `Scale`, use a valid such model
(`Scale.Ok`). During calculations involving this assumption we
sometimes package it as the instance `Fact Scale.Ok`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow

section

open Ultra Param
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

variable [Scale]

lemma Scale.Ok.fact (h : Scale.Ok) : Fact Scale.Ok := ⟨h⟩

lemma scaleOk [Fact Scale.Ok] : Scale.Ok := Fact.out

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedAddCommGroup H]
  {p q a b : Hy ℝ} {x y z : Hy E} {j k : Hy ℕ}

namespace Mic

lemma tiny (h : Mic p x y) : ‖y - x‖ ≺[Budget.level YY] 1 := h.1
lemma bound (h : Mic p x y) : ‖y - x‖ ≲[sub] hh ^ p := h.2

lemma refl (x : Hy E) : Mic p x x := by
  constructor <;> simp only [sub_self, norm_zero] <;> ugrow []

lemma symm (h : Mic p x y) : Mic p y x := by
  simpa only [Mic, norm_sub_rev] using h

lemma trans (h : Mic p x y) (h' : Mic p y z) : Mic p x z := by
  have e : Ev (‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖) := .of_forall (by
    intro; simpa only [← dist_eq_norm] using dist_triangle z y x)
  constructor
  · ugrow [e, h.1, h'.1]
  · ugrow [e, h.2, h'.2]

lemma of_zero (e : ‖y - x‖ ≺[Budget.level YY] 1) : Mic 0 x y :=
  ⟨e, by simpa only [Real.rpow_zero] using e.bound.mono level_le_sub⟩

lemma zero (h : Mic p x y) : Mic 0 x y := of_zero h.1

lemma mono [Fact Scale.Ok] (h : Mic p x y) (e : Ev (q ≤ p)) : Mic q x y :=
  ⟨h.1, h.2.trans (scaleOk.rpow_le e)⟩

lemma of_pos [Fact Scale.Ok] (sp : Std YY p) (pos : Ev (0 < p))
    (h : ‖y - x‖ ≲[sub] hh ^ p) : Mic p x y :=
  ⟨fun g ↦ scaleOk.strict_rpow sp pos ((g.mono level_le_sub).trans h), h⟩

lemma smaller {u v : Hy F} (h : Mic p x y)
    (e : ‖v - u‖ ≲[Budget.level YY] ‖y - x‖) : Mic p u v :=
  ⟨by ugrow [e, h.1], (e.mono level_le_sub).trans h.2⟩

lemma of_closer {u v : Hy F} (h : Mic p x y)
    (e : Ev (‖v - u‖ ≤ ‖y - x‖)) : Mic p u v :=
  h.smaller (.of_le (.of_forall (norm_nonneg _)) e)

lemma ball (h : Mic p x y) (e : Ev (z ∈ Metric.closedBall x ‖y - x‖)) : Mic p x z :=
  h.of_closer (by simpa only [Metric.mem_closedBall, dist_eq_norm] using e)

lemma of_ball {r : Hy ℝ} (tr : r ≺[Budget.level YY] 1)
    (br : r ≲[sub] hh ^ p)
    (e : Ev (y ∈ Metric.closedBall x r)) : Mic p x y := by
  simp only [Metric.mem_closedBall, dist_eq_norm] at e
  exact ⟨by ugrow [tr, e], by ugrow [br, e]⟩

lemma of_eq (e : Ev (x = y)) : Mic p x y :=
  (refl x).of_closer (e.mono fun h => by rw [h])

lemma prodMk {u v : Hy F} (h : Mic p x y) (h' : Mic p u v) :
    Mic p (x, u) (y, v) :=
  trans (y := (y, u))
    (h.of_closer (.of_forall (by simp [Prod.norm_def])))
    (h'.of_closer (.of_forall (by simp [Prod.norm_def])))

lemma eventually [Fact Scale.Ok] {P : Hy (E → Prop)}
    (h : ∀ y : Hy E, Mic p x y → Ev (P y)) : Ev (∀ᶠ y in 𝓝 x, P y) := by
  let r : Hy ℝ := min hh (hh ^ p)
  have hr : Ev (0 < r) := filter_all _ => lt_min ¡scaleOk.pos ¡(scaleOk.rpow_pos p)
  have tr : r ≺[Budget.level YY] 1 := by
    refine fun h ↦ scaleOk.strict ((h.mono level_le_sub).trans ?_)
    exact .of_le (hr.mono le_of_lt) (.of_forall (min_le_left ..))
  have br : r ≲[sub] hh ^ p :=
    .of_le (hr.mono le_of_lt) (.of_forall (min_le_right ..))
  have e : Ev (∀ y ∈ Metric.closedBall x r, P y) := ev_forall.mpr fun y ↦
    ev_imp.mpr fun e ↦ h y (of_ball tr br e)
  exact filter_all _ =>
    Filter.Eventually.mono (Metric.closedBall_mem_nhds x ¡hr) fun _ hy => (¡e) _ hy

lemma eventuallyEq [Fact Scale.Ok] {α : Type} {f g : Hy (E → α)}
    (h : ∀ y : Hy E, Mic p x y → Ev (f y = g y)) :
    Ev (f =ᶠ[𝓝 x] g) :=
  eventually h

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma map (m : E →L[ℝ] F) (h : Mic p x y) :
    Mic p (m x) (m y) := by
  have e : Ev (‖m y - m x‖ ≤ ‖m‖ * ‖y - x‖) :=
    .of_forall (by intro; rw [← map_sub]; exact m.le_opNorm _)
  exact h.smaller (by ugrow [e])

lemma mean_value {b : Budget} {A : Hy ℝ} {f : Hy (E → F)} (h : Mic p x y)
    (hf : ∀ z : Hy E, Mic p x z → Ev (DifferentiableAt ℝ f z) ∧
      ‖fderiv ℝ f z‖ ≲[b] A) :
    ‖f y - f x‖ ≲[b] A * ‖y - x‖ := by
  obtain ⟨C, hb, _, hd⟩ := b.uniform (· ∈ Metric.closedBall x ‖y - x‖)
    (fun z ↦ ‖fderiv ℝ f z‖) (fun _ ↦ A) fun _ e ↦ (hf _ (h.ball e)).2
  have hf' : Ev (∀ z ∈ Metric.closedBall x ‖y - x‖, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun _ ↦ ev_imp.mpr fun e ↦ (hf _ (h.ball e)).1
  have e : Ev (‖f y - f x‖ ≤ C * |A| * ‖y - x‖) := by
    filter_upwards [hf', hd] with i hf' hd
    exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le hf'
      (fun z ez ↦ (le_abs_self _).trans (hd z ez))
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl])
  ugrow [hb, e]

lemma smooth {f : Hy (E → F)} (h : Mic p x y)
    (hf : ∀ z : Hy E, Mic p x z → Ev (DifferentiableAt ℝ f z) ∧ Lim ‖fderiv ℝ f z‖) :
    Mic p (f x) (f y) :=
  h.smaller (by simpa only [one_mul] using h.mean_value hf)

end Mic

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
  {f g : Hy (E → F)}

namespace Jet

lemma cd (hf : Jet k p a f x) : Ev (ContDiffAt ℝ k f x) := hf.1

lemma iter (hf : Jet k p a f x) (e : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f x‖ ≲[sub] hh ^ (a - j * p) :=
  hf.2 j e

lemma val (hf : Jet k p a f x) : ‖f x‖ ≲[sub] hh ^ a := by
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero] using
    hf.iter (.of_forall (Nat.zero_le _))

lemma of_le (hf : Jet k p a f x) (e : Ev (j ≤ k)) :
    Jet j p a f x :=
  ⟨filter_all _ => (¡hf.cd).of_le (by exact_mod_cast ¡e), fun _ h ↦
    hf.iter (filter_all _ => (¡h).trans ¡e)⟩

lemma mono_each [Fact Scale.Ok] (hf : Jet k p a f x)
    (e : Ev (∀ i : ℕ, i ≤ k → b - i * q ≤ a - i * p)) : Jet k q b f x :=
  ⟨hf.1, fun i h ↦ (hf.iter h).trans (scaleOk.rpow_le (filter_all _ => (¡e) i ¡h))⟩

lemma mono [Fact Scale.Ok] (hf : Jet k p a f x) (ep : Ev (p ≤ q)) (ea : Ev (b ≤ a)) :
    Jet k q b f x := by
  apply hf.mono_each
  exact filter_all _ => fun i _ ↦ sub_le_sub ¡ea
    (mul_le_mul_of_nonneg_left ¡ep (Nat.cast_nonneg i))

lemma mono_p [Fact Scale.Ok] (hf : Jet k p a f x) (e : Ev (p ≤ q)) : Jet k q a f x :=
  hf.mono e (.of_forall le_rfl)

lemma mono_cost [Fact Scale.Ok] (hf : Jet k p a f x) (e : Ev (b ≤ a)) : Jet k p b f x :=
  hf.mono (.of_forall le_rfl) e

lemma congr (hf : Jet k p a f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Jet k p a g x := by
  refine ⟨filter_all _ => (¡hf.cd).congr_of_eventuallyEq ¡he, fun i e ↦ ?_⟩
  exact Budget.Bound.trans (.of_ev_eq
    (he.mono fun h ↦ congrArg _ (h.iteratedFDeriv ℝ i).eq_of_nhds)) (hf.iter e)

lemma congr_point (hf : Jet k p a f x) (he : Ev (x = y)) : Jet k p a f y := by
  refine ⟨filter_all _ => by simpa only [¡he] using ¡hf.cd, fun i e ↦ ?_⟩
  exact Budget.Bound.trans (.of_ev_eq (he.mono fun h => by rw [h])) (hf.iter e)

lemma congr_cost (hf : Jet k p a f x) (e : Ev (a = b)) : Jet k p b f x := by
  refine ⟨hf.1, fun i h ↦ (hf.iter h).trans ?_⟩
  exact .of_ev_eq (e.mono fun h => by rw [h])

lemma congr_p (hf : Jet k p a f x) (e : Ev (p = q)) : Jet k q a f x := by
  refine ⟨hf.1, fun i h ↦ (hf.iter h).trans ?_⟩
  exact .of_ev_eq (e.mono fun h => by rw [h])

lemma zero_iff : Jet k 0 a f x ↔ JetAt sub k (hh ^ a) f x := by
  constructor
  · intro h
    refine JetAt.of_iter h.1 fun i e ↦ ?_
    simpa only [mul_zero, sub_zero] using h.iter e
  · intro h
    refine ⟨h.cd, fun i e ↦ ?_⟩
    simpa only [mul_zero, sub_zero] using h.iter e

lemma order_zero_iff : Jet 0 p a f x ↔ Ev (ContDiffAt ℝ 0 f x) ∧ ‖f x‖ ≲[sub] hh ^ a := by
  refine ⟨fun h ↦ ⟨by simpa only [Nat.cast_zero] using h.1, h.val⟩,
    fun h ↦ ⟨by simpa only [Nat.cast_zero] using h.1, ?_⟩⟩
  intro j e
  exact Budget.Bound.trans (.of_ev_eq (e.mono fun e ↦ by
      rw [Nat.eq_zero_of_le_zero e, norm_iteratedFDeriv_zero]))
    (h.2.trans (.of_ev_eq (e.mono fun e ↦ by rw [Nat.eq_zero_of_le_zero e,
      Nat.cast_zero, zero_mul, sub_zero])))

end Jet

/-! ### Zooming -/

omit [Scale] in
/-- Norm scaling of arbitrary derivatives. The nonzero-scale assumption
lets the identity work even without regularity. -/
lemma norm_iter_zoom (f : E → F) (x y : E) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖iteratedFDeriv ℝ k (fun z ↦ f (x + r • z)) y‖ =
      r ^ k * ‖iteratedFDeriv ℝ k f (x + r • y)‖ := by
  let L := Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ E
  let g := fun z ↦ f (x + z)
  have h := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
    (show L y ∈ Set.univ from Set.mem_univ _) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have d : iteratedFDeriv ℝ k (fun z ↦ f (x + r • z)) y =
      r ^ k • iteratedFDeriv ℝ k (fun z ↦ f (x + z)) (r • y) := by
    refine h.trans (ContinuousMultilinearMap.ext fun v ↦ ?_)
    have h' := (iteratedFDeriv ℝ k g (r • y)).map_smul_univ (fun _ ↦ r) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h'
    exact h'
  rw [d, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _), iteratedFDeriv_comp_add_left]

namespace Jet

section
variable [Fact Scale.Ok]

/-- Pulling back by a zoom changes the jet exponent. -/
lemma zoom_shift
    (hf : Jet k p a f (x + hh ^ q • y)) :
    Jet k (p - q) a (fun z ↦ f (x + hh ^ q • z)) y := by
  refine ⟨hf.1.mono fun h ↦ h.comp (f := fun z ↦ x + hh ^ q • z) _
      (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)),
    fun j e ↦ ?_⟩
  calc
    _ ≲[sub] (hh ^ q) ^ j * ‖iteratedFDeriv ℝ j f (x + hh ^ q • y)‖ :=
      .of_ev_eq ((scaleOk.rpow_pos q).mono (norm_iter_zoom f x y j))
    _ ≲[sub] (hh ^ q) ^ j * hh ^ (a - j * p) := .mul (.refl _) (hf.iter e)
    _ ≲[sub] _ := .of_ev_eq (scaleOk.pos.mono fun h ↦ by
      rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_add h]
      congr 1
      ring)

/-- Scaling by the jet's own exponent gives a jet bound
where all orders are at the same cost. -/
lemma zoom_at
    (hf : Jet k p a f (x + hh ^ p • y)) :
    JetAt sub k (hh ^ a) (fun z ↦ f (x + hh ^ p • z)) y :=
  zero_iff.mp (hf.zoom_shift.congr_p (.of_forall (sub_self _)))

lemma zoom (hf : Jet k p a f x) :
    JetAt sub k (hh ^ a) (fun z ↦ f (x + hh ^ p • z)) 0 :=
  zoom_at (hf.congr_point (.of_forall (by simp)))

lemma of_zoom
    (hf : JetAt sub k (hh ^ a) (fun z ↦ f (x + hh ^ p • z)) 0) : Jet k p a f x := by
  apply Jet.congr
  · exact (zoom_shift (q := -p) (x := -(hh ^ (-p) • x)) ((zero_iff.mpr hf).congr_point
        (.of_forall (neg_add_cancel _).symm))).congr_p (.of_forall (by simp))
  · filter_upwards [scaleOk.pos] with i h
    refine Filter.Eventually.of_forall fun z ↦ ?_
    beta_reduce
    rw [smul_add, smul_neg, smul_smul, smul_smul, ← Real.rpow_add h, add_neg_cancel,
      Real.rpow_zero, one_smul, one_smul, add_neg_cancel_left]

lemma zero : Jet k p a (fun _ ↦ (0 : F)) x :=
  of_zoom JetAt.zero

lemma const {c : Hy F} (hc : ‖c‖ ≲[sub] hh ^ a) : Jet k p a (fun _ ↦ c) x :=
  of_zoom (.const hc)

lemma add (hf : Jet k p a f x) (hg : Jet k p a g x) : Jet k p a (fun z ↦ f z + g z) x :=
  of_zoom (hf.zoom.add hg.zoom)

lemma neg (hf : Jet k p a f x) : Jet k p a (fun z ↦ -f z) x :=
  of_zoom hf.zoom.neg

protected lemma sub (hf : Jet k p a f x) (hg : Jet k p a g x) :
    Jet k p a (fun z ↦ f z - g z) x :=
  of_zoom (hf.zoom.sub hg.zoom)

lemma prodMk {g : Hy (E → G)} (hf : Jet k p a f x) (hg : Jet k p a g x) :
    Jet k p a (fun z ↦ (f z, g z)) x :=
  of_zoom (hf.zoom.prodMk hg.zoom)

lemma of_zoom_mul
    (hf : JetAt sub k (hh ^ a * hh ^ b) (fun z ↦ f (x + hh ^ p • z)) 0) :
    Jet k p (a + b) f x :=
  of_zoom (hf.mono (.of_ev_eq (scaleOk.pos.mono fun h => (Real.rpow_add h _ _).symm)))

lemma map (m : F →L[ℝ] G) (hf : Jet k p a f x) :
    Jet k p a (fun z ↦ m (f z)) x :=
  of_zoom (hf.zoom.map m)

lemma fst {f : Hy (E → F × G)} (hf : Jet k p a f x) :
    Jet k p a (fun z ↦ (f z).1) x :=
  of_zoom hf.zoom.fst

lemma snd {f : Hy (E → F × G)} (hf : Jet k p a f x) :
    Jet k p a (fun z ↦ (f z).2) x :=
  of_zoom hf.zoom.snd

lemma pi {I : Type} [Fintype I] {f : Hy (E → I → F)}
    (hf : ∀ i, Jet k p a (fun z ↦ f z i) x) :
    Jet k p a f x :=
  of_zoom (.pi fun i ↦ (hf i).zoom)

lemma apply {I : Type} [Fintype I] {f : Hy (E → I → F)} (hf : Jet k p a f x) (i : I) :
    Jet k p a (fun z ↦ f z i) x :=
  of_zoom (hf.zoom.apply i)

lemma clm {m : Hy (F →L[ℝ] G)} (hf : Jet k p a f x) (hm : ‖m‖ ≲[sub] 1) :
    Jet k p a (fun z ↦ m (f z)) x :=
  of_zoom ((hf.zoom.clm_comp hm).mono (.of_ev_eq (.of_forall (one_mul _))))

lemma clm_cost {m : Hy (F →L[ℝ] G)} (hf : Jet k p a f x) (hm : ‖m‖ ≲[sub] hh ^ b) :
    Jet k p (b + a) (fun z ↦ m (f z)) x :=
  of_zoom_mul (hf.zoom.clm_comp hm)

lemma const_smul {c : Hy ℝ} (hf : Jet k p a f x) (hc : c ≲[sub] 1) :
    Jet k p a (fun z ↦ c • f z) x :=
  of_zoom ((hf.zoom.const_smul hc).mono (.of_ev_eq (.of_forall (one_mul _))))

lemma const_smul_cost {c : Hy ℝ} (hf : Jet k p a f x) (hc : c ≲[sub] hh ^ b) :
    Jet k p (b + a) (fun z ↦ c • f z) x :=
  of_zoom_mul (hf.zoom.const_smul hc)

lemma clm_apply {f : Hy (E → F →L[ℝ] G)}
    (hf : Jet k p a f x) (hg : Jet k p b g x) (hk : Std YY k) :
    Jet k p (a + b) (fun z ↦ f z (g z)) x :=
  of_zoom_mul (hf.zoom.clm_apply hg.zoom (sub_powers hk))

lemma bilinear (m : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : Jet k p a f x) (hg : Jet k p b g x) (hk : Std YY k) :
    Jet k p (a + b) (fun z ↦ m (f z) (g z)) x :=
  (hf.map m).clm_apply hg hk

lemma smul {f : Hy (E → ℝ)}
    (hf : Jet k p a f x) (hg : Jet k p b g x) (hk : Std YY k) :
    Jet k p (a + b) (fun z ↦ f z • g z) x :=
  of_zoom_mul (hf.zoom.smul hg.zoom (sub_powers hk))

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (hf : Jet k p a f x) (hg : Jet k p b g x) (hk : Std YY k) :
    Jet k p (a + b) (fun z ↦ f z * g z) x :=
  of_zoom_mul (hf.zoom.mul hg.zoom (sub_powers hk))

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {f : Hy (I → E → F)}
    (hf : ∀ i : Hy I, Ev (i ∈ s) → Jet k p a (f i) x)
    (hs : ↑s.card ≲[sub] hh ^ b) :
    Jet k p (a + b) (fun z ↦ ∑ i ∈ s, f i z) x := by
  apply of_zoom_mul
  obtain ⟨C, hb, hp, h⟩ := jetAt_uniform sub (· ∈ s) (fun _ ↦ k) (fun _ ↦ hh ^ a)
    (fun i z ↦ f i (x + hh ^ p • z)) (fun _ ↦ 0) fun i e ↦ (hf i e).zoom
  have m : ↑s.card * (C * |hh ^ a|) ≲[sub] hh ^ a * hh ^ b := by
    ugrow [hs, hb]
  refine JetAt.of_bound m ?_
  filter_upwards [h] with i h
  exact ⟨ContDiffAt.sum fun j e ↦ (h j e).1,
    (jnorm_fun_sum (fun j e ↦ (h j e).1)).trans (Finset.sum_le_card_nsmul _ _ _
      (fun j e ↦ (h j e).2) |>.trans (nsmul_eq_mul ..).le)⟩

lemma center (hf : Jet k p a f x) :
    Jet k p a (fun z ↦ f z - f x) x :=
  hf.sub (const hf.val)

lemma comp_centered {g : Hy (F → G)} (hg : Jet k q a g (f x))
    (hf : Jet k p q (fun z ↦ f z - f x) x) (hk : Std YY k) :
    Jet k p a (fun z ↦ g (f z)) x := by
  let h : Hy (E → F) := fun z ↦ (hh ^ q)⁻¹ • (f (x + hh ^ p • z) - f x)
  have hh' : JetAt sub k 1 h 0 :=
    (hf.zoom.const_smul (.refl _)).mono (.of_ev_eq
      ((scaleOk.rpow_pos q).mono fun e ↦ inv_mul_cancel₀ e.ne'))
  have e : Ev (0 = h 0) := .of_forall (by simp [h])
  refine of_zoom ((hh'.comp_left (hg.zoom.congr_point e) (sub_powers hk)).congr ?_)
  filter_upwards [scaleOk.rpow_pos q] with i hp
  exact Filter.Eventually.of_forall fun z ↦ by
    change _ = g (f x + hh ^ q • ((hh ^ q)⁻¹ • _))
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]

lemma comp {g : Hy (F → G)} (hg : Jet k q a g (f x)) (hf : Jet k p q f x)
    (hk : Std YY k) : Jet k p a (fun z ↦ g (f z)) x :=
  hg.comp_centered hf.center hk

lemma shift (hf : Jet k p a f (x + y)) : Jet k p a (fun z ↦ f (x + z)) y := by
  apply of_zoom
  simpa only [add_assoc] using hf.zoom

lemma id_sub : Jet k p p (fun z ↦ z - x) x := by
  apply of_zoom
  have hz : ‖(0 : E)‖ ≲[sub] 1 := .const _
  have h := (JetAt.id (k := k) hz).const_smul (.refl (hh ^ p))
  simpa only [add_sub_cancel_left, mul_one] using h

lemma id (h : ‖x‖ ≲[sub] hh ^ p) : Jet k p p (fun z ↦ z) x := by
  simpa only [sub_add_cancel] using (id_sub (k := k) (x := x)).add (const h)

end

/-! ### Derivatives -/

protected lemma fderiv (hf : Jet (k + 1) p a f x) :
    Jet k p (a - p) (fderiv ℝ f) x := by
  refine ⟨hf.cd.mono fun h ↦ h.fderiv_right (Nat.cast_succ k).ge, fun j e ↦ ?_⟩
  simp only [norm_iteratedFDeriv_fderiv]
  exact (hf.iter (e.mono Nat.succ_le_succ)).trans (.of_ev_eq (.of_forall (by
    intro
    rw [Nat.cast_succ]
    congr 1
    ring)))

section
variable {I : Type} [Fintype I] [DecidableEq I]
  {f : Hy ((I → ℝ) → F)} {x : Hy (I → ℝ)}

lemma val_pds (hf : Jet k p a f x) {l : Hy (List I)} (hl : Ev (l.length ≤ k)) :
    ‖pds l f x‖ ≲[sub] hh ^ (a - l.length * p) := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hf.iter hl)
  exact (hf.of_le hl).cd.mono fun h ↦ norm_pds_le h

lemma of_pds (hk : Std YY k) (h : Ev (ContDiffAt ℝ k f x))
    (hf : ∀ l : Hy (List I), Ev (l.length ≤ k) →
      ‖pds l f x‖ ≲[sub] hh ^ (a - l.length * p)) :
    Jet k p a f x := by
  obtain ⟨C, hb, _, e⟩ := sub.uniform (fun l ↦ l.length ≤ k) (fun l ↦ ‖pds l f x‖)
    (fun l ↦ hh ^ (a - l.length * p)) hf
  refine ⟨h, fun j hj ↦ ?_⟩
  have m : (Fintype.card I : ℝ) ^ j ≲[sub] 1 :=
    ((hk.of_le hj).map _).level_bound.mono level_le_sub
  have e' : Ev (‖iteratedFDeriv ℝ j f x‖ ≤
      (Fintype.card I : ℝ) ^ j * (C * |hh ^ (a - j * p)|)) := by
    filter_upwards [h, e, hj] with i hi e hj
    refine norm_iteratedFDeriv_le_of_pds (hi.of_le (Nat.cast_le.mpr hj)) ?_
    intro l hl
    simpa only [hl] using (le_abs_self _).trans (e l (hl.trans_le hj))
  ugrow [hb, m, e']

protected lemma pds (l : Hy (List I)) (hf : Jet (k + l.length) p a f x) (hk : Std YY k) :
    Jet k p (a - l.length * p) (pds l f) x := by
  refine of_pds hk (hf.cd.mono fun h ↦ h.pds l (Nat.cast_add ..).ge) ?_
  intro l' h
  have e : Ev ((l' ++ l).length ≤ k + l.length) :=
    h.mono fun h ↦ by rw [List.length_append]; gcongr
  simp only [← pds_append]
  exact (hf.val_pds e).trans (.of_ev_eq (.of_forall (by
    intro
    rw [List.length_append, Nat.cast_add]
    congr 1
    ring)))

protected lemma pd (i : Hy I) (hf : Jet (k + 1) p a f x) (hk : Std YY k) :
    Jet k p (a - p) (pd i f) x := by
  simpa only [List.length_singleton, Nat.cast_one, one_mul] using! hf.pds [i] hk

end

end Jet

lemma Mic.of_jet [Fact Scale.Ok] (h : Mic p x y)
    (hf : ∀ z : Hy E, Mic p x z → Jet 1 q a f z)
    (sb : Std YY b) (hb : Ev (0 < b)) (e : Ev (b ≤ a - q + p)) :
    Mic b (f x) (f y) := by
  refine .of_pos sb hb ?_
  have hm := h.mean_value fun z hz ↦
    show Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[sub] hh ^ (a - q) from
      ⟨(hf z hz).cd.mono fun h ↦ h.differentiableAt (by simp),
        ((hf z hz).fderiv (k := 0)).val⟩
  refine hm.trans (((Budget.Bound.refl _).mul h.2).trans ?_)
  exact Budget.Bound.trans
    (.of_ev_eq (scaleOk.pos.mono fun h ↦ (Real.rpow_add h _ _).symm)) (scaleOk.rpow_le e)

namespace Typed

lemma jet (hf : Typed p a f x) (hk : Std YY k) : Jet k p a f x :=
  hf k hk

lemma val (hf : Typed p a f x) : ‖f x‖ ≲[sub] hh ^ a :=
  (hf.jet (.const 0)).val

lemma congr (hf : Typed p a f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Typed p a g x :=
  fun _ hk ↦ (hf.jet hk).congr he

lemma congr_point (hf : Typed p a f x) (he : Ev (x = y)) : Typed p a f y :=
  fun _ hk ↦ (hf.jet hk).congr_point he

lemma congr_cost (hf : Typed p a f x) (e : Ev (a = b)) : Typed p b f x :=
  fun _ hk ↦ (hf.jet hk).congr_cost e

lemma congr_p (hf : Typed p a f x) (e : Ev (p = q)) : Typed q a f x :=
  fun _ hk ↦ (hf.jet hk).congr_p e

section
variable [Fact Scale.Ok]

lemma mono (hf : Typed p a f x) (ep : Ev (p ≤ q)) (ea : Ev (b ≤ a)) :
    Typed q b f x :=
  fun _ hk ↦ (hf.jet hk).mono ep ea

lemma mono_p (hf : Typed p a f x) (e : Ev (p ≤ q)) : Typed q a f x :=
  hf.mono e (.of_forall le_rfl)

lemma mono_cost (hf : Typed p a f x) (e : Ev (b ≤ a)) : Typed p b f x :=
  hf.mono (.of_forall le_rfl) e

lemma const {c : Hy F} (hc : ‖c‖ ≲[sub] hh ^ a) : Typed p a (fun _ ↦ c) x :=
  fun _ _ ↦ .const hc

lemma map (m : F →L[ℝ] G) (hf : Typed p a f x) :
    Typed p a (fun z ↦ m (f z)) x :=
  fun k hk ↦ (hf k hk).map m

lemma fst {f : Hy (E → F × G)} (hf : Typed p a f x) :
    Typed p a (fun z ↦ (f z).1) x :=
  fun k hk ↦ (hf k hk).fst

lemma snd {f : Hy (E → F × G)} (hf : Typed p a f x) :
    Typed p a (fun z ↦ (f z).2) x :=
  fun k hk ↦ (hf k hk).snd

lemma pi {I : Type} [Fintype I] {f : Hy (E → I → F)}
    (hf : ∀ i, Typed p a (fun z ↦ f z i) x) :
    Typed p a f x :=
  fun k hk ↦ Jet.pi fun i ↦ hf i k hk

lemma apply {I : Type} [Fintype I] {f : Hy (E → I → F)} (hf : Typed p a f x) (i : I) :
    Typed p a (fun z ↦ f z i) x :=
  fun k hk ↦ (hf k hk).apply i

lemma clm {m : Hy (F →L[ℝ] G)} (hf : Typed p a f x) (hm : ‖m‖ ≲[sub] 1) :
    Typed p a (fun z ↦ m (f z)) x :=
  fun k hk ↦ (hf k hk).clm hm

lemma clm_cost {m : Hy (F →L[ℝ] G)} (hf : Typed p a f x) (hm : ‖m‖ ≲[sub] hh ^ b) :
    Typed p (b + a) (fun z ↦ m (f z)) x :=
  fun k hk ↦ (hf k hk).clm_cost hm

lemma const_smul {c : Hy ℝ} (hf : Typed p a f x) (hc : c ≲[sub] 1) :
    Typed p a (fun z ↦ c • f z) x :=
  fun k hk ↦ (hf k hk).const_smul hc

lemma const_smul_cost {c : Hy ℝ} (hf : Typed p a f x) (hc : c ≲[sub] hh ^ b) :
    Typed p (b + a) (fun z ↦ c • f z) x :=
  fun k hk ↦ (hf k hk).const_smul_cost hc

lemma clm_apply {f : Hy (E → F →L[ℝ] G)} (hf : Typed p a f x) (hg : Typed p b g x) :
    Typed p (a + b) (fun z ↦ f z (g z)) x :=
  fun k hk ↦ (hf k hk).clm_apply (hg k hk) hk

lemma bilinear (m : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : Typed p a f x) (hg : Typed p b g x) :
    Typed p (a + b) (fun z ↦ m (f z) (g z)) x :=
  fun k hk ↦ (hf k hk).bilinear m (hg k hk) hk

lemma smul {f : Hy (E → ℝ)} (hf : Typed p a f x) (hg : Typed p b g x) :
    Typed p (a + b) (fun z ↦ f z • g z) x :=
  fun k hk ↦ (hf k hk).smul (hg k hk) hk

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (hf : Typed p a f x) (hg : Typed p b g x) :
    Typed p (a + b) (fun z ↦ f z * g z) x :=
  fun k hk ↦ (hf k hk).mul (hg k hk) hk

lemma prodMk {g : Hy (E → G)} (hf : Typed p a f x) (hg : Typed p a g x) :
    Typed p a (fun z ↦ (f z, g z)) x :=
  fun k hk ↦ (hf k hk).prodMk (hg k hk)

lemma zero : Typed p a (fun _ ↦ (0 : F)) x :=
  fun _ _ ↦ Jet.zero

lemma add (hf : Typed p a f x) (hg : Typed p a g x) :
    Typed p a (fun z ↦ f z + g z) x :=
  fun k hk ↦ (hf k hk).add (hg k hk)

lemma neg (hf : Typed p a f x) : Typed p a (fun z ↦ -f z) x :=
  fun k hk ↦ (hf k hk).neg

protected lemma sub (hf : Typed p a f x) (hg : Typed p a g x) :
    Typed p a (fun z ↦ f z - g z) x :=
  fun k hk ↦ (hf k hk).sub (hg k hk)

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {f : Hy (I → E → F)}
    (hf : ∀ i : Hy I, Ev (i ∈ s) → Typed p a (f i) x)
    (hs : ↑s.card ≲[sub] hh ^ b) :
    Typed p (a + b) (fun z ↦ ∑ i ∈ s, f i z) x :=
  fun k hk ↦ Jet.sum (fun i e ↦ hf i e k hk) hs

lemma center (hf : Typed p a f x) : Typed p a (fun z ↦ f z - f x) x :=
  hf.sub (const hf.val)

lemma comp_centered {g : Hy (F → G)} (hg : Typed q a g (f x))
    (hf : Typed p q (fun z ↦ f z - f x) x) :
    Typed p a (fun z ↦ g (f z)) x :=
  fun k hk ↦ (hg k hk).comp_centered (hf k hk) hk

lemma comp {g : Hy (F → G)} (hg : Typed q a g (f x)) (hf : Typed p q f x) :
    Typed p a (fun z ↦ g (f z)) x :=
  hg.comp_centered hf.center

lemma shift (hf : Typed p a f (x + y)) : Typed p a (fun z ↦ f (x + z)) y :=
  fun k hk ↦ (hf k hk).shift

lemma zoom_shift (hf : Typed p a f (x + hh ^ q • y)) :
    Typed (p - q) a (fun z ↦ f (x + hh ^ q • z)) y :=
  fun k hk ↦ (hf k hk).zoom_shift

lemma id_sub : Typed p p (fun z ↦ z - x) x :=
  fun _ _ ↦ Jet.id_sub

lemma id (h : ‖x‖ ≲[sub] hh ^ p) : Typed p p (fun z ↦ z) x :=
  fun _ _ ↦ .id h

end

protected lemma fderiv (hf : Typed p a f x) : Typed p (a - p) (fderiv ℝ f) x :=
  fun _ hk ↦ (hf.jet (hk.map _)).fderiv

variable {I : Type} [Fintype I] [DecidableEq I]
  {f : Hy ((I → ℝ) → F)} {x : Hy (I → ℝ)}

protected lemma pds (hf : Typed p a f x) {l : Hy (List I)} (hl : Std YY l.length) :
    Typed p (a - l.length * p) (pds l f) x :=
  fun _ hk ↦ (hf.jet (hk.map₂ hl _)).pds l hk

protected lemma pd (hf : Typed p a f x) (i : Hy I) : Typed p (a - p) (pd i f) x :=
  fun _ hk ↦ (hf.jet (hk.map _)).pd i hk

end Typed

/-! ### Interpolation -/

lemma small_ball [Fact Scale.Ok] (hp : Ev (0 ≤ p)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺[Budget.level YY] 1 ∧ r ≐[sub] hh ^ p := by
  have e : Ev (hh ^ p ≤ 1) := filter_all _ =>
    Real.rpow_le_one (¡scaleOk.pos).le (¡scaleOk.lt_one).le ¡hp
  refine ⟨hh ^ p / L,
    filter_all _ => div_pos ¡(scaleOk.rpow_pos p) ¡scaleOk.L_pos,
    by ugrow [scaleOk.one_strict_L, e, scaleOk.rpow_pos p],
    ⟨?_, ?_⟩⟩ <;> ugrow [scaleOk.L_sub, scaleOk.L_pos]

/-- For a jet bound through order k, control values and order k itself locally.
Uses deterministic interpolation on a microscopic ball with only a subpower
shrink from nominal size. -/
lemma jet_of_top [Fact Scale.Ok]
    (hk : Std YY k) (hp : Ev (0 ≤ p))
    (cd : ∀ y : Hy E, Mic p x y → Ev (ContDiffAt ℝ k f y))
    (val : ∀ y : Hy E, Mic p x y → ‖f y‖ ≲[sub] hh ^ a)
    (hi : ∀ y : Hy E, Mic p x y → ‖iteratedFDeriv ℝ k f y‖ ≲[sub] hh ^ (a - k * p)) :
    Jet k p a f x := by
  obtain ⟨r, hr, rt, rs⟩ := small_ball hp
  have mic (y : Hy E) (e : Ev (y ∈ Metric.ball x r)) : Mic p x y :=
    Mic.of_ball rt rs.1 (e.mono fun h => Metric.ball_subset_closedBall h)
  obtain ⟨A, hA, _, hval⟩ := sub.uniform (· ∈ Metric.ball x r) (fun y ↦ ‖f y‖) (fun _ ↦ hh ^ a)
    fun y e ↦ val y (mic y e)
  obtain ⟨B, hB, _, htop⟩ := sub.uniform (· ∈ Metric.ball x r)
    (fun y ↦ ‖iteratedFDeriv ℝ k f y‖) (fun _ ↦ hh ^ (a - k * p)) fun y e ↦ hi y (mic y e)
  have hcd : Ev (∀ y ∈ Metric.ball x r, ContDiffAt ℝ k f y) :=
    ev_forall.mpr fun y ↦ ev_imp.mpr fun e ↦ cd y (mic y e)
  refine ⟨cd x (.refl _), fun j hj ↦ ?_⟩
  have e : Ev (‖iteratedFDeriv ℝ j f x‖ ≤
      (interpC k * (A * |hh ^ a|) + (B * |hh ^ (a - k * p)|) * r ^ k) / r ^ j) := by
    filter_upwards [hr, hj, hval, htop, hcd] with i hr hj hval htop hcd
    exact norm_iteratedFDeriv_on_ball hr (fun y hy ↦ (le_abs_self _).trans (hval y hy))
      (fun y hy ↦ (le_abs_self _).trans (htop y hy))
      (fun y hy ↦ (hcd y hy).contDiffWithinAt) hj
  have rp (n : Hy ℕ) : Ev (hh ^ (n * p : ℝ) = (hh ^ p) ^ n) :=
    filter_all _ => by rw [mul_comm, Real.rpow_mul_natCast (¡scaleOk.pos).le]
  ugrow [e, hA, hB, (hk.map interpC).level_bound.mono level_le_sub,
    rs.1.pow_of_closed (sub_powers hk), rs.2.pow_of_closed (sub_powers (hk.of_le hj)),
    rp k, rp j, scaleOk.pos]

lemma jet_interp [Fact Scale.Ok]
    (hk : Std YY k) (hp : Ev (0 ≤ p))
    (hf : ∀ y : Hy E, Mic p x y → Jet k q a f y)
    (val : ∀ y : Hy E, Mic p x y → ‖f y‖ ≲[sub] hh ^ b)
    (e : Ev (b - k * p ≤ a - k * q)) : Jet k p b f x :=
  jet_of_top hk hp (fun y h ↦ (hf y h).cd) val fun y h ↦
    ((hf y h).iter (.of_forall le_rfl)).trans (scaleOk.rpow_le e)

lemma Scale.Ok.close_loss (ok : Scale.Ok) {w a : Hy ℝ}
    (h : ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) → w ≲[sub] hh ^ (a - ε)) :
    w ≲[sub] hh ^ a := by
  refine ok.bound_iff.mpr fun ε s hε ↦ ?_
  have hm : Std YY (ε / 2) := s.map (· / 2)
  have pos := hε.mono (fun e ↦ half_pos e)
  have hb := ok.bound_iff.mp (h _ hm pos) _ hm pos
  simpa only [sub_sub, add_halves] using hb

lemma typed_of_thicker [Fact Scale.Ok]
    (h : ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) → Typed (p + ε) a f x) :
    Typed p a f x := by
  intro k hk
  refine ⟨(h 1 (.const _) (.of_forall one_pos) k hk).cd, fun j hj ↦ ?_⟩
  refine scaleOk.close_loss fun ε s hε ↦ ?_
  let d : Hy ℝ := ε / (j + 1)
  have sd : Std YY d := s.map₂ (hk.of_le hj) fun e j ↦ e / (j + 1)
  have hd : Ev (0 < d) := hε.mono fun hε ↦ div_pos hε (by positivity)
  have b := (h d sd hd k hk).iter hj
  refine b.trans (scaleOk.rpow_le ?_)
  filter_upwards [hd] with i hi
  have : d * (j + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [this, hi]

lemma typed_sharpen [Fact Scale.Ok]
    (ha : Std YY a) (hb : Std YY b) (hp : Ev (0 ≤ p))
    (hf : ∀ y : Hy E, Mic p x y → Typed p a f y)
    (val : ∀ y : Hy E, Mic p x y → ‖f y‖ ≲[sub] hh ^ b) :
    Typed p b f x := by
  refine typed_of_thicker ?_
  intro ε s hε k hk
  have hq : Ev (p ≤ p + ε) := hε.mono (fun e ↦ le_add_of_nonneg_right e.le)
  let n : Hy ℕ := max k ⌈(b - a) / ε⌉₊
  have sn : Std YY n := by
    unfold n
    ustd [ha, hb, hk, s]
  have e : Ev (b - n * (p + ε) ≤ a - n * p) := by
    filter_upwards [hε] with i hi
    have h : (b - a) / ε ≤ n :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
    linarith only [(div_le_iff₀ hi).mp h]
  exact (jet_interp sn (filter_all _ => (¡hp).trans ¡hq)
    (fun y h ↦ hf y (h.mono hq) n sn)
    (fun y h ↦ val y (h.mono hq)) e).of_le (.of_forall (le_max_left ..))

lemma jet_negl [Fact Scale.Ok]
    (hk : Std YY k) (sp : Std YY p) (sa : Std YY a)
    (hf : ∀ y : Hy E, Mic p x y → Jet (k + 1) p a f y)
    (h : ∀ y : Hy E, Mic p x y → ‖f y‖ ≺[powb] 1)
    (sb : Std YY b) : Jet k 0 b f x := by
  let q : Hy ℝ := max (max 0 p) (b - a + (k + 1) * p)
  have sq : Std YY q := by unfold q; ustd [sp, sb, sa, hk]
  have hq : Ev (0 ≤ q) := .of_forall (le_max_of_le_left (le_max_left ..))
  have ep : Ev (p ≤ q) := .of_forall (le_max_of_le_left (le_max_right ..))
  let c : Hy ℝ := b + k * q
  have sc : Std YY c := by unfold c; ustd [sb, hk, sq]
  have hf' : Jet (k + 1) q c f x := jet_interp (hk.map _) hq
    (fun y hy ↦ hf y (hy.mono ep))
    (fun y hy ↦ scaleOk.negl_iff.mp (h y (hy.mono ep)) _ sc) (.of_forall (by
      intro
      rw [Nat.cast_add, Nat.cast_one]
      have e : b - a + (k + 1) * p ≤ q := le_max_right ..
      change _ + _ - _ ≤ _
      linarith only [e]))
  refine (hf'.of_le (.of_forall (Nat.le_succ k))).mono_each ?_
  filter_upwards [hq] with i hq j hj
  rw [mul_zero, sub_zero, le_sub_iff_add_le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hq)

end

open Ultra Param
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

/-! ### Staying in a good region -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {x y : Hy E} {P : Hy (E → Prop)}

/-- Infinitesimally close to a standard point satisfying the condition. -/
def Warm (P : Hy (E → Prop)) (x : Hy E) : Prop :=
  ∃ y : Hy E, Std YY y ∧ Ev (P y) ∧ dist x y ≺[Budget.level YY] 1

namespace Warm

lemma of_std (s : Std YY x) (h : Ev (P x)) : Warm P x :=
  ⟨x, s, h, by simp only [dist_self]; ugrow []⟩

lemma mono {Q : Hy (E → Prop)} (h : Warm P x) (e : Ev (∀ z, P z → Q z)) : Warm Q x := by
  obtain ⟨y, s, hy, hm⟩ := h
  exact ⟨y, s, filter_all _ => (¡e) y ¡hy, hm⟩

lemma and {Q : Hy (E → Prop)} (h : Warm P x) (h' : Warm Q x) :
    Warm (fun z ↦ P z ∧ Q z) x := by
  obtain ⟨y, s, hy, hm⟩ := h
  obtain ⟨z, sz, hz, hz'⟩ := h'
  have e := nearAt_unique s sz ((nearAt_nhds_iff s).mpr hm) ((nearAt_nhds_iff sz).mpr hz')
  exact ⟨y, s, filter_all _ => ⟨¡hy, by change Q y; rw [¡e]; exact ¡hz⟩, hm⟩

lemma perturb (h : Warm P x) (e : ‖y - x‖ ≺[Budget.level YY] 1) : Warm P y := by
  obtain ⟨z, s, hz, hm⟩ := h
  have g : Ev (dist y z ≤ ‖y - x‖ + dist x z) :=
    .of_forall (by intro; simpa only [← dist_eq_norm] using dist_triangle y x z)
  exact ⟨z, s, hz, by ugrow [g, e, hm, show Ev (0 ≤ dist y z) from .of_forall dist_nonneg]⟩

lemma congr (h : Warm P x) (e : Ev (x = y)) : Warm P y := by
  have g : Ev (‖y - x‖ = 0) := e.mono fun e => by rw [e, sub_self, norm_zero]
  exact h.perturb (by ugrow [g])

lemma lim (h : Warm P x) : Lim ‖x‖ := by
  obtain ⟨y, s, _, hm⟩ := h
  have g : Ev (‖x‖ ≤ dist x y + ‖y‖) :=
    .of_forall (by intro; simpa only [dist_zero_right] using dist_triangle x y 0)
  unfold Lim
  ugrow [g, hm, (s.map norm).level_bound]

lemma of_compact {K : Hy (Set E)} (s : Std YY K) (c : Ev (IsCompact K))
    (hx : Ev (x ∈ K)) : Warm (· ∈ K) x := by
  obtain ⟨y, sy, hy, hm⟩ := nearAt_of_isCompact s c hx
  exact ⟨y, sy, hy, (nearAt_nhds_iff sy).mp hm⟩

lemma of_lim [ProperSpace E] (h : Lim ‖x‖) : Warm (fun _ ↦ True) x := by
  obtain ⟨C, s, hx⟩ := Budget.ok_level_iff.mp ((Budget.bound_one _).mp h)
  have hx' : Ev (x ∈ Metric.closedBall 0 C) := hx.mono fun h => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (le_abs_self _).trans h
  exact (of_compact (s.map (Metric.closedBall 0))
    (.of_forall (by intro; exact isCompact_closedBall ..)) hx').mono
    (.of_forall (fun _ _ ↦ trivial))

lemma prodMk {Q : Hy (F → Prop)} {y : Hy F} (h : Warm P x) (h' : Warm Q y) :
    Warm (fun v ↦ P v.1 ∧ Q v.2) (x, y) := by
  obtain ⟨u, s, hu, hm⟩ := h
  obtain ⟨v, sv, hv, hm'⟩ := h'
  refine ⟨(u, v), s.map₂ sv _, hu.and hv, ?_⟩
  simp only [Prod.dist_eq]
  have g : Ev (max (dist x u) (dist y v) ≤ dist x u + dist y v) :=
    .of_forall (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))
  ugrow [g, hm, hm', show Ev (0 ≤ max (dist x u) (dist y v)) from
    .of_forall (dist_nonneg.trans (le_max_left ..))]

/-- Test an open property in the good region. -/
lemma ev {Q : Hy (E → Prop)} (h : Warm P x) (s : Std YY Q)
    (e : Ev (∀ z, P z → ∀ᶠ w in 𝓝 z, Q w)) : Ev (Q x) := by
  obtain ⟨y, sy, hy, hm⟩ := h
  exact ((nearAt_nhds_iff sy).mpr hm).ev s (filter_all _ => (¡e) y ¡hy)

lemma of_isOpen (h : Warm P x) (s : Std YY P) (e : Ev (IsOpen {z | P z})) : Ev (P x) :=
  h.ev s (filter_all _ => fun _ hz ↦ (¡e).mem_nhds hz)

variable {f : Hy (E → F)}

lemma image {Q : Hy (F → Prop)} (h : Warm P x) (s : Std YY f)
    (e : Ev (∀ z, P z → Q (f z) ∧ ContinuousAt f z)) :
    Warm Q (f x) := by
  obtain ⟨y, sy, hy, hm⟩ := h
  have s' : Std YY (f y) := s.map₂ sy (fun f x => f x)
  have e' : Ev (Q (f y) ∧ ContinuousAt f y) := filter_all _ => (¡e) y ¡hy
  exact ⟨f y, s', e'.left, (nearAt_nhds_iff s').mp
    (((nearAt_nhds_iff sy).mpr hm).map s e'.right)⟩

lemma limited (h : Warm P x) (s : Std YY f)
    (e : Ev (∀ z, P z → ContinuousAt f z)) : Lim ‖f x‖ :=
  (h.image (Q := fun _ => True) s
    (filter_all _ => fun _ hz => ⟨trivial, (¡e) _ hz⟩)).lim

lemma diag (h : Warm P x) : Warm (fun v ↦ P v.1 ∧ v.1 = v.2) (x, x) :=
  h.image (f := fun z => (z, z)) (.const _)
    (.of_forall (fun _ hz => ⟨⟨hz, rfl⟩, continuousAt_id.prodMk continuousAt_id⟩))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {k : Hy ℕ}

lemma jetAt (h : Warm P x) (s : Std YY f) (hk : Std YY k)
    (e : Ev (∀ z, P z → ContDiffAt ℝ k f z)) :
    JetAt (Budget.level YY) k 1 f x := by
  refine ⟨h.ev (by ustd [s, hk]) (filter_all _ => fun z hz =>
    ((¡e) z hz).eventually (by simp)), ?_⟩
  have b := h.limited (hk.map₂ s (fun k f ↦ jnorm k f))
    (filter_all _ => fun z hz => ((¡e) z hz).continuousAt_jnorm)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)] using b

variable [Scale]

lemma jet (h : Warm P x) (s : Std YY f) (hk : Std YY k)
    (e : Ev (∀ z, P z → ContDiffAt ℝ k f z)) :
    Jet k 0 0 f x := by
  rw [Jet.zero_iff]
  simpa only [Real.rpow_zero] using (h.jetAt s hk e).mono_budget level_le_sub

lemma typed (h : Warm P x) (s : Std YY f)
    (e : Ev (∀ z, P z → ContDiffAt ℝ ∞ f z)) :
    Typed 0 0 f x :=
  fun _ hk ↦ h.jet s hk (filter_all _ => fun z hz => ((¡e) z hz).of_le
    (WithTop.coe_le_coe.mpr le_top))

end Warm

/-! ### Pointwise Taylor rules with jet errors -/

namespace Taylor

open _root_.Filter

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

private lemma smooth_seg {g : F → G} {z : F} (h : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun v : F × F ↦ segDeriv g v.1 v.2) (z, z) := by
  refine (TendsCAt.segDeriv (l := pure ()) contDiffAt_fst.tendsCAt contDiffAt_snd.tendsCAt
    (Φ := fun _ ↦ g) (n := ∞) ?_ le_rfl (by simp)).contDiffAt
  intro y hy
  have : y = z := by simpa using hy
  rw [this]
  exact h.tendsCAt

variable [CompleteSpace G]

private lemma eventually_seg {g : F → G} {z : F} (h : ContDiffAt ℝ ∞ g z) :
    ∀ᶠ v in 𝓝 (z, z), segDeriv g v.1 v.2 (v.2 - v.1) = g v.2 - g v.1 := by
  have h1 : ContDiffAt ℝ 1 g z := h.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : Tendsto (fun v => ((), v)) (𝓝 (z, z)) (pure () ×ˢ 𝓝 (z, z)) :=
    tendsto_const_pure.prodMk tendsto_id
  exact h2.eventually h1.tendsCAt.eventually_segDeriv

variable [NormedSpace ℝ E] [Scale] [Fact Scale.Ok]
    {f f' d : Hy (E → F)} {g : Hy (F → G)} {Q : Hy (F → Prop)}
    {p a b : Hy ℝ} {k : Hy ℕ}

private lemma pair
    (hf : Jet k p 0 f x) (hw : Warm Q (f x))
    (ha : Std YY a) (ha' : Ev (0 < a))
    (he : Jet k p a (fun z ↦ f' z - f z) x) :
    Jet k p 0 (fun z ↦ (f z, f' z)) x ∧ Warm (fun v ↦ Q v.1 ∧ v.1 = v.2) (f x, f' x) := by
  have hf' := (he.mono_cost (ha'.mono le_of_lt)).add hf
  simp only [sub_add_cancel] at hf'
  refine ⟨hf.prodMk hf', hw.diag.perturb ?_⟩
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)] using (Mic.of_pos ha ha' he.val).tiny

private lemma base
    (hf : Jet k p 0 f x) (hw : Warm Q (f x)) (hk : Std YY k)
    (ha : Std YY a) (ha' : Ev (0 < a))
    (he : Jet k p a (fun z ↦ f' z - f z) x)
    (s : Std YY g) (hg : Ev (∀ y, Q y → ContDiffAt ℝ ∞ g y)) :
    Jet k p 0 (fun z ↦ segDeriv g (f z) (f' z)) x ∧
    Ev (∀ᶠ z in 𝓝 x, segDeriv g (f z) (f' z) (f' z - f z) = g (f' z) - g (f z)) := by
  obtain ⟨hpair, hw'⟩ := pair hf hw ha ha' he
  constructor
  · have s' := s.map (fun g (v : F × F) => segDeriv g v.1 v.2)
    refine (hw'.typed s' ?_ k hk).comp (f := fun z => (f z, f' z)) hpair hk
    filter_upwards [hg] with i h
    rintro ⟨u, v⟩ ⟨hu, e⟩
    change u = v at e
    subst v
    exact smooth_seg (h u hu)
  · have s' := s.map (fun g u => ∀ᶠ v : F × F in 𝓝 u,
      segDeriv g v.1 v.2 (v.2 - v.1) = g v.2 - g v.1)
    refine (hw'.ev s' ?_).mp ?_
    · filter_upwards [hg] with i h
      rintro ⟨u, v⟩ ⟨hu, e⟩
      change u = v at e
      subst v
      exact (eventually_seg (h u hu)).eventually_nhds
    · exact filter_all _ => fun h => (¡hpair.cd).continuousAt.eventually h

lemma diff
    (hf : Jet k p 0 f x) (hw : Warm Q (f x)) (hk : Std YY k)
    (ha : Std YY a) (ha' : Ev (0 < a))
    (he : Jet k p a (fun z ↦ f' z - f z) x)
    (s : Std YY g) (hg : Ev (∀ y, Q y → ContDiffAt ℝ ∞ g y)) :
    Jet k p a (fun z ↦ g (f' z) - g (f z)) x := by
  obtain ⟨hm, e⟩ := base hf hw hk ha ha' he s hg
  exact ((hm.clm_apply he hk).congr_cost (.of_forall (zero_add _))).congr
    (e.mono fun h ↦ h.mono fun _ h ↦ h.symm)

lemma second
    (hf : Jet k p 0 f x) (hw : Warm Q (f x)) (hk : Std YY k)
    (ha : Std YY a) (ha' : Ev (0 < a))
    (he : Jet k p a (fun z ↦ f' z - f z) x)
    (s : Std YY g) (hg : Ev (∀ y, Q y → ContDiffAt ℝ ∞ g y))
    (hd : Jet k p b (fun z ↦ f' z - f z - d z) x) (hab : Ev (b ≤ a + a)) :
    Jet k p b (fun z ↦ g (f' z) - g (f z) - fderiv ℝ g (f z) (d z)) x := by
  obtain ⟨_, e⟩ := base hf hw hk ha ha' he s hg
  have h1 : Jet k p 0 (fun z ↦ fderiv ℝ g (f z)) x := by
    refine (hw.typed (s.map (fderiv ℝ)) ?_ k hk).comp hf hk
    exact filter_all _ => fun _ h ↦ ((¡hg) _ h).fderiv_right le_rfl
  have hp : Jet k p a (fun z ↦ (f z, f' z) - (f z, f z)) x := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact Jet.zero.prodMk he
  have h2 : Jet k p a (fun z ↦ segDeriv g (f z) (f' z) - segDeriv g (f z) (f z)) x := by
    refine diff (g := fun v : F × F => segDeriv g v.1 v.2)
      (f := fun z => (f z, f z)) (f' := fun z => (f z, f' z)) (hf.prodMk hf) hw.diag hk ha ha' hp
      (s.map (fun g (v : F × F) => segDeriv g v.1 v.2)) ?_
    filter_upwards [hg] with i h
    rintro ⟨u, v⟩ ⟨hu, e⟩
    change u = v at e
    subst v
    exact smooth_seg (h u hu)
  have h3 := (h2.clm_apply he hk).mono_cost hab
  refine (h3.add ((h1.clm_apply hd hk).congr_cost (.of_forall (zero_add _)))).congr ?_
  filter_upwards [e] with i h
  filter_upwards [h] with z hz
  rw [sub_apply, segDeriv_self, hz,
    map_sub _ _ (d z)]
  abel

end Taylor

/-! ### Spacetime and zones -/

variable [Scale] {p : Hy ℝ} {n : ℕ}

protected lemma Mic.sp {x y : Hy (V (n + 1))} (h : Mic p x y) :
    Mic p (sp x) (sp y) := h.map (spCLM n)

lemma Mic.time {x y : Hy (V (n + 1))} (h : Mic p x y) :
    Mic p (x 0) (y 0) := h.map (ContinuousLinearMap.proj 0)

protected lemma Mic.tx {x y : Hy (V n)} {t u : Hy ℝ}
    (h : Mic p t u) (h' : Mic p x y) :
    Mic p (tx t x) (tx u y) :=
  (h.prodMk h').map (txCLE n).toContinuousLinearMap

variable {x y : Hy (V 4)}

omit [Scale] in
lemma Inner.lt (h : Inner x) : Ev (rad (sp x) < Rcpu) :=
  let ⟨_, _, e⟩ := h
  e.mono fun h => h.2.trans_lt h.1

omit [Scale] in
lemma Inner.of_le {r : ℝ} (hr : r < Rcpu) (h : Ev (rad (sp x) ≤ r)) :
    Inner x :=
  ⟨r, .const _, h.mono fun h => ⟨hr, h⟩⟩

lemma Inner.mic (h : Inner x) (m : Mic p (sp x) (sp y)) : Inner y := by
  obtain ⟨r, s, e⟩ := h
  have b : rad (sp y) - rad (sp x) ≺[Budget.level YY] 1 := by
    have h : Ev (|rad (sp y) - rad (sp x)| ≤ ‖sp y - sp x‖ * Real.sqrt ((3 : ℕ) : ℝ)) :=
      .of_forall ((abs_rad_sub_rad_le ..).trans ((rad_le _).trans_eq (mul_comm ..)))
    ugrow [m.tiny, h]
  have b' := Budget.infinitesimal_level_iff.mp b _ (s.map (fun r => (Rcpu - r) / 2))
    (e.mono fun h => half_pos (sub_pos.mpr h.1))
  refine ⟨(r + Rcpu) / 2, s.map (fun r => (r + Rcpu) / 2), ?_⟩
  filter_upwards [e, b'] with i hi bi
  constructor <;> linarith only [hi.1, hi.2, (abs_lt.mp bi).2]

lemma InCh.alive [Clock] (h : InCh x) : Alive (x 0) := h.1
lemma InCh.ok [Clock] (h : InCh x) : Scale.Ok := h.alive.ok
lemma InCh.inner [Clock] (h : InCh x) : Inner x := h.2

lemma Mic.lim {t u : Hy ℝ} (h : Mic p t u) : Lim (u - t) := by
  have e : |u - t| ≲[Budget.level YY] 1 := by
    simpa only [Real.norm_eq_abs] using h.1.bound
  unfold Lim
  ugrow [e]

lemma InCh.mic [Clock] [ClockOK] (h : InCh x) (m : Mic p x y) : InCh y :=
  ⟨h.1.shift (m.time.lim.mono level_le_powb), h.2.mic m.sp⟩

namespace Zone

variable {c t u : Hy ℝ}

omit [Scale] in
private lemma triangle {r : Hy ℝ}
    (h : max (c - t) 0 ≺[Budget.level YY] r)
    (h' : max (t - u) 0 ≺[Budget.level YY] r) :
    max (c - u) 0 ≺[Budget.level YY] r := by
  have e : Ev (max (c - u) 0 ≤ max (c - t) 0 + max (t - u) 0) :=
    .of_forall (max_le (by
        rw [← sub_add_sub_cancel c t u]
        exact add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..)))
  have g : Ev (0 ≤ max (c - u) 0) := .of_forall (le_max_right ..)
  ugrow [h, h', e, g]

lemma trans (h : Zone c t) (h' : Zone t u) : Zone c u :=
  ⟨triangle h.1 h'.1, triangle h'.2 h.2⟩

lemma of_lim (ok : Scale.Ok) (h : Lim (t - c)) : Zone c t := by
  have g : Ev (|max (c - t) 0| ≤ |t - c| ∧ |max (t - c) 0| ≤ |t - c|) :=
    .of_forall (by
      intro
      rw [abs_of_nonneg (le_max_right ..), abs_of_nonneg (le_max_right (t - c) 0)]
      exact ⟨max_le ((le_abs_self _).trans_eq (abs_sub_comm ..)) (abs_nonneg _),
        max_le (le_abs_self _) (abs_nonneg _)⟩)
  unfold Lim at h
  constructor <;> ugrow [ok.one_strict_L, h, g.left, g.right]

lemma refl (ok : Scale.Ok) (t : Hy ℝ) : Zone t t :=
  of_lim ok (by simp only [Lim, sub_self]; ugrow [])

lemma moderate (h : Zone c t) (ok : Scale.Ok) : t - c ≲[powb] 1 := by
  have e : Ev (t - c = max (t - c) 0 - max (c - t) 0) := .of_forall (by
    intro
    rcases le_total t c with g|g
    · rw [max_eq_right (sub_nonpos.mpr g), max_eq_left (sub_nonneg.mpr g), zero_sub, neg_sub]
    · rw [max_eq_left (sub_nonneg.mpr g), max_eq_right (sub_nonpos.mpr g), sub_zero])
  ugrow [h.1, h.2, e, ok.L_sub, level_le_sub, sub_le_powb]

lemma alive [Clock] [ClockOK] (h : Zone c t) (hc : Alive c) : Alive t :=
  hc.shift (h.moderate hc.ok)

lemma mic (h : Zone c t) (ok : Scale.Ok) (m : Mic p t u) : Zone c u :=
  h.trans (of_lim ok m.lim)

end Zone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
