module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Working near the focus

Infrastructure for [V] L5–6.

The working area `Yard` has an infinitesimal radius δ which is large
up to subpower losses. `Here` are points of size O(δ), and there is a
clock with gradient close to that of coordinate time. We'll work
with fields known to be supported here (often in the future half),
and with the following L² norms as measured on spacetime:

* `dn` distributed forcing (`D` in the text);
* `xn` displacement (`X`).

Up to subpower losses, this is the ring description from the text;
we actually use a single weighted integral. The majorant point of
view (`RingMajor`) allows for direct pointwise comparison.

Also: cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow Ultra.JGrow

open WJ Ultra
open _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory Gauge
open scoped Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : Scale} {n m : ℕ∞ω}
variable {P Q : Hy X → Prop} {f g : Hy (X → E)} {u : Hy (X → F)}
variable {x y : Hy X}

/-! ### Localized fields -/

abbrev Active (f : Hy (X → E)) (x : Hy X) : Prop := Ev (x ∈ tsupport f)

omit [NormedSpace ℝ E] in
lemma active (hx : Ev (f x ≠ 0)) : Active f x := hx.mono fun hi => subset_tsupport _ hi

omit [NormedSpace ℝ E] in
lemma quiet (hx : ¬Active f x) : Ev (f =ᶠ[𝓝 x] 0) :=
  (ev_not.mpr hx).mono fun hi => notMem_tsupport_iff_eventuallyEq.mp hi

omit [NormedSpace ℝ E] in
lemma hush (hx : ¬Active f x) : Ev (f x = 0) :=
  (quiet hx).mono fun hi => hi.eq_of_nhds

/-- Support confined to an external set. -/
structure Loc (P : Hy X → Prop) (n : ℕ∞ω) (f : Hy (X → E)) : Prop where
  sm : Ev (ContDiff ℝ n f)
  cp : Ev (HasCompactSupport f)
  loc {x : Hy X} : Active f x → P x

abbrev Global := fun _ : Hy X => True

namespace Loc

lemma mono (hf : Loc P n f) (h : ∀ x : Hy X, P x → Q x) : Loc Q n f :=
  ⟨hf.sm, hf.cp, fun hx => h _ (hf.loc hx)⟩

lemma loose (hf : Loc P n f) : Loc Global n f :=
  hf.mono fun _ _ => trivial

lemma lower (hf : Loc P n f) (le : m ≤ n) : Loc P m f :=
  ⟨hf.sm.mono fun h => h.of_le le, hf.cp, hf.loc⟩

lemma congr (hf : Loc P n f) (h : Ev (f = g)) : Loc P n g := by
  constructor
  · filter_upwards [hf.sm, h] with i s e using e ▸ s
  · filter_upwards [hf.cp, h] with i s e using e ▸ s
  · intro x hx
    apply hf.loc
    filter_upwards [hx, h] with i k e
    rw [e]
    exact k

lemma cd (hf : Loc P n f) (x : Hy X) : Ev (ContDiffAt ℝ n f x) :=
  hf.sm.mono fun h => h.contDiffAt

lemma away (hf : Loc P n f) (hx : ¬P x) : ¬Active f x := fun k => hx (hf.loc k)

lemma off (hf : Loc P n f) (hx : ¬P x) : Ev (f x = 0) := hush (hf.away hx)

lemma make (sm : ∀ x : Hy X, P x → Ev (ContDiffAt ℝ n f x)) (cp : Ev (HasCompactSupport f))
    (loc : ∀ x : Hy X, Active f x → P x) : Loc P n f := by
  refine ⟨?_, cp, loc _⟩
  suffices h : Ev (∀ x, ContDiffAt ℝ n f x) from h.mono fun k => contDiff_iff_contDiffAt.mpr k
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Active f x
  · exact sm x (loc x hx)
  · exact (quiet hx).mono fun h => contDiffAt_const.congr_of_eventuallyEq h

lemma over (hf : Loc P n f) (sm : ∀ x : Hy X, Active f x → Ev (ContDiffAt ℝ m u x))
    (sub : ∀ x : Hy X, ¬ Active f x → Ev (u x = 0)) : Loc P m u := by
  have a : Ev (∀ x, u x ≠ 0 → x ∈ tsupport f) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => by
      by_contra k; exact (ev_not.mp hx) (sub x k)
  have b : Ev (tsupport u ⊆ tsupport f) :=
    a.mono fun h => closure_minimal (fun x => h x) (isClosed_tsupport _)
  suffices t : Loc (Active f) m u from t.mono fun _ k => hf.loc k
  refine make sm ?_ (fun _ hx => filter_all _ => (¡b) ¡hx)
  exact filter_all _ => (¡hf.cp).isCompact.of_isClosed_subset (isClosed_tsupport _) ¡b

lemma zero : Loc P n (0 : Hy (X → E)) := by
  refine ⟨.of_forall contDiff_const, .of_forall (fun [_] => HasCompactSupport.zero), ?_⟩
  intro x hx
  obtain ⟨_, e⟩ := hx.exists; simp at e

lemma add (hf : Loc P n f) (hg : Loc P n g) :
    Loc P n (fun x => f x + g x) := by
  refine ⟨filter_all _ => (¡hf.sm).add ¡hg.sm, filter_all _ => (¡hf.cp).add ¡hg.cp, ?_⟩
  intro x hx
  have k : Ev (x ∈ tsupport f ∨ x ∈ tsupport g) := hx.mono fun hi => tsupport_add _ _ hi
  exact (ev_or.mp k).elim hf.loc hg.loc

lemma neg (hf : Loc P n f) : Loc P n (fun x => -f x) :=
  hf.over (fun x _ => (hf.cd x).mono fun h => h.neg)
    (fun _ hx => (hush hx).mono fun h => neg_eq_zero.mpr h)

lemma sub (hf : Loc P n f) (hg : Loc P n g) :
    Loc P n (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma clm (hf : Loc P n f) {H : Hy (X → E →L[ℝ] F)}
    (hc : ∀ x : Hy X, Active f x → Ev (ContDiffAt ℝ n H x)) :
    Loc P n (fun x => H x (f x)) :=
  hf.over (fun x hx => filter_all _ => (¡(hc x hx)).clm_apply ¡(hf.cd x))
    (fun _ hx => (hush hx).mono fun h => by rw [h, map_zero])

lemma map (hf : Loc P n f) (L : Hy (E →L[ℝ] F)) :
    Loc P n (fun x => L (f x)) :=
  hf.clm (H := fun _ => L) (fun _ _ => .of_forall contDiffAt_const)

lemma bil {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : Loc P n f) (L : F →L[ℝ] E →L[ℝ] G)
    (hu : ∀ x : Hy X, Active f x → Ev (ContDiffAt ℝ n u x)) :
    Loc P n (fun x => L (u x) (f x)) :=
  hf.clm (H := fun x => L (u x)) (fun x hx =>
    (hu x hx).mono fun h => L.contDiff.comp_contDiffAt _ h)

lemma smul (hf : Loc P n f) {c : Hy (X → ℝ)}
    (hc : ∀ x : Hy X, Active f x → Ev (ContDiffAt ℝ n c x)) :
    Loc P n (fun x => c x • f x) :=
  hf.bil (ContinuousLinearMap.lsmul ℝ ℝ) hc

lemma smul_const (hf : Loc P n f) (c : Hy ℝ) :
    Loc P n (fun x => c • f x) :=
  hf.smul (c := fun _ => c) (fun _ _ => .of_forall contDiffAt_const)

lemma pd_lower (hf : Loc P n f) (i : Fin 4) (le : m + 1 ≤ n) :
    Loc P m (pd i f) :=
  hf.over (fun x _ => (hf.cd x).mono fun h => h.pd i le)
    (fun _ hx => (quiet hx).mono fun h => h.pd_eq.trans pd_zero)

protected lemma pd (hf : Loc P ∞ f) (i : Fin 4) : Loc P ∞ (pd i f) :=
  hf.pd_lower i (by decide)

end Loc

lemma quiet_j2 (hx : ¬Active f x) : Ev (j2 f x = 0) :=
  (quiet hx).mono fun h => (j2_congr h).trans j2_zero

lemma quiet_grad (hx : ¬Active f x) : Ev (grad f x = 0) :=
  (quiet_j2 hx).mono fun h => congrArg (fun p => p.1.2) h

variable {I : Type} [Fintype I]

lemma quiet_wc {w : Hy (X → I → ℝ)} (hx : ¬Active w x) (L : Hy (X → LC I ℝ)) :
    Ev (wc L w x = 0) :=
  (quiet hx).mono fun h => (wc_congr rfl h).trans (wc_zero _)

namespace Loc
lemma grad_lower (hf : Loc P n f) (le : m + 1 ≤ n) :
    Loc P m (grad f) :=
  hf.over (fun x _ => (hf.cd x).mono fun h => h.grad le)
    (fun _ hx => quiet_grad hx)

protected lemma grad (hf : Loc P ∞ f) : Loc P ∞ (grad f) :=
  hf.grad_lower (by decide)

protected lemma j2 (hf : Loc P ∞ f) : Loc P ∞ (j2 f) :=
  hf.over (fun x _ => (hf.cd x).mono fun h => j2_cd h (by decide))
    (fun _ hx => quiet_j2 hx)

protected lemma wc {w : Hy (X → I → ℝ)} {L : Hy (X → LC I ℝ)}
    (hf : Loc P ∞ w)
    (hs : ∀ x : Hy X, Active w x → Ev (ContDiffAt ℝ ∞ L x)) :
    Loc P ∞ (wc L w) :=
  hf.over (fun x hx => filter_all _ => wc_cd ¡(hs x hx) ¡(hf.cd x) (by decide))
    (fun _ hx => quiet_wc hx L)

end Loc

/-! ### Working area -/

structure Yard (W : Scale) where
  δ : Hy ℝ
  time : Hy (X → ℝ)
  pos : Ev (0 < δ)
  small : δ ≺ 1
  large : 1 ≲[W.sub] δ
  clock (x : Hy X) : ‖x‖ ≲ δ →
    Ev (ContDiffAt ℝ 1 time x) ∧ Near (𝓝 (tx 1 0)) (grad time x)

namespace Yard
variable (Y : Yard W)

abbrev Here (x : Hy X) := ‖x‖ ≲ Y.δ

def Future (x : Hy X) := Y.Here x ∧ Ev (0 ≤ Y.time x)

abbrev Local (f : Hy (X → E)) := Loc Y.Here ∞ f
abbrev Forward (f : Hy (X → E)) := Loc Y.Future ∞ f

def Center := Y.time 0 ≺ Y.δ

lemma facts : Ev (0 < Y.δ) ∧ Y.δ ≺ 1 ∧ 1 ≲[W.sub] Y.δ := ⟨Y.pos, Y.small, Y.large⟩

lemma origin : Y.Here 0 := by unfold Here; vgrow []

variable {Y}

lemma Here.size (hx : Y.Here x) : ‖x‖ ≲ Y.δ := hx

lemma Here.halo (hx : Y.Here x) : Halo x := near_nhds_iff.mpr (by vgrow [hx.size, Y.small])

lemma Here.rr_le (hx : Y.Here x) : rr W.K x ≲ Y.δ := by
  ugrow [rr_size W x, radius_le x, hx.size, Y.large, W.K_sub]

lemma Here.sp (hx : Y.Here x) : ‖sp x‖ ≲ Y.δ := by
  ugrow [hx.size, size_radius x, radius_le x]

lemma Here.t (hx : Y.Here x) : x 0 ≲ Y.δ := by
  have h : ‖x 0‖ ≲ Y.δ := by vgrow [hx.size]
  vgrow [h]

lemma size_x (x : Hy X) : ‖x‖ ≐ |x 0| + ‖sp x‖ := by
  have h : Ev (‖x‖ = |x 0| ∧ ‖sp x‖ ≤ ‖x‖ ∨ ‖x‖ = ‖sp x‖ ∧ |x 0| ≤ ‖x‖) := by
    refine .of_forall (fun [_] => ?_)
    have k := norm_tx (x 0) (sp x)
    rw [tx_sp, Real.norm_eq_abs] at k
    rw [k]
    rcases le_total |x 0| ‖sp x‖ with e | e
    · exact .inr ⟨max_eq_right e, le_max_left ..⟩
    · exact .inl ⟨max_eq_left e, le_max_right ..⟩
  ugrow [h]

lemma here (ht : x 0 ≲ Y.δ) (hs : ‖sp x‖ ≲ Y.δ) : Y.Here x := by
  unfold Here; ugrow [ht, hs, size_x x]

lemma Here.visits (hx : Y.Here x) (hy : ‖y - x‖ ≲ Y.δ) : Y.Here y := by
  unfold Here; vgrow! [hx.size, hy]

lemma Here.between (hx : Y.Here x) (hy : Y.Here y) {z : Hy X}
    (hz : Ev (z ∈ segment ℝ x y)) : Y.Here z := by
  have h : Ev (‖z‖ ≤ ‖x‖ + ‖y‖) := by
    filter_upwards [hz] with i hz
    rw [← mem_closedBall_zero_iff]
    exact (convex_closedBall 0 _).segment_subset
      (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right (norm_nonneg _)))
      (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_left (norm_nonneg _))) hz
  unfold Here; ugrow [h, hx.size, hy.size]

end Yard

lemma tx_one : (tx 1 0 : X) = Pi.single 0 1 := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

lemma size_rad {j : ℕ} (x : Hy (V j)) : rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x ∧ rad x ≤ √j * ‖x‖) := .of_forall ⟨norm_le_rad x, rad_le x⟩
  ugrow [h]

lemma size_dot {j : ℕ} (x y : Hy (V j)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  have h : Ev (|x ⬝ᵥ y| ≤ rad x * rad y) := .of_forall (abs_dotProduct_le x y)
  ugrow [h, size_rad x, size_rad y]

namespace Yard
variable {Y : Yard W}

lemma Here.drift (hx : Y.Here x) (hy : Y.Here y) :
    Y.time y - Y.time x - (y 0 - x 0) ≺₀ ‖y - x‖ := by
  have d : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ Y.time z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (Y.clock _ (hx.between hy hz)).1.mono fun s => s.differentiableAt (by decide)
  obtain ⟨z, hz⟩ := ev_exists.mp (d.mono fun k => domain_mvt
    (fun _ h => (k _ h).hasFDerivAt.hasFDerivWithinAt)
    (convex_segment x y) (left_mem_segment ..) (right_mem_segment ..))
  have e : Ev (Y.time y - Y.time x - (y 0 - x 0) =
      (y - x) ⬝ᵥ (grad Y.time z - tx 1 0)) := by
    filter_upwards [hz.right] with i k
    rw [k, fderiv_apply_eq_sum_pd, dotProduct_sub, tx_one, dotProduct_single, mul_one]
    rfl
  have s := near_nhds_iff.mp (Y.clock _ (hx.between hy hz.left)).2
  simp only [dist_eq_norm] at s
  ugrow [e, size_dot (y - x) (grad Y.time z - tx 1 0), s]

lemma Here.advance (hx : Y.Here x) (hy : Y.Here y)
    (ht : Ev (x 0 ≤ y 0)) (hd : ‖y - x‖ ≲ y 0 - x 0) :
    Ev (Y.time x ≤ Y.time y) := by
  suffices s : Ev (0 ≤ Y.time y - Y.time x) from s.mono fun k => sub_nonneg.mp k
  ugrow [hx.drift hy, hd, show Ev (0 ≤ y 0 - x 0) from ht.mono fun k => sub_nonneg.mpr k]

lemma Center.error (c : Y.Center) (hx : Y.Here x) : Y.time x - x 0 ≺ Y.δ := by
  have d := Y.origin.drift hx
  simp only [Pi.zero_apply, sub_zero] at d
  have e : Ev (Y.time x - x 0 - Y.time 0 = Y.time x - Y.time 0 - x 0) :=
    .of_forall (sub_right_comm ..)
  unfold Center at c
  ugrow [d, e, hx.size, c]

lemma Center.starts (c : Y.Center) (hx : Y.Future x) : Ev (-Y.δ < x 0) := by
  ugrow [Y.pos, c.error hx.1, hx.2]

/-- Local statements on `Here` give germ statements. -/
lemma germ (p : Hy (X → Prop)) (h : ∀ y : Hy X, Y.Here y → Ev (p y))
    (hx : Y.Here x) : Ev (∀ᶠ y in 𝓝 x, p y) := by
  have k : Ev (∀ y, dist y x < Y.δ → p y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => h y (hx.visits (by vgrow [hy]))
  filter_upwards [k, Y.pos] with i k pos
  exact (Metric.eventually_nhds_iff.mpr ⟨_, pos, @k⟩)

omit [NormedSpace ℝ E] in
lemma confined (h : ∀ x : Hy X, Ev (f x ≠ 0) → Y.Here x) :
    ∃ L : ℝ, 0 < L ∧ Ev (∀ x ∈ tsupport f, ‖x‖ ≤ L * Y.δ) := by
  obtain ⟨L, Lpos, k⟩ := uniformizeBound (fun x => f x ≠ 0) (fun x => ‖x‖) (fun _ => Y.δ) h
  refine ⟨L, Lpos, ?_⟩
  filter_upwards [Y.pos, k] with i pos s
  exact closure_minimal (s := Function.support f) (t := {x | ‖x‖ ≤ L * Y.δ})
    (fun x hx => by
      have b := s x hx
      rw [abs_of_pos pos] at b
      exact le_trans (le_abs_self _) b)
    (isClosed_le continuous_norm continuous_const)

omit [NormedSpace ℝ E] in
lemma keeps (h : ∀ x : Hy X, Ev (f x ≠ 0) → Y.Here x) :
    Ev (HasCompactSupport f) ∧ ∀ x : Hy X, Active f x → Y.Here x := by
  obtain ⟨L, _, s⟩ := confined h
  constructor
  · filter_upwards [s] with i k
    exact (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _)
      (fun _ hx => mem_closedBall_zero_iff.mpr (k _ hx))
  · intro x hx
    have g : Ev (‖x‖ ≤ L * Y.δ) := filter_all _ => (¡s) _ ¡hx
    unfold Here; ugrow [g]

lemma make (sm : ∀ x : Hy X, Y.Here x → Ev (ContDiffAt ℝ n f x))
    (loc : ∀ x : Hy X, Ev (f x ≠ 0) → Y.Here x) : Loc Y.Here n f :=
  .make sm (keeps loc).1 (keeps loc).2

lemma future_make (sm : ∀ x : Hy X, Y.Future x → Ev (ContDiffAt ℝ n f x))
    (loc : ∀ x : Hy X, Ev (f x ≠ 0) → Y.Future x) : Loc Y.Future n f := by
  obtain ⟨cp, sub⟩ := keeps fun x hx => (loc x hx).1
  have k : Ev (∀ x, f x ≠ 0 → 0 ≤ Y.time x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (loc x hx).2
  refine Loc.make sm cp (fun x hx => ⟨sub x hx, ?_⟩)
  filter_upwards [hx, k, (Y.clock _ (sub x hx)).1] with i h r s
  by_contra! b
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    ((s.continuousAt.eventually (gt_mem_nhds b)).mono fun y hy =>
      by_contradiction fun n => hy.not_ge (r y n))) h

end Yard
variable {Y : Yard W}

lemma Loc.home (hf : Loc Y.Future n f) : Loc Y.Here n f :=
  hf.mono fun _ p => p.1

lemma Loc.future (hf : Loc Y.Here n f)
    (ht : ∀ x : Hy X, Ev (f x ≠ 0) → Ev (0 ≤ Y.time x)) :
    Loc Y.Future n f :=
  Y.future_make (fun x _ => hf.cd x)
    fun x hx => ⟨hf.loc (active hx), ht x hx⟩

lemma Loc.confined (hf : Loc Y.Here n f) :
    ∃ L : ℝ, 0 < L ∧ Ev (∀ x ∈ tsupport f, ‖x‖ ≤ L * Y.δ) :=
  Yard.confined fun _ hx => hf.loc (active hx)

lemma Loc.causal (hf : Loc Y.Future n f) : Ev (∀ x, Y.time x ≤ 0 → f x = 0) := by
  have k : Ev (∀ x, f x ≠ 0 → 0 ≤ Y.time x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (hf.loc (active hx)).2
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  by_cases ha : Active f x
  · have z := ((Y.clock _ (hf.home.loc ha)).2.apply 0).ev_pos (by simp)
    filter_upwards [k, hx, hf.cd x, z] with i h t s p
    by_contra e
    have m : IsLocalMin Y.time x :=
      (s.continuousAt.eventually_ne e).mono fun _ g => t.trans (h _ g)
    rw [grad, pd, m.fderiv_eq_zero] at p
    exact lt_irrefl _ p
  · exact hush ha

lemma Loc.starts (hf : Loc Y.Future n f) (c : Y.Center) :
    Ev (∀ x ∈ tsupport f, -Y.δ < x 0) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => c.starts (hf.loc hx)

/-! ### Ring majorants -/

namespace RingMajor
variable {p q : Hy X → Hy ℝ → Prop}

lemma imp (h : RingMajor W p) (k : RingMajor W fun x M => p x M → q x M) :
    RingMajor W q := Major.mp h k

lemma true_of_all (h : ∀ (x : Hy X) (M : Hy ℝ), p x M) :
    RingMajor W p := Major.of_forall (fun x _ => h x _)

lemma positive (W : Scale) : RingMajor W fun _ M => Ev (0 < M) := by
  majorize [Major.pos (.of_forall inferInstance)] with x A pos
  ugrow [pos, (rr_size W x).2]

lemma forall_countable {ι : Sort*} [Countable ι] {r : ι → Hy X → Hy ℝ → Prop}
    (h : ∀ i, RingMajor W (r i)) : RingMajor W (fun x M => ∀ i, r i x M) :=
  Major.all h

end RingMajor

open Lean in
/-- Like `majorize`, specialized to `RingMajor`. -/
scoped macro "ring_maj" "[" hs:term,* "]" " with" xs:(ppSpace colGt term:max)+ : tactic => do
  let mut proof ← `(RingMajor.true_of_all ?_)
  for h in hs.getElems do
    proof ← `(RingMajor.imp $h $proof)
  `(tactic| (refine $proof; intro $[$xs:term]*))

variable {b : Budget} {A : Hy ℝ}

lemma RingMajor.integral {g : Hy (X → ℝ)}
    (h : RingMajor W fun x M => rr W.K x ^ 3 * g x ≲[b] M^2 * A) :
    (∫ x, g x) ≲[b] A := by
  apply GBound.lintegral_real
  apply gbound_major_one.mpr
  majorize [h] with x M k
  vgrow [k, (rr_size W x).2]

lemma RingMajor.integral_little {g : Hy (X → ℝ)}
    (h : RingMajor W fun x M => rr W.K x ^ 3 * g x ≺₀[b] M^2 * A) :
    (∫ x, g x) ≺₀[b] A := by
  apply GBound.lintegral_real
  apply gbound_major_one.mpr
  majorize [h] with x M k
  vgrow [k, (rr_size W x).2]

/-! ### Norms -/

def wn (w : X → ℝ) (f : X → E) : ℝ :=
  (L2 volume).norm (fun x => w x • f x)

lemma wn_nonneg (w : X → ℝ) (f : X → E) : 0 ≤ wn w f :=
  L_valid.norm_nonneg _

lemma Loc.cont (hf : Loc P n f) : Ev (Continuous f) :=
  hf.sm.mono fun h => h.continuous

lemma Loc.int (hf : Loc P n f) : Ev (Integrable f) :=
  filter_all _ => (¡hf.cont).integrable_of_hasCompactSupport ¡hf.cp

lemma wn_int {w : X → ℝ} {f : X → E} (hw : Continuous w)
    (hc : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun x => ‖w x • f x‖ ^ 2) := by
  simp only [sq]
  exact ((hw.smul hc).norm.mul (hw.smul hc).norm).integrable_of_hasCompactSupport
    hk.smul_left.norm.mul_left

lemma wn_ball {w : X → ℝ} {f : X → E} (hw : Continuous w)
    (hc : Continuous f) (hk : HasCompactSupport f) :
    L2 volume (fun x => w x • f x) (wn w f) :=
  L_valid.self ⟨_, ball.lof_integrable_sq (wn_int hw hc hk)⟩

lemma wn_sq {w : X → ℝ} {f : X → E} (hw : Continuous w)
    (hc : Continuous f) (hk : HasCompactSupport f) :
    wn w f ^ 2 = ∫ x, ‖w x • f x‖ ^ 2 :=
  L2_norm_sq (wn_int hw hc hk)

variable {w : Hy (X → ℝ)}

lemma Loc.ball (hf : Loc P n f) (hw : Ev (Continuous w)) :
    Ev (L2 volume (fun x => w x • f x) (wn w f)) :=
  filter_all _ => wn_ball ¡hw ¡hf.cont ¡hf.cp

lemma Loc.w_major (hf : Loc P n f) (hw : Ev (Continuous w)) :
    Major volume (fun x M => w x * ‖f x‖ ≲ M * wn w f) := by
  have b : (fun x => w x • f x) ≲g[L2 volume] wn w f := GBound.of_ball (hf.ball hw)
  majorize [b.major] with x M h
  vgrow [h]

lemma wn_of (h : Major volume (fun x M => w x * ‖f x‖ ≲[b] M * A)) :
    wn w f ≲[b] A := by
  apply L_ev.norm
  apply gbound_major_two.mpr
  majorize [h] with x M g
  vgrow [g]

lemma wn_little (h : Major volume (fun x M => w x * ‖f x‖ ≺₀[b] M * A)) :
    wn w f ≺₀[b] A := by
  apply L_ev.norm
  apply gbound_major_two.mpr
  majorize [h] with x M g
  vgrow [g]

def dw (W : Scale) : Hy (X → ℝ) := fun x => √(rr W.K x)
def xw (W : Scale) : Hy (X → ℝ) := fun x => (√(rr W.K x))⁻¹

def dn (W : Scale) : Hy ((X → E) → ℝ) := wn (dw W)
def xn (W : Scale) : Hy ((X → E) → ℝ) := wn (xw W)

lemma dw_cd (W : Scale) : Ev (ContDiff ℝ ∞ (dw W)) :=
  W.K_pos.mono fun h => (rr_info _).1.sqrt (fun x => (rr_pos h x).ne')

lemma xw_cd (W : Scale) : Ev (ContDiff ℝ ∞ (xw W)) :=
  filter_all _ => (¡(dw_cd W)).inv (fun x => (Real.sqrt_pos.mpr (rr_pos ¡W.K_pos x)).ne')

lemma dw_cont (W : Scale) : Ev (Continuous (dw W)) :=
  (dw_cd W).mono fun h => h.continuous

lemma Loc.d_major (hf : Loc P n f) (W : Scale) :
    RingMajor W fun x M => rr W.K x ^ 2 * ‖f x‖ ≲ M * dn W f := by
  majorize [hf.w_major (dw_cont W)] with x M g
  unfold dn
  unfold dw at *
  ugrow [g, (rr_size W x).2]

lemma dn_of (h : RingMajor W fun x M => rr W.K x ^ 2 * ‖f x‖ ≲[b] M * A) :
    dn W f ≲[b] A := by
  apply wn_of
  majorize [h] with x M g
  unfold dw
  ugrow [g, (rr_size W x).2]

lemma xw_cont (W : Scale) : Ev (Continuous (xw W)) :=
  (xw_cd W).mono fun h => h.continuous

lemma Loc.x_major (hf : Loc P n f) (W : Scale) :
    RingMajor W fun x M => rr W.K x * ‖f x‖ ≲ M * xn W f := by
  majorize [hf.w_major (xw_cont W)] with x M g
  unfold xn
  unfold xw at *
  ugrow [g, (rr_size W x).2]

lemma xn_of (h : RingMajor W fun x M => rr W.K x * ‖f x‖ ≲[b] M * A) :
    xn W f ≲[b] A := by
  apply wn_of
  majorize [h] with x M g
  unfold xw
  ugrow [g, (rr_size W x).2]

lemma dn_little (h : RingMajor W fun x M => rr W.K x ^ 2 * ‖f x‖ ≺₀[b] M * A) :
    dn W f ≺₀[b] A := by
  apply wn_little
  majorize [h] with x M g
  unfold dw
  ugrow [g, (rr_size W x).2]

lemma xn_little (h : RingMajor W fun x M => rr W.K x * ‖f x‖ ≺₀[b] M * A) :
    xn W f ≺₀[b] A := by
  apply wn_little
  majorize [h] with x M g
  unfold xw
  ugrow [g, (rr_size W x).2]

/-- Energy bound Z up to subpower losses. -/
abbrev Energy (W : Scale) (v : Hy (X → E)) (B : Hy ℝ) : Prop :=
  RingMajor W fun x M => (‖v x‖ ≲[W.sub] M * B) ∧
    rr W.K x * ‖grad v x‖ ≲[W.sub] M * B

lemma Energy.mono (hf : Energy W f A) {B : Hy ℝ} (le : A ≲[W.sub] B) : Energy W f B := by
  ring_maj [hf] with x M h
  ugrow [h, le]

lemma Loc.x_energy (hf : Loc Y.Here n f) (he : Energy W f A) : xn W f ≲[W.sub] A := by
  apply xn_of
  ring_maj [he] with x M h
  by_cases k : Y.Here x
  · ugrow [h.1, k.rr_le, Y.small]
  · vgrow [hf.off k]

lemma Loc.d_of_x (hf : Loc Y.Here n f) : dn W f ≲ xn W f := by
  apply Budget.bound_base.mp
  apply dn_of
  ring_maj [hf.x_major W] with x M h
  by_cases k : Y.Here x
  · ugrow [h, k.rr_le, Y.small]
  · vgrow [hf.off k]

/-! ### Time and spacetime cutoffs -/

def mid (d : ℝ) (x : X) : ℝ := Real.smoothTransition (2 - (x 0 / d)^2)

section
variable {d : ℝ} {x : X}
lemma mid_cd (d : ℝ) : ContDiff ℝ ∞ (mid d) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_apply ℝ ℝ 0).div_const d).pow 2))

lemma mid_one (hd : 0 < d) (hx : |x 0| ≤ d) : mid d x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have a : |x 0 / d| ≤ 1 := by rwa [abs_div, abs_of_pos hd, div_le_one hd]
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  linarith only [b]

lemma mid_zero (hd : 0 < d) (hx : 2*d ≤ |x 0|) : mid d x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have a : 2 ≤ |x 0 / d| := by rwa [abs_div, abs_of_pos hd, le_div_iff₀ hd]
  have b := pow_le_pow_left₀ (by norm_num) a 2
  rw [sq_abs] at b
  linarith only [b]

lemma mid_tsupport (hd : 0 < d) (hx : x ∈ tsupport (mid d)) : |x 0| ≤ 2*d :=
  closure_minimal (s := Function.support (mid d)) (t := {x | |x 0| ≤ 2*d})
    (fun _ hn => le_of_not_gt fun e => hn (mid_zero hd e.le))
    (isClosed_le (continuous_apply 0).abs continuous_const) hx

lemma mid_germ (hd : 0 < d) (hx : |x 0| < d) : mid d =ᶠ[𝓝 x] fun _ => 1 :=
  ((continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ hy => mid_one hd hy.le

lemma dx_mid (d : ℝ) (x : X) (i : Fin 3) : pd i.succ (mid d) x = 0 := by
  let g (t : ℝ) := Real.smoothTransition (2 - (t/d)^2)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.div_const d).pow 2))
  change pd _ (g ∘ fun y => y 0) x = _
  rw [pd_comp (hg.differentiable (by decide) _) (differentiable_apply _ _),
    pd_proj, ite_eq_right i.succ_ne_zero.symm, map_zero]

end

lemma mid_mag {d s : Hy ℝ} (hd : Ev (0 < d)) (hs : s ≲[b] d) (r : Hy ℝ) (x : Hy X) :
    Magnify b s r x 1 (mid d) := by
  by_cases hx : Active (mid d) x
  · have a : Ev (|x 0| ≤ 2*d) := filter_all _ => mid_tsupport ¡hd ¡hx
    have t : Magnify b s r x d (fun y => y 0) := by
      simp only [Magnify, zero_zoom]
      jgrow [sj_id_zero X, hs, a]
    apply sj_transition
    · refine .of_forall (fun [_] => ?_)
      exact continuousAt_const.sub ((((continuous_apply 0).comp
        (cd_zoom (n := ∞) s r x).continuous).continuousAt.div_const d).pow 2)
    · intro _; exact (by jgrow [t, hd] : Magnify b s r x 1 (fun y => 2 - (y 0/d)^2))
  · exact Magnify.local_eq (u := fun _ => 0) (by jgrow []) (quiet hx)

lemma mid_sj {d : Hy ℝ} (hd : Ev (0 < d)) (h : 1 ≲[b] d) (x : Hy X) :
    SmoothJetAt b 1 (mid d) x :=
  (mid_mag hd h 1 x).sj (.refl _) (.refl _)

def disk (d : ℝ) (x : X) : ℝ := mid d x * (1 - shell d x)

lemma radius_le_two (x : X) : radius x ≤ 2 * ‖x‖ :=
  (rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
    (norm_sp_le _) (norm_nonneg _) (by norm_num))

section
variable {d : ℝ} {x : X}

lemma disk_cd (d : ℝ) : ContDiff ℝ ∞ (disk d) :=
  (mid_cd d).mul (contDiff_const.sub (shell_info d).1)

lemma disk_one (hd : 0 < d) (hx : ‖x‖ ≤ d/2) : disk d x = 1 := by
  have ht : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
  rw [disk, mid_one hd (by linarith only [ht, hx, hd]),
    shell_zero hd (by linarith only [radius_le_two x, hx]), sub_zero, mul_one]

lemma disk_zero (hd : 0 < d) (hx : 2*d ≤ ‖x‖) : disk d x = 0 := by
  have h := norm_tx (x 0) (sp x)
  rw [tx_sp, Real.norm_eq_abs] at h
  rw [h, le_max_iff] at hx
  rcases hx with t | t
  · rw [disk, mid_zero hd t, zero_mul]
  · rw [disk, shell_one hd (t.trans (norm_le_rad _)), sub_self, mul_zero]

lemma disk_germ (hd : 0 < d) (hx : ‖x‖ < d/2) : disk d =ᶠ[𝓝 x] fun _ => 1 :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ hy => disk_one hd hy.le

lemma disk_tsupport (hd : 0 < d) (hx : x ∈ tsupport (disk d)) : ‖x‖ ≤ 2*d :=
  closure_minimal (s := Function.support (disk d)) (t := {x | ‖x‖ ≤ 2*d})
    (fun _ hn => le_of_not_gt fun e => hn (disk_zero hd e.le))
    (isClosed_le continuous_norm continuous_const) hx

end

lemma disk_mag {d s r : Hy ℝ} (hd : Ev (0 < d)) (hs : s ≲[b] d) (hr : r ≲[b] d)
    (x : Hy X) : Magnify b s r x 1 (disk d) := by
  have h : r ≲[b] radius x + d := by
    ugrow [hd, hr, show Ev (0 ≤ radius x) from .of_forall (radius_nonneg _)]
  unfold disk
  jgrow [mid_mag hd hs r x, mag_shell s hd h]

lemma disk_sj {d : Hy ℝ} (hd : Ev (0 < d)) (h : 1 ≲[b] d) (x : Hy X) :
    SmoothJetAt b 1 (disk d) x :=
  (disk_mag hd h h x).sj (.refl _) (.refl _)

lemma Yard.disk_local {d : Hy ℝ} (hd : Ev (0 < d)) (hs : d ≲ Y.δ) :
    Y.Local (disk d) := by
  refine Y.make (fun _ _ => .of_forall (disk_cd _).contDiffAt) ?_
  intro x hx
  have k : Ev (‖x‖ ≤ 2*d) := filter_all _ => disk_tsupport ¡hd ¡(active hx)
  unfold Yard.Here
  ugrow [k, hs]

lemma Yard.Here.rr_poly (hx : Y.Here x) : rr W.K x ≐[W.poly] 1 := by
  ugrow [hx.rr_le, Y.small, rr_size W x, W.K_poly, W.K_pos]

lemma Yard.unit (Y : Yard W) :
    Major volume (fun x M => Y.Here x → 1 ≲ M) := by
  let u : Set X := Metric.closedBall 0 1
  let μ := volume.restrict u
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall ..).measure_lt_top.ne
  have m : MeasurableSet u := measurableSet_closedBall
  have b : Ev (L2 μ (fun _ => (1 : ℝ)) (√(μ.real Set.univ))) := .of_forall ball.lunit
  have k : Major μ (fun x M => 1 ≲ M) := by
    have s : (fun _ => (1 : ℝ)) ≲g[L2 μ] √(μ.real Set.univ) := GBound.of_ball b
    majorize [s.major] with _ M h
    rw [norm_one] at h
    ugrow [h, show √(μ.real Set.univ) ≲ 1 from Bound.const _]
  majorize [(Major.restrict_iff (.of_forall m)).mp k] with x M h hx
  exact h (hx.halo.mem (Metric.closedBall_mem_nhds _ one_pos))

lemma Yard.floor (Y : Yard W) :
    RingMajor W fun x M => Y.Here x → rr W.K x * √(rr W.K x) ≲ M := by
  majorize [Y.unit] with x M h hx
  ugrow [h hx]

lemma Yard.floor_poly (Y : Yard W) :
    RingMajor W fun x M => Y.Here x → 1 ≲[W.poly] M := by
  ring_maj [Y.floor] with x M h hx
  ugrow [h hx, hx.rr_poly, (rr_size W x).2]

/-! ### The parametrix target -/

namespace Yard

variable (Y)

/-- Testing region. -/
def Core (x : Hy X) := Ev (‖x‖ ≤ Y.δ / 16)

/-- Wider patch. -/
def Wide (x : Hy X) := Ev (‖x‖ < Y.δ)

def patch : Hy (X → ℝ) := disk (Y.δ / 4)

lemma patch_local : Y.Local Y.patch :=
  Yard.disk_local (by ugrow [Y.pos]) (by ugrow [])

lemma patch_sj (x : Hy X) : SmoothJetAt W.sub 1 Y.patch x :=
  disk_sj (by ugrow [Y.pos]) (by ugrow [Y.large]) x

variable {Y}
lemma Wide.here (hx : Y.Wide x) : Y.Here x := by
  unfold Here; unfold Wide at hx; ugrow [hx]

lemma Core.wide (hx : Y.Core x) : Y.Wide x :=
  filter_all _ => lt_of_le_of_lt ¡hx (div_lt_self ¡Y.pos (by norm_num))

lemma Core.here (hx : Y.Core x) : Y.Here x := hx.wide.here

lemma Core.germ (hx : Y.Core x) : Ev (Y.patch =ᶠ[𝓝 x] fun _ => 1) := by
  filter_upwards [hx, Y.pos] with i h pos
  exact disk_germ (by positivity) (by linarith only [h, pos])

lemma Core.one (hx : Y.Core x) : Ev (Y.patch x = 1) := hx.germ.mono fun h => h.eq_of_nhds

lemma patch_sub (hx : Active Y.patch x) : Y.Wide x := by
  filter_upwards [hx, Y.pos] with i h pos
  exact lt_of_le_of_lt (disk_tsupport (d := Y.δ / 4) (by positivity) h)
    (by linarith only [pos])

lemma wide_germ (p : Hy (X → Prop)) (h : ∀ y : Hy X, Y.Wide y → Ev (p y))
    (hx : Y.Wide x) : Ev (∀ᶠ y in 𝓝 x, p y) := by
  have k : Ev (∀ y, ‖y‖ < Y.δ → p y) := ev_forall.mpr fun y => ev_imp.mpr (h y)
  filter_upwards [k, hx] with i g s
  exact (continuous_norm.continuousAt.eventually (gt_mem_nhds s)).mono g

lemma patched (le : n ≤ ∞)
    (sm : ∀ x : Hy X, Y.Wide x → Ev (ContDiffAt ℝ n f x))
    (loc : ∀ x : Hy X, Y.Wide x → Ev (f x ≠ 0) → Ev (0 ≤ Y.time x)) :
    Loc Y.Future n (fun x => Y.patch x • f x) := by
  refine Loc.future (Y.patch_local.over ?_ ?_) ?_
  · exact fun x hx => filter_all _ =>
      (¡((Y.patch_local.lower le).cd x)).smul ¡(sm x (patch_sub hx))
  · exact fun _ hx => (hush hx).mono fun k => by rw [k, zero_smul]
  · intro x hx
    have p : Ev (Y.patch x ≠ 0) := hx.mono fun k e => k (by rw [e, zero_smul])
    exact loc x (patch_sub (active p)) (hx.mono fun k e => k (by rw [e, smul_zero]))

variable {f g v : Hy (X → I → ℝ)} {L : Hy (X → LC I ℝ)}

/--
A forcing term has been treated successfully if it admits an approximate
preimage, with controlled L² norm and negligible error on the core.
-/
def Good (Y : Yard W) (L : Hy (X → LC I ℝ)) (f : Hy (X → I → ℝ)) : Prop :=
  ∃ v : Hy (X → I → ℝ), Loc Y.Future 2 v ∧
    RingMajor W fun x M => Y.Core x →
      (‖v x‖ ≲[W.poly] M) ∧
      rr W.K x ^ 2 * ‖wc L v x - f x‖ ≺₀ M

namespace Good

lemma improve (hf : Y.Good L f)
    (err : RingMajor W fun x M => Y.Core x → rr W.K x ^ 2 * ‖g x - f x‖ ≺₀ M) :
    Y.Good L g := by
  obtain ⟨v, hv, e⟩ := hf
  refine ⟨v, hv, ?_⟩
  ring_maj [e, err] with x M h k hx
  have q : Ev (wc L v x - g x = wc L v x - f x - (g x - f x)) :=
    .of_forall (sub_sub_sub_cancel_right ..).symm
  vgrow [h hx, k hx, q]

lemma congr (hf : Y.Good L f) (h : ∀ x : Hy X, Y.Core x → Ev (f x = g x)) :
    Y.Good L g := by
  apply hf.improve
  ring_maj [] with x M hx
  have e : Ev (g x - f x = 0) := (h x hx).mono fun k => sub_eq_zero.mpr k.symm
  vgrow [e]

lemma tiny (err : RingMajor W fun x M => Y.Core x → rr W.K x ^ 2 * ‖f x‖ ≺₀ M) :
    Y.Good L f := by
  refine ⟨0, Loc.zero, ?_⟩
  ring_maj [err] with x M k hx
  simp only [Pi.zero_apply, wc_zero, zero_sub, norm_neg]
  vgrow [k hx]

lemma add (hf : Y.Good L f) (hg : Y.Good L g) :
    Y.Good L (fun x => f x + g x) := by
  obtain ⟨u, hu, e⟩ := hf
  obtain ⟨v, hv, d⟩ := hg
  refine ⟨_, hu.add hv, ?_⟩
  ring_maj [e, d] with x M h k hx
  have q : Ev (wc L (fun y => u y + v y) x - (f x + g x) =
      (wc L u x - f x) + (wc L v x - g x)) := by
    filter_upwards [hu.cd x, hv.cd x] with i s t
    exact (congrArg (· - _) (wc_add L s t)).trans (by abel)
  vgrow [h hx, k hx, q]

lemma neg (hf : Y.Good L f) : Y.Good L (fun x => -f x) := by
  obtain ⟨u, hu, e⟩ := hf
  refine ⟨_, hu.neg, ?_⟩
  ring_maj [e] with x M h hx
  have q : Ev (wc L (fun y => -u y) x - -f x = -(wc L u x - f x)) :=
    .of_forall ((congrArg (· - _) (wc_neg L)).trans (by abel))
  vgrow [h hx, q]

lemma sub (hf : Y.Good L f) (hg : Y.Good L g) :
    Y.Good L (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma local_wave (sm : ∀ x : Hy X, Y.Wide x → Ev (ContDiffAt ℝ 2 v x))
    (loc : ∀ x : Hy X, Y.Wide x → Ev (v x ≠ 0) → Ev (0 ≤ Y.time x))
    (poly : RingMajor W fun x M => Y.Core x → ‖v x‖ ≲[W.poly] M) :
    Y.Good L (wc L v) := by
  refine ⟨_, patched (by decide) sm loc, ?_⟩
  ring_maj [poly] with x M k hx
  have q : Ev (wc L (fun y => Y.patch y • v y) x - wc L v x = 0) :=
    hx.germ.mono fun g => sub_eq_zero.mpr (wc_congr rfl
      (g.mono fun _ e => by dsimp only; rw [e, one_smul]))
  vgrow [q, hx.one, k hx]

lemma energy (hv : Y.Forward v) (en : Energy W v A) (le : A ≲[W.poly] 1) :
    Y.Good L (wc L v) := by
  refine ⟨v, hv.lower (by decide), ?_⟩
  ring_maj [en] with x M k _
  simp only [sub_self, norm_zero]
  ugrow [k.1, le, W.sub_le]

end Good
end Yard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
