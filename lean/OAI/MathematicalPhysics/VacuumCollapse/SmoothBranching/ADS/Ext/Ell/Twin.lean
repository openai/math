module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Two-point estimates

A little calculus for Hölder-type estimates on pairs of hyperpoints.
Includes tools for working with the weighted norms Y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

public section
noncomputable section

open Ultra Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x x' : Hy E} {y y' : Hy F} {A B d : Hy ℝ} {b : Budget}

/-- Two values at a given scale, whose discrepancy is smaller by a factor d. -/
structure Twin (b : Budget) (d A : Hy ℝ) (x x' : Hy E) : Prop where
  left : ‖x‖ ≲[b] A
  right : ‖x'‖ ≲[b] A
  diff : ‖x - x'‖ ≲[b] d * A

lemma nb_le (h : Ev (‖x‖ ≤ B)) : ‖x‖ ≲[b] B :=
  .of_le (.of_forall (norm_nonneg _)) h

lemma nb_eq (h : Ev (x = x')) (hx : ‖x'‖ ≲[b] A) : ‖x‖ ≲[b] A :=
  (nb_le (h.mono fun e => by rw [e])).trans hx

lemma nb_add (hx : ‖x‖ ≲[b] A) (hy : ‖x'‖ ≲[b] A) : ‖x + x'‖ ≲[b] A :=
  (nb_le (.of_forall (norm_add_le ..))).trans (hx.add hy)

lemma nb_sub (hx : ‖x‖ ≲[b] A) (hy : ‖x'‖ ≲[b] A) : ‖x - x'‖ ≲[b] A :=
  (nb_le (.of_forall (norm_sub_le ..))).trans (hx.add hy)

lemma near_nb {p : E} (h : Near (𝓝 p) x) : ‖x‖ ≲[b] 1 :=
  (nb_le (h.tendsto.norm.eventually_le_const (lt_add_one _))).trans (.const _)

lemma near_of_nb [ProperSpace E] (h : ‖x‖ ≲[.base] 1) : ∃ p, Near (𝓝 p) x := by
  obtain ⟨C, hc⟩ := bound_one_iff.mp (Budget.bound_base.mp h)
  have : Ev (x ∈ Metric.closedBall 0 C) := hc.mono fun hi => by simpa using hi
  obtain ⟨p, _, hp⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds (ultra.map @x)
    (le_principal_iff.mpr this)
  exact ⟨p, hp⟩

namespace Twin

theorem same (hx : ‖x‖ ≲[b] A) : Twin b d A x x :=
  ⟨hx, hx, by simpa using Budget.Bound.zero⟩

theorem const (c : E) : Twin b d 1 c c := same (.const _)

theorem zero : Twin (E := E) b d A 0 0 :=
  same (by simpa using Budget.Bound.zero)

theorem mono (h : Twin b d A x x') (he : A ≲[b] B) : Twin b d B x x' :=
  ⟨h.left.trans he, h.right.trans he, h.diff.trans (.mul .rfl he)⟩

theorem mono_d (h : Twin b d A x x') (he : d ≲[b] B) : Twin b B A x x' :=
  ⟨h.left, h.right, h.diff.trans (.mul he .rfl)⟩

variable {u u' : Hy E}

theorem congr (h : Twin b d A x x') (hx : Ev (u = x)) (hy : Ev (u' = x')) :
    Twin b d A u u' :=
  ⟨nb_eq hx h.left, nb_eq hy h.right,
    nb_eq ((hx.and hy).mono fun e => by rw [e.1, e.2]) h.diff⟩

theorem add (h : Twin b d A x x') (g : Twin b d A u u') :
    Twin b d A (x + u) (x' + u') :=
  ⟨nb_add h.left g.left, nb_add h.right g.right,
    nb_eq (.of_forall (by intro; abel)) (nb_add h.diff g.diff)⟩

theorem prod (h : Twin b d A x x') (g : Twin b d A y y') :
    Twin b d A (x, y) (x', y') :=
  ⟨h.left.max g.left, h.right.max g.right, h.diff.max g.diff⟩

theorem far (hx : ‖x‖ ≲[b] A) (hy : ‖x'‖ ≲[b] A)
    (hd : 1 ≲[b] d) : Twin b d A x x' :=
  ⟨hx, hy, (nb_sub hx hy).trans (by simpa using hd.mul (.refl A))⟩

theorem norm (h : Twin b d A x x') : Twin b d A ‖x‖ ‖x'‖ :=
  ⟨h.left.abs, h.right.abs,
    (nb_le (.of_forall (abs_norm_sub_norm_le ..))).trans h.diff⟩

theorem gap (h : Twin b d 1 x x') : ‖x - x'‖ ≲[b] d := by simpa using h.diff

theorem post_near {p q : E} {f : E → F} [NormedSpace ℝ E] [NormedSpace ℝ F]
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 q) x') (hd : ‖x - x'‖ ≲[b] d)
    (hf : ContDiffAt ℝ ∞ f p) (hq : ContinuousAt f q) :
    Twin b d 1 (f x) (f x') := by
  have h₁ := near_nb (b := b) (hx.map hf.continuousAt)
  have h₂ := near_nb (b := b) (hy.map hq)
  by_cases e : p = q
  · subst q
    obtain ⟨K, s, hs, hK⟩ := (hf.of_le (by simp)).exists_lipschitzOnWith
    refine ⟨h₁, h₂, (nb_le ((hx.ev hs).and (hy.ev hs) |>.mono fun e =>
      hK.norm_sub_le e.1 e.2)).trans ?_⟩
    simpa using (Budget.Bound.const K).mul_left hd
  · refine far h₁ h₂ (.trans ?_ hd)
    have ht := (hx.tendsto.sub hy.tendsto).norm
    have hv := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    obtain ⟨r, hr, hr'⟩ := exists_between hv
    exact b.of_bound (.of_at r⁻¹ ((ht.eventually_const_le hr').mono
      fun _ h => by simpa [le_inv_mul_iff₀ hr] using h))

end Twin

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)}

lemma nb_clm (h : ‖L‖ ≲[b] A) (hx : ‖x‖ ≲[b] B) :
    ‖L x‖ ≲[b] A * B :=
  (nb_le (.of_forall (L.le_opNorm x))).trans (h.mul hx)

namespace Twin

theorem smooth [FiniteDimensional ℝ E] {f : E → F}
    (h : Twin .base d 1 x x') (hf : ContDiff ℝ ∞ f) : Twin .base d 1 (f x) (f x') := by
  obtain ⟨p, hp⟩ := near_of_nb h.left
  obtain ⟨q, hq⟩ := near_of_nb h.right
  exact post_near hp hq h.gap hf.contDiffAt hf.continuous.continuousAt

variable {L' : Hy (E →L[ℝ] F)}

theorem eval (h : Twin b d A L L') (g : Twin b d B x x') :
    Twin b d (A * B) (L x) (L' x') := by
  refine ⟨nb_clm h.left g.left, nb_clm h.right g.right,
    nb_eq (x' := L (x - x') + (L - L') x') (.of_forall ?_) (nb_add ?_ ?_)⟩
  · intro; simp
  · simpa only [mul_left_comm] using nb_clm h.left g.diff
  · simpa only [mul_assoc] using nb_clm h.diff g.right

theorem apply (h : Twin b d 1 L L') (g : Twin b d A x x') :
    Twin b d A (L x) (L' x') := by simpa using h.eval g

theorem map (M : E →L[ℝ] F) (h : Twin b d A x x') : Twin b d A (M x) (M x') :=
  (const M).apply h

theorem fst {z z' : Hy (E × F)} (h : Twin b d A z z') : Twin b d A z.1 z'.1 :=
  h.map (.fst ..)

theorem snd {z z' : Hy (E × F)} (h : Twin b d A z z') : Twin b d A z.2 z'.2 :=
  h.map (.snd ..)

theorem smul {s t : Hy ℝ} (h : Twin b d 1 s t) (g : Twin b d A x x') :
    Twin b d A (s • x) (t • x') :=
  (h.map (ContinuousLinearMap.lsmul ℝ ℝ)).apply g

end Twin

lemma nb_mean {f : Hy (E → F)}
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x x') →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[b] A) :
    ‖f x - f x'‖ ≲[b] A * ‖x - x'‖ := by
  obtain ⟨C, hc, _, h⟩ := b.uniform (fun z => z ∈ segment ℝ x x')
    (fun z => ‖fderiv ℝ f z‖) (fun _ => A) fun z hz => (hf z hz).2
  have hd : Ev (∀ z ∈ segment ℝ x x', DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hf z hz).1
  refine (nb_le (B := (C * |A|) * ‖x - x'‖) ((hd.and h).mono fun ⟨d, h⟩ => ?_)).trans
    (((b.bound_one.mpr hc).mul_left (.abs .rfl)).mul .rfl)
  exact (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le d
    (fun z hz => (le_abs_self _).trans (h z hz)) (right_mem_segment ..) (left_mem_segment ..)

end

open scoped Real
variable {E : Type} [NormedAddCommGroup E] {A B d h r : Hy ℝ} {b : Budget} {α : ℝ}

theorem cost_rpow (h : A ≲[b] B) (hα : 0 ≤ α) (hp : Ev (0 ≤ B)) :
    A ^ α ≲[b] B ^ α := by
  have hb : b.StdPowers 0 := by
    intro d hd x hx
    obtain ⟨n, hn⟩ := std_zero_iff.mp hd
    exact (Budget.Bound.of_ev_eq (y := x ^ n) (hn.mono fun e => by rw [e])).trans
      (by simpa using hx.pow n)
  exact h.rpow hb (.const _) (.of_forall hα) hp

/-- Y norm bound with constants (budget b). -/
@[expose] def YCost (b : Budget) (α : ℝ) (h A : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (Y α h C f)

namespace YCost
open scoped Ultra.Grow
variable {x y : Hy (V 4)} {f : Hy (V 4 → E)}

theorem of_ev (hY : Ev (Y α h A f)) : YCost b α h A f :=
  ⟨_, .rfl, hY⟩

theorem mono (hY : YCost b α h A f) (ha : A ≲[b] B) : YCost b α h B f :=
  hY.elim fun _ hc => ⟨_, hc.1.trans ha, hc.2⟩

theorem rad (hh : Ev (0 < h)) (x : Hy (V 4)) : Ev (0 < radius h x) :=
  hh.mono fun hi => by unfold radius; positivity

theorem bound (hY : YCost b α h A f) (hh : Ev (0 < h)) (hx : Ev (x ∈ belt)) :
    ‖f x‖ ≲[b] A / √(radius h x) := by
  obtain ⟨C, hc, h⟩ := hY
  ugrow [hc, rad hh x, show Ev (√(radius _ x) * ‖f x‖ ≤ C) from
    (h.and hx).mono fun ⟨h, hx⟩ => h.bound _ hx]

/-- Reformat a weighted difference estimate as a bound on the difference itself. -/
private theorem flip {D : Hy ℝ} (hr : Ev (0 < r)) (hd : Ev (0 ≤ d)) :
    r ^ (0.5 + α) * D ≲[b] A * d ^ α ↔
      D ≲[b] (d / r) ^ α * (A / √r) := by
  have e : Ev ((d / r) ^ α * (A / √r) = A * d ^ α / r ^ (0.5 + α)) := by
    filter_upwards [hr, hd] with i hr hd
    rw [Real.div_rpow hd hr.le, Real.rpow_add hr, Real.sqrt_eq_rpow,
      show (1 : ℝ) / 2 = 0.5 by norm_num]
    ring
  have hp : Ev (0 < r ^ (0.5 + α)) := hr.mono fun h => by positivity
  constructor <;> intro h <;> ugrow [h, hp, e]

abbrev pairRad (h : ℝ) (x y : V 4) := min (radius h x) (radius h y)

theorem pr (hh : Ev (0 < h)) (x y : Hy (V 4)) : Ev (0 < pairRad h x y) :=
  ((rad hh x).and (rad hh y)).mono fun h => lt_min h.1 h.2

theorem holder (hY : YCost b α h A f) (hh : Ev (0 < h)) (hx : Ev (x ∈ belt))
    (hy : Ev (y ∈ belt)) :
    ‖f x - f y‖ ≲[b] (dist x y / pairRad h x y) ^ α * (A / √(pairRad h x y)) := by
  obtain ⟨C, hc, hc'⟩ := hY
  apply (flip (pr hh x y) (.of_forall dist_nonneg)).mp
  refine .trans (.of_le ((pr hh x y).mono fun h => by positivity)
    (((hc'.and hx).and hy).mono fun ⟨⟨h, hx⟩, hy⟩ => h.holder _ hx _ hy)) (hc.mul .rfl)

private theorem larger (hr : Ev (0 < r)) (hb : Ev (0 < B)) (hrb : r ≲[b] B) :
    A / √B ≲[b] A / √r := by ugrow [hr, hb, hrb]

theorem twin (hY : YCost b α h A f) (hh : Ev (0 < h)) (hα : 0 ≤ α)
    (hx : Ev (x ∈ belt)) (hy : Ev (y ∈ belt)) (hr : Ev (0 < r))
    (hrx : r ≲[b] radius h x) (hry : r ≲[b] radius h y)
    (hd : Ev (0 ≤ d)) (hd' : dist x y ≲[b] d) :
    Twin b ((d / r) ^ α) (A / √r) (f x) (f y) := by
  have hm : r ≲[b] pairRad h x y := by
    rcases ev_or.mp (.of_forall (min_choice (radius h x) (radius h y))) with l | r
    · exact hrx.trans (.of_ev_eq (l.mono Eq.symm))
    · exact hry.trans (.of_ev_eq (r.mono Eq.symm))
  refine ⟨(hY.bound hh hx).trans (larger hr (rad hh x) hrx),
    (hY.bound hh hy).trans (larger hr (rad hh y) hry),
    (hY.holder hh hx hy).trans (.mul ?_ (larger hr (pr hh x y) hm))⟩
  exact cost_rpow (by ugrow [hd', hm, hr]) hα (by ugrow [hr, hd])

theorem of_full (hh : Ev (0 < h))
    (hv : ∀ x : Hy (V 4), Ev (x ∈ belt) → ‖f x‖ ≲[b] A / √(radius h x))
    (hd : ∀ x y : Hy (V 4), Ev (x ∈ belt) → Ev (y ∈ belt) →
      ‖f x - f y‖ ≲[b] (dist x y / pairRad h x y) ^ α * (A / √(pairRad h x y))) :
    YCost b α h A f := by
  obtain ⟨P, hp, _, hp'⟩ := b.uniform (fun x => x ∈ belt)
    (fun x => √(radius h x) * ‖f x‖) (fun _ => A)
    (fun x hx => by ugrow [hv x hx, rad hh x])
  obtain ⟨Q, hq, _, hq'⟩ := b.uniform (fun p : V 4 × _ => p.1 ∈ belt ∧ p.2 ∈ belt)
    (fun p => pairRad h p.1 p.2 ^ (0.5 + α) * ‖f p.1 - f p.2‖)
    (fun p => A * dist p.1 p.2 ^ α)
    (fun p hp => (flip (pr hh p.1 p.2) (.of_forall dist_nonneg)).mpr
      (hd _ _ (ev_and.mp hp).1 (ev_and.mp hp).2))
  refine ⟨max P Q * |A|,
    ((b.bound_one).mpr (b.max_ok hp hq)).mul_left (.abs .rfl), ?_⟩
  filter_upwards [hp', hq'] with i hp hq
  refine ⟨fun x hx => (le_abs_self _).trans ((hp x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))), ?_⟩
  intro x hx y hy
  refine (le_abs_self _).trans ((hq (x, y) ⟨hx, hy⟩).trans ?_)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

theorem mk (hh : Ev (0 < h)) (hα : 0 ≤ α)
    (hv : ∀ x : Hy (V 4), Ev (x ∈ belt) → ‖f x‖ ≲[b] A / √(radius h x))
    (hd : ∀ x y : Hy (V 4), Ev (x ∈ belt) → Ev (y ∈ belt) →
      dist x y ≺[.base] pairRad h x y →
      ‖f x - f y‖ ≲[b] (dist x y / pairRad h x y) ^ α * (A / √(pairRad h x y))) :
    YCost b α h A f := by
  apply of_full hh hv
  intro x y hx hy
  by_cases hn : pairRad h x y ≲[.base] dist x y
  · have hp := pr hh x y
    have hd1 : 1 ≲[b] dist x y / pairRad h x y := by ugrow [hp, hn]
    exact (Twin.far
      ((hv x hx).trans (larger hp (rad hh x)
        (.of_le (hp.mono le_of_lt) (.of_forall (min_le_left ..)))))
      ((hv y hy).trans (larger hp (rad hh y)
        (.of_le (hp.mono le_of_lt) (.of_forall (min_le_right ..)))))
      (by simpa using cost_rpow hd1 hα (hp.mono fun h => by positivity))).diff
  · exact hd x y hx hy hn

theorem of_twin (hh : Ev (0 < h)) (hα : 0 ≤ α)
    (hd : ∀ x y : Hy (V 4), Ev (x ∈ belt) → Ev (y ∈ belt) →
      dist x y ≺[.base] pairRad h x y →
      Twin b ((dist x y / pairRad h x y) ^ α) (A / √(pairRad h x y)) (f x) (f y)) :
    YCost b α h A f := by
  refine mk hh hα (fun x hx => ?_) fun x y hx hy h => (hd x y hx hy h).diff
  have hz : dist x x ≺[.base] pairRad h x x := by
    simp only [dist_self]
    ugrow [pr hh x x]
  simpa [pairRad] using (hd x x hx hx hz).left

end YCost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
