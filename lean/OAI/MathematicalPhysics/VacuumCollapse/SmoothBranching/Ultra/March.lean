module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Low-order ODE comparison and continuation

Convenience wrappers in the ultrapower. Here bounds use *standard*
multiplicative losses. No bound on the duration: think of an interval
of length L being rescaled to a unit interval. Our main comparison
result is a continuation theorem along an approximate solution:
if in a halo of that solution the vector field passes a pointwise
test against the guiding velocity, the true trajectory exists on
the whole interval. We can do this even if time derivatives are
uncontrolled. Used in an impulsive limit.

See also `Ultra.Move` (jets) and `Gronwall` (integral techniques,
allowing e.g. a budget on forcing vs standard losses on the linear
term). We use `Billing.Stop` and the `stop_*` lemmas for membership
in our interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March

set_option autoImplicit false

@[expose] public section

open scoped Grow

open Set Filter Topology Billing
open scoped FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` has velocity `v` on the interval. -/
def Route (a b : Hy ℝ) (f v : Hy (ℝ → E)) : Prop :=
  ∀ ⦃t : Hy ℝ⦄, Stop a b t → Ev (HasDerivAt f (v t) t)

variable {a b s t : Hy ℝ} {f v g w : Hy (ℝ → E)}

lemma length_le (hs : Stop a b s) (ht : Stop a b t) : Ev (|t-s| ≤ |b-a|) := by
  filter_upwards [hs, ht] with _ hs ht using abs_sub_le_of_uIcc_subset_uIcc
    (uIcc_subset_uIcc hs ht)

lemma length (ht : Stop a b t) : t-a ≲ b-a :=
  .of_abs_le (length_le stop_left ht)

lemma route_const (x : Hy E) : Route a b (fun _ => x) (fun _ => 0) :=
  fun _ _ => .of_forall (hasDerivAt_const ..)

lemma route_id : Route a b (fun t => t) (fun _ => 1) :=
  fun _ _ => .of_forall (hasDerivAt_id' _)

namespace Route

lemma ev (hf : Route a b f v) :
    Ev (∀ t ∈ uIcc a b, HasDerivAt f (v t) t) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht => hf ht

lemma sub (hf : Route a b f v) (hg : Route a b g w) :
    Route a b (fun t => f t - g t) (fun t => v t - w t) :=
  fun _ ht => ((hf ht).and (hg ht)).mono fun h => h.1.sub h.2

lemma add (hf : Route a b f v) (hg : Route a b g w) :
    Route a b (fun t => f t + g t) (fun t => v t + w t) :=
  fun _ ht => ((hf ht).and (hg ht)).mono fun h => h.1.add h.2

lemma sub_const (hf : Route a b f v) (c : Hy E) :
    Route a b (fun t => f t - c) v :=
  fun _ ht => (hf ht).mono fun h => h.sub_const _

lemma clm (hf : Route a b f v) (L : Hy (E →L[ℝ] F)) :
    Route a b (fun t => L (f t)) (fun t => L (v t)) :=
  fun _ ht => (hf ht).mono fun h => L.hasFDerivAt.comp_hasDerivAt _ h

lemma prodMk {g w : Hy (ℝ → F)} (hf : Route a b f v) (hg : Route a b g w) :
    Route a b (fun t => (f t, g t)) (fun t => (v t, w t)) :=
  fun _ ht => ((hf ht).and (hg ht)).mono fun h => h.1.prodMk h.2

lemma part (hf : Route a b f v) (hs : Stop a b s) (ht : Stop a b t) :
    Route s t f v :=
  fun _ hu => hf (stop_part hs ht hu)

lemma first (hf : Route a b f v) (ht : Stop a b t) : Route a t f v :=
  hf.part stop_left ht

lemma congr_velocity (hf : Route a b f v)
    (he : ∀ t : Hy ℝ, Stop a b t → Ev (v t = w t)) :
    Route a b f w :=
  fun t ht => ((hf ht).and (he t ht)).mono fun h => h.1.congr_deriv h.2

private lemma mean_right {a b : ℝ} {f v : ℝ → ℝ}
    (h : ∀ t ∈ uIcc a b, HasDerivAt f (v t) t) (hab : a < b) :
    ∃ t ∈ uIcc a b, f b - f a = (b-a) * v t := by
  rw [uIcc_of_le hab.le] at h ⊢
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f v hab
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨t, Ioo_subset_Icc_self ht, (by
    rw [he]; field_simp [sub_ne_zero.mpr hab.ne'])⟩

private lemma mean_aux {a b : ℝ} {f v : ℝ → ℝ}
    (h : ∀ t ∈ uIcc a b, HasDerivAt f (v t) t) :
    ∃ t ∈ uIcc a b, f b - f a = (b-a) * v t := by
  rcases lt_trichotomy a b with hl|rfl|hl
  · exact mean_right h hl
  · exact ⟨a, left_mem_uIcc, by simp⟩
  · rw [uIcc_comm] at h ⊢
    obtain ⟨t, ht, e⟩ := mean_right h hl
    exact ⟨t, ht, by linarith⟩

lemma mean {f v : Hy (ℝ → ℝ)} (hf : Route a b f v) :
    ∃ t : Hy ℝ, Stop a b t ∧ Ev (f b - f a = (b-a) * v t) := by
  obtain ⟨t, h⟩ := ev_exists.mp (hf.ev.mono fun h => mean_aux h)
  exact ⟨t, h.left, h.right⟩

private lemma speed_aux {a b : ℝ} {f v : ℝ → E}
    (h : ∀ t ∈ uIcc a b, HasDerivAt f (v t) t) :
    ∃ t ∈ uIcc a b, ‖f b - f a‖ ≤ |b-a| * ‖v t‖ := by
  obtain ⟨L, hl, he⟩ := exists_dual_vector'' ℝ (f b - f a)
  obtain ⟨t, ht, e⟩ := mean_aux fun t ht => L.hasFDerivAt.comp_hasDerivAt _ (h t ht)
  rw [map_sub] at he
  change L (f b) - L (f a) = ‖f b - f a‖ at he
  refine ⟨t, ht, ?_⟩
  rw [← he]
  change L (f b) - L (f a) = _ at e
  rw [e]
  apply (le_abs_self _).trans
  rw [abs_mul, ← Real.norm_eq_abs (L _)]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl)) (abs_nonneg _)

lemma speed_le (hf : Route a b f v) :
    ∃ t : Hy ℝ, Stop a b t ∧ Ev (‖f b - f a‖ ≤ |b-a| * ‖v t‖) := by
  obtain ⟨t, h⟩ := ev_exists.mp (hf.ev.mono fun h => speed_aux h)
  exact ⟨t, h.left, h.right⟩

lemma speed (hf : Route a b f v) :
    ∃ t : Hy ℝ, Stop a b t ∧ ‖f b - f a‖ ≲ |b-a| * ‖v t‖ := by
  obtain ⟨t, ht, e⟩ := hf.speed_le
  exact ⟨t, ht, .of_le (.of_forall (norm_nonneg _)) e⟩

private lemma bound_aux {a b d C D : ℝ} {f v : ℝ → E}
    (h : ∀ t ∈ uIcc a b, HasDerivAt f (v t) t) (hC : 0 < C) (hD : 0 < D)
    (hb : ∀ t ∈ uIcc a b, abs (|b-a| * ‖v t‖) ≤ C * abs (‖f t‖ + |d|))
    (ha : |‖f a‖| ≤ D * |d|) :
    |‖f b‖| ≤ ((D+1)*Real.exp C) * |d| := by
  simp only [abs_norm] at ha ⊢
  by_cases he : b = a
  · subst b
    apply ha.trans
    gcongr
    nlinarith [Real.one_le_exp hC.le]
  have ht : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr he)
  let k := C / |b-a|
  have hk : 0 < k := div_pos hC ht
  have hlo (t) (ht' : t ∈ uIcc a b) : ‖v t‖ ≤ k * ‖f t‖ + k * |d| := by
    rw [← mul_add]
    unfold k
    rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
    have h := hb t ht'
    rwa [abs_of_nonneg (by positivity : 0 ≤ |b-a| * ‖v t‖),
      abs_of_nonneg (by positivity : 0 ≤ ‖f t‖ + |d|)] at h
  apply (norm_le_gronwall (fun t ht => (h t ht).hasDerivWithinAt) ha hlo).trans
  rw [gronwallBound_of_K_ne_0 hk.ne',
    mul_div_cancel_left₀ _ hk.ne']
  dsimp only [k]
  rw [div_mul_cancel₀ C ht.ne']
  linarith [abs_nonneg d]

/-- Endpoint Grönwall with the duration factored in. -/
lemma bound {d : Hy ℝ} (hf : Route a b f v) (ha : ‖f a‖ ≲ d)
    (hb : ∀ t : Hy ℝ, Stop a b t → |b-a| * ‖v t‖ ≲ ‖f t‖ + |d|) :
    ‖f b‖ ≲ d := by
  obtain ⟨D, hD, ha⟩ := ha
  obtain ⟨C, hC, hb⟩ := uniformizeBound (fun t => t ∈ uIcc a b)
    (fun t => |b-a| * ‖v t‖) (fun t => ‖f t‖ + |d|) hb
  refine .of_at ((D+1)*Real.exp C) ?_
  filter_upwards [hf.ev, hb, ha] with _ hf hb ha using bound_aux hf hC hD hb ha

lemma bound_all {d : Hy ℝ} (hf : Route a b f v) (ha : ‖f a‖ ≲ d)
    (hb : ∀ t : Hy ℝ, Stop a b t → |b-a| * ‖v t‖ ≲ ‖f t‖ + |d|)
    (ht : Stop a b t) :
    ‖f t‖ ≲ d :=
  (hf.first ht).bound ha fun u hu =>
    .trans (by ugrow [length ht]) (hb u (stop_of_left ht hu))

end Route

lemma room {x y : Hy ℝ} (h : x ≺ y) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ x ≺ r ∧ r ≺ y := by
  obtain ⟨n, hn, -⟩ := overspill (fun _ => True) (fun _ => .of_forall trivial)
  have hm : 1 ≺ (Nat.cast n + 1) := by
    rintro ⟨C, -, hb⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    obtain ⟨i, hi, hi'⟩ := (hb.and (hn.eventually (eventually_ge_atTop k))).exists
    have : (k : ℝ) ≤ @n i := by exact_mod_cast hi'
    simp only [abs_one, mul_one] at hi
    linarith [le_abs_self ((@n i:ℝ)+1)]
  have hp : Ev (0 < (n:ℝ) + 1) := .of_forall (by intro; positivity)
  refine ⟨Real.sqrt (|x| * |y|) + |y| / ((n:ℝ)+1), ?_, ?_, ?_⟩ <;> ugrow [h, hm, hp]

section Trap

omit [NormedSpace ℝ E] in
/-- Continuation criterion in a compact tube around a curve. -/
lemma trap [ProperSpace E] {a b r : ℝ} {f : ℝ → E}
    {x : E} {P : Evolution E} (hp : P.Good)
    (hf : ContinuousOn f (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, ∀ y, ‖y - f t‖ ≤ r → (t,y) ∈ P.domain)
    (hx : ‖x - f a‖ ≤ r)
    (h : ∀ t ∈ uIcc a b, P.Lives a x t →
      (∀ u ∈ uIcc a t, ‖P.flow a x u - f u‖ ≤ r) →
      ‖P.flow a x t - f t‖ < r) :
    P.Lives a x b ∧ ∀ t ∈ uIcc a b, ‖P.flow a x t - f t‖ ≤ r := by
  have hb (t) (ht : t ∈ uIcc a b) (hl : P.Lives a x t) :
      ‖P.flow a x t - f t‖ ≤ r := by
    by_contra! hj
    obtain ⟨u, hu, he, hr⟩ := first_hit
      ((hp.continuousOn (hp.sol_segment hl)).sub (hf.mono (uIcc_subset_uIcc_left ht))).norm
      (by rw [Pi.sub_apply, P.flow_self]; exact hx) hj.le
    exact (h u (uIcc_subset_uIcc_left ht hu) (hp.uIcc_life hl hu) hr).ne he
  let K := (fun p : ℝ × E => (p.1, f p.1 + p.2)) ''
    (uIcc a b ×ˢ Metric.closedBall (0:E) r)
  have hc : IsCompact K :=
    (isCompact_uIcc.prod (isCompact_closedBall ..)).image_of_continuousOn
      (continuousOn_fst.prodMk ((hf.comp continuousOn_fst (fun _ ht => ht.1)).add continuousOn_snd))
  have life : uIcc a b ⊆ P.life a x := by
    refine hp.subset_life_of_isCompact_graph isPreconnected_uIcc left_mem_uIcc
      (hd _ left_mem_uIcc x hx) hc ?_ ?_
    · rintro _ ⟨⟨t,y⟩, ⟨ht, hy⟩, rfl⟩
      exact hd t ht _ (by simpa using hy)
    · intro t ht hl
      exact ⟨(t, P.flow a x t - f t), ⟨ht, by simpa using hb t ht hl⟩, by simp⟩
  exact ⟨life right_mem_uIcc, fun t ht => hb t ht (life ht)⟩

end Trap

/-- The C¹-locus ODE lives up to b. -/
def Walk (W : Hy (ℝ × E → E)) (a : Hy ℝ) (x : Hy E) (b : Hy ℝ) : Prop :=
  Ev ((odeC W).Lives a x b)

variable {W : Hy (ℝ × E → E)} {x : Hy E}
local notation "P" => odeC W

namespace Walk

variable [CompleteSpace E]

omit [CompleteSpace E] in
lemma ev (h : Walk W a x b) : Ev ((P).Lives a x b) := h

lemma first (h : Walk W a x b) (ht : Stop a b t) : Walk W a x t :=
  (h.ev.and ht).mono fun hg => (odeC_good W).uIcc_life hg.1 hg.2

lemma route (h : Walk W a x b) :
    Route a b ((P).flow a x) (fun t => W (t, (P).flow a x t)) :=
  fun _ ht => (h.first ht).ev.mono fun hg => (odeC_good W).hasDerivAt hg

lemma variation (h : Walk W a x b) (v : Hy E) :
    Route a b (fun t => (P).stateDeriv a x t v)
      (fun t => fderiv ℝ W (t, (P).flow a x t) (0, (P).stateDeriv a x t v)) := by
  intro t ht
  filter_upwards [(h.first ht).ev] with _ hl
  have g := odeC_good W
  exact g.hasDerivAt_stateDeriv_apply' hl (fun _ hu => g.finish (g.uIcc_life hl hu)) _

lemma trans (h : Walk W a x b) (h' : Walk W b ((P).flow a x b) t) :
    Walk W a x t :=
  (h.ev.and h'.ev).mono fun hg => (odeC_good W).lives_trans hg.1 hg.2

end Walk

/-- Continuation along a guide. No time derivatives in the
estimate, just a comparison of velocity in a halo with the guide's.
Duration priced explicitly; no hypothesis of forward direction. -/
theorem Route.follow [ProperSpace E] {d R : Hy ℝ}
    (hf : Route a b f v) (hd : d ≺ R) (hx : ‖x - f a‖ ≲ d)
    (h : ∀ (t : Hy ℝ) (y : Hy E), Stop a b t → ‖y - f t‖ ≺ R →
      Ev (ContDiffAt ℝ 1 W (t,y)) ∧
      |b-a| * ‖W (t,y) - v t‖ ≲ ‖y - f t‖ + |d|) :
    Walk W a x b ∧
    ∀ t : Hy ℝ, Stop a b t → ‖(P).flow a x t - f t‖ ≲ d := by
  obtain ⟨r, hr, dr, hR⟩ := room hd
  have hi : Ev (‖x - f a‖ ≤ r) := by ugrow [hx, hr, dr]
  have inc {t : Hy ℝ} {y : Hy E} (he : Ev (‖y - f t‖ ≤ r)) : ‖y - f t‖ ≺ R := by
    ugrow [he, hR]
  have dom : Ev (∀ t ∈ uIcc a b, ∀ y, ‖y - f t‖ ≤ r → (t,y) ∈ (P).domain) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ev_forall.mpr fun y => ev_imp.mpr fun he => (h t y ht (inc he)).1
  have step (t : Hy ℝ) (ht : Stop a b t) (hw : Walk W a x t)
      (hs : Ev (∀ u ∈ uIcc a t, ‖(P).flow a x u - f u‖ ≤ r)) :
      ‖(P).flow a x t - f t‖ ≲ d := by
    refine (hw.route.sub (hf.first ht)).bound ?_ fun u hu => ?_
    · simpa only [Evolution.flow_self] using hx
    · have e : Ev (‖(P).flow a x u - f u‖ ≤ r) :=
        (hs.and hu).mono fun hi => hi.1 _ hi.2
      ugrow [(h _ _ (stop_of_left ht hu) (inc e)).2, length ht]
  have improve : Ev (∀ t ∈ uIcc a b, (P).Lives a x t →
      (∀ u ∈ uIcc a t, ‖(P).flow a x u - f u‖ ≤ r) → ‖(P).flow a x t - f t‖ < r) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_imp.mpr fun hl =>
      ev_imp.mpr fun hs => by ugrow [step t ht hl hs, dr, hr]
  have cont : Ev ((P).Lives a x b ∧ ∀ t ∈ uIcc a b, ‖(P).flow a x t - f t‖ ≤ r) := by
    filter_upwards [hf.ev, dom, hi, improve] with _ hf dom hi improve
    exact trap (odeC_good W)
      (fun _ ht => (hf _ ht).continuousAt.continuousWithinAt) dom hi improve
  have hw : Walk W a x b := cont.left
  refine ⟨hw, fun t ht => step t ht (hw.first ht) ?_⟩
  filter_upwards [cont.right, ht] with _ hs ht
  exact fun _ hu => hs _ (uIcc_subset_uIcc_left ht hu)

section Segment

abbrev Seg (x y z : Hy E) := Ev (z ∈ segment ℝ x y)

variable {y z : Hy E}

lemma Seg.close (hz : Seg x y z) : ‖z-x‖ ≲ ‖y-x‖ :=
  .of_le (.of_forall (norm_nonneg _)) (hz.mono fun he => norm_sub_le_of_mem_segment he)

lemma seg_line (ht : Stop 0 1 t) : Seg x y (AffineMap.lineMap x y t) := by
  filter_upwards [ht] with _ ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [segment_eq_image_lineMap]
  exact mem_image_of_mem _ ht

lemma route_line {G : Hy (E → F)}
    (h : ∀ z : Hy E, Seg x y z → Ev (DifferentiableAt ℝ G z)) :
    Route 0 1 (fun t => G (AffineMap.lineMap x y t))
      (fun t => fderiv ℝ G (AffineMap.lineMap x y t) (y-x)) :=
  fun _ ht => (h _ (seg_line ht)).mono fun hd =>
    hd.hasFDerivAt.comp_hasDerivAt _ AffineMap.hasDerivAt_lineMap

lemma segment_mean {G : Hy (E → ℝ)}
    (h : ∀ z : Hy E, Seg x y z → Ev (DifferentiableAt ℝ G z)) :
    ∃ z : Hy E, Seg x y z ∧ Ev (G y - G x = fderiv ℝ G z (y-x)) := by
  obtain ⟨t, ht, e⟩ := (route_line h).mean
  exact ⟨_, seg_line ht, by simpa using e⟩

lemma segment_speed {G : Hy (E → F)}
    (h : ∀ z : Hy E, Seg x y z → Ev (DifferentiableAt ℝ G z)) :
    ∃ z : Hy E, Seg x y z ∧ ‖G y - G x‖ ≲ ‖fderiv ℝ G z (y-x)‖ := by
  obtain ⟨t, ht, e⟩ := (route_line h).speed
  exact ⟨_, seg_line ht, by simpa using e⟩

lemma segment_bound {G : Hy (E → F)}
    (h : ∀ z : Hy E, Seg x y z → Ev (DifferentiableAt ℝ G z)) :
    ∃ z : Hy E, Seg x y z ∧ ‖G y - G x‖ ≲ ‖fderiv ℝ G z‖ * ‖y-x‖ := by
  obtain ⟨z, hz, e⟩ := segment_speed h
  exact ⟨z, hz, e.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((fderiv ℝ G z).le_opNorm _)))⟩

end Segment

omit [NormedSpace ℝ E] in
lemma triangle (x y z : Hy E) : ‖x-z‖ ≲ ‖x-y‖ + ‖y-z‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))

/-- Version with a bound on state derivatives of the field. -/
theorem Route.follow_deriv [ProperSpace E] {d R : Hy ℝ}
    (hf : Route a b f v) (hd : d ≺ R) (hx : ‖x - f a‖ ≲ d)
    (defect : ∀ t : Hy ℝ, Stop a b t → |b-a| * ‖W (t,f t) - v t‖ ≲ d)
    (h : ∀ (t : Hy ℝ) (y : Hy E), Stop a b t → ‖y - f t‖ ≺ R →
      Ev (ContDiffAt ℝ 1 W (t,y)) ∧
      |b-a| * ‖fderiv ℝ (fun z => W (t,z)) y‖ ≲ 1) :
    Walk W a x b ∧
    ∀ t : Hy ℝ, Stop a b t → ‖(P).flow a x t - f t‖ ≲ d := by
  refine hf.follow hd hx fun t y ht hy => ⟨(h t y ht hy).1, ?_⟩
  have aux (z : Hy E) (hz : Seg (f t) y z) := h t z ht (by ugrow [hy, hz.close])
  obtain ⟨z, hz, e⟩ := segment_bound (G := fun z => W (t,z)) (x := f t) (y := y)
    (fun u hu => (aux u hu).1.mono fun c =>
      c.differentiableAt_one.comp (f := fun z => (t,z)) _ ((differentiableAt_const _).prodMk differentiableAt_id))
  ugrow [triangle (W (t,y)) (W (t,f t)) (v t), defect t ht, e, (aux z hz).2]

lemma short_walk [ProperSpace E] (hlen : b-a ≺ 1)
    (h : ∀ (t : Hy ℝ) (y : Hy E), Stop a b t → ‖y - x‖ ≺ 1 →
      Ev (ContDiffAt ℝ 1 W (t,y)) ∧ ‖W (t,y)‖ ≲ 1) :
    Walk W a x b ∧
    ∀ t : Hy ℝ, Stop a b t → ‖(P).flow a x t - x‖ ≲ b-a := by
  refine (route_const x).follow hlen ?_ fun t y ht hy => ⟨(h t y ht hy).1, ?_⟩
  · simp; exact .zero
  · simp only [sub_zero]
    ugrow [(h t y ht hy).2]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March
