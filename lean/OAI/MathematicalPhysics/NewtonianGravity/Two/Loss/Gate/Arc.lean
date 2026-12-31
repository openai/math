module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Domain
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.State
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Cone

/-!
# Using the endpoint cone test

In the exceptional case the sum of the delays is strictly positive and e > 0.
Thus as we perturb, the difference of forward and backward signed jumps is
a strictly positive multiple of q.

* On negative energies this prevents simultaneous parabolicity near the
  exceptional launch. We get compactness of doubles.
* At positive energy near this launch, if the outgoing jump is
  nearly zero (compared to q) or negative, we have incoming hyperbolic
  success. More precisely, for some b > 0, if q ≥ 0 then all that is needed
  is that the outgoing jump be < 3 b q. This gives access to a loss test;
  see rectangle construction below.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Hol Filter Set
open scoped Topology

variable {m : Wedge} {D M : Wall} {e d d' : ℝ}

/-- Difference of jumps in forward and backward time. -/
private theorem difference (hm : m.Pos) (he : 0 < e) (hd : 0 < d + d') :
    ∃ c : ℝ, 0 < c ∧ ∀ x,
      jump m e d x - jump m (-e) d' (reverse x) = c * x.1 := by
  refine ⟨e * slope m (d + d'),
    mul_pos he (div_pos (mul_pos (by norm_num) hd) (b_pos hm)), fun x => ?_⟩
  simp only [jump, reverse, slope]
  ring

private theorem rev_tendsto (e : ℝ) : Tendsto reverse (𝓝 (0, e)) (𝓝 (0, -e)) :=
  smooth_reverse.continuous.continuousAt

theorem launch_speed_continuous (hm : m.Pos) (T : TailSpec)
    {x : Plane} (hyp : m.Hyper D (m.launch M x.1 x.2)) :
    ContinuousAt (fun y : Plane => m.speed D 1 (m.launch M y.1 y.2)) x :=
  (T.continuous_speed (hm.valid_launch ..) hyp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_launch m M).continuousAt, .of_forall fun _ => hm.valid_launch ..⟩)

theorem incoming (hm : m.Pos) (T : TailSpec) (C : ConeLaw m D M)
    (ha : m.GateArc D M e d) :
    ∃ b : ℝ, 0 < b ∧ ∀ K, ∀ᶠ x in 𝓝 (0, e),
      0 ≤ x.1 → jump m e d x < 3 * b * x.1 →
        Fast m D K (m.launch M x.1 (-x.2)) := by
  by_cases h : m.Exceptional
  · obtain ⟨he, d', happ, hd⟩ := ha.exceptional h
    obtain ⟨c, hc, hdiff⟩ := difference hm he hd
    have hb : 0 < c / 4 := by est [hc]
    refine ⟨_, hb, fun K => ?_⟩
    obtain ⟨t, -, ht⟩ := C (neg_ne_zero.mpr ha.ne) happ hb K 0
    filter_upwards [(rev_tendsto e).eventually ht] with x hx hq hj
    refine (hx.left ?_).2
    rw [show (reverse x).1 = x.1 from rfl, abs_of_nonneg hq]
    est [hdiff x, hj]
  · refine ⟨1, one_pos, fun K => ?_⟩
    have hyp : m.Hyper D (m.launch M 0 (-e)) := ha.ordinary h
    have hlt := (continuousAt_const (y := K)).mul continuousAt_fst.abs
      |>.eventually_lt ((launch_speed_continuous (x := (0, -e)) hm T hyp).pow 2)
        (by simpa using sq_pos_of_pos hyp.pos)
    filter_upwards [(rev_tendsto e).eventually hlt,
      (rev_tendsto e).eventually ((isOpen_launchHyper hm T).eventually_mem hyp)]
      with x hlt hyp _ _
    exact ⟨hyp, hlt⟩

private def bothSet (m : Wedge) (D M : Wall) : Set Plane :=
  {x | x.1 ≤ 0 ∧ m.Gate D M x.1 x.2} ∩
  {x | ¬ m.Hyper D (m.launch M x.1 x.2) ∧ ¬ m.Hyper D (m.launch M x.1 (-x.2))}

private theorem both_rev {x} (h : x ∈ bothSet m D M) : reverse x ∈ bothSet m D M :=
  ⟨⟨h.1.1, h.1.2.neg⟩, h.2.2, by simpa only [reverse, neg_neg] using h.2.1⟩

variable (hm : m.Pos) (T : TailSpec) (G : GateSpec) (C : ConeLaw m D M)
include hm G C

private theorem jump_bound (he : e ≠ 0) (hg : m.HalfGate D M 0 e)
    (happ : m.Approach D (m.launch M 0 e) d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0, e), x ∈ bothSet m D M → |jump m e d x| ≤ ε * |x.1| := by
  obtain ⟨s, hs, hd⟩ := hg
  obtain ⟨t, ht, hc⟩ := C he happ hε 0 s
  filter_upwards [hc, G.local_test hm hs hd ht] with x hc eq hx
  exact abs_le.mpr ⟨le_of_not_gt fun h => hx.2.1 (hc.left h).2.hyper,
    le_of_not_gt fun h => hc.right h (eq.mp hx.1.2.forward).clear⟩

include T

private theorem compact_shape (ha : m.GateArc D M e d) :
    IsCompact {x | x ∈ bothSet m D M ∧ x.1 < 0} := by
  have kb : IsCompact (bothSet m D M) :=
    (G.compact hm D M).inter_right
      ((isOpen_launchHyper hm T).isClosed_compl.inter
        ((isOpen_launchHyper hm T).isClosed_compl.preimage smooth_reverse.continuous))
  refine kb.of_isClosed_subset (isClosed_of_closure_subset ?_) fun _ h => h.1
  rintro ⟨q, v⟩ hx
  have hb : (q, v) ∈ bothSet m D M := closure_minimal (fun _ h => h.1) kb.isClosed hx
  refine ⟨hb, lt_of_le_of_ne hb.1.1 ?_⟩
  change q ≠ 0
  rintro rfl
  obtain ⟨exc, cases⟩ := ha.classify hb.1.2 hb.2.1 hb.2.2
  obtain ⟨he, d', happ, hd⟩ := ha.exceptional exc
  obtain ⟨c, hc, hdiff⟩ := difference hm he hd
  have hg := ha.gate (show |e| ≤ |e| from le_rfl)
  have no : ∀ᶠ x in 𝓝 (0, e), x ∈ bothSet m D M → ¬ x.1 < 0 := by
    have hc' : 0 < c / 3 := by est [hc]
    filter_upwards [jump_bound hm G C ha.ne hg.forward ha.endpoint hc',
      (rev_tendsto e).eventually
        (jump_bound hm G C (neg_ne_zero.mpr ha.ne) hg.backward happ hc')]
      with x h₁ h₂ hx hq
    specialize h₁ hx
    specialize h₂ (both_rev hx)
    rw [show (reverse x).1 = x.1 from rfl] at h₂
    est [hdiff x, hc, hq, h₁, h₂]
  apply mem_closure_iff_frequently.mp hx
  rcases cases with rfl | rfl
  · exact no.mono fun _ h hx => h hx.1 hx.2
  · have ht := rev_tendsto (-e)
    rw [neg_neg] at ht
    exact (ht.eventually no).mono fun _ h hx => h (both_rev hx.1) hx.2

theorem compact_doubles (ha : m.GateArc D M e d) {h : ℝ} (hh : h < 0) :
    IsCompact (doubles m D M h) := by
  have aux (p : Plane) (hp : 0 < p.1) :
      p ∈ doubles m D M h ↔ shape m h p ∈ bothSet m D M ∧ (shape m h p).1 < 0 := by
    constructor
    · rintro ⟨⟨hf, hf'⟩, hb, hb'⟩
      have neg : (shape m h p).1 < 0 :=
        mul_neg_of_neg_of_pos hh (sq_pos_of_pos (rad_pos hm hp))
      exact ⟨⟨⟨neg.le, hf.2, hb.2⟩, fun hyp => hf' ⟨hp, hyp⟩, fun hyp => hb' ⟨hp, hyp⟩⟩, neg⟩
    · rintro ⟨⟨⟨-, hg⟩, hf, hb⟩, -⟩
      exact ⟨⟨⟨hp, hg.forward⟩, fun hyp => hf hyp.hyper⟩,
        ⟨hp, hg.backward⟩, fun hyp => hb hyp.hyper⟩
  refine Eq.mp (congrArg IsCompact ?_) ((compact_shape hm T G C ha).image (continuous_launchOf m h))
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hp : 0 < (launchOf m h x).1 :=
      mul_pos (b_pos hm) (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg hx.2 hh))
    rwa [aux _ hp, shape_launchOf hm hh hx.2.le]
  · intro p hp
    exact ⟨_, (aux p hp.1.1.1).mp hp, launchOf_shape hm hh.ne hp.1.1.1⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Hol Set Filter
open scoped Topology unitInterval

private abbrev Box := ℝ × Plane

variable {m : Wedge} {D M : Wall} {e d : ℝ} {A : Atlas}

private def wsq (m : Wedge) (D M : Wall) (p : Plane) : ℝ :=
  m.speed D (rad m p) (start m M (1 / 2) p) ^ 2

section
variable (hm : m.Pos) (T : TailSpec) (G : GateSpec) (ha : m.GateArc D M e d)
include hm

private theorem wsq_lt {p q : Plane} (hk : 0 < D.split.k m)
    (hp : Hyper m D M (1 / 2) p) (hlt : wsq m D M p < wsq m D M q) :
    action m D M (1 / 2) q < action m D M (1 / 2) p := by
  have hr := rad_pos hm hp.pos
  have pos := (m.lt_speed_sq_iff _ _ hr).mpr hp.hyper.sq
  rw [q_start, mul_div_cancel_right₀ _ (sq_pos_of_pos hr).ne'] at pos
  exact div_lt_div_of_pos_left hk (Real.sqrt_pos.mpr (sub_pos.mpr pos))
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr pos.le) (sub_lt_sub_right hlt _))

include T

private theorem wsq_cont {p : Plane} (hp : Hyper m D M (1 / 2) p) :
    ContinuousAt (wsq m D M) p := by
  unfold wsq
  simp_rw [Wedge.speed_eq m D (rad m _)]
  exact (((launch_speed_continuous hm T hp.hyper).comp
    ((continuous_shape m _).continuousAt)).div
      (smooth_rad m).continuous.continuousAt (rad_pos hm hp.pos).ne').pow 2

omit hm T in
private theorem tube {X : Type} [TopologicalSpace X] {s : Set X} {P : ℝ × X → Prop}
    (hs : IsCompact s) (h : ∀ x ∈ s, ∀ᶠ p in 𝓝 (0, x), P p) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ s, P (r, x) :=
  hs.eventually_forall_of_forall_eventually h

omit hm T in
private theorem follow {X : Type} [TopologicalSpace X] {s : Set X} {f : X → Box}
    (hs : IsPreconnected s) (hf : Continuous f) (hd : ∀ x ∈ s, f x ∈ A.dom)
    {p : Box} {x : X} (hx : x ∈ s) (hx' : f x ∈ connectedComponentIn A.dom p)
    {y : X} (hy : y ∈ s) :
    f y ∈ connectedComponentIn A.dom p := by
  rw [connectedComponentIn_eq hx']
  exact (hs.image f hf.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hx)
    (image_subset_iff.mpr fun _ => hd _) (mem_image_of_mem _ hy)

include G ha

private theorem seed {h : ℝ} (hh : h < 0) (hd : A.dom = domain m D M) :
    ∃ r ∈ safe m D M h, ∀ p : Plane, 0 < p.1 → |p.2| < |e| →
      (0, p) ∈ connectedComponentIn A.dom (h, r, 0) := by
  have hz : |(0 : ℝ)| < |e| := by rw [abs_zero]; exact abs_pos.mpr ha.ne
  have hl := half_eventually hm T G (ha.gate hz.le).forward (ha.hyper hz)
  have hu := (isOpen_launchHyper hm T).eventually_mem (show (0, 0) ∈ _ from ha.hyper hz)
  have ev (g : ℝ) : ∀ᶠ x in 𝓝 (0, g), 0 < x.1 → x.1 ∈ safe m D M x.2 := by
    have ht : Tendsto (fun x => shape m x.2 (x.1, 0)) (𝓝 (0, g)) (𝓝 (0, 0)) := by
      rw [← show shape m g (0, 0) = (0, 0) by simp [shape, rad]]
      exact ((smooth_shape m).continuous.comp
        (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))).continuousAt
    exact (ht.eventually (hl.and hu)).mono fun _ e hp => ⟨⟨hp, e.1⟩, hp, e.2⟩
  obtain ⟨r, hr, (rp : 0 < r)⟩ := ((tube (s := Icc h 0) isCompact_Icc
    (fun g _ => ev g)).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  have d g (hg : g ∈ Icc h 0) : (g, r, 0) ∈ A.dom :=
    hd.symm ▸ domain_of_safe (hr g hg rp)
  have lc := left_mem_Icc.mpr hh.le
  have reach := follow (f := fun g => (g, r, 0)) isPreconnected_Icc
    (continuous_id.prodMk continuous_const) d lc (mem_connectedComponentIn (d _ lc))
    (right_mem_Icc.mpr hh.le)
  refine ⟨r, hr h lc rp, fun p hp hab => ?_⟩
  refine follow (s := Ioi 0 ×ˢ Ioo (-|e|) |e|) (f := fun p => (0, p))
    (isPreconnected_Ioi.prod isPreconnected_Ioo) (continuous_const.prodMk continuous_id)
    ?_ (x := (r, 0)) ⟨rp, abs_lt.mp hz⟩ reach ⟨hp, abs_lt.mp hab⟩
  intro p hp
  have lab := abs_lt.mpr hp.2
  rw [hd]
  refine ⟨⟨hp.1, ?_⟩, hp.1, ?_⟩
  · simpa only [start, reverse, zero_mul] using ha.hyper (show |-p.2| < |e| by rwa [abs_neg])
  · simpa only [start, zero_mul] using ha.hyper lab

end

private structure Row (m : Wedge) (D M : Wall) (A : Atlas) (z : Box)
    (t K : ℝ) (f : I → Plane) : Prop where
  hyp (x) : Hyper m D M (1 / 2) (reverse (f x))
  cutoff (x) : ¬ m.Contact D.other (m.flow (start m M (1 / 2) (f x)) t)
  speed (x) : K < wsq m D M (reverse (f x))
  left : (1 / 2, f 0) ∈ connectedComponentIn A.dom z ∧ m.Direct D (start m M (1 / 2) (f 0)) t
  right : ¬ m.Clear D (start m M (1 / 2) (f 1)) t

private theorem fast_wsq (hm : m.Pos) {K : ℝ} {p : Plane} (hp : 0 < p.1)
    (hf : Fast m D (2 * K) (start m M (1 / 2) p)) : K < wsq m D M p := by
  have hr := sq_pos_of_pos (rad_pos hm hp)
  rw [wsq, m.speed_eq, div_pow, lt_div_iff₀ hr]
  refine lt_of_eq_of_lt ?_ hf.gt
  rw [q_start, abs_of_pos (by est [hr])]
  ring

/-- Rows with uniformly high speed. The launch `p (ρ,h,x)` below uses
horizontal parameter x in [0,1]. With h = 1/2 the jump ranges
from -2 b q to 2 b q, so `SplitAt` (with ε = b) gives the appropriate
effect on the left and right; meanwhile `incoming` gives incoming
success with speed bound throughout.

Also, at x = 0 with h varying down to zero, outgoing success still holds
by splitting, and so does incoming success. -/
private theorem rows (hm : m.Pos) (T : TailSpec) (C : ConeLaw m D M)
    (ha : m.GateArc D M e d) (hd : A.dom = domain m D M)
    {z : Box} (reach : ∀ p : Plane, 0 < p.1 → |p.2| < |e| →
      (0, p) ∈ connectedComponentIn A.dom z) :
    ∃ (t : ℝ) (f : ℝ × I → Plane), Continuous f ∧
      ∀ K, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Row m D M A z t K (fun x => f (ρ, x)) := by
  obtain ⟨b, hb, inc⟩ := incoming hm T C ha
  obtain ⟨t, -, out⟩ := C ha.ne ha.endpoint hb 0 0
  let p (w : ℝ × ℝ × I) : Plane := (2 * m.bStar * w.1,
    e - slope m d * (w.2.1 * w.1 ^ 2) + b * w.1 ^ 2 * (2 * (w.2.2 : ℝ) - 1) / e)
  have cp : Continuous p := by unfold p; fun_prop
  refine ⟨t, fun r => p (r.1, 1 / 2, r.2),
    cp.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)), fun K => ?_⟩
  let S := Icc (0 : ℝ) (1 / 2)
  have ht (a) : Tendsto (fun w => shape m w.2.1 (p w)) (𝓝 (0, a)) (𝓝 (0, e)) := by
    rw [← show shape m a.1 (p (0, a)) = (0, e) by simp [shape, rad, p]]
    exact ((smooth_shape m).continuous.comp
      (continuous_snd.fst.prodMk cp)).continuousAt
  have ev := tube (s := S ×ˢ univ) (isCompact_Icc.prod isCompact_univ)
    fun a _ => (ht a).eventually (out.and (inc (2 * K)))
  have small : ∀ᶠ ρ in 𝓝 (0 : ℝ), b * ρ ^ 2 < e ^ 2 :=
    ((continuousAt_const.mul (continuousAt_id.pow 2))).eventually (gt_mem_nhds
      (show b * 0 ^ 2 < e ^ 2 by simpa using sq_pos_of_ne_zero ha.ne))
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [ev, small] with ρ test sm (hp : 0 < ρ)
  let w (h : ℝ) (x : I) := shape m h (p (ρ, h, x))
  have pos h x : 0 < (p (ρ, h, x)).1 := mul_pos (b_pos hm) hp
  have fst h x : (w h x).1 = h * ρ ^ 2 :=
    congrArg (fun r => h * r ^ 2) (mul_div_cancel_left₀ ρ (b_pos hm).ne')
  have jp h x : jump m e d (w h x) = b * ρ ^ 2 * (2 * (x : ℝ) - 1) := by
    rw [jump, fst]
    dsimp [w, shape, p]
    linear_combination mul_div_cancel₀ (b * ρ ^ 2 * (2 * (x : ℝ) - 1)) ha.ne
  have lo : (0 : ℝ) ∈ S := left_mem_Icc.mpr (by norm_num)
  have hi : (1 / 2 : ℝ) ∈ S := right_mem_Icc.mpr (by norm_num)
  have fast (h) (hh : h ∈ S) (x : I) (hx : h = 1 / 2 ∨ x = 0) :
      Fast m D (2 * K) (start m M h (reverse (p (ρ, h, x)))) := by
    apply (test (h, x) ⟨hh, trivial⟩).2
    · change 0 ≤ (w h x).1
      rw [fst]; exact mul_nonneg hh.1 (sq_nonneg _)
    · change jump m e d (w h x) < 3 * b * (w h x).1
      rw [jp, fst]
      rcases hx with rfl | rfl
      · est [hb, hp, x.2.2]
      · rw [show ((0 : I) : ℝ) = 0 from rfl]
        est [hb, hp, hh.1]
  have split h (hh : h ∈ S) x : SplitAt m D M e d b 0 t (w h x) :=
    (test (h, x) ⟨hh, trivial⟩).1
  have left h (hh : h ∈ S) := (split h hh 0).left (by
    rw [jp, fst, show ((0 : I) : ℝ) = 0 from rfl]
    est [hb, hp, hh.1, hh.2])
  refine ⟨fun x => ⟨pos _ x, (fast _ hi x (.inl rfl)).hyper⟩,
    fun x => (split _ hi x).cutoff, fun x => fast_wsq hm (pos _ x) (fast _ hi x (.inl rfl)),
    ⟨?_, (left _ hi).1⟩, (split _ hi 1).right ?_⟩
  · refine follow (f := fun h => (h, p (ρ, h, 0))) isPreconnected_Icc
      (continuous_id.prodMk (cp.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
      ?_ lo (reach _ (pos _ _) ?_) hi
    · intro h hh
      rw [hd]
      exact ⟨⟨pos _ _, (fast h hh 0 (.inr rfl)).hyper⟩, pos _ _, (left h hh).2.hyper⟩
    · simp only [p, zero_mul, mul_zero, sub_zero, show ((0 : I) : ℝ) = 0 from rfl,
        zero_sub, mul_neg_one]
      est [sm, hb, hp]
  · rw [jp, fst, show ((1 : I) : ℝ) = 1 from rfl]
    est [hb, hp]

theorem rectangle (hm : m.Pos) (hk : 0 < D.split.k m)
    (T : TailSpec) (G : GateSpec) (C : ConeLaw m D M)
    (ha : m.GateArc D M e d) (hd : A.dom = domain m D M) {h : ℝ} (hh : h < 0) :
    ∃ r ∈ safe m D M h, ∃ t f, Crossing m D M A h (r, 0) t f := by
  obtain ⟨r, hr, reach⟩ := seed hm T G ha hh hd
  obtain ⟨t, f, cf, rows⟩ := rows hm T C ha hd reach
  obtain ⟨b, (hb : 0 < b), sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (rows 0)
  have row {ρ} (hρ : ρ ∈ Ioc 0 b) : Row m D M A (h, r, 0) t 0 (fun x => f (ρ, x)) :=
    sub hρ
  have hyp := (row ⟨hb, le_rfl⟩).hyp
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image
    (f := fun x => wsq m D M (reverse (f (b, x)))) fun x _ =>
      ((wsq_cont hm T (hyp x)).comp
        (f := fun x => reverse (f (b, x))) ((smooth_reverse.continuous.comp
          (cf.comp (continuous_const.prodMk continuous_id))).continuousAt)).continuousWithinAt
  obtain ⟨a, ra, ha⟩ := ((rows K).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hb))).exists
  let ρ (y : I) := a + (b - a) * y
  have ry (y) := row (show ρ y ∈ Ioc 0 b by
    unfold ρ; constructor <;> est [ha.1, ha.2, y.2.1, y.2.2])
  refine ⟨r, hr, t, (fun u => f (ρ u.2, u.1)), ?_, fun u => (ry u.2).hyp u.1,
    fun u => (ry u.2).cutoff u.1, ?_, fun y => (ry y).left, fun y => (ry y).right⟩
  · unfold ρ; fun_prop
  · intro x y
    dsimp only
    rw [show ρ 0 = a by simp [ρ], show ρ 1 = b by simp [ρ]]
    exact wsq_lt hm hk (hyp y)
      (lt_of_le_of_lt (hK ⟨y, trivial, rfl⟩) (ra.speed x))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

/-!
# Gate arc: cone argument applied to both energies
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Hol

theorem arc (E : Euler.Spec) {m : Wedge} {D M : Wall} {e d : ℝ}
    (hm : m.Ordered) (ha : m.GateArc D M e d) {h : ℝ} (hh : h < 0)
    {A : Atlas} (hd : A.dom = domain m D M) :
    IsCompact (doubles m D M h) ∧
    ∃ r ∈ safe m D M h, ∃ t f, Crossing m D M A h (r, 0) t f := by
  have c : ConeLaw m D M := cone_law E.ejection E.collinear.tail hm.pos D M
  exact ⟨compact_doubles hm.pos E.collinear.tail E.collinear.gates c ha hh,
    rectangle hm.pos (D.split.k_pos hm.pos) E.collinear.tail E.collinear.gates c ha hd hh⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
