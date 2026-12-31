module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.SafetyArmor
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor.SafetyTransit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor

/-!
# Deployment of safety

Tune the two corner estimates using local control from the guard. Prove guard
persistence and the Armor contract, thus concluding the safety construction
(Xk and Md6).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching
open _root_.Set _root_.Filter Cal SmoothBranching.Bichar SmoothBranching.Geometry SmoothBranching.Ultra
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-! ### Working at a scale -/

section
variable {E F : Type}

def Gap [PseudoMetricSpace E] (d : Hy ℝ) (x y : Hy E) : Prop :=
  dist x y ≲ d

namespace Gap

section Metric
variable [PseudoMetricSpace E] [PseudoMetricSpace F]
variable {d : Hy ℝ} {x y z : Hy E}

lemma bound (h : Gap d x y) : dist x y ≲ d := h

lemma mono {e : Hy ℝ} (h : Gap d x y) (h' : d ≲ e) : Gap e x y := h.bound.trans h'

lemma le (h : Ev (dist x y ≤ d)) : Gap d x y :=
  Bound.of_le (.of_forall dist_nonneg) h

lemma symm (h : Gap d x y) : Gap d y x := by
  apply (le _).mono h.bound
  exact .of_forall (dist_comm ..).le

lemma trans (h : Gap d x y) (k : Gap d y z) : Gap d x z :=
  (le (.of_forall (dist_triangle ..))).mono (h.bound.add k.bound)

lemma eq (h : Ev (x = y)) : Gap d x y :=
  (le (filter_all _ => show dist x y ≤ 0 from by rw [¡h, dist_self])).mono Bound.zero

lemma refl : Gap d x x := eq (.of_forall rfl)

lemma near {a} (h : Gap d x y) (hd : d ≺ 1) (hx : Near (𝓝 a) x) : Near (𝓝 a) y :=
  hx.trans_dist (near_zero_iff.mpr (h.bound.trans_strict hd))

lemma pair {v w : Hy F} (h : Gap d x y) (k : Gap d v w) : Gap d (x, v) (y, w) := by
  refine (le (.of_forall ?_)).mono (h.bound.add k.bound)
  intro
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

variable {u v : Hy (E × F)}

lemma fst (h : Gap d u v) : Gap d u.1 v.1 := by
  refine (le (.of_forall ?_)).mono h.bound
  exact le_max_left ..

lemma snd (h : Gap d u v) : Gap d u.2 v.2 := by
  refine (le (.of_forall ?_)).mono h.bound
  exact le_max_right ..

end Metric

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : Hy ℝ} {x y : Hy E}

lemma map {a} {f : E → F} (h : Gap d x y) (hd : d ≺ 1)
    (hx : Near (𝓝 a) x) (hf : ContDiffAt ℝ 1 f a) : Gap d (f x) (f y) := by
  obtain ⟨K, t, ht, hk⟩ := hf.exists_lipschitzOnWith
  refine (le ?_).mono (h.bound.const_mul (K:ℝ))
  exact filter_all _ => hk.dist_le_mul _ ¡(hx.mem ht) _ ¡((h.near hd hx).mem ht)

lemma map₂ {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {u v : Hy F} {a b} (h : Gap d x y) (k : Gap d u v) (hd : d ≺ 1)
    (hx : Near (𝓝 a) x) (hu : Near (𝓝 b) u) (f : E → F → L)
    (hf : ContDiffAt ℝ 1 (fun p => f p.1 p.2) (a, b)) : Gap d (f x u) (f y v) :=
  (h.pair k).map hd (hx.prodMk hu) hf

lemma along {z : Hy E} (h : Gap d x y) (hz : Ev (z ∈ segment ℝ x y)) : Gap d x z := by
  refine (le ?_).mono h.bound
  filter_upwards [hz] with i hi
  rw [dist_comm x z, dist_comm x y]
  exact (convex_closedBall x (dist y x)).segment_subset
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) hi

end Gap
end

/-! ### Compact tests in reference geometry -/

variable {φ : Farm}

lemma near_unit {p : Hy (V 3)} (hp : Ev (rad p = 1)) :
    ∃ p₀, rad p₀ = 1 ∧ Near (𝓝 p₀) p := by
  exact (isCompact_rad_eq 1).exists_near hp

lemma near_event {P r : ℝ} {z : Hy (V 4)} (ht : Ev (z 0 ∈ Icc 0 P))
    (hz : Ev (height z ≤ r)) : ∃ z₀, height z₀ ≤ r ∧ Near (𝓝 z₀) z := by
  have hm : Ev (z ∈ tube 0 r (Icc 0 P)) := filter_all _ => ⟨¡ht, mem_shell.mpr ¡hz⟩
  obtain ⟨z₀, h, h'⟩ := (compact_tube isCompact_Icc _).exists_near hm
  exact ⟨z₀, mem_shell.mp h.2, h'⟩

lemma near_phase {a : Hy Spot} {a₀} (ha : Near (𝓝 a₀) a) :
    Near (𝓝 (phase a₀)) (phase a) :=
  (ha.fst.map_nhds continuous_sp.continuousAt).prodMk ha.snd

lemma near_age {a : Hy Spot} {t : Hy ℝ} {a₀ t₀}
    (ha : Near (𝓝 a₀) a) (ht : Near (𝓝 t₀) t) :
    Near (𝓝 |t₀ - a₀.1 0|) |t - a.1 0| :=
  (ht.sub (ha.fst.apply 0)).norm

lemma compact_test {s : Shell} (hc : Chamber φ s) {P r : ℝ} (hr : r < Sector.R)
    {a : Hy Spot} {t : Hy ℝ}
    (h : Ev (Track s.fi r a t)) (ha : Ev (a.1 0 ∈ Icc 0 P)) :
    ∃ a₀ t₀, Near (𝓝 a₀) a ∧ Near (𝓝 t₀) t ∧ Track s.fi r a₀ t₀ := by
  obtain ⟨z, -, hz⟩ := near_event ha (filter_all _ => (¡h).start)
  obtain ⟨p, hu, hp⟩ := near_unit (filter_all _ => (¡h).unit)
  let I := Icc (-1) (P + 1)
  have hai : Ev (a.1 0 ∈ I) :=
    ha.mono fun hi => Icc_subset_Icc (by norm_num) (by linarith only) hi
  have hti : Ev (t ∈ I) := by
    filter_upwards [ha, h] with i hi k
    have q := abs_le.mp k.age
    exact ⟨by linarith only [hi.1, q.1], by linarith only [hi.2, q.2]⟩
  obtain ⟨t₀, -, ht⟩ := isCompact_Icc.exists_near hti
  let a₀ := (z, p)
  have hn : Near (𝓝 a₀) a := hz.prodMk hp
  refine ⟨a₀, t₀, hn, ht, hu, (near_age hn ht).le (.const _) (h.mono fun k => k.age), ?_⟩
  have hl : Lite uf (fun _ => s.fi) s.fi {z | height z < Sector.R} :=
    lite_self (isOpen_lt continuous_height continuous_const)
      (fun _ hi => hc.regular (le_of_lt hi))
  have he : Ev (Through s.fi (tube 0 r I) (a.1 0) (phase a) t) := by
    filter_upwards [hai, hti, h] with i hi hj k
    exact ⟨k.through.lives, fun u hm => ⟨uIcc_subset_Icc hi hj hm, k.through.mem u hm⟩⟩
  refine (hl.through_compact (compact_tube isCompact_Icc r) ?_
    (hn.fst.apply 0).tendsto (near_phase hn).tendsto ht.tendsto (ne_unit hu)
    (Eventually.frequently he)).mono (fun _ hi => hi.2)
  exact fun _ hi => hi.2.2.trans_lt hr

lemma smooth_fly {g : Met} {a : Spot} {t} (h : Lives g (a.1 0) (phase a) t) :
    ContDiffAt ℝ 1 (fun v => fly g v.1 v.2) (a, t) := by
  have hin : ContDiffAt ℝ 1 (fun v => (v.1.1 0, phase v.1, v.2)) (a, t) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp _ contDiffAt_fst.fst).prodMk
      ((contDiffAt_fst.fst.sp.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)
  have hp := h.p_cd1.comp (a, t) (f := fun v => (v.1.1 0, phase v.1, v.2)) hin
  dsimp only [Function.comp_def, inputs] at hp
  exact (contDiffAt_snd.tx hp.fst).prodMk hp.snd

lemma track_near {g : Met} {r R : ℝ} (hr : r < R) {a : Hy Spot} {t : Hy ℝ} {a₀ t₀}
    (ha : Near (𝓝 a₀) a) (ht : Near (𝓝 t₀) t) (hu : Ev (rad a.2 = 1))
    (h : Track g r a₀ t₀) (hs : |t₀ - a₀.1 0| < 1) : Ev (Track g R a t) := by
  have hn := (ha.fst.apply 0).prodMk ((near_phase ha).prodMk ht)
  have he : Ev (Through g (shell 0 R) (a.1 0) (phase a) t) := by
    apply hn.ev (h.through.eventually_of_mem _)
    intro u hm
    have hh := (mem_shell.mp (h.through.mem u hm)).trans_lt hr
    filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds hh] with z hz
    exact mem_shell.mpr (le_of_lt hz)
  exact filter_all _ => ⟨¡hu, le_of_lt ¡((near_age ha ht).ev_lt (.const _) hs), ¡he⟩

lemma center_time {P : ℝ} (hp : 0 < P) (t : Hy ℝ) :
    ∃ n : Hy ℤ, Ev (t + n • P ∈ Icc 0 P) :=
  ev_exists.mp (.of_forall (shift_into hp _))

lemma ref_gap {s : Shell} (hc : Chamber φ s) {d : Hy ℝ} (hd : d ≺ 1)
    {a a' : Hy Spot} {t t' : Hy ℝ} (ha : Gap d a a') (ht : Gap d t t')
    (h : Ev (Track s.fi 0.106 a t)) (hs : Ev (|t - a.1 0| ≤ 0.2))
    (hu : Ev (rad a'.2 = 1)) :
    Ev (Track s.fi 0.112 a' t') ∧ Gap d (fly s.fi a t) (fly s.fi a' t') := by
  obtain ⟨n, hn⟩ := center_time hc.pos (a.1 0)
  let k : Hy ℝ := n • s.P
  have hp : Ev (Period s.fi k) := .of_forall (hc.period.zsmul _)
  have h' : Ev (Track s.fi 0.106 (later a k) (t+k)) :=
    filter_all _ => (¡hp).track_later.mpr ¡h
  have hs' : Ev (|t+k - (later a k).1 0| ≤ 0.2) := by
    simpa only [time_later, add_sub_add_right_eq_sub] using hs
  obtain ⟨a₀, t₀, hna, hnt, hw⟩ :=
    compact_test hc (by norm_num [Sector.R]) h' (by simpa only [time_later] using hn)
  have hw' := (near_age hna hnt).le (.const _) hs'
  have ha' : Gap d (later a k) (later a' k) := by simpa only [Gap, dist_later] using ha
  have ht' : Gap d (t+k) (t'+k) := by simpa only [Gap, dist_add_right] using ht
  constructor
  · have hi := track_near (by norm_num : (0.106:ℝ) < 0.112)
      (ha'.near hd hna) (ht'.near hd hnt) hu hw (hw'.trans_lt (by norm_num))
    exact filter_all _ => (¡hp).track_later.mp ¡hi
  · have hi := (ha'.pair ht').map hd (hna.prodMk hnt) (smooth_fly hw.through.lives)
    dsimp only at hi
    refine (Gap.le ?_).mono hi.bound
    filter_upwards [hp] with i hpi
    rw [hpi.fly_later, hpi.fly_later, dist_later]

/-! ### Comparison of flights and of metrics -/

/-- Day works with a scale d for step errors. Flights between central
points have in reference geometry a compactness margin (after period shift)
relative to the comparison region. This is enough to perturb either side
of a flight by O(d), even switching between any two screened chambers.
We also gain local metric continuity to O(d) for inputs at that scale.
We do *not* need convergence of chambers. -/
structure Day (φ : Farm) (ref : Shell) (s : Hy Shell) (β d : Hy ℝ) : Prop where
  chamber : Chamber φ ref
  small : Ev (β ∈ Ioo 0 0.001)
  here : Ev (Chamber φ s)
  screen : Ev (Screen ref.fi s.fi β)
  low : Ev (β ^ 900000 ≤ d)
  tiny : d ≺ 1

def Central (φ : Farm) (a : Hy Spot) : Prop :=
  Ev (height a.1 ≤ φ.rho)

namespace Day

variable {ref : Shell} {s : Hy Shell} {β d : Hy ℝ}
variable (H : Day φ ref s β d) {a b c : Hy Spot} {t : Hy ℝ}
include H

lemma pos : Ev (0 < d) :=
  filter_all _ => (pow_pos (¡H.small).1 _).trans_le ¡H.low

lemma gap (h : Ev (Track ref.fi 0.112 a t)) : Gap d (fly s.fi a t) (fly ref.fi a t) :=
  Gap.le (filter_all _ => ((¡H.screen).gap ¡h).le.trans ¡H.low)

lemma cross [Sheet.ArenaAPI] {s' : Hy Shell} (K : Day φ ref s' β d)
    (ha : Central φ a) (hb : Central φ b) (h : Ev (Transit s.fi a b))
    (hu : Ev (rad c.2 = 1)) (hac : Gap d a c) (ht : Gap d (b.1 0) t) :
    Ev (Transit s'.fi c (fly s'.fi c t)) ∧ Gap d b (fly s'.fi c t) := by
  have hs : Ev (|b.1 0 - a.1 0| ≤ 0.2) :=
    filter_all _ => (¡H.here).age ¡ha ¡hb ¡h
  have hw : Ev (Track ref.fi 0.106 a (b.1 0)) :=
    filter_all _ => (¡H.screen).lift H.chamber ¡H.small
      ⟨(¡h).unit, (¡hs).trans (by norm_num), (¡H.here).interior_through ¡ha ¡hb ¡h⟩
  obtain ⟨hi, hg⟩ := ref_gap H.chamber H.tiny hac ht hw hs hu
  refine ⟨filter_all _ => ((¡K.screen).send ¡K.small ¡hi).transit (by norm_num [Sector.R]), ?_⟩
  have he : Gap d b (fly s.fi a (b.1 0)) := Gap.eq (h.mono fun k => k.fly_eq.symm)
  exact he.trans ((H.gap (hw.mono fun k => k.mono (by norm_num))).trans
    (hg.trans (K.gap hi).symm))

lemma step [Sheet.ArenaAPI] (ha : Central φ a) (hu : Ev (rad a.2 = 1))
    (ht : Gap d (a.1 0) t) : Gap d a (fly s.fi a t) :=
  (H.cross H ha ha (filter_all _ => (¡H.here).refl ¡ha ¡hu) hu Gap.refl ht).2

lemma metric (ha : Central φ a) {z : Hy (V 4)} (hz : Gap d a.1 z) :
    (∃ G, Sliced G ∧ Near (𝓝 G) (s.fi a.1)) ∧ Gap d (s.fi a.1) (s.fi z) := by
  obtain ⟨n, hn⟩ := center_time H.chamber.pos (a.1 0)
  let v : Hy (V 4) := tx (n • ref.P) 0
  have hv (x : Hy (V 4)) : Ev (height (x+v) = height x) := .of_forall (height_add ..)
  have hx : Ev (height (a.1+v) ≤ φ.rho) :=
    filter_all _ => le_trans (le_of_eq ¡(hv a.1)) ¡ha
  obtain ⟨x, hx', hnx⟩ := near_event hn hx
  have hz' : Gap d (a.1+v) (z+v) := by simpa only [Gap, dist_add_right] using hz
  have aux (y : Hy (V 4)) (hy : Near (𝓝 x) (y+v)) :
      Gap d (ref.fi (y+v)) (s.fi y) := by
    have he := (hy.map_nhds continuous_height.continuousAt).ev_lt (.const 0.112)
      (hx'.trans_lt (H.chamber.base.small.trans (by norm_num)))
    apply Gap.symm
    apply Gap.le
    filter_upwards [he, hv y, H.screen, H.low] with i hi he hs hl
    rw [he] at hi
    dsimp only [v]
    rw [(H.chamber.period.zsmul n).eq]
    exact (hs.metric _ hi.le).le.trans hl
  have hr := H.chamber.regular (hx'.trans H.chamber.small.le)
  have hg := aux _ hnx
  have hgap := hz'.map H.tiny hnx (hr.cd.of_le (by norm_num))
  exact ⟨⟨_, hr.sliced, hg.near H.tiny (hnx.map_nhds hr.cd.continuousAt)⟩,
    hg.symm.trans (hgap.trans (aux _ (hz'.near H.tiny hnx)))⟩

lemma regular (ha : Central φ a) : Ev (Regular s.fi a.1) :=
  filter_all _ => (¡H.here).regular (le_trans ¡ha H.chamber.small.le)

end Day

/-! ### Secant error -/

lemma secant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : ℝ} (hne : t-s ≠ 0)
    {f f' : ℝ → E} (hf : ∀ u ∈ uIcc s t, HasDerivAt f (f' u) u) (v : E) :
    ∃ u ∈ uIcc s t, dist ((t-s)⁻¹ • (f t - f s)) v ≤ 2 * dist (f' u) v := by
  let R := dist ((t-s)⁻¹ • (f t - f s)) v
  change ∃ u ∈ _, R ≤ _
  by_contra! h
  have hm : ‖f t - t • v - (f s - s • v)‖ ≤ (R/2)* ‖t-s‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => f u - u • v) (f' := fun u => f' u - v) ?_ ?_
      (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
    · intro u hu
      have hd : HasDerivAt (fun u => u • v) v u := by
        simpa using ((hasDerivAt_id' u).smul_const v)
      exact ((hf u hu).sub hd).hasDerivWithinAt
    · intro u hu
      rw [← dist_eq_norm]
      linarith only [h u hu]
  have hr : R ≤ R/2 := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hne)
    apply le_trans _ hm
    nth_rw 1 [mul_comm]
    dsimp only [R]
    rw [dist_eq_norm, ← norm_smul, smul_sub, smul_inv_smul₀ hne, sub_smul]
    exact le_of_eq (congrArg norm (by abel))
  linarith only [hr, h s left_mem_uIcc, dist_nonneg (x := f' s) (y := v)]

def arrow (g : Met) (a : Spot) := tang (g a.1) a.2

lemma fly_deriv {g : Met} {a : Spot} {t} (h : Lives g (a.1 0) (phase a) t) :
    HasDerivAt (fun u => (fly g a u).1) (arrow g (fly g a t)) t := by
  dsimp only [arrow, fly, pRay, normed, rescale]
  rw [tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr h.finish.2))]
  exact h.base_deriv

def chordSlope (a b : Spot) := (b.1 0 - a.1 0)⁻¹ • (b.1 - a.1)

lemma chord_symm (a b) : chordSlope b a = chordSlope a b := by
  unfold chordSlope
  rw [← neg_sub (b.1 0), inv_neg, neg_smul, ← smul_neg, neg_sub]

lemma chord_error {g : Met} {a b : Spot}
    (h : Transit g a b) (hne : b.1 0 - a.1 0 ≠ 0) :
    ∃ t ∈ uIcc (a.1 0) (b.1 0),
      dist (chordSlope a b) (arrow g a) ≤ 2 * dist (arrow g (fly g a t)) (arrow g a) := by
  have hs := secant hne (fun _ hu => fly_deriv (h.through.lives.sub hu)) (arrow g a)
  rw [h.fly_eq, (h.trans h.symm).fly_eq] at hs
  exact hs

lemma Day.expand [Sheet.ArenaAPI] {ref : Shell} {s : Hy Shell} {β d : Hy ℝ}
    (H : Day φ ref s β d) {a b : Hy Spot} (ha : Central φ a)
    (h : Ev (Transit s.fi a b)) (hd : Ev (|b.1 0 - a.1 0| = d)) :
    Gap d a b ∧ Gap d (chordSlope a b) (arrow s.fi a) := by
  have hu := h.mono fun k => k.unit
  have hdt : Gap d (b.1 0) (a.1 0) := Gap.le (hd.mono fun e => e.le)
  refine ⟨(H.step ha hu hdt.symm).trans (Gap.eq (h.mono fun k => k.fly_eq)), ?_⟩
  have hne : Ev (b.1 0 - a.1 0 ≠ 0) :=
    filter_all _ => abs_pos.mp ((¡hd).symm ▸ ¡H.pos)
  obtain ⟨t, ht⟩ := ev_exists.mp (filter_all _ => chord_error ¡h ¡hne)
  have hdt' : Gap d t (a.1 0) :=
    Gap.le (filter_all _ => (abs_sub_left_of_mem_uIcc (¡ht).1).trans (¡hd).le)
  have hz := H.step ha hu hdt'.symm
  obtain ⟨⟨G, hG, hG'⟩, hg⟩ := H.metric ha hz.fst
  obtain ⟨p, hp, hp'⟩ := near_unit hu
  have harr : Gap d (arrow s.fi a) (arrow s.fi (fly s.fi a t)) :=
    hg.map₂ hz.snd H.tiny hG' hp' tang (cd_tang hG (ne_unit hp))
  exact (Gap.le ht.right).mono (harr.symm.bound.const_mul 2)

/-! ### Corner estimate

Run two d-steps meeting to within d² and forming no strictly timelike
chord (with d² tolerance). By the secant estimate the sum of velocities
thus isn't timelike beyond O(d). All metrics are within O(d) of one
another and near a common sliced matrix. Hence the velocities agree to
O(√d); the smooth velocity-to-direction inverse finishes the estimate. -/

abbrev M4 := Mat 4 4
def sq (G : M4) (v : V 4) := bil G v v

lemma smooth_sq {x : M4 × V 4} : ContDiffAt ℝ 1 (fun y => sq y.1 y.2) x :=
  contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd

lemma coercive {G : Hy M4} {G₀} (h : Near (𝓝 G₀) G) (hs : Sliced G₀) :
    ∃ k : ℝ, 0 < k ∧ Ev (∀ v : V 4, v 0 = 0 → k * ‖v‖^2 ≤ sq G v) := by
  obtain ⟨k, hk, hc⟩ := hs.sliceMetric_posDef.eventually_coercive
  refine ⟨k, hk, ?_⟩
  filter_upwards [h.tendsto.sliceMetric.eventually hc] with i hi v hv
  rw [← tx_sp v, hv, norm_tx, norm_zero, max_eq_right (norm_nonneg _), sq, ← bil_sliceMetric]
  exact hi _

lemma parallelogram {G H J : M4} {u v w : V 4} (hu : sq G u = 0)
    (hv : sq H v = 0) (hw : 0 ≤ sq J w) :
    sq G (u-v) ≤ 2 * dist (sq G v) (sq H v) + dist (sq G (u+v)) (sq J w) := by
  have hid : sq G (u-v) + sq G (u+v) = 2*sq G u + 2*sq G v := by
    simp only [sq, bil_add_left, bil_add_right, bil_sub_left, bil_sub_right]
    ring
  rw [Real.dist_eq, dist_comm, Real.dist_eq]
  linarith only [hid, hu, hv, hw, le_abs_self (sq G v - sq H v),
    le_abs_self (sq J w - sq G (u+v))]

lemma corner_vel {d : Hy ℝ} (hd : d ≺ 1) (hd' : Ev (0 < d))
    {G H J : Hy M4} {u v w : Hy (V 4)} {G₀ u₀ v₀}
    (h : Near (𝓝 G₀) G) (hs : Sliced G₀) (hu : Near (𝓝 u₀) u) (hv : Near (𝓝 v₀) v)
    (hH : Gap d G H) (hJ : Gap d G J) (hw : Gap d (u+v) w)
    (hu' : Ev (sq G u = 0)) (hv' : Ev (sq H v = 0)) (he : Ev (u 0 = v 0))
    (hw' : Ev (0 ≤ sq J w)) : Gap (Real.sqrt d) u v := by
  obtain ⟨k, hk, hc⟩ := coercive h hs
  have h₁ := hH.map₂ Gap.refl hd h hv sq smooth_sq
  have h₂ := hJ.map₂ hw hd h (hu.add hv) sq smooth_sq
  have hb : k * dist u v ^2 ≲ d := by
    refine (Bound.of_le (.of_forall (mul_nonneg hk.le (sq_nonneg _))) ?_).trans
      ((h₁.bound.const_mul 2).add h₂.bound)
    filter_upwards [hc, he, hu', hv', hw'] with i hi e a b c
    rw [dist_eq_norm]
    exact (hi _ (sub_eq_zero.mpr e)).trans (parallelogram a b c)
  unfold Gap
  ugrow [hb, hk, hd']

def aim (G : M4) (v : V 4) := dir (mom G v)

lemma aim_tang {G : M4} (hs : Sliced G) {p} (hp : rad p = 1) :
    aim G (tang G p) = p := by
  rw [aim, dir_mom_tang hs (ne_unit hp), dir, hp, inv_one, one_smul]

lemma smooth_aim_at {x : M4 × V 4} (hn : mom x.1 x.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun y => aim y.1 y.2) x := by
  have hm : ContDiffAt ℝ 1 (fun y => mom y.1 y.2) x :=
    by unfold mom; exact (contDiffAt_fst.matrix_mulVec contDiffAt_snd).neg.sp
  suffices ∀ f : M4 × V 4 → V 3, ContDiffAt ℝ 1 f x → f x ≠ 0 →
      ContDiffAt ℝ 1 (fun y => dir (f y)) x from this _ hm hn
  intro f hf hx
  exact ContDiffAt.comp x (contDiffAt_dir hx) hf

lemma smooth_aim {G : M4} (hs : Sliced G) {p} (hp : rad p = 1) :
    ContDiffAt ℝ 1 (fun y => aim y.1 y.2) (G, tang G p) := by
  have hn : mom G (tang G p) ≠ 0 := by
    intro he
    have hi := aim_tang hs hp
    rw [aim, he, dir_zero] at hi
    exact ne_unit hp hi.symm
  apply smooth_aim_at
  dsimp only
  exact hn

lemma root_gaps {d : Hy ℝ} (hd : d ≺ 1) (hd' : Ev (0 < d)) :
    Real.sqrt d ≺ 1 ∧ d ≲ Real.sqrt d := by
  ugrow [hd, hd']

lemma corner_dir {d : Hy ℝ} (hd : d ≺ 1) (hd' : Ev (0 < d))
    {G H J : Hy M4} {p q : Hy (V 3)} {w : Hy (V 4)} {G₀}
    (h : Near (𝓝 G₀) G) (hs : Sliced G₀) (hH : Gap d G H) (hJ : Gap d G J)
    (hg : Ev (Sliced G)) (hh : Ev (Sliced H))
    (hp : Ev (rad p = 1)) (hq : Ev (rad q = 1))
    (hw : Gap d (tang G p + tang H q) w) (hw' : Ev (0 ≤ sq J w)) :
    Gap (Real.sqrt d) p q := by
  obtain ⟨p₀, hp₀, hp'⟩ := near_unit hp
  obtain ⟨q₀, hq₀, hq'⟩ := near_unit hq
  have hu := (h.prodMk hp').map_nhds (cd_tang (n := 1) hs (ne_unit hp₀)).continuousAt
  have hv := ((hH.near hd h).prodMk hq').map_nhds (cd_tang (n := 1) hs (ne_unit hq₀)).continuousAt
  dsimp only at hu hv
  have hz := corner_vel hd hd' h hs hu hv hH hJ hw
    (filter_all _ => tang_null ¡hg (ne_unit ¡hp)) (filter_all _ => tang_null ¡hh (ne_unit ¡hq))
    (.of_forall (by intro; simp only [tang_time])) hw'
  obtain ⟨hr, hdr⟩ := root_gaps hd hd'
  have hi := ((hH.mono hdr).pair hz).map hr (h.prodMk hu) (smooth_aim hs hp₀)
  dsimp only at hi
  exact (Gap.eq (filter_all _ => (aim_tang ¡hg ¡hp).symm)).trans
    (hi.trans (Gap.eq (filter_all _ => aim_tang ¡hh ¡hq)))

lemma chord_dist {g : Met} {a b c e : Spot} {z : V 4} {d}
    (h : Bend g d a b c e) (hd : 0 < d) (hz : dist a.1 z ≤ d^2) :
    dist (chordSlope b a + chordSlope c e) (d⁻¹ • (e.1-z)) ≤ 2*d := by
  rw [chord_symm a b, chordSlope, chordSlope, h.dt, h.dt', dist_eq_norm, ← smul_add,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    inv_mul_le_iff₀ hd, show b.1-a.1+(e.1-c.1)-(e.1-z) = b.1-c.1-(a.1-z) by abel]
  refine (norm_sub_le ..).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (add_le_add h.mismatch hz).trans_eq (by ring)

lemma nontime {G : M4} {y z : V 4} (ht : z 0 < y 0)
    (h : ¬ (Cone.ofSlice G).time (y-z)) {c : ℝ} (hc : 0 < c) :
    0 ≤ sq G (c • (y-z)) := by
  rw [sq, bil_smul_left, bil_smul_right]
  rw [Cone.ofSlice_time] at h
  exact mul_nonneg hc.le (mul_nonneg hc.le (not_lt.mp (fun h' => h ⟨h', sub_pos.mpr ht⟩)))

lemma Gap.add {x y u v : Hy (V 4)} {d : Hy ℝ} (h : Gap d x y) (k : Gap d u v) :
    Gap d (x+u) (y+v) :=
  (Gap.le (.of_forall (dist_add_add_le ..))).mono (h.bound.add k.bound)

lemma Day.bend [Sheet.ArenaAPI] {ref : Shell} {s : Hy Shell} {β d : Hy ℝ}
    (H : Day φ ref s β d) {a b c e : Hy Spot} (hb : Central φ b) (hc : Central φ c)
    (h : Ev (Bend s.fi d a b c e)) : Gap (Real.sqrt d) b c := by
  have h₁ := h.mono fun k => k.first.symm
  have h₂ := h.mono fun k => k.second
  obtain ⟨hba, hs₁⟩ := H.expand hb h₁
    (filter_all _ => by rw [abs_sub_comm, (¡h).dt, abs_of_pos ¡H.pos])
  obtain ⟨hce, hs₂⟩ := H.expand hc h₂
    (filter_all _ => by rw [(¡h).dt', abs_of_pos ¡H.pos])
  obtain ⟨z, hz⟩ := ev_exists.mp (h.mono fun k => k.chord)
  obtain ⟨w, hw⟩ := ev_exists.mp hz.right.right
  have hsq : d^2 ≲ d := by ugrow [H.tiny]
  have hbc := (Gap.le (h.mono fun k => k.mismatch)).mono hsq
  have hbz := hba.fst.trans ((Gap.le hz.left).mono hsq)
  have hbw := hbz.trans ((hbz.symm.trans (hbc.trans hce.fst)).along hw.left)
  obtain ⟨⟨G, hG, hG'⟩, hg⟩ := H.metric hb hbc
  let v : Hy (V 4) := d⁻¹ • (e.1-z)
  have hv : Gap d (arrow s.fi b + arrow s.fi c) v :=
    (hs₁.symm.add hs₂.symm).trans
      ((Gap.le (filter_all _ => chord_dist ¡h ¡H.pos (¡hz).1)).mono (Bound.rfl.const_mul 2))
  refine (hbc.mono (root_gaps H.tiny H.pos).2).pair ?_
  exact corner_dir H.tiny H.pos hG' hG hg (H.metric hb hbw).2
    ((H.regular hb).mono fun k => k.sliced) ((H.regular hc).mono fun k => k.sliced)
    (h₁.mono fun k => k.unit) (h₂.mono fun k => k.unit) hv
    (filter_all _ => nontime (¡hz).2.1 (¡hw).2 (inv_pos.mpr ¡H.pos))

/-! ### Extraction of tuning -/

lemma ctor₂ {p q r : Hy Prop} (c : Ev (p → q → r)) : Ev p → Ev q → Ev r :=
  fun h k => ev_imp.mp (ev_imp.mp c h) k

lemma strict_le {x d y : Hy ℝ} (hx : x ≲ d) (hd : d ≺ y) (hy : Ev (0 < y)) :
    Ev (x ≤ y) := by
  filter_upwards [(hx.trans_strict hd).lt, hy] with i hi h
  rw [abs_of_pos h] at hi
  exact (le_abs_self _).trans hi.le

lemma powinf {β : Hy ℝ} (hp : Ev (β ∈ Ioc 0 1)) (ht : β ≺ 1) (n : Hy ℕ) :
    β^(n+1) ≺ β^n ∧ β^(n+1) ≺ 1 := by
  have h : β^(n+1) ≺ β^n := by
    simpa only [pow_succ, mul_one] using
      Bound.rfl.mul_strict ht (hp.mono fun k => (pow_pos k.1 _).ne')
  exact ⟨h, h.trans_bound (Bound.of_le (hp.mono fun k => pow_nonneg k.1.le n)
    (hp.mono fun k => pow_le_one₀ k.1.le k.2))⟩

lemma sqrt_strict {d x : Hy ℝ} (hd : Ev (0 < d)) (h : d ≺ x^2) : Real.sqrt d ≺ x := by
  ugrow [hd, h]

lemma tuning [Sheet.ArenaAPI] {s₀ : Shell} (hs₀ : Chamber φ s₀) (δ : ℝ) :
    ∀ᶠ b in 𝓝[>] 0, (Armor.mk s₀ δ b).Tuned φ := by
  apply eventually_iff_near.mpr
  intro β hb
  have hb' : Ev (β ∈ Ioo 0 0.001) := hb.mem (Ioo_mem_nhdsGT (by norm_num))
  have hp : Ev (β ∈ Ioc 0 1) := hb'.mono fun k => ⟨k.1, k.2.le.trans (by norm_num)⟩
  have ht := powinf hp (near_zero_iff.mp hb.of_within)
  have hpos (n : Hy ℕ) : Ev (0 < β^n) := hp.mono fun k => pow_pos k.1 _
  have day {s : Hy Shell} {d : Hy ℝ} (hs : Ev ((Armor.mk s₀ δ β).Screened φ s))
      (hl : Ev (β ^ 900000 ≤ d)) (hd : d ≺ 1) : Day φ s₀ s β d :=
    ⟨hs₀, hb', hs.mono (fun k => k.chamber), hs.mono (fun k => k.screen), hl, hd⟩
  refine ctor₂ (.of_forall Tuned.mk) ?_ ?_
  · simp only [ev_forall, ev_imp]
    intro s s' hs hs' n hn a b c ha hb h hu hac t ht'
    have hl : Ev (β^900000 ≤ β^(n+1)) :=
      filter_all _ => pow_le_pow_of_le_one (¡hp).1.le (¡hp).2 ¡hn
    obtain ⟨hi, hg⟩ := (day hs hl (ht n).2).cross (day hs' hl (ht n).2)
      ha hb h hu (Gap.le hac) (Gap.le ht').symm
    exact ev_and.mpr ⟨hi, strict_le hg.bound (ht n).1 (hpos n)⟩
  · simp only [ev_forall, ev_imp]
    intro s hs n d hl hu a b c e h hb hc
    have hp' : Ev (0 < d) := filter_all _ => (¡(hpos 900000)).trans_le ¡hl
    have hbd := Bound.of_le (hp'.mono fun k => k.le) hu
    obtain ⟨h₁, h₂⟩ := ht (2*n)
    have hg := (day hs hl (hbd.trans_strict h₂)).bend hb hc h
    apply strict_le hg.bound _ (hpos n)
    apply sqrt_strict hp'
    simpa only [← pow_mul'] using hbd.trans_strict h₁

/-! ### Guard persistence

To keep the screened comparison we just test tracks starting in one
period, thus on compact windows. For tracks of the reference the initial
geometry is already screened, so such tests run within the chamber where
weak fake convergence applies, and the comparison persists because strict.
For actuals only speeds needed. -/

lemma mkScreen {P b : ℝ} {f g : Met} (hp : 0 < P) (hg : Period g P) (hf : Period f P)
    (hm : ∀ z, z 0 ∈ Icc 0 P → height z ≤ 0.112 → dist (f z) (g z) < b ^ 900000)
    (hr : ∀ a : Spot, a.1 0 ∈ Icc 0 P → ∀ t, Track g 0.112 a t →
      Lives f (a.1 0) (phase a) t ∧
      dist (pRay f (a.1 0) (phase a) t) (pRay g (a.1 0) (phase a) t) < b ^ 900000) :
    Screen g f b where
  metric z hz := by
    obtain ⟨n, hn⟩ := shift_into hp (z 0)
    rw [← (hf.zsmul n).eq z, ← (hg.zsmul n).eq z]
    exact hm _ hn (by rw [height_add]; exact hz)
  ray s e t hu ha ht := by
    obtain ⟨n, hn⟩ := shift_into hp s
    let a : Spot := (tx s e.1, e.2)
    have hpa : phase a = e := by simp [a, phase]
    have hw : Track g 0.112 a t := ⟨hu, ha, by rw [hpa]; exact ht⟩
    have hi := hr _ hn _ ((hg.zsmul n).track_later.mpr hw)
    rw [time_later, phase_later, hpa, ← lives_shift, (hf.zsmul n).ray_add,
      (hg.zsmul n).ray_add] at hi
    have hf' := hf.zsmul n
    unfold Period at hf'
    rw [hf'] at hi
    exact hi

variable [SiteCore] [HeaderFace]
variable {r : ℝ} {A : Armor} {s₀ : Shell} {s : Hy Shell} {c ci : Hy Corr}

section
variable (lim : HeaderLimit φ r s c ci s₀)
include lim

lemma keepScreen (hc : Chamber φ A.refShell) (hb : A.b ∈ Ioo 0 0.001)
    (hg : A.Guard φ s₀) : Ev (Screen A.refShell.fi s.fi A.b) := by
  have hp : Ev (Period s.fi s₀.P) := by
    filter_upwards [lim.header, lim.same_P] with i hi e
    rw [← e]
    exact (chamber hi).period
  refine ctor₂ (filter_all _ => mkScreen (chamber lim.seed).pos (hc.period.dvd hg.dvd) ¡hp)
    ?_ ?_
  · simp only [ev_forall, ev_imp]
    intro z ht hz
    obtain ⟨x, hx, hn⟩ := near_event ht hz
    have hv := hn.map_nhds (hc.regular (hx.trans (by norm_num [Sector.R]))).cd.continuousAt
    exact (((lim.chamber_fi _ trivial).near hn).dist hv).ev_lt (.const _) (hg.screen.metric _ hx)
  · simp only [ev_forall, ev_imp]
    intro a ha t ht
    obtain ⟨a₀, t₀, hna, hnt, h⟩ := compact_test hc (by norm_num [Sector.R]) ht ha
    have hw : Through s₀.fi {z | rad (sp z) < 0.14} (a₀.1 0) (phase a₀) t₀ :=
      (hg.screen.send hb h).through.mono fun _ hi => hi.2.trans_lt (by norm_num)
    have hl := lim.weak_fi.toLite.at_segment hw
    have hn := (hna.fst.apply 0).prodMk ((near_phase hna).prodMk hnt)
    have hL : Ev (Lives s.fi (a.1 0) (phase a) t) := hn.index_pair.ev hl.lives
    have hnr : Near (𝓝 (ray s₀.fi (a₀.1 0) (phase a₀) t₀)) (ray s.fi (a.1 0) (phase a) t) :=
      hn.index_pair.map hl.ray_tendsto
    have hnv : Near (𝓝 (pRay s₀.fi (a₀.1 0) (phase a₀) t₀)) (pRay s.fi (a.1 0) (phase a) t) :=
      hnr.map_nhds (cd_normed (n := 1) hw.lives.finish.2).continuousAt
    have hng := hn.map_nhds h.through.lives.p_cd1.continuousAt
    dsimp only [inputs] at hng
    exact ev_and.mpr ⟨hL, (hnv.dist hng).ev_lt (.const _)
      (hg.screen.ray _ _ _ h.unit h.age h.through).2⟩

lemma speed {z : Hy (V 4)} (hz : Ev (height z ≤ φ.rho))
    {p : Hy (V 3)} (hp : Ev (p ≠ 0)) :
    ∃ x q, height x ≤ φ.rho ∧ q ≠ 0 ∧
      Near (𝓝 ‖Bichar.vel (s₀.i x) q‖) ‖Bichar.vel (s.i z) p‖ := by
  have hc := chamber lim.seed
  obtain ⟨n, hn⟩ := center_time hc.pos (z 0)
  let y : Hy (V 4) := z + tx (n • s₀.P) 0
  have hy : Ev (height y ≤ φ.rho) := by simpa only [y, height_add] using hz
  obtain ⟨x, hx, hnx⟩ := near_event hn hy
  have he : Ev (s.i y = s.i z) := by
    filter_upwards [lim.header, lim.same_P] with i hi hP
    have ht : Period s.i s₀.P := by
      rw [← hP]
      exact hi.setting.periodic.metric
    exact (ht.zsmul n).eq z
  obtain ⟨q, hq, hnq⟩ := near_unit (hp.mono fun k => rad_dir k)
  have hs := (lim.seed.setting.setup.regular x (mem_shell.mpr (hx.trans hc.small.le))).sliced
  have hnf := ((lim.chamber_i _ trivial).near hnx).congr he
  have hv := (hnf.prodMk hnq).map_nhds (cd_vel (n := 1) hs (ne_unit hq)).continuousAt
  dsimp only at hv
  refine ⟨_, _, hx, ne_unit hq, (hv.congr ?_).norm⟩
  exact hp.mono fun k => vel_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr k))

lemma keep (hc : Chamber φ A.refShell) (hb : A.b ∈ Ioo 0 0.001) (hd : 0 < A.δ)
    (hg : A.Guard φ s₀) : Ev (A.Guard φ s) := by
  refine ctor₂ (filter_all _ => Guard.mk (by rw [¡lim.same]; exact hg.dvd)
    ¡(keepScreen lim hc hb hg)) ?_ (lim.spread hd.le hg.spread)
  simp only [ev_forall, ev_imp]
  intro z hz p hp
  obtain ⟨x, q, hx, hq, hn⟩ := speed lim hz (ev_imp.mpr hp)
  exact hn.ev_lt (.const _) (hg.speed _ hx _ hq)

lemma init_guard {δ : ℝ} {b : Hy ℝ} (hd : δ ∈ Ioo 0 φ.rho)
    (hs : Sector.Spread φ.rho φ.ok s₀.sheet s₀.fi δ) (hb : Near (𝓝[>] 0) b)
    (hc : Ev (Screen s₀.fi s.fi b)) : Ev ((Armor.mk s₀ δ b).Guard φ s) := by
  refine ctor₂ (filter_all _ => Guard.mk (by rw [¡lim.same]) ¡hc)
    ?_ (lim.spread hd.1.le hs)
  simp only [ev_forall, ev_imp]
  intro z hz p hp
  obtain ⟨x, q, -, -, hn⟩ := speed lim hz (ev_imp.mpr hp)
  let R := ‖Bichar.vel (s₀.i x) q‖ + 1
  exact filter_all _ => lt_trans ¡(hn.ev_lt (.const R) (lt_add_one _))
    ¡((hb.map tendsto_inv_nhdsGT_zero).ev (eventually_gt_atTop R))

end

variable [HeaderWeak]

lemma keep_strong {ι : Type} {l : Filter ι} {fam : ι → Shell}
    (hc : Chamber φ A.refShell) (hb : A.b ∈ Ioo 0 0.001) (hd : 0 < A.δ)
    (hg : A.Guard φ s₀) (hs : Header φ r s₀) (ht : StrongShell φ l fam s₀) :
    ∀ᶠ i in l, A.Guard φ (fam i) := by
  obtain ⟨L, _, hle, hl⟩ := ht.coarsen.exists
  apply Eventually.filter_mono hle
  apply eventually_iff_near.mpr
  intro i hi
  exact keep (hs.strongLimit (hl.reindex hi.tendsto)) hc hb hd hg

/-! ### Deployment -/

structure Ready (A : Armor) (φ : Farm) : Prop where
  ref_header : ∃ r, Header φ r A.refShell
  margin : A.δ ∈ Ioo 0 φ.rho
  size : A.b ∈ Ioo 0 (A.δ / 100)
  small : A.b ∈ Ioo 0 0.001
  tune : Tuned A φ

namespace Ready

variable {X : Set (V 4)} (h : Ready A φ)
include h

omit [HeaderWeak]
lemma field (hs : Header φ r s₀) (hg : A.Guard φ s₀) (hx : A.Holes s₀ X) :
    Fielding A φ s₀ X where
  ref := chamber h.ref_header.choose_spec
  here := chamber hs
  guard := hg
  holes := hx
  margin := h.margin
  size := h.size
  clean _ hz := hs.clean hz
  tune := h.tune

variable [Sheet.ArenaAPI]

lemma inv : (A.safety φ X).Invariant φ (fun s => A.Guard φ s ∧ A.Holes s X) where
  valid hs hp := (h.field hs hp.1 hp.2).deployed
  rep _ hp n _ := ⟨hp.1.rep n, hp.2.rep n⟩
  weak {_ _} hp {_ _ _} lim hd :=
    let hg := keep lim (chamber h.ref_header.choose_spec) h.small h.margin.1 hp.1
    (hg.and (lim.same.and hd)).mono fun k => ⟨k.1, hp.2.mono k.2.1 k.2.2⟩

lemma good : A.Good φ where
  ref_header := h.ref_header
  δ_mem := h.margin
  b_mem := h.small
  stable _ hg hx := ⟨_, rfl, _, h.inv, hg, hx⟩
  sight hs hg hx _ hz ht _ hu := (h.field hs hg hx).sight hz ht hu

end Ready

public theorem makeAPI [Sheet.ArenaAPI] : API where
  activate {φ' _ _ δ} hs hd := by
    have h₁ : 0 < δ / 100 := div_pos hd.1 (by norm_num)
    have h₂ : (0:ℝ) < 0.001 := by norm_num
    filter_upwards [tuning (chamber hs) δ, Ioo_mem_nhdsGT h₁, Ioo_mem_nhdsGT h₂] with b ht hb hb'
    exact Ready.good ⟨⟨_, hs⟩, hd, hb, hb', ht⟩
  start lim := init_guard lim
  weak h hg lim := keep lim (chamber h.ref_header.choose_spec) h.b_mem h.δ_mem.1 hg
  strong h := keep_strong (chamber h.ref_header.choose_spec) h.b_mem h.δ_mem.1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Armor.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor
