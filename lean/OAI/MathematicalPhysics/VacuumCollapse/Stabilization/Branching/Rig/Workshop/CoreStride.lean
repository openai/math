module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreAlight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# The radial clock

For small radius, keep the time of the quadratic normal chart.
For large radius, use exponential progression; for clipped
future, reach roof at radius one. Join the two clocks by a
monotone interpolation. The formula is defined on raw data (only
used when launches work, or at very short range).
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section
open scoped SmoothBranching.Ultra.Grow Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

def roll (γ a : ℝ) := Real.smoothTransition (a/γ - 1)

namespace Desk

variable (D : Desk) (k : Half) (t : ℝ) (w : V 3)

def first (a : ℝ) := k.sign * (D.N (put k t a w) 0 - D.birth t 0)

def peak := crossing D.g D.roof (D.birth t) (D.aim t w) - D.birth t 0

def volume (D : Desk) (k : Half) (t : ℝ) (w : V 3) :=
  if Clipped D.roof k then D.peak t w else D.v.L

def stride (a : ℝ) := roll D.γ a * (D.volume k t w * Real.exp (a-1)) +
  (1 - roll D.γ a) * D.first k t w a

def clock (a : ℝ) := D.birth t 0 + k.sign * D.stride k t w a

lemma first_zero : D.first k t w 0 = 0 := by
  simp [first,birth,pin,put,e₀,← tx_smul]

def rise (a : ℝ) := fderiv ℝ D.N (put k t a w) (tx 1 w) 0

lemma first_deriv (a) : HasDerivAt (D.first k t w) (D.rise k t w a) a := by
  have d := hasDerivAt_pi.mp
    ((D.N_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      (deriv_put_ρ k t a w)) 0
  convert (d.sub_const (D.birth t 0)).const_mul k.sign using 1
  all_goals try rfl
  rw [rise,map_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,← sq,sign_sq,one_mul]

lemma first_mean {a : ℝ} (p : 0 ≤ a) :
    ∃ s ∈ Icc 0 a, D.first k t w a = D.rise k t w s * a := by
  rcases p.eq_or_lt with e|l
  · subst a; exact ⟨_,left_mem_Icc.mpr p,by rw [mul_zero,first_zero]⟩
  obtain ⟨s,m,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ l
    (fun _ _ => (D.first_deriv k t w _).continuousAt.continuousWithinAt)
    (fun _ _ => D.first_deriv k t w _) _ _ continuousOn_id (fun _ _ => hasDerivAt_id _)
  rw [first_zero,sub_zero,mul_one,id_eq,id_eq,sub_zero,mul_comm] at e
  exact ⟨_,Ioo_subset_Icc_self m,e.symm⟩

def pace (a : ℝ) :=
  let u := D.volume k t w * Real.exp (a-1)
  roll D.γ a * u + (1-roll D.γ a)*D.rise k t w a +
    deriv (roll D.γ) a * (u - D.first k t w a)

lemma stride_deriv (a) : HasDerivAt (D.stride k t w) (D.pace k t w a) a := by
  have r : DifferentiableAt ℝ (roll D.γ) a := by
    unfold roll
    fun_prop
  convert (r.hasDerivAt.mul (((hasDerivAt_id' a).sub_const 1).exp.const_mul (D.volume k t w))).add
    ((r.hasDerivAt.const_sub 1).mul (D.first_deriv k t w a)) using 1
  all_goals try rfl
  · dsimp only [pace]
    ring

lemma clock_deriv (a) : HasDerivAt (D.clock k t w) (k.sign * D.pace k t w a) a :=
  ((D.stride_deriv k t w a).const_mul k.sign).const_add _

lemma clock_sub (a) : k.sign * (D.clock k t w a - D.birth t 0) = D.stride k t w a := by
  rw [clock,add_sub_cancel_left,← mul_assoc,← sq,sign_sq,one_mul]

end Desk

section

variable {b : ℝ} (p : 0 < b)
include p

lemma roll_mono : Monotone (roll b) :=
  fun _ _ l => Real.smoothTransition.monotone
    (sub_le_sub ((div_le_div_iff_of_pos_right p).mpr l) le_rfl)

lemma roll_first {a} (l : a < b) : roll b a = 0 ∧ deriv (roll b) a = 0 :=
  have e : roll b =ᶠ[𝓝 a] fun _ => 0 :=
    (gt_mem_nhds l).mono fun _ g =>
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one p).mpr g.le))
  ⟨e.self_of_nhds,by rw [e.deriv_eq,deriv_const]⟩

lemma roll_last {a} (l : 2*b < a) : roll b a = 1 ∧ deriv (roll b) a = 0 :=
  have e : roll b =ᶠ[𝓝 a] fun _ => 1 :=
    (lt_mem_nhds l).mono fun _ g =>
      Real.smoothTransition.one_of_one_le (by linarith only [(le_div_iff₀ p).mpr g.le])
  ⟨e.self_of_nhds,by rw [e.deriv_eq,deriv_const]⟩

end

namespace Desk

variable (D : Desk) (p : 0 < D.γ) (k : Half) (t : ℝ) (w : V 3)
include p

lemma early {a} (l : a < D.γ) :
    D.stride k t w a = D.first k t w a ∧ D.pace k t w a = D.rise k t w a := by
  simp [stride,pace,(roll_first p l).1,(roll_first p l).2]

lemma clock_early {a} (l : a < D.γ) :
    D.clock k t w a = D.N (put k t a w) 0 := by
  rw [clock,(D.early p k t w l).1,first,← mul_assoc,← sq,sign_sq,one_mul,add_sub_cancel]

lemma late {a} (l : 2*D.γ < a) :
    D.stride k t w a = D.volume k t w * Real.exp (a-1) ∧
      D.pace k t w a = D.volume k t w * Real.exp (a-1) := by
  simp [stride,pace,(roll_last p l).1,(roll_last p l).2]

lemma rollout (a) (l : D.first k t w a ≤ D.volume k t w * Real.exp (a-1)) :
    D.stride k t w a ∈ Icc (D.first k t w a) (D.volume k t w * Real.exp (a-1)) ∧
      min (D.rise k t w a) (D.volume k t w * Real.exp (a-1)) ≤ D.pace k t w a := by
  have z : 0 ≤ roll D.γ a := Real.smoothTransition.nonneg _
  have u : 0 ≤ 1-roll D.γ a := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  refine ⟨⟨?_,?_⟩, ?_⟩
  · unfold stride; linear_combination roll D.γ a * l
  · unfold stride; linear_combination (1-roll D.γ a) * l
  · dsimp only [pace]
    have z' : 0 ≤ deriv (roll D.γ) a := (roll_mono p).deriv_nonneg
    let x := D.rise k t w a
    let y := D.volume k t w * Real.exp (a-1)
    change min x y ≤ roll D.γ a * y + (1-roll D.γ a)*x +
      deriv (roll D.γ) a * (y - D.first k t w a)
    change _ ≤ y at l
    linear_combination roll D.γ a * min_le_right x y + (1-roll D.γ a)*min_le_left x y +
      deriv (roll D.γ) a * l

end Desk

lemma sign_unit (k : Hy Half) : Ev (|k.sign|=1) := .of_forall (sign_abs _)

lemma one_exp {a : Hy ℝ} (p : Ev (0 ≤ a)) (h : Ev (a ≤ 1)) : Real.exp a ≐ 1 := by
  ugrow [p.mono Real.one_le_exp,h.mono Real.exp_le_exp.mpr]

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

/-- Release data. -/
structure Token (_ : Station d i) (k : Hy Half) (t : Hy ℝ) (w : Hy (V 3)) : Prop where
  tiny : t ≺[low] 1
  one : Ev (rad w = 1)

namespace Token

variable {h} {k : Hy Half} {t : Hy ℝ} {w : Hy (V 3)} (g : h.Token k t w)

abbrev Launch (_ : h.Token k t w) := h.Warrant k (h.D.birth t) (h.D.aim t w)

variable [CurvatureAPI] {a : Hy ℝ}
include g

lemma rise (ua : a ≺[low] 1) :
    Ev (0 < h.D.rise k t w a) ∧ h.D.rise k t w a ≐[low] h.D.v.L := by
  refine h.rising ?_ (.of_forall rfl) ?_
  · unfold put
    rigrow [ua,g.tiny,g.one,sign_unit k]
  · filter_upwards [g.one] with _ o
    exact (sliced_eta _).causal_iff.mpr (by simp [bil_eta,← rad_sq,o])

lemma short (p : Ev (0 ≤ a)) (ua : a ≺[low] 1) :
    Ev (0 ≤ h.D.first k t w a) ∧ h.D.first k t w a ≐[low] h.D.v.L * a := by
  obtain ⟨s,e⟩ := ev_exists.mp (p.mono (Desk.first_mean h.D k t w))
  rigrow [p,e.right,g.rise (a:=s) (by rigrow [e.left.left,e.left.right,ua])]

section
omit [CurvatureAPI]

lemma tick : rad (h.D.birth t) ≐[low] h.D.v.L := by
  rigrow [h.length,(h.birth_local g.tiny).rad_eq]

lemma peak (l : g.Launch) (f : Ev (Clipped roof k)) :
    Ev (0 < h.D.peak t w) ∧ h.D.peak t w ≐[low] h.D.v.L :=
  ⟨(l.gap f).1, ⟨(l.gap f).2.1.trans g.tick.1,g.tick.2.trans (l.gap f).2.2⟩⟩

lemma volume (l : g.Launch) : Ev (0 < h.D.volume k t w) ∧ h.D.volume k t w ≐[low] h.D.v.L := by
  by_cases f : Ev (Clipped roof k)
  · rigrow [f.mono (fun e => show h.D.volume k t w = h.D.peak t w by rw [Desk.volume,ite_eq_left e]),
      g.peak l f]
  · rigrow [(ev_not.mpr f).mono (fun e => show h.D.volume k t w = h.D.v.L by rw [Desk.volume,ite_eq_right e]),
      h.vp]

end

lemma speed (p : Ev (0 ≤ a)) (u : Ev (a < γ) ∨ g.Launch) :
    Ev (0 ≤ h.D.stride k t w a ∧ 0 < h.D.pace k t w a) ∧
    h.D.stride k t w a ≐[light] h.D.v.L * Real.exp a * min 1 a ∧
    h.D.v.L * Real.exp a ≲[light] h.D.pace k t w a := by
  by_cases small : Ev (a < γ)
  · have e := (γ_tick.1.and small).mono fun q => h.D.early q.1 k t w q.2
    have tiny : a ≺[low] 1 := by rigrow [p,small,γ_tick]
    rigrow [p,e,g.rise tiny,g.short p tiny,tiny,low_light,one_exp p (by rigrow [tiny])]
  have v := g.volume (u.resolve_left small)
  have y : Ev (0 < h.D.volume k t w * Real.exp (a-1)) ∧
      h.D.volume k t w * Real.exp (a-1) ≐[low] h.D.v.L * Real.exp a := by
    simp only [Real.exp_sub]
    rigrow [v, Real.exp_pos 1, p.mono Real.one_le_exp]
  have p' : 1 ≲[light] a := by rigrow [small,γ_tick]
  by_cases big : Ev (2 * γ < a)
  · have e := (γ_tick.1.and big).mono fun q => h.D.late q.1 k t w q.2
    rigrow [p,p',y,low_light,e]
  have tiny : a ≺[low] 1 := by rigrow [p,big,γ_tick]
  have f := g.short p tiny
  have ya := one_exp p (by rigrow [tiny])
  have l : Ev (h.D.first k t w a ≤ h.D.volume k t w * Real.exp (a-1)) := by
    rigrow [y,f,tiny,ya]
  have e := (γ_tick.1.and l).mono fun q => h.D.rollout q.1 k t w _ q.2
  rigrow [p,p',tiny,g.rise tiny,y,f,ya,e.left.left,e.left.right,e.right,low_light]

lemma strict {b : Hy ℝ} (l : Ev (0 ≤ a)) (r : Ev (a < b)) (u : Ev (b < γ) ∨ g.Launch) :
    Ev (h.D.stride k t w a < h.D.stride k t w b) := by
  have m : Ev (∀ x ∈ Icc a b, 0 < h.D.pace k t w x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun e =>
      (g.speed (by rigrow [l,e.left]) (u.imp_left fun f => by rigrow [f,e.right])).1.right
  filter_upwards [r,m] with _ r m
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun _ _ => (h.D.stride_deriv k t w _).continuousAt.continuousWithinAt)
    _ (left_mem_Icc.mpr r.le) (right_mem_Icc.mpr r.le) r
  intro x hx
  rw [(h.D.stride_deriv k t w _).deriv]
  exact m _ (interior_subset hx)

omit [CurvatureAPI] g in
lemma one_future (f : Ev (Clipped roof k)) : Ev (h.D.stride k t w 1 = h.D.peak t w) := by
  have l : Ev (2*γ < 1) := by rigrow [γ_tick]
  filter_upwards [l,f,γ_tick.1] with _ l f p
  rw [(h.D.late p k t w l).1,Desk.volume,ite_eq_left f,sub_self,Real.exp_zero,mul_one]

end Token
end Station

def Desk.event (D : Desk) (k : Half) (t : ℝ) (w : V 3) (a : ℝ) :=
  pos D.g (D.birth t) (D.aim t w) (D.clock k t w a)

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

structure Pass (k : Hy Half) (t : Hy ℝ) (w : Hy (V 3)) (a : Hy ℝ) : Prop
    extends Token h k t w where
  pos_a : Ev (0 < a)
  range_a : a ≲ T
  depth : Ev (Clipped roof k → a < 1)
  launch : a ≺[light] 1 ∨ toToken.Launch

namespace Pass

variable {h} {k : Hy Half} {t a : Hy ℝ} {w : Hy (V 3)} (v : h.Pass k t w a)

abbrev q (_ : h.Pass k t w a) : Hy ℝ := h.D.clock k t w a
abbrev x (_ : h.Pass k t w a) : Hy (V 4) := h.D.birth t
abbrev p (_ : h.Pass k t w a) : Hy (V 3) := h.D.aim t w
abbrev y (_ : h.Pass k t w a) : Hy (V 4) := h.D.event k t w a

include v

lemma x_local : Local low h.D.v.x v.x := h.birth_local v.tiny
lemma nonneg : Ev (0 ≤ a) := v.pos_a.mono le_of_lt

lemma use_speed : Ev (a < γ) ∨ v.toToken.Launch :=
  v.launch.imp_left fun l => by rigrow [l,γ_tick]

lemma q_sub : Ev (k.sign * (v.q - v.x 0) = h.D.stride k t w a) :=
  .of_forall (by intro; exact h.D.clock_sub ..)

variable [CurvatureAPI]

lemma unit : Ev (rad v.p * rad v.x = 1) := h.aim_unit v.tiny v.one

lemma stride_specs :
    Ev (0 < k.sign * (v.q-v.x 0)) ∧
    v.q-v.x 0 ≐[light] h.D.v.L * Real.exp a * min 1 a := by
  rigrow [v.speed v.nonneg v.use_speed,v.q_sub,sign_unit k,h.vp,v.pos_a,v.nonneg.mono Real.one_le_exp]

lemma pace :
    Ev (0 < h.D.pace k t w a) ∧
    h.D.v.L * Real.exp a ≲[light] h.D.pace k t w a :=
  ⟨(v.speed v.nonneg v.use_speed).1.right, (v.speed v.nonneg v.use_speed).2.2⟩

lemma age_cut : age v.x v.q ≲ T :=
  age_tick v.x_local.right v.nonneg v.range_a (by
    rigrow [v.tick,low_light,light_mac,v.stride_specs,v.nonneg])

lemma below (l : v.toToken.Launch) (f : Ev (Clipped roof k)) :
    Ev (v.q ∈ uIcc (v.x 0) l.stop) := by
  have s := v.strict v.nonneg (f.mp v.depth) (.inr l)
  have e : Ev (h.D.stride k t w 1 = l.stop-v.x 0) := Token.one_future f
  filter_upwards [s,e,v.q_sub,f,v.stride_specs.1] with _ s e k f p
  rw [e,← k] at s
  rw [f.2,Half.sign_future,one_mul] at s p
  exact Icc_subset_uIcc ⟨(sub_pos.mp p).le,(sub_lt_sub_iff_right _ |>.mp s).le⟩

lemma seg_long (l : v.toToken.Launch) : Ev (Segment roof h.D.g k v.x v.p v.q) := by
  by_cases f : Ev (Clipped roof k)
  · exact ((l.stop_at f).left.and (v.below l f)).mono fun g => seg_sub g.1 g.2
  · exact l.unclipped (ev_not.mpr f) (v.stride_specs.1.mono le_of_lt)

lemma gap_tiny (s : a ≺[light] 1) : v.q-v.x 0 ≺[light] rad v.x := by
  rigrow [s,v.stride_specs,v.tick,v.nonneg,low_light,x_pos v.x_local.right,
    one_exp v.nonneg (by rigrow [s])]

lemma arc : Arc h.D.g v.x v.p v.q := by
  rcases v.launch with s|l
  · exact (h.air.short (by rigrow [v.unit]) (by rigrow [v.gap_tiny s,low_light])).mono low_subp
  · exact l.arc (v.seg_long l) v.age_cut

lemma reach : Ev (Reach h.D.g v.x v.p v.q) := v.arc.reach

lemma motion : ‖v.y-v.x‖ ≐[low] v.q-v.x 0 := h.shift v.reach

lemma short_y (s : a ≺[light] 1) : Local low v.x v.y :=
  ⟨by rigrow [v.gap_tiny s,v.motion,low_light]⟩

lemma land : Land d i v.y :=
  v.launch.elim (fun s => h.near_land (v.x_local.trans (v.short_y s)))
    (fun l => l.land (v.seg_long l))

lemma seg : Ev (Segment roof h.D.g k v.x v.p v.q) := by
  filter_upwards [h.ceiling,v.reach,v.stride_specs.1,(h.near_land v.x_local).lat_le,
    v.land.lat_le] with _ c r g a b using c.segment r g.le a (fun _ => b)

lemma radius_eq : rad v.y ≐[light] h.D.v.L * Real.exp a := by
  rcases v.launch with s|l
  · rigrow [(v.short_y s).rad_eq,v.tick,low_light,one_exp v.nonneg (by rigrow [s])]
  · have g : rad v.y ≐[low] rad v.x + |v.q-v.x 0| := l.radius_est v.seg
    by_cases e : Ev (a ≤ 1)
    · rigrow [g,v.stride_specs,v.tick,v.nonneg,low_light,one_exp v.nonneg e]
    · rigrow [g,v.stride_specs,v.tick,v.nonneg.mono Real.one_le_exp,e,low_light]

lemma deep (f : Ev (Clipped roof k)) (g : Ev (1-4*δ ≤ a)) :
    Ev (protectMargin < lat v.y) := by
  have e : a-1 ≺[low] 1 := by
    have l : Ev (-(4*δ) ≤ a-1) := g.mono (by intro _ g; linarith only [g])
    rigrow [l,f.mp v.depth,margin_tick,low_light]
  have l := v.launch.resolve_left (by rigrow [e,low_light])
  apply l.last_part f (v.below l f)
  change v.q-l.stop ≺[low] rad v.x
  have m : Ev (2 * γ < a) := by rigrow [e,γ_tick]
  have eq : Ev (v.q-l.stop = (l.stop-v.x 0) * (Real.exp (a-1)-1)) := by
    filter_upwards [γ_tick.1,m,v.q_sub,f] with _ p m s f
    rw [(h.D.late p k t w m).1,Desk.volume,ite_eq_left f] at s
    change k.sign * (v.q-v.x 0) = (l.stop-v.x 0) * _ at s
    rw [f.2,Half.sign_future] at s
    linear_combination s
  have k : Ev (a-1 ≤ Real.exp (a-1)-1 ∧ Real.exp (a-1) ≤ 1) :=
    (f.mp v.depth).mono fun p =>
      ⟨le_sub_iff_add_le.mpr (Real.add_one_le_exp _), Real.exp_le_one_iff.mpr (sub_nonpos.mpr p.le)⟩
  have d : l.stop-v.x 0 ≐[low] rad v.x := (l.gap f).2
  rigrow [k,e,eq,d,x_pos v.x_local.right]

end Pass
end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
