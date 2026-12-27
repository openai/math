module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Increment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Splitter
import Mathlib.Tactic.Linarith


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CAT _root_.Filter Filter Topology

variable {X Y : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [CAT0 X] [IsCone X]
  [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
  (R : Solar X Y) (d : X)

/-- Bounded defect against ray. -/
def shaded (x : X) : Prop := ∃ C, ∀ t, R.defect x (scale t d) ≤ C

def Cool : Prop := Dense {x | shaded R d x}

namespace Cool

def flash (x : X) : UL transverseFilter ((R.dir d).flow 0) :=
  UL.mk _ _ (fun t => R.step d t x)

lemma norm_step (t : ℝ) (x : X) :
    dist ((R.dir d).flow 0 t) (R.step d t x) = dist 0 x := by simp [Solar.step]

lemma rep (x) : (flash R d x).Rep (fun t => R.step d t x) :=
  UL.Bd.rep ⟨dist 0 x, .of_forall fun _ => by rw [dist_comm,norm_step]⟩

lemma step_scale {s : ℝ} (hs : 0 ≤ s) (x : X) (t) :
    R.step d t (scale s x) = (R.dir x).flow (R (scale t d)) s := by
  rw [eq_comm, ← dist_eq_zero]
  apply le_antisymm _ dist_nonneg
  apply le_of_sq_le_sq _ le_rfl
  refine (R.step_prox ..).trans ?_
  rw [R.J_scale hs, R.J_scale hs, R.J_def, R.J_def,
    Direction.bus_flow _ _ _ hs, dist_zero_scale hs,
    dist_comm, Direction.dist_flow _ _ hs, R.dir_speed]
  exact le_of_eq (by ring)

lemma norm_flash (x) : dist 0 (flash R d x) = dist 0 x :=
  tendsto_nhds_unique_of_eventuallyEq (UL.rep_zero.dist_lim (rep R d x))
    tendsto_const_nhds (.of_forall fun t => norm_step R d t x)

lemma short (x y) : dist (flash R d x) (flash R d y) ≤ dist x y := by
  refine le_of_tendsto' ((rep R d x).dist_lim (rep R d y)) (fun _ => ?_)
  exact le_trans (Direction.dist_flow_le _ _ _ zero_le_one)
    (by simpa using R.dir_dist_le x y)

@[fun_prop] lemma continuous_flash : Continuous (flash R d) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ => by simpa using short R d _ _).continuous

variable {R d} (H : Cool R d)
include H

lemma region (x) : flash R d x ∈ (R.dir d).region 0 := by
  refine (Dense.denseRange_val H).induction_on x (((R.dir d).isClosed_region 0).preimage
    (continuous_flash R d)) ?_
  rintro ⟨x,C,h⟩
  refine region_of_charge _ _ (rep R d x)
    (E := fun t => 2 * (C - R.defect x (scale t d)))
    (fun t => mul_nonneg (by norm_num) (sub_nonneg.mpr (h t))) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs t ht
  rw [dist_comm]
  linarith only [R.step_continue d x hs ht]

def gamma (x : X) : (R.dir d).region 0 :=
  ⟨flash R d x,H.region x⟩

lemma norm_gamma (x) : dist 0 (H.gamma x) = dist 0 x := norm_flash ..

@[fun_prop] lemma continuous_gamma : Continuous H.gamma :=
  (continuous_flash R d).subtype_mk _

lemma rep_gamma (x) : (H.gamma x).val.Rep (fun t => R.step d t x) :=
  rep ..

lemma dist_gamma (x y) :
    dist (H.gamma x) (H.gamma y) ≤
      dist ((asDir d).enter 0 x) ((asDir d).enter 0 y) := by
  refine (Dense.denseRange_val H).induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  rintro ⟨x,_,hx⟩ ⟨y,_,hy⟩
  refine ge_of_tendsto ((asDir d).dist_enter 0 x y) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  refine le_of_forall_pos_le_add ?_
  intro ε he
  exact le_of_tendsto ((H.rep_gamma x).dist_lim (H.rep_gamma y))
    (transverse_le (R.step_contract (.of_forall hx) (.of_forall hy) hs he))

lemma project (x) (s : ℝ) (hx : shaded R d x) :
    dist (((R.dir d).long 0).shift s 0) (H.gamma x) ^ 2 ≤
      s^2 * dist 0 d ^ 2 + dist 0 x ^ 2 - 2 * s * pair x d := by
  obtain ⟨_, hx⟩ := hx
  let f t := R.defect x (scale t d)
  obtain ⟨c,h⟩ : ∃ c, Tendsto f atTop (𝓝 c) :=
    R.defect_scale_limit (fun t _ => hx t)
  have k (a : ℝ) : Tendsto (fun t => a + 2 * (f t - f (t+s)))
      (transverseFilter : Filter ℝ) (𝓝 a) := by
    simpa using ((((h.sub (h.comp (tendsto_atTop_add_const_right _ s tendsto_id))).const_mul 2)
      |>.const_add a).mono_left transverse_le)
  rw [← (R.dir d).enter_base, Direction.long_shift_enter]
  apply le_of_tendsto_of_tendsto
    ((((R.dir d).rep_enterBack 0 s 0).dist_lim (H.rep_gamma x)).pow 2) (k _)
  apply transverse_le
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (-s)] with t ht ts
  rw [R.dir_flow]
  simpa only [add_sub_cancel_left] using R.step_proj d x (show 0 ≤ t+s by linarith) ht

lemma coord_gamma (x) :
    ((R.dir d).long 0).coord 0 (H.gamma x) = pair x d := by
  refine (Dense.denseRange_val H).induction_on x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  rintro ⟨x,hx⟩
  change ((R.dir d).long 0).coord 0 (H.gamma x) = pair x d
  have a := H.project x 1 hx
  have b := H.project x (-1) hx
  rw [Splitter.dist_shift_swap, Splitter.dist_shift_sq, Direction.long_speed,
    R.dir_speed, H.norm_gamma] at a b
  linarith only [a,b]

lemma dist_translated (x y) (s t) :
    dist (((R.dir d).long 0).shift s (H.gamma x))
        (((R.dir d).long 0).shift t (H.gamma y)) ≤
      dist ((asDir d).enterBack 0 s x) ((asDir d).enterBack 0 t y) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← Direction.long_shift_enter, ← Direction.long_shift_enter,
    Splitter.dist_shift_shift_sq, Splitter.dist_shift_shift_sq,
    ← ((R.dir d).long 0).coord_sub 0, ← ((asDir d).long 0).coord_sub 0,
    H.coord_gamma, H.coord_gamma, Direction.coord_enter_pair, Direction.coord_enter_pair,
    point_asDir, Direction.long_speed, Direction.long_speed, asDir_speed, R.dir_speed]
  exact add_le_add (add_le_add (pow_le_pow_left₀ dist_nonneg (H.dist_gamma x y) _) le_rfl) le_rfl

lemma exists_new :
    ∃ f : (asDir d).region 0 → (R.dir d).region 0,
      Continuous f ∧ ∀ a x, f ((asDir d).enterBack 0 a x) =
        ((R.dir d).long 0).shift a (H.gamma x) := by
  obtain ⟨f,c,h⟩ := ((asDir d).dense_enterBack 0).exists_continuous_of_dist
    (K := 1) (fun p => ((R.dir d).long 0).shift p.1 (H.gamma p.2))
    (fun i j => by rw [one_mul]; exact H.dist_translated ..)
  exact ⟨f,c,fun a x => h (a,x)⟩

def new := H.exists_new.choose

@[fun_prop] lemma continuous_new : Continuous H.new := H.exists_new.choose_spec.1

lemma new_rule (a x) : H.new ((asDir d).enterBack 0 a x) =
    ((R.dir d).long 0).shift a (H.gamma x) :=
  H.exists_new.choose_spec.2 a x

lemma new_enter (x) : H.new ((asDir d).enter 0 x) = H.gamma x := by
  simpa using H.new_rule 0 x

lemma dist_new (x y) : dist (H.new x) (H.new y) ≤ dist x y := by
  refine ((asDir d).dense_enterBack 0).induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  rintro ⟨a,x⟩ ⟨b,y⟩
  simp only [Function.uncurry_apply_pair, H.new_rule]
  exact H.dist_translated ..

lemma norm_new (x) : dist 0 (H.new x) = dist 0 x := by
  refine ((asDir d).dense_enterBack 0).induction_on x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  rintro ⟨a,x⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Function.uncurry_apply_pair, H.new_rule, ← Direction.long_shift_enter,
    Splitter.dist_shift_sq, Splitter.dist_shift_sq, H.norm_gamma, H.coord_gamma,
    Direction.norm_enter, Direction.coord_enter_pair, point_asDir, Direction.long_speed,
    Direction.long_speed, R.dir_speed, asDir_speed]

lemma new_long (a x) :
    H.new (((asDir d).long 0).shift a x) = ((R.dir d).long 0).shift a (H.new x) := by
  refine ((asDir d).dense_enterBack 0).induction_on x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  rintro ⟨b,x⟩
  rw [Function.uncurry_apply_pair, Direction.long_shift_enterBack, H.new_rule, H.new_rule,
    Splitter.shift_add]

omit H

end Cool

lemma unshrunk {Z : Type*} [MetricSpace Z] [CAT0 Z] (D : Direction Z) {o z : Z}
    (h : dist 0 (D.enter o z) = dist o z) {t} (ht : 0 ≤ t) :
    dist (D.flow o t) (D.flow z t) = dist o z := by
  refine (D.short ..).antisymm ?_
  simpa [h] using D.dist_enterBack_le o o z (t:=t) (a:=0) (b:=0)
    (by simpa) (by simpa)

lemma step_unshrunk (x)
    (h : ∀ s, 0 < s →
      dist 0 ((R.dir d).enter 0 (R (scale s x))) = dist 0 (R (scale s x)))
    {t} (ht : 0 ≤ t) :
    (R.dir d).flow (R x) t = R.step d t x := by
  let f := R (scale t d)
  let z s := (R.dir d).flow (R (scale s x)) t
  have hd {s} (hs : 0 ≤ s) : dist f (z s) = s * dist 0 x := by
    rcases hs.eq_or_lt with rfl|hs'
    · simp [z,f]
    simpa [z,f,dist_zero_scale hs] using unshrunk (R.dir d) (h _ hs') ht
  have ray : Ray z (dist 0 x) := by
    intro s u hs hu
    refine ((Direction.short ..).trans (R.ray x hs hu).le).antisymm ?_
    have e := abs_dist_sub_le (z s) (z u) f
    rwa [dist_comm _ f, dist_comm _ f, hd hs, hd hu, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg] at e
  have e : z 1 = (R.dir x).flow f 1 := by
    refine ray.unique ((R.dir x).ray f) (by simp [z,f])
      (C := t * (R.dir d).speed + dist 0 f) ?_ zero_le_one
    refine .of_forall fun s => ?_
    apply (dist_triangle _ ((R.dir x).flow 0 s) _).trans
    apply add_le_add _ (Direction.short ..)
    rw [dist_comm,R.dir_flow]
    exact ((R.dir d).dist_flow _ ht).le
  simpa only [z,f,Solar.step,scale_one] using e

lemma Cool.agree (H : Cool R d) (x)
    (h : ∀ s, 0 < s →
      dist 0 ((R.dir d).enter 0 (R (scale s x))) = dist 0 (R (scale s x))) :
    (R.dir d).enter 0 (R x) = H.new ((asDir d).enter 0 x) := by
  rw [H.new_enter]
  apply Subtype.ext
  exact (((R.dir d).rep_enter 0 (R x)).congr
    (transverse_le ((eventually_ge_atTop 0).mono (fun _ ht =>
      step_unshrunk R d x h ht)))).unique (H.rep_gamma x)

section

variable (g : Splitter X) (l : Splitter Y)
  (h : ∀ a x, R (g.shift a x) = l.shift a (R x))

private lemma pair_tau {Z : Type*} [MetricSpace Z] [CAT0 Z] [Zero Z]
    (s : Splitter Z) (x y : Z) (t) :
    pair (s.shift t x) y = pair x y + t * s.coord 0 y := by
  rw [pair,pair,dist_comm (s.shift t x),s.dist_shift_sq,s.dist_shift_sq,
    ← s.coord_sub 0 x y,dist_comm y x]
  ring

include h

omit [IsCone X] [CompleteSpace Y] in
lemma coord_R (x) : l.coord 0 (R x) = g.coord 0 x := by
  have hs : g.speed = l.speed := by
    rw [← g.dist_shift_one 0, ← R.norm, h,R.map_zero,l.dist_shift_one]
  have e := congrArg (· ^ 2) (R.norm (g.shift 1 x))
  rw [h, l.dist_shift_sq, g.dist_shift_sq, R.norm, hs] at e
  linarith only [e]

lemma J_tau (x) (y) (a) :
    R.J (g.shift a x) y = R.J x y + a * l.coord 0 y :=
  R.J_of_pair_add fun t ht => by
    rw [g.scale_shift ht,h,pair_tau,mul_assoc]

lemma defect_tau (x y) (a) : R.defect (g.shift a x) y = R.defect x y := by
  unfold Solar.defect
  rw [J_tau R g l h, pair_tau, coord_R R g l h]
  ring

end

omit [Lattice X] [Shifted X] in
lemma pair_increment (x) {z : (asDir d).region 0} {f} (hz : z.val.Rep f) :
    Tendsto (fun t => pair x (f t) - pair x (scale t d))
      (transverseFilter : Filter ℝ) (𝓝 (pair ((asDir d).enter 0 x) z)) := by
  let p := (asDir d).enter 0 x
  have e (s : ℝ) :
      Tendsto (fun t => dist (f t) ((asDir x).flow (scale t d) s))
        (transverseFilter : Filter ℝ) (𝓝 (dist z ((asDir p).flow 0 s))) := by
    unfold p
    rw [asDir_flow, plus_zero_left, Direction.scale_enter]
    exact (hz.dist_lim ((asDir d).rep_enter 0 (scale s x))).congr
      (fun t => by rw [asDir_flow,asDir_flow,plus_comm])
  rw [pair_comm, ← neg_neg (pair z p), ← asDir_bus]
  have k := (asDir p).bus_lim 0 z (hd := fun s _ => e s)
    (by simp [p])
  refine k.neg.congr (fun t => ?_)
  rw [← (asDir x).bus_sub 0,asDir_bus,asDir_bus,pair_comm (f t),pair_comm (scale t d)]
  ring

lemma Cool.J_increment (H : Cool R d) (x : X)
    (D : Direction ((R.dir d).region 0))
    (speed : D.speed = dist 0 x)
    (ray : ∀ s, D.flow 0 s = H.new ((asDir d).enter 0 (scale s x)))
    {z : (R.dir d).region 0} {f} (hz : z.val.Rep f) :
    Tendsto (fun t => R.J x (f t) - R.J x (R (scale t d)))
      (transverseFilter : Filter ℝ) (𝓝 (- D.bus 0 z)) := by
  have e (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun t => dist (f t) ((R.dir x).flow (R (scale t d)) s))
        (transverseFilter : Filter ℝ) (𝓝 (dist z (D.flow 0 s))) := by
    rw [ray,H.new_enter]
    exact (hz.dist_lim (H.rep_gamma (scale s x))).congr
      (fun t => by rw [Cool.step_scale R d hs x])
  have k := D.bus_lim 0 z (hd := e) (by simp [speed])
  refine k.neg.congr (fun t => ?_)
  rw [← (R.dir x).bus_sub 0,R.J_def,R.J_def]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
