module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Wind.Basin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Refraction
import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HSystem.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Extend

/-!
# The recentered system

Recenter simultaneously on the generic site and each local site.
Specialization (`through`) from the recentered generic geometry to the
recentered local one uses bounded defect against the chosen ray for
points of finite height. Check compatibility with iso action, tensor,
blocks and shifts. Thus a new system `harbor`.

Also record the increment relation on **defects** that will let us
transfer height bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Aim

open CAT _root_.Filter Filter Topology CategoryTheory MonoidalCategory

variable {P : Places} {G : Rig} {S : HSystem P G} (w : Aim S) (v : P)
  {A B T : G}

lemma scale_d (t : ℝ) (A) : S.h (scale t (w.d A)) = 0 := by
  rw [← scale_max, S.h_scale (le_max_right _ _), w.free, smul_zero]

lemma cool (A) : Cool (S.solar A v) (w.d A) := by
  refine (w.dense A).mono ?_
  intro x hx
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (show S.h x ≠ ⊤ from hx)
  refine ⟨a / P.weight v,fun t => ?_⟩
  rw [le_div_iff₀' (P.pos v), ← S.toSystem.Q_singleton, ← WithTop.coe_le_coe, ha]
  exact S.Q_le_h {v} (w.scale_d t A) x

def here : Wind S.gen where
  dir A := asDir (w.d A)
  act e t := by
    rw [asDir_flow, asDir_flow, plus_zero_left, plus_zero_left, Raw.act_scale, w.act]
  ten A B t := by
    simp only [asDir_flow,plus_zero_left]
    rw [Raw.ten_scale,w.ten]
  blk l t := by
    simp only [asDir_flow,plus_zero_left]
    rw [Raw.blk_scale,w.blk]
  centered A t := by
    rw [asDir_flow, plus_zero_left]
    exact (w.centered A).scale t

def there : Wind (S.loc v) where
  dir A := (S.solar A v).dir (w.d A)
  act e t := by
    simp only [Solar.dir_flow,System.solar_apply]
    rw [← S.R_act,Raw.act_scale,w.act]
  ten A B t := by
    simp only [Solar.dir_flow,System.solar_apply]
    rw [← S.R_ten,Raw.ten_scale,w.ten]
  blk l t := by
    simp only [Solar.dir_flow,System.solar_apply]
    rw [← S.R_blk,Raw.blk_scale,w.blk]
  centered A t := by
    rw [Solar.dir_flow,System.solar_apply,System.centered_R]
    exact (w.centered A).scale t

lemma here_flow (x : S.gen.pt A) (t) :
    w.here.flow x t = plus x (scale t (w.d A)) := rfl

lemma here_zero (t) (A) : w.here.flow (0 : S.gen.pt A) t = scale t (w.d A) := plus_zero_left _

lemma there_zero (t) (A) :
    (w.there v).flow (0 : (S.loc v).pt A) t = S.R v (scale t (w.d A)) :=
  (S.solar A v).dir_flow ..

lemma here_speed (A) : (w.here.dir A).speed = dist 0 (w.d A) := rfl

lemma there_speed (A) : ((w.there v).dir A).speed = dist 0 (w.d A) :=
  (S.solar A v).dir_speed _

lemma h_flow (x : S.gen.pt A) (t) : S.h (w.here.flow x t) ≤ S.h x := by
  rw [here_flow]
  exact (S.h_plus ..).trans (by rw [w.scale_d,add_zero])

def through : w.here.coast.pt A → (w.there v).coast.pt A := (w.cool v A).new

lemma continuous_through (A) : Continuous (w.through v (A := A)) :=
  (w.cool v A).continuous_new

lemma through_dist (x y : w.here.coast.pt A) :
    dist (w.through v x) (w.through v y) ≤ dist x y :=
  (w.cool v A).dist_new x y

lemma through_norm (x : w.here.coast.pt A) :
    dist 0 (w.through v x) = dist 0 x :=
  (w.cool v A).norm_new x

lemma through_tau (a) (x : w.here.coast.pt A) :
    w.through v ((w.here.tau A).shift a x) =
      ((w.there v).tau A).shift a (w.through v x) :=
  (w.cool v A).new_long a x

lemma agree (x : S.gen.pt A)
    (h : ∀ s, 0 < s →
      dist 0 ((w.there v).ride 0 (S.R v (scale s x))) = dist 0 (S.R v (scale s x))) :
    (w.there v).ride 0 (S.R v x) = w.through v (w.here.ride 0 x) :=
  (w.cool v A).agree _ _ x h

def step (x : S.gen.pt A) (t : ℝ) := (S.solar A v).step (w.d A) t x

lemma step_eq (x : S.gen.pt A) (t) :
    w.step v x t = ((S.solar A v).dir x).flow ((w.there v).flow 0 t) 1 := by
  rw [there_zero]
  rfl

lemma step_act (e : A ≅ B) (x : S.gen.pt A) (t) :
    e ◃ w.step v x t = w.step v (e ◃ x) t := by
  rw [step_eq, step_eq, flowing_act e (E := (S.solar B v).dir (e ◃ x)),
    (w.there v).act_flow, Raw.act_zero]
  intro u
  simp only [Solar.dir_flow,System.solar_apply]
  rw [← S.R_act, Raw.act_scale]

lemma step_ten (x : S.gen.pt A) (y : S.gen.pt B) (t) :
    w.step v x t ⊗ₛ w.step v y t = w.step v (x ⊗ₛ y) t := by
  rw [step_eq, step_eq, step_eq, flowing_ten (F := (S.solar _ v).dir (x ⊗ₛ y)),
    (w.there v).ten_flow, Raw.ten_zero_zero]
  intro u
  simp only [Solar.dir_flow,System.solar_apply]
  rw [← S.R_ten, Raw.ten_scale]

lemma step_blk (l : SumFrame A B T) (x : S.gen.pt A) (y : S.gen.pt B) (t) :
    l⟬w.step v x t,w.step v y t⟭ = w.step v l⟬x,y⟭ t := by
  rw [step_eq, step_eq, step_eq, flowing_blk l (F := (S.solar T v).dir l⟬x,y⟭),
    (w.there v).blk_flow, Raw.blk_zero]
  intro u
  simp only [Solar.dir_flow,System.solar_apply]
  rw [← S.R_blk, Raw.blk_scale]

lemma step_shift (a) (x : S.gen.pt A) (t) :
    shift a (w.step v x t) = w.step v (shift a x) t := by
  rw [step_eq, step_eq]
  have h (s : ℝ) (hs : 0 ≤ s) :
      ((S.solar A v).dir (shift a x)).flow 0 s =
        shift (s*a) (((S.solar A v).dir x).flow 0 s) := by
    rw [Solar.dir_flow,Solar.dir_flow,scale_shift hs,Solar.map_shift]
  rw [flow_shift_dir _ _ a 0 h _ zero_le_one,one_mul]

lemma rep (x : S.gen.pt A) : (w.there v).Rep (w.through v (w.here.ride 0 x)) (w.step v x) := by
  have e : w.through v (w.here.ride 0 x) = (w.cool v A).gamma x :=
    (w.cool v A).new_enter x
  rw [e]
  exact (w.cool v A).rep_gamma x

lemma through_act (e : A ≅ B) (x : w.here.coast.pt A) :
    e ◃ w.through v x = w.through v (e ◃ x) := by
  refine w.here.ind x ?_ ?_
  · exact Wind.closed_comm (w.here.coast.continuous_act e) ((w.there v).coast.continuous_act e)
      (w.continuous_through v A) (w.continuous_through v B)
  intro a x
  rw [← Wind.tau_pi, through_tau, Wind.tau_act, Wind.tau_act,
    through_tau, ← Wind.ride_act]
  exact congrArg _ (((w.rep v x).act e).eq (w.rep v _) (w.step_act v e x))

lemma through_shift (t) (x : w.here.coast.pt A) :
    shift t (w.through v x) = w.through v (shift t x) := by
  refine w.here.ind x ?_ ?_
  · exact Wind.closed_comm (f := shift t) (g := shift t) (by fun_prop) (by fun_prop)
      (w.continuous_through v A) (w.continuous_through v A)
  intro a x
  rw [← Wind.tau_pi, through_tau, Wind.tau_shift, Wind.tau_shift,
    through_tau, ← Wind.ride_shift]
  exact congrArg _ (((w.rep v x).shift t).eq (w.rep v _) (w.step_shift v t x))

lemma through_ten (x : w.here.coast.pt A) (y : w.here.coast.pt B) :
    w.through v x ⊗ₛ w.through v y = w.through v (x ⊗ₛ y) := by
  refine w.here.ind₂ x y ?_ ?_
  · exact Wind.closed_comm₂ (w.here.coast.continuous_ten A B) ((w.there v).coast.continuous_ten A B)
      (w.continuous_through v A) (w.continuous_through v B) (w.continuous_through v _)
  intro a x y
  rw [← Wind.tau_pi, ← Wind.tau_pi _ a y, through_tau, through_tau, Wind.tau_ten, Wind.tau_ten,
    through_tau, ← Wind.ride_ten]
  exact congrArg _ (((w.rep v x).ten (w.rep v y)).eq (w.rep v _) (w.step_ten v x y))

lemma through_blk (l : SumFrame A B T) (x : w.here.coast.pt A) (y : w.here.coast.pt B) :
    l⟬w.through v x,w.through v y⟭ = w.through v l⟬x,y⟭ := by
  refine w.here.ind₂ x y ?_ ?_
  · exact Wind.closed_comm₂ (w.here.coast.continuous_blk l) ((w.there v).coast.continuous_blk l)
      (w.continuous_through v A) (w.continuous_through v B) (w.continuous_through v T)
  intro a x y
  rw [← Wind.tau_pi, ← Wind.tau_pi _ a y, through_tau, through_tau, Wind.tau_blk, Wind.tau_blk,
    through_tau, ← Wind.ride_blk]
  exact congrArg _ (((w.rep v x).blk (w.rep v y) l).eq (w.rep v _) (w.step_blk v l x y))

/-- The recentered system. -/
abbrev harbor : System P G where
  gen := w.here.coast
  loc v := (w.there v).coast
  R := w.through
  dist_R := w.through_dist
  norm_R := w.through_norm
  R_shift _ _ _ _ := (w.through_shift ..).symm
  R_act _ _ _ _ _ := (w.through_act ..).symm
  R_ten _ _ _ _ _ := (w.through_ten ..).symm
  R_blk _ _ _ _ _ _ _ := (w.through_blk ..).symm

lemma defect_tau (a) (x y : w.here.coast.pt A) :
    (w.harbor.solar A v).defect ((w.here.tau A).shift a x) y =
      (w.harbor.solar A v).defect x y :=
  Recenter.defect_tau (w.harbor.solar A v) (w.here.tau A) ((w.there v).tau A)
    (w.through_tau v) _ _ _

lemma J_lim (x : S.gen.pt A) {z : (w.there v).coast.pt A} {g} (hz : (w.there v).Rep z g) :
    Tendsto (fun t => (S.solar A v).J x (g t) - (S.solar A v).J x (S.R v (scale t (w.d A))))
      (transverseFilter : Filter ℝ) (𝓝 ((w.harbor.solar A v).J (w.here.ride 0 x) z)) := by
  rw [Solar.J_def]
  let D := (w.harbor.solar A v).dir (w.here.ride 0 x)
  have s : D.speed = dist 0 x := (Solar.dir_speed ..).trans (w.here.norm_pi x)
  have r (t) : D.flow 0 t = w.through v (w.here.ride 0 (scale t x)) := by
    rw [← w.here.scale_pi]
    exact Solar.dir_flow ..
  exact (w.cool v A).J_increment _ _ x D s r (z := z) hz

lemma pair_lim (x : S.gen.pt A) {z : w.here.coast.pt A} {f} (hz : w.here.Rep z f) :
    Tendsto (fun t => pair x (f t) - pair x (scale t (w.d A)))
      (transverseFilter : Filter ℝ) (𝓝 (pair (w.here.ride 0 x) z)) :=
  pair_increment (w.d A) x (z := z) hz

lemma defect_lim (x : S.gen.pt A) {z : w.here.coast.pt A} {f}
    (hz : w.here.Rep z f) (hv : (w.there v).Rep (w.through v z) (fun t => S.R v (f t))) :
    Tendsto
      (fun t => (S.solar A v).defect x (f t) - (S.solar A v).defect x (scale t (w.d A)))
      (transverseFilter : Filter ℝ)
      (𝓝 ((w.harbor.solar A v).defect (w.here.ride 0 x) z)) :=
  ((w.J_lim v x hv).sub (w.pair_lim x hz)).congr (fun t => by
    rw [Solar.defect, Solar.defect, System.solar_apply, System.solar_apply]
    ring)

/-! ## Height

Instead of passing directly to an envelope, we check finite test
demands; the maximalization theorem then takes care of convexity
and semicontinuity.

The test points are compatible under continuation at all sites.
More: for the generic test `m'` in the new system there is a
representative `f t` of height zero (each t) such that `S.R v (f t)`
represents the new specialization of `m'`. Thus the demand against
`m'`, on continued `x`, is the ultralimit of **increments** of old
demand. But the positive term alone is bounded by the height of x,
since it is demand against `f t`.
-/

lemma pi_test {X : Raw G} [X.Geo] (W : Wind X) (m : Test A) :
    W.ride 0 (m.eval X) = m.eval W.coast := by
  induction m <;> simp only [Test.eval_zero, Test.eval_shift, Test.eval_act, Test.eval_blk,
    Test.eval_ten, Wind.pi_zero, Wind.ride_shift, Wind.ride_act, Wind.ride_blk, Wind.ride_ten, *]

private lemma sh_flow {X : Raw G} [X.Geo] (W : Wind X) (a) (x : X.pt A) (t) :
    W.flow (shift a x) t = shift a (W.flow x t) :=
  flow_shift ..

lemma test_R (m : Test A) (t) :
    S.R v (w.here.flow (m.eval S.gen) t) = (w.there v).flow (m.eval (S.loc v)) t := by
  induction m with
  | zero A => rw [Test.eval_zero,Test.eval_zero,here_zero,there_zero]
  | shift _ _ h =>
    rw [Test.eval_shift,Test.eval_shift,sh_flow,sh_flow,S.R_shift,h]
  | act _ _ h =>
    rw [Test.eval_act,Test.eval_act,← Wind.act_flow,← Wind.act_flow,S.R_act,h]
  | blk _ _ _ h k =>
    rw [Test.eval_blk,Test.eval_blk,← Wind.blk_flow,← Wind.blk_flow,S.R_blk,h,k]
  | ten _ _ h k =>
    rw [Test.eval_ten,Test.eval_ten,← Wind.ten_flow,← Wind.ten_flow,S.R_ten,h,k]

lemma test_reps (m : Test A) :
    (w.there v).Rep (w.through v (m.eval w.here.coast))
      (fun t => S.R v (w.here.flow (m.eval S.gen) t)) := by
  have e : w.through v (m.eval w.here.coast) = m.eval (w.there v).coast :=
    w.harbor.R_test v m
  rw [e, ← pi_test]
  exact ((w.there v).rep_pi _).congr (.of_forall fun t => (w.test_R v m t).symm)

lemma Q_lim (u : Finset P) (a) (x : S.gen.pt A) (m : Test A) :
    Tendsto
      (fun t => S.Q u x (w.here.flow (m.eval S.gen) t) - S.Q u x (scale t (w.d A)))
      (transverseFilter : Filter ℝ)
      (𝓝 (w.harbor.Q u (w.here.ride a x) (m.eval w.here.coast))) := by
  simp only [System.Q, ← Finset.sum_sub_distrib, ← mul_sub]
  refine tendsto_finsetSum _ (fun v _ => Tendsto.const_mul _ ?_)
  rw [← Wind.tau_pi, w.defect_tau v]
  exact w.defect_lim v x (by rw [← pi_test]; exact w.here.rep_pi _) (w.test_reps v m)

def Bound (y : w.harbor.gen.pt A) (c : ℝ) : Prop :=
  ∃ (a : ℝ) (x : S.gen.pt A), w.here.ride a x = y ∧ S.h x ≤ ↑c

lemma admissible : w.harbor.Admissible w.Bound where
  test m := ⟨0,m.eval S.gen,pi_test w.here m,by rw [S.h_test,WithTop.coe_zero]⟩
  ten := by
    rintro _ _ _ _ c d ⟨a,x,rfl,h⟩ ⟨b,y,rfl,k⟩
    refine ⟨min a b,w.here.flow x (a-min a b) ⊗ₛ w.here.flow y (b-min a b),?_,?_⟩
    · rw [Wind.ride_ten,w.here.ride_early x (min_le_left a b),w.here.ride_early y (min_le_right a b)]
    · rw [S.h_ten,WithTop.coe_add]
      exact add_le_add ((w.h_flow ..).trans h) ((w.h_flow ..).trans k)
  bound := by
    rintro _ _ c ⟨a,x,rfl,h⟩ u m
    apply le_of_tendsto' (w.Q_lim u a x m)
    intro t
    have e : S.h (w.here.flow (m.eval S.gen) t) = 0 :=
      le_antisymm ((w.h_flow ..).trans_eq (S.h_test m)) (S.h_nonneg _)
    exact (sub_le_self _ (S.toSystem.Q_nonneg ..)).trans
      (WithTop.coe_le_coe.mp ((S.Q_le_h u e x).trans h))

lemma exists_height :
    ∃ h, w.harbor.Maximal h ∧ ∀ {A} (a) (x : S.gen.pt A), h (w.here.ride a x) ≤ S.h x := by
  obtain ⟨h,b,c⟩ := w.admissible.exists_maximal
  exact ⟨h,b,fun a x => Cost.upper (fun _ he => c ⟨a,x,rfl,he.le⟩)⟩

abbrev port : HSystem P G where
  toSystem := w.harbor
  h := w.exists_height.choose
  maximal := w.exists_height.choose_spec.1

lemma h_ride (a) (x : S.gen.pt A) : w.port.h (w.here.ride a x) ≤ S.h x :=
  w.exists_height.choose_spec.2 a x

lemma port_dense (A) : Dense {x : w.port.gen.pt A | w.port.h x ≠ ⊤} := by
  intro x
  refine w.here.ind x isClosed_closure ?_
  intro a y
  exact map_mem_closure (w.here.continuous_ride a A) (w.dense A y) (fun z hz =>
    ((w.h_ride a z).trans_lt (lt_top_iff_ne_top.2 hz)).ne)

lemma agree_still (h : ((w.there v).dir A).speed = 0) (x : S.gen.pt A) :
    (w.there v).ride 0 (S.R v x) = w.through v (w.here.ride 0 x) := by
  apply agree
  intro s _
  rw [← Wind.pi_zero, Wind.still_dist _ h]

/-- Retain a system in the zero-speed part. -/
def retain {H : Rig} {U : HSystem P H} {c : ℝ}
    (f : U.Embedding S c) (h : ∀ A, w.d (f.F.obj A) = 0) :
    U.Embedding w.port c where
  F := f.F
  cnt_obj := f.cnt_obj
  gen := w.here.retain f.gen (fun _ => by rw [here_speed,h,dist_self])
  loc v := (w.there v).retain (f.loc v) (fun _ => by rw [there_speed,h,dist_self])
  map_R v _ x := by
    change (w.there v).ride 0 ((f.loc v).map (U.R v x)) = _
    rw [f.map_R]
    exact w.agree_still v (by rw [there_speed,h,dist_self]) (f.gen.map x)
  h_le x := (w.h_ride 0 (f.gen.map x)).trans (f.h_le x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Aim
