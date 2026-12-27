module

public import OAI.NumberTheory.BirchSwinnertonDyer.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.Splitter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open Set _root_.Filter Filter Topology

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.DenseRange.exists_continuous_of_dist {ι X Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {e : ι → X} (he : DenseRange e) (f : ι → Y) {K : ℝ}
    (h : ∀ i j, dist (f i) (f j) ≤ K * dist (e i) (e j)) :
    ∃ g : X → Y, Continuous g ∧ ∀ i, g (e i) = f i := by
  let := PseudoMetricSpace.induced e ‹_›
  have hi : IsUniformInducing e := ⟨rfl⟩
  have hf : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε/(|K|+1), by positivity, fun {i j} hij => (h i j).trans_lt ?_⟩
    change K * dist i j < ε
    rw [lt_div_iff₀' (by positivity)] at hij
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) dist_nonneg) hij
  exact ⟨_, (uniformContinuous_uniformly_extend hi he hf).continuous,
    uniformly_extend_of_ind hi he hf⟩

def transverseFilter : Ultrafilter ℝ := Ultrafilter.of atTop

theorem transverse_le : (transverseFilter : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

namespace Direction

variable {X : Type*} [MetricSpace X] (D : Direction X) (o : X)

/-- Dense charts for the synchronized transverse space. -/
def region : Set (UL transverseFilter (D.flow o)) :=
  closure (range (fun p : ℝ × X => UL.mk _ _ (fun t => D.flow p.2 (t+p.1))))

theorem isClosed_region : IsClosed (D.region o) := isClosed_closure

instance : CompleteSpace (UL transverseFilter (D.flow o)) := by
  choose f hf using (fun t : ℝ => exists_nat_gt t)
  refine UL.complete ⟨f, tendsto_atTop.2 fun n => transverse_le ?_⟩
  filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
  exact_mod_cast ht.trans (hf t).le

instance : CompleteSpace (D.region o) := (D.isClosed_region o).isComplete.completeSpace_coe

def enterBack (a : ℝ) (x : X) : D.region o :=
  ⟨_, subset_closure ⟨(a,x),rfl⟩⟩

theorem dense_enterBack : DenseRange (Function.uncurry (D.enterBack o)) := by
  intro p
  rw [closure_subtype, ← range_comp]
  exact p.property

theorem rep_enterBack (a : ℝ) (x : X) :
    (D.enterBack o a x).val.Rep (fun t => D.flow x (t+a)) := by
  apply UL.Bd.rep
  refine ⟨|a| * D.speed + dist x o, transverse_le ?_⟩
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop (0:ℝ)] with t ha ht
  apply (dist_triangle _ (D.flow x t) _).trans
  rw [D.ray _ (by linarith) ht, add_sub_cancel_left]
  exact add_le_add le_rfl (D.short ..)

def enter (x : X) : D.region o := D.enterBack o 0 x

@[simp] theorem enterBack_zero (x : X) : D.enterBack o 0 x = D.enter o x := rfl

theorem rep_enter (x : X) : (D.enter o x).val.Rep (D.flow x) := by
  simpa using D.rep_enterBack o 0 x

theorem zero_mem_region : 0 ∈ D.region o := by
  rw [← (D.rep_enter o o).unique UL.rep_zero]
  exact (D.enter o o).property

instance : Zero (D.region o) := ⟨⟨0,D.zero_mem_region o⟩⟩

@[simp] theorem val_zero : (0 : D.region o).val = 0 := rfl

@[simp] theorem enter_base : D.enter o o = 0 :=
  Subtype.ext ((D.rep_enter o o).unique UL.rep_zero)

theorem short_enterBack (a : ℝ) (x y : X) :
    dist (D.enterBack o a x) (D.enterBack o a y) ≤ dist x y :=
  le_of_tendsto' ((D.rep_enterBack o a x).dist_lim (D.rep_enterBack o a y))
    (fun _ => D.short ..)

theorem short_enter (x y : X) :
    dist (D.enter o x) (D.enter o y) ≤ dist x y :=
  D.short_enterBack o 0 x y

theorem line_enterBack (x : X) (a b : ℝ) :
    dist (D.enterBack o a x) (D.enterBack o b x) = |a-b| * D.speed := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((D.rep_enterBack o a x).dist_lim (D.rep_enterBack o b x))
    tendsto_const_nhds
  apply transverse_le
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop (-b)] with t ha hb
  rw [D.ray _ (by linarith) (by linarith), add_sub_add_left_eq_sub]

variable [CAT0 X]

theorem enterBack_flow (x : X) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    D.enterBack o a (D.flow x t) = D.enterBack o (a+t) x := by
  apply Subtype.ext
  exact (D.rep_enterBack o a _).unique ((D.rep_enterBack o (a+t) _).congr (transverse_le (by
    filter_upwards [eventually_ge_atTop (-a)] with s hs
    rw [← D.flow_add _ ht (by linarith), ← add_assoc, add_comm t])))

theorem enterBack_rebase (x : X) {a t : ℝ} (h : 0 ≤ t+a) :
    D.enterBack o (-t) (D.flow x (t+a)) = D.enterBack o a x := by
  rw [D.enterBack_flow _ _ _ h, neg_add_cancel_left]

theorem dist_enterBack_le (x y : X) {a b t : ℝ} (h : 0 ≤ t+a) (h' : 0 ≤ t+b) :
    dist (D.enterBack o a x) (D.enterBack o b y) ≤
      dist (D.flow x (t+a)) (D.flow y (t+b)) := by
  rw [← D.enterBack_rebase _ _ h, ← D.enterBack_rebase _ _ h']
  exact D.short_enterBack ..

theorem dist_enterBack (x y : X) (a b : ℝ) :
    Tendsto (fun t => dist (D.flow x (t+a)) (D.flow y (t+b))) atTop
      (𝓝 (dist (D.enterBack o a x) (D.enterBack o b y))) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop (-b)] with t ha hb
    exact hc.trans_le (D.dist_enterBack_le _ _ _ (by linarith) (by linarith))
  intro c hc
  have hd := (D.rep_enterBack o a x).dist_lim (D.rep_enterBack o b y)
  obtain ⟨s, hs, ha, hb⟩ := ((hd.eventually (gt_mem_nhds hc)).and
    (((eventually_ge_atTop (-a)).and (eventually_ge_atTop (-b))).filter_mono transverse_le)).exists
  filter_upwards [eventually_ge_atTop s] with t ht
  apply lt_of_le_of_lt _ hs
  rw [show t+a = s+a+(t-s) by ring, show t+b = s+b+(t-s) by ring,
    D.flow_add _ (by linarith) (sub_nonneg.mpr ht),
    D.flow_add _ (by linarith) (sub_nonneg.mpr ht)]
  exact D.short ..

theorem dist_enter (x y : X) :
    Tendsto (fun t => dist (D.flow x t) (D.flow y t)) atTop
      (𝓝 (dist (D.enter o x) (D.enter o y))) := by
  simpa using D.dist_enterBack o x y 0 0

private theorem enter_mix_aux (x y : X) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Tendsto (fun t => (D.enterBack o (-t) (mix s (D.flow x (t+a)) (D.flow y (t+b)))).val)
      atTop (𝓝 (mix s (D.enterBack o a x).val (D.enterBack o b y).val)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := (((D.dist_enterBack o x y a b).pow 2).sub
      (tendsto_const_nhds (x:= (dist (D.enterBack o a x) (D.enterBack o b y))^2))).const_mul (s*(1-s))
  rw [sub_self,mul_zero] at hd
  filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos hε)),
    eventually_ge_atTop (-a), eventually_ge_atTop (-b)] with t hd ha hb
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine (dist_mix_sq_le hs ..).trans_lt (lt_of_le_of_lt ?_ hd)
  rw [← D.enterBack_rebase o x (show 0 ≤ t+a by linarith),
    ← D.enterBack_rebase o y (show 0 ≤ t+b by linarith)]
  rw [mul_sub _ (_^2)]
  apply sub_le_sub _ le_rfl
  rw [dist_comm]
  simp only [← Subtype.dist_eq]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (D.short_enterBack ..) 2)
      (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (D.short_enterBack ..) 2) hs.1))
  rw [dist_mix_left hs, dist_mix_right hs]
  exact le_of_eq (by ring)

instance : MixClosed (D.region o) where
  mix_mem {s} hs {x y} hx hy := by
    suffices ∀ a b : D.region o, mix s a.val b.val ∈ D.region o from this ⟨_,hx⟩ ⟨_,hy⟩
    intro p q
    refine (D.dense_enterBack o).induction_on₂ ?_ ?_ p q
    · exact (D.isClosed_region o).preimage (by fun_prop)
    rintro ⟨a,x⟩ ⟨b,y⟩
    apply (D.isClosed_region o).mem_of_tendsto (D.enter_mix_aux o x y a b hs)
    exact Eventually.of_forall fun _ => Subtype.property _

theorem enter_mix_lim (x y : X) (a b s : ℝ) :
    Tendsto (fun t => D.enterBack o (-t) (mix s (D.flow x (t+a)) (D.flow y (t+b))))
      atTop (𝓝 (mix s (D.enterBack o a x) (D.enterBack o b y))) := by
  rw [tendsto_subtype_rng]
  simpa using D.enter_mix_aux o x y a b (clip_mem s)

theorem exists_long :
    ∃ S : Splitter (D.region o), S.speed = D.speed ∧
      ∀ s a x, S.shift s (D.enterBack o a x) = D.enterBack o (s+a) x := by
  have hd (s a b : ℝ) (x y : X) :
      dist (D.enterBack o (s+a) x) (D.enterBack o (s+b) y) =
        dist (D.enterBack o a x) (D.enterBack o b y) := by
    apply tendsto_nhds_unique (D.dist_enterBack ..)
    simpa only [Function.comp_def, add_assoc, id_eq] using
      (D.dist_enterBack o x y a b).comp (tendsto_atTop_add_const_right _ s tendsto_id)
  have h (s : ℝ) := (D.dense_enterBack o).exists_continuous_of_dist (K:=1)
    (fun p => D.enterBack o (s+p.1) p.2) (fun p q => by rw [hd,one_mul]; rfl)
  choose sh cont he using h
  refine ⟨⟨sh, D.speed, ?_, ?_, ?_⟩, rfl, fun s a x => he s (a,x)⟩
  · intro p
    refine (D.dense_enterBack o).induction_on p (isClosed_eq (cont _) continuous_id') ?_
    intro i; rw [he, zero_add]; rfl
  · intro p s t
    refine (D.dense_enterBack o).induction_on p
      (isClosed_eq ((cont _).dist (cont _)) continuous_const) ?_
    intro i
    rw [he, he, D.line_enterBack, add_sub_add_right_eq_sub]
  · intro p q s
    refine (D.dense_enterBack o).induction_on₂ ?_ ?_ p q
    · apply isClosed_le <;> fun_prop
    intro i j
    rw [he, he, hd]
    exact le_rfl

/-- Longitudinal splitting. -/
def long : Splitter (D.region o) := (D.exists_long o).choose

@[simp] theorem long_speed : (D.long o).speed = D.speed :=
  (D.exists_long o).choose_spec.1

theorem long_shift_enterBack (s a : ℝ) (x : X) :
    (D.long o).shift s (D.enterBack o a x) = D.enterBack o (s+a) x :=
  (D.exists_long o).choose_spec.2 s a x

theorem long_shift_enter (s : ℝ) (x : X) :
    (D.long o).shift s (D.enter o x) = D.enterBack o s x := by
  simpa using D.long_shift_enterBack o s 0 x

theorem enter_flow (x : X) {t : ℝ} (ht : 0 ≤ t) :
    D.enter o (D.flow x t) = (D.long o).shift t (D.enter o x) := by
  rw [long_shift_enter, ← enterBack_zero, enterBack_flow _ _ _ _ ht, zero_add]

theorem rep_long_shift_zero {s : ℝ} (hs : 0 ≤ s) :
    ((D.long o).shift s 0).val.Rep (fun t => D.flow (D.flow o t) s) := by
  rw [← D.enter_base o, long_shift_enter]
  apply (D.rep_enterBack ..).congr
  apply transverse_le
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using D.flow_add o ht hs

theorem long_coord_lim {p : D.region o} {x : ℝ → X} (hx : p.val.Rep x) :
    Tendsto (fun t => -D.bus (D.flow o t) (x t)) (transverseFilter : Filter ℝ)
      (𝓝 ((D.long o).coord 0 p)) := by
  apply Tendsto.neg
  refine bus_lim _ _ _ ?_ ?_
  · simp only [Splitter.dir_speed, long_speed]; exact tendsto_const_nhds
  intro s hs
  rw [Splitter.dir_flow _ _ hs]
  exact hx.dist_lim (D.rep_long_shift_zero o hs)

theorem long_coord_enter (x : X) :
    (D.long o).coord 0 (D.enter o x) = -D.bus o x := by
  apply tendsto_nhds_unique_of_eventuallyEq (D.long_coord_lim o (D.rep_enter o x))
    tendsto_const_nhds
  apply transverse_le
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← D.bus_sub o, bus_flow _ _ _ ht, bus_flow _ _ _ ht, bus_self]
  ring

omit [CAT0 X] in
@[fun_prop] theorem continuous_enter : Continuous (D.enter o) := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  exact fun ε h => ⟨ε,h,fun {_ _} h => (D.short_enter ..).trans_lt h⟩

@[fun_prop] theorem continuous_enterBack {ι : Type*} [TopologicalSpace ι]
    {a : ι → ℝ} {x : ι → X} (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun i => D.enterBack o (a i) (x i)) := by
  simp only [← long_shift_enter]
  fun_prop

theorem dist_enter_eq_of_zero (h : D.speed = 0) (x y : X) :
    dist (D.enter o x) (D.enter o y) = dist x y := by
  have := Nonempty.intro o
  obtain rfl := D.speed_eq_zero.mp h
  exact tendsto_nhds_unique (Direction.dist_enter 0 o x y) tendsto_const_nhds

theorem surjective_enter_of_zero [CompleteSpace X] (h : D.speed = 0) :
    Function.Surjective (D.enter o) := by
  have hd : DenseRange (D.enter o) := by
    refine (D.dense_enterBack o).mono ?_
    rintro _ ⟨⟨a,x⟩,rfl⟩
    refine ⟨x, dist_eq_zero.mp ?_⟩
    simpa [h] using D.line_enterBack o x 0 a
  obtain ⟨g,c,e⟩ := hd.exists_continuous_of_dist (K:=1) id (fun i j => by
    rw [D.dist_enter_eq_of_zero o h, one_mul]; exact le_rfl)
  intro p
  refine ⟨g p, hd.induction_on p ?_ ?_⟩
  · exact isClosed_eq ((D.continuous_enter o).comp c) continuous_id
  · intro i; rw [e]; rfl

variable [Zero X] [IsCone X]

@[simp] theorem norm_enter (x : X) : dist 0 (D.enter 0 x) = dist 0 x := by
  rw [← D.enter_base]
  refine tendsto_nhds_unique (D.dist_enter ..) (tendsto_const_nhds.congr (fun t => ?_))
  rw [flow_eq_plus, flow_eq_plus, plus_zero_left, plus_comm, dist_plus]

theorem coord_enter_pair (x : X) :
    (D.long 0).coord 0 (D.enter 0 x) = pair x D.point := by
  rw [long_coord_enter,bus_eq_neg_pair,neg_neg]

private theorem ray_enter (x : X) :
    Ray (fun s => D.enter 0 (scale s x)) (dist 0 x) := by
  intro s t hs ht
  apply le_antisymm ((D.short_enter ..).trans (ray_scale x hs ht).le)
  rw [← abs_of_nonneg (dist_nonneg (x:=0) (y:=x)), ← abs_mul, sub_mul,
    ← dist_zero_scale hs, ← dist_zero_scale ht, ← D.norm_enter (scale s x),
    ← D.norm_enter (scale t x)]
  rw [dist_comm 0, dist_comm 0]
  exact abs_dist_sub_le _ _ _

private theorem ray_enterBack (a : ℝ) (x : X) :
    Ray (fun s => D.enterBack 0 (s*a) (scale s x)) (dist 0 (D.enterBack 0 a x)) := by
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  simp only [← long_shift_enter]
  rw [Splitter.dist_shift_shift_sq, ← (D.long 0).coord_sub 0, coord_enter_pair, coord_enter_pair,
    pair_scale_left hs, pair_scale_left ht, ray_enter _ _ hs ht, mul_pow, sq_abs, mul_pow, sq_abs,
    Splitter.dist_shift_sq, coord_enter_pair, norm_enter]
  ring

private theorem dilation_enterBack {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) (x y : X) :
    dist (D.enterBack 0 (s*a) (scale s x)) (D.enterBack 0 (s*b) (scale s y)) =
      s * dist (D.enterBack 0 a x) (D.enterBack 0 b y) := by
  rcases hs.eq_or_lt with h|h
  · subst s; simp
  apply tendsto_nhds_unique_of_eventuallyEq
    ((D.dist_enterBack ..).comp (tendsto_id.const_mul_atTop h))
    ((D.dist_enterBack ..).const_mul s)
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop (-b)] with t ha hb
  simp only [Function.comp_apply, id_eq, ← mul_add, flow_eq_plus]
  rw [← dist_scale_scale hs, scale_plus, scale_plus, scale_scale hs (by linarith),
    scale_scale hs (by linarith)]

instance : IsCone (D.region 0) := by
  have hd (s : ℝ) :=
    (D.dense_enterBack 0).exists_continuous_of_dist (K:=max s 0)
      (fun p => D.enterBack 0 (max s 0*p.1) (scale (max s 0) p.2))
      (fun p q => (D.dilation_enterBack (le_max_right s 0) ..).le)
  choose f cont he using hd
  have hf {s : ℝ} (hs : 0 ≤ s) (a x) :
      f s (D.enterBack 0 a x) = D.enterBack 0 (s*a) (scale s x) := by
    simpa [max_eq_left hs] using he s (a,x)
  constructor
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p
    refine (D.dense_enterBack 0).induction_on p (isClosed_eq (cont _) continuous_const) ?_
    rintro ⟨a,x⟩; simpa using hf le_rfl a x (s:=0)
  · intro p
    refine (D.dense_enterBack 0).induction_on p (isClosed_eq (cont _) continuous_id) ?_
    rintro ⟨a,x⟩; simpa using hf zero_le_one a x
  · intro p s t hs ht
    refine (D.dense_enterBack 0).induction_on p ?_ ?_
    · apply isClosed_eq <;> fun_prop
    rintro ⟨a,x⟩
    simp only [Function.uncurry_apply_pair,hf hs,hf ht]
    exact D.ray_enterBack a x hs ht
  · intro s hs p q
    refine (D.dense_enterBack 0).induction_on₂ ?_ ?_ p q
    · apply isClosed_eq <;> fun_prop
    rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [Function.uncurry_apply_pair,hf hs]
    exact D.dilation_enterBack hs ..

theorem scale_enterBack {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (x : X) :
    scale s (D.enterBack 0 a x) = D.enterBack 0 (s*a) (scale s x) := by
  simpa using ((D.ray_enterBack a x).eq_scale (by simp) hs).symm

theorem scale_enter (s : ℝ) (x : X) :
    scale s (D.enter 0 x) = D.enter 0 (scale s x) := by
  simpa using D.scale_enterBack (le_max_right s 0) 0 x

end Direction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
