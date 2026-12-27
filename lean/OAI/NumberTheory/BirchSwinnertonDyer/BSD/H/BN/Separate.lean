module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Vanishing under separation; product support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {w r : World v} {x y : Run v}
variable {c : ι → Base} {P : Page}
  {d : Plane} {h : ℝ} {U : Cell}

/-- On a cell, a strictly positive function can be scaled to dominate a prescribed
target up to arbitrarily small cost, despite the infinite mass near zero. -/
lemma steep {μ : Measure Plane} {f g : Plane → ℝ}
    (cf : Continuous f) (cg : Continuous g) (nf : ∀ q, 0 ≤ f q)
    (away : ∀ S : Set Plane, MeasurableSet S → Sᶜ ∈ 𝓝 0 → Integrable (S.indicator f) μ)
    (pos : ∀ q ∈ U, 0 < g q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∃ e : Plane → ℝ, Integrable e μ ∧ (∀ q, 0 ≤ e q) ∧
      (∫ q, e q ∂μ) < ε ∧ ∀ q ∈ U, f q ≤ n * g q + e q := by
  classical
  let S (n : ℝ) : Set Plane := U ∩ {q | n * g q < f q}
  have meas n : MeasurableSet (S n) :=
    U.measurableSet.inter (measurableSet_lt (measurable_const.mul cg.measurable) cf.measurable)
  obtain ⟨N,far⟩ : ∃ N, (S N)ᶜ ∈ 𝓝 0 := by
    by_cases m : 0 ∈ U
    · obtain ⟨N,hN⟩ := exists_gt (f 0 / g 0)
      rw [div_lt_iff₀ (pos 0 m)] at hN
      have lt : ∀ᶠ q in 𝓝 0, f q < N * g q :=
        (isOpen_lt cf (continuous_const.mul cg)).mem_nhds hN
      exact ⟨N, lt.mono fun _ h k => h.not_gt k.2⟩
    · exact ⟨0, (Cell.eventually_notMem m).mono fun _ h k => h k.1⟩
  let e n := (S n).indicator f
  have non n q : 0 ≤ e n q := Set.indicator_nonneg (fun q _ => nf q) _
  have integ := away (S N) (meas N) far
  have em n : AEStronglyMeasurable (e n) μ :=
    (cf.measurable.indicator (meas n)).aestronglyMeasurable
  have major : ∀ᶠ n in atTop, ∀ᵐ q ∂μ, ‖e n q‖ ≤ e N q := by
    filter_upwards [eventually_ge_atTop N] with n h
    refine .of_forall fun q => ?_
    rw [Real.norm_of_nonneg (non _ _)]
    by_cases m : q ∈ S n
    · have k : q ∈ S N :=
        ⟨m.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (pos q m.1).le) m.2⟩
      simp [e,m,k]
    · simpa [e,m] using non N q
  have lim : Tendsto (fun n => ∫ q, e n q ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Plane ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence _ (.of_forall em) major integ
    refine .of_forall fun q => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (f q / g q)] with n h
    refine (Set.indicator_of_notMem (s := S n) (fun m => ?_) f).symm
    exact (not_lt.mpr ((div_le_iff₀ (pos q m.1)).mp h)) m.2
  filter_upwards [lim.eventually_lt_const hε,major,eventually_ge_atTop 0] with n hi mj nn
  refine ⟨_,integ.mono' (em n) mj,non n,hi,fun q m => ?_⟩
  by_cases l : n * g q < f q
  · have : q ∈ S n := ⟨m,l⟩
    rw [show e n q = f q by simp [e,this]]
    linarith [mul_nonneg nn (pos q m).le]
  · linarith [non n q]

lemma Weight.separated (wx : Weight w c P d h x) (p : Part w c P U x y)
    (l : ∀ q ∈ U, h < ⟪d,q⟫) : Like w c y 0 := by
  intro b
  rw [sub_zero]
  apply Cheap.val
  intro r le
  apply Cap.of_all_gt
  intro ε hε
  obtain ⟨a,k⟩ := wx
  have ev := steep (μ := Lam) (f := fun _ => max (b-a) 0)
    (g := fun q => ⟪d,q⟫ - h) (U := U)
    continuous_const (by fun_prop) (fun _ => le_max_right ..)
    (fun _ m far => (integrable_indicator_iff m).mpr
      (integrableOn_const (Lam_finite far).ne))
    (fun q m => sub_pos.mpr (l q m)) hε
  obtain ⟨n,nn,e,ie,ne,lt,pos⟩ := ((eventually_ge_atTop 0).and ev).exists
  have read : Read w c P Set.univ y (fun q => b - e q) := by
    apply p.read _ (a := b) (fun q => sub_le_self _ (ne q))
    refine ((k n nn).read (S := U)).weaken fun q m => ?_
    rw [real_inner_smul_left]
    linarith [le_trans (le_max_left ..) (pos q m)]
  exact Cap.mono ((read.mono le).flat_toll ie (.of_forall ne)) lt.le

open scoped Pointwise in
private lemma distribute {J : Type*} {s : Finset J} {V : J → Set Plane}
    (ne : ∀ j ∈ s, (V j).Nonempty)
    (l : ∀ q ∈ ∑ j ∈ s, V j, ⟪d,q⟫ ≤ h) :
    ∃ g : J → ℝ, ∑ j ∈ s, g j ≤ h ∧ ∀ j ∈ s, ∀ q ∈ V j, ⟪d,q⟫ ≤ g j := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    simpa using l 0 (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at l
    simp only [Finset.mem_insert, forall_eq_or_imp] at ne
    have ne' : (∑ j ∈ s, V j).Nonempty := by
      choose! q mq using ne.2
      exact ⟨_,(Set.mem_finsetSum ..).mpr ⟨q, fun {j} => mq j,rfl⟩⟩
    let S := (fun q => ⟪d,q⟫) '' V i
    have upper q (m : q ∈ ∑ j ∈ s, V j) : h - ⟪d,q⟫ ∈ upperBounds S := by
      rintro _ ⟨a,ma,rfl⟩
      have n := l (a+q) (Set.add_mem_add ma m)
      rwa [le_sub_iff_add_le,← inner_add_right]
    obtain ⟨g,lg,mg⟩ := ih ne.2 (h := h - sSup S) (by
      intro q m
      linarith [csSup_le (ne.1.image _) (upper q m)])
    let k := Function.update g i (sSup S)
    have ki : k i = sSup S := Function.update_self ..
    have ks j (m : j ∈ s) : k j = g j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨k,?_,?_⟩
    · rw [Finset.sum_insert hi,ki,Finset.sum_congr rfl ks]
      linarith
    · simp only [Finset.mem_insert, forall_eq_or_imp]
      constructor
      · intro q m
        obtain ⟨a,ma⟩ := ne'
        exact ki.symm ▸ le_csSup (s := S) ⟨_,upper a ma⟩ ⟨_,m,rfl⟩
      · intro j m; rw [ks j m]; exact mg j m

open scoped Pointwise in
lemma separate_sum {J : Type*} {s : Finset J} {V : J → Cell}
    (dis : ¬ ∃ q : J → Plane, (∀ j ∈ s, q j ∈ V j) ∧ ∑ j ∈ s, q j ∈ U) :
    ∃ d : Plane, ∃ g : J → ℝ, (∀ j ∈ s, ∀ q ∈ V j, ⟪d,q⟫ ≤ g j) ∧
      ∀ q ∈ U, ∑ j ∈ s, g j < ⟪d,q⟫ := by
  classical
  let S j : Set Plane := V j
  by_cases ne : ∀ j ∈ s, (S j).Nonempty
  · have dj : Disjoint (U : Set Plane) (∑ j ∈ s, S j) := by
      rw [Set.disjoint_left]
      intro x mx h
      obtain ⟨q,m,rfl⟩ := (Set.mem_finsetSum ..).mp h
      exact dis ⟨q,fun _ => m,mx⟩
    obtain ⟨f,b,lt,le⟩ := geometric_hahn_banach_open U.convex U.isOpen
      (convex_sum S (fun _ _ => Cell.convex _)) dj
    let d := -(InnerProductSpace.toDual ℝ Plane).symm f
    have eval q : ⟪d,q⟫ = -f q := by
      simp [d,InnerProductSpace.toDual_symm_apply]
    obtain ⟨g,l,m⟩ := distribute ne (h := -b) (d := d)
      (fun q m => by rw [eval]; exact neg_le_neg (le q m))
    exact ⟨d,g,m,fun q m => by rw [eval]; exact l.trans_lt (neg_lt_neg (lt q m))⟩
  · obtain ⟨i,ne⟩ := not_forall.mp ne
    obtain ⟨mi,no⟩ := Classical.not_imp.mp ne
    refine ⟨0,fun j => if i = j then -1 else 0,?_,?_⟩
    · intro j _ q m
      have e : i ≠ j := by rintro rfl; exact no ⟨_,m⟩
      simp [e]
    · simp [mi]

lemma Weight.absorb (wx : Weight w c P d h x) (ne : h ≠ 0)
    (p : Part w c P (.cut d h) x y) : Like w c y x := by
  have l := wx.separated (p.opp_cut ne) (fun q m => by
    rwa [Cell.mem_cut (neg_ne_zero.mpr ne), inner_neg_left,neg_lt_neg_iff] at m)
  suffices Like w c x y from this.symm
  intro b; simpa using l b

/-! ## Splitters

We choose steep tent masks giving the two pieces of a cut.
-/

private def Big (t : Temp) (U : Cell) (a : Pair Plane) : Prop :=
  ∃ e : Plane → ℝ, Integrable e (nu t) ∧ (∀ q, 0 ≤ e q) ∧
    (∫ q, e q ∂nu t) ≤ 1/t ∧ ∀ q ∈ U, t * (1 + ‖q‖) ≤ a.eval q + e q

private lemma big (t : Temp) (d : Plane) (b : ℝ)
    (l : ∀ q ∈ U, 0 < ⟪d,q⟫ + b) :
    ∀ᶠ n : ℝ in atTop, Big t U (n • d, -(t:ℝ) + n*b) := by
  have ht := tpos t
  let f (q : Plane) := (t:ℝ) * (2+‖q‖)
  have cf : Continuous f := by unfold f; fun_prop
  have away (S : Set Plane) (m : MeasurableSet S) (z : Sᶜ ∈ 𝓝 0) :
      Integrable (S.indicator f) (nu t) := by
    refine integrable_nu_of _ (cf.measurable.indicator m) ?_ ⟨2*t,?_⟩
    · filter_upwards [z] with q h using Set.indicator_of_notMem h _
    · intro q
      by_cases h : q ∈ S
      · rw [Set.indicator_of_mem h]
        unfold f; rw [abs_of_nonneg (by positivity)]
        nlinarith [norm_nonneg q]
      · rw [Set.indicator_of_notMem h,abs_zero]; positivity
  filter_upwards [steep cf (by fun_prop) (fun q => by unfold f; positivity)
    away l (one_div_pos.mpr ht)] with n h
  rcases h with ⟨e,i,ne,le,p⟩
  refine ⟨e,i,ne,le.le,fun q m => ?_⟩
  simp only [Pair.eval,real_inner_smul_left]
  have := p q m
  unfold f at this
  linarith

private lemma big_gone {a : Temp → Pair Plane}
    (big : ∀ t, Big t U (a t))
    (free : Free w (tap x fun i => (a (z.t i)).mapX (place c P i))) :
    Gone w c P d U x := by
  choose e ie ne le pos using big
  intro b
  refine ⟨_,free,fun i => e (z.t i),⟨.of_forall fun _ => ie _,
    .of_forall fun _ => .of_forall (ne _),?_⟩,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (z.grow.const_div_atTop 1) (fun _ => integral_nonneg (ne _)) (fun _ => le _)
  filter_upwards [z.grow.eventually (eventually_ge_atTop b),
    z.grow.eventually (eventually_ge_atTop ‖d‖)] with i hb hd
  refine .of_forall fun q m => in_span _ (List.mem_singleton_self _) ?_
  linarith [pos (z.t i) q m, real_inner_le_norm d q,
    mul_le_mul_of_nonneg_right hd (norm_nonneg q)]

def splitOut {R : Type} [AddCommGroup R] (flag : Bool) (x y : R) : R :=
  if flag then x+y else -y

@[simp] lemma splitRun (flag : Bool) (x y : Run v) (i) :
    splitOut flag x y i = splitOut flag (x i) (y i) := by cases flag <;> rfl

def rowX (v : View K z) (r : ι → Row) : Run v :=
  fun i => Signal.X (r i)

structure Splitter (U : Cell) where
  m : Temp → Mask Plane Unit
  flag : Bool
  proper (t) : (m t).Proper
  low (t q) : (m t).profile q ≤ -(t:ℝ)
  piece {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
      {w : World v} {x : Run v} {c P} (r : ι → Unit → Row)
      (l : ∀ᶠ i in z.ul, ∀ j, loc (r i j) = (m (z.t i)).loc (place c P i) j)
      (h : ∀ᶠ i in z.ul, (m (z.t i)).taps (place c P i) (r i) (x i) ⊆ w.t i) :
    Piece w c P U x (splitOut flag x (rowX v (fun i => r i ())))

private lemma splitter_pos (D : Plane) {b : ℝ} (hb : 0 < b) :
    Nonempty (Splitter (Cell.cut D b)) := by
  let U := Cell.cut D b
  let V := Cell.cut (-D) (-b)
  have one (t : Temp) : ∃ a k : Pair Plane, Big t V a ∧ Big t U k ∧
      (Mask.tent a k).Proper ∧ ∀ q, (Mask.tent a k).profile q ≤ -(t:ℝ) := by
    have x := big t D (-b) (U := V) (by
      intro q h
      have := (Cell.mem_cut (neg_ne_zero.mpr hb.ne')).mp h
      rw [inner_neg_left] at this
      linarith)
    have y := big t (-D) b (U := U) (by
      intro q h
      rw [inner_neg_left]
      linarith [(Cell.mem_cut hb.ne').mp h])
    obtain ⟨n,nn,ba,bk⟩ := ((eventually_gt_atTop 0).and (x.and y)).exists
    refine ⟨_,_,ba,bk,(Mask.tent_proper _ _).mpr (Or.inl ?_),?_⟩
    · dsimp; linarith [mul_pos nn hb]
    · intro q
      simp only [Mask.tent_profile,Pair.eval,real_inner_smul_left, inner_neg_left]
      rw [min_le_iff]; by_contra! no; linarith [no.1,no.2]
  choose a k ba bk proper low using one
  refine ⟨⟨fun t => Mask.tent (a t) (k t),true,proper,low,?_⟩⟩
  intro ι K _ z v w x c P r l inc d
  let y := rowX v (fun i => r i ())
  change Patch _ _ _ _ U x (x+y)
  constructor
  · rw [show x - (x+y) = -y by abel]
    refine Gone.neg (big_gone bk ?_)
    intro s _
    apply Cap.of_le
    filter_upwards [l] with i l
    have e : loc (r i ()) = (k (z.t i)).mapX (place c P i) := l ()
    unfold price joint factor
    rw [append_t,tap_t,← e]
    exact le_of_eq (Bose.price_row _ _ _ _ (r i ()))
  · refine (big_gone ba (x := x+y) ?_).ae ?_
    · apply Free.of_le
      apply tap_le.mpr
      filter_upwards [inc] with i inc
      apply inc
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a _, List.mem_cons_self, by simp [Mask.tested,y,rowX]⟩
    · filter_upwards [Cell.ae_mem_cut_or D hb.ne'] with q h n using h.resolve_left n

lemma splitter (D : Plane) {b : ℝ} (hb : b ≠ 0) :
    Nonempty (Splitter (Cell.cut D b)) := by
  rcases lt_or_gt_of_ne hb with l | g
  · obtain ⟨s⟩ := splitter_pos (-D) (neg_pos.mpr l)
    refine ⟨⟨s.m,!s.flag,s.proper,s.low,?_⟩⟩
    intro ι K _ z v w x c P r l inc
    have p := (s.piece r l inc).opp_cut (neg_ne_zero.mpr hb)
    rw [neg_neg,neg_neg] at p
    have rule (y : Run v) (f : Bool) : splitOut (!f) x y = x - splitOut f x y := by
      cases f <;> simp [splitOut]
    rwa [rule]
  · exact splitter_pos D g

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
