module

public import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore

/-!
# Compact tests, hints and limits

* Local constancy of the order and sign hints on compact tests, and
  their NC prediction before sensor reads.
* Framework for runtime geometry proofs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout
open Set Metric Filter Topology
open OAI.MathematicalPhysics.NewtonianGravity.Three (Dim)

/-! ## Local constancy

For the hints we compute at true masses. -/

section

open SiteRow

variable {p : ℕ} {m : Mass (StationIx p)} {i : StationIx p} {R T : SiteRow (Fin p)}

public theorem residual_ne (h : VisitTest m i R T) (j) :
    residual m i R T j ≠ 0 := by
  have hh := h.rel_det j
  intro hz
  apply hh
  rw [sub_eq_zero, (sub_eq_zero.mp hz)]
  rw [← mul_assoc, mul_div_cancel₀ _ (h.rel_ne j), mul_comm]

variable {α : Type} {l : Filter α}

theorem tendsto_residual {r t : α → SiteRow (Fin p)}
    (h : VisitTest m i R T) (hr : Tendsto r l (𝓝 R)) (ht : Tendsto t l (𝓝 T)) (j) :
    Tendsto (fun a => residual m i (r a) (t a) j) l (𝓝 (residual m i R T j)) := by
  have v := (relVel m i j).continuous
  have x := (relPos i j).continuous
  exact (v.tendsto T |>.comp ht).sub
    (((v.tendsto R |>.comp hr).div (x.tendsto R |>.comp hr) (h.rel_ne j)).mul
      (x.tendsto T |>.comp ht))

lemma eventually_lt_iff {x y : α → ℝ} {c d : ℝ}
    (hx : Tendsto x l (𝓝 c)) (hy : Tendsto y l (𝓝 d)) (ne : c ≠ d) :
    ∀ᶠ a in l, x a < y a ↔ c < d := by
  rcases ne.lt_or_gt with h | h
  · exact (hx.eventually_lt hy h).mono fun _ h' => iff_of_true h' h
  · exact (hy.eventually_lt hx h).mono fun _ h' => iff_of_false h'.not_gt h.not_gt

end

public theorem eventually_orderHint {α : Type} {l : Filter α}
    (D : Dim) {m : Mass (StationIx D.p)} {i : StationIx D.p} {R T : SiteRow D.Ext}
    {r t : α → SiteRow D.Ext}
    (h : VisitTest m i R T) (hr : Tendsto r l (𝓝 R)) (ht : Tendsto t l (𝓝 T)) (f : Bool) :
    ∀ᶠ a in l, orderHint D m i (r a) (t a) f = orderHint D m i R T f := by
  let key x j := |SiteRow.relPos i j x|
  have c j : Tendsto (fun a => key (r a) j) l (𝓝 (key R j)) :=
    ((SiteRow.relPos i j).continuous.abs.tendsto _).comp hr
  have cmp j k : ∀ᶠ a in l, key (r a) k < key (r a) j ↔ key R k < key R j := by
    obtain rfl | ne := eq_or_ne k j
    · exact Eventually.of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
    exact eventually_lt_iff (c k) (c j) (h.rel_dist.ne ne)
  have sign j := eventually_lt_iff tendsto_const_nhds (tendsto_residual h hr ht j)
    (residual_ne h j).symm
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (cmp j)),
    eventually_all.mpr sign] with a e s
  exact congrArg₂ _ (congrArg permHint <| funext fun j => funext fun k => propext (e j k))
    (funext fun j => congrArg (f ^^ ·) <| decide_eq_decide.mpr (s j))

/-- Hint agreement along the pose segment. -/
public theorem Clears.poseHint {r : ℕ} (D : Dim)
    {B : Blueprint D.p r} {m : Mass (SplitIx D.p)} {y v : SiteRow D.Ext}
    (h : Clears B m y v) {u : ℝ} (hu : |u| ≤ 1) (t : Tape r) (e : Edge) (f : Bool) :
    let i := (B.leg e).src
    let hint x :=
      let a := testData B m x t e
      orderHint D (Y.joined m i) i a.2.1 a.2.2 f
    hint (y + u • v) = hint y := by
  obtain ⟨K, -, test, mem⟩ := h
  intro i hint
  let : TopologicalSpace D.Order := ⊥
  have := discreteTopology_bot D.Order
  let F (u : ℝ) := hint (y + u • v)
  have c : ContinuousOn F (Icc (-1) 1) := by
    intro s hs
    suffices ev : F =ᶠ[𝓝 s] fun _ => F s from
      (show ContinuousAt F s from tendsto_const_nhds.congr' ev.symm).continuousWithinAt
    have h' := (test _ _ (mem s (abs_le.mpr hs) t e)).src
    exact eventually_orderHint D h' tendsto_const_nhds
      (((B.tail m t e .future).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).fst.tendsto s) _
  have eq : F u = F 0 := isPreconnected_Icc.constant c (abs_le.mp hu) (by simp)
  simpa only [F, zero_smul, add_zero] using eq

/-! ## Hint prediction

A locally constant readout on a compact range of parameters can be
computed if the parameters can be obtained in NC up to arbitrarily small
fixed error.
-/

open NC

lemma runs_approx {α : Type} {C : Ctx α} {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Coord X] [ProperSpace X] [Encode Y]
    {x : α → X} {y : α → Y} {K : Set X} (g : X → Y)
    (hK : IsCompact K) (hm : ∀ᶠ a in C.l, x a ∈ K ∧ y a = g (x a))
    (hg : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, g w = g z)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x', RunsR .nc C x' ∧
      ∀ᶠ a in C.l, dist (x' a) (x a) ≤ ε) :
    Runs .nc C y := by
  have cover : K ⊆ ⋃ v, interior {w | g w = v} := fun z hz =>
    mem_iUnion.mpr ⟨_, mem_interior_iff_mem_nhds.mpr (hg z hz)⟩
  obtain ⟨δ, hd, sub⟩ := lebesgue_number_lemma_of_metric hK
    (fun _ => isOpen_interior) cover
  obtain ⟨u, ru, close⟩ := ha (δ / 2) (half_pos hd)
  have t : Tendsto u C.l (𝓝ˢ (cthickening (δ / 2) K)) :=
    fun _ h => (hm.and close).mono fun a hh => subset_of_mem_nhdsSet h
      (mem_cthickening_of_dist_le _ _ _ _ hh.1.1 hh.2)
  apply Runs.of_locally ru hK.cthickening t
  intro z _
  refine ⟨_, ball_mem_nhds z (half_pos hd), ?_⟩
  refine (Runs.const (g z)).congr (C.eventually_on.mpr ?_)
  filter_upwards [hm, close] with a h near hz
  obtain ⟨v, hv⟩ := sub _ h.1
  have vz : g z = v :=
    (hv.trans interior_subset) <| mem_ball.mpr (dist_triangle _ (u a) _ |>.trans_lt
      ((add_lt_add_of_lt_of_le (mem_ball'.mp hz) near).trans_eq (add_halves δ)))
  have vx : g (x a) = v := (hv.trans interior_subset) <| mem_ball_self hd
  exact vz.trans (h.2.trans vx).symm

section

variable {p r : ℕ} {B : Blueprint p r} {m : Mass (SplitIx p)} {T : Theme r}

lemma test_close {C r₀ : ℝ} (h : B.Uniform m T C r₀)
    (x : SiteRow (Fin p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 m, ∀ t e, dist (testData B z x t e) (testData B m x t e) ≤ ε := by
  have ev a : ∀ᶠ z in 𝓝 m, C * dist z m * a ≤ ε := by
    have c : Continuous (fun z => C * dist z m * a) := by fun_prop
    exact (c.tendsto m).eventually <| ge_mem_nhds (by simpa only [dist_self, mul_zero,
      zero_mul] using hε)
  have hm := mem_closedBall_self (x := m) h.radius.le
  filter_upwards [closedBall_mem_nhds m h.radius, ev 1, ev ‖B.first‖, ev ‖x‖]
    with z hz h₁ h₂ h₃ t e
  have aux {A D : SiteRow (Fin p) →L[ℝ] TipRow p} {y}
      (lip : dist A D ≤ C * dist z m) (hy : C * dist z m * ‖y‖ ≤ ε) :
      dist (A y).1 (D y).1 ≤ ε := by
    have : dist (A y).1 (D y).1 ≤ dist (A y) (D y) :=
      Prod.dist_eq (x := A y) ▸ le_max_left _ _
    apply this.trans
    rw [dist_eq_norm_sub]
    rw [dist_eq_norm_sub] at lip
    exact ((A - D).le_opNorm y).trans ((mul_le_mul_of_nonneg_right lip (norm_nonneg _)).trans hy)
  rw [Prod.dist_eq, max_le_iff]
  rw [mul_one] at h₁
  refine ⟨(h.lip_time hz hm t e).trans h₁, ?_⟩
  rw [Prod.dist_eq]
  exact max_le (aux (h.lip_full hz hm _ _ _) h₂) (aux (h.lip_tail hz hm _ _ _) h₃)

lemma test_approx {C r₀ : ℝ} (h : B.Uniform m T C r₀) (hp : B.Predictable m T)
    {x : SiteRow (Fin p)} (hx : NCConst x)
    {α : Type} {A : Ctx α} {w : α → Song r} {b : α → ℕ} {e : α → Edge}
    (hw : Song.Known .nc A w b) (he : Runs .nc A e)
    (hi : ∀ᶠ a in A.l, (e a).i / T.K ≤ b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, RunsR .nc A v ∧
      ∀ a, dist (v a) (testData B m x (w a).tape (e a)) ≤ ε := by
  obtain ⟨r', hr, compute⟩ := hp.compute
  have hh : ∃ᶠ z in 𝓝 m, NCConst z := mem_closure_iff_frequently.mp (dense_ncConst _ m)
  obtain ⟨z, hz, zm, close⟩ := (hh.and_eventually <| (eventually_mem_set.mpr
    (closedBall_mem_nhds m hr)).and (test_close h x hε)).exists
  obtain ⟨a, b, c⟩ := compute hz.runsR (Eventually.of_forall fun _ => zm) hw he
    (.const .future) hi
  exact ⟨fun i => testData B z x (w i).tape (e i), a.pair <|
    (c.clm_apply hp.first.runsR).fst.pair (b.clm_apply hx.runsR).fst, fun _ => close _ _⟩

end

/-- Predicting the discrete geometry hints. -/
public theorem hints (P : Problem) (h : P.Blueprints) : P.Hints := by
  apply h.mono
  intro k hk y v frame enc α C w i b f hw hi hf hb
  let B := P.blueprint k
  obtain ⟨K, c, test, mem⟩ := hk.strong.clears frame
  apply Runs.finite_cases ((hk.predictable.leg hi.edge).pair hf)
  rintro ⟨l, f₀⟩
  let g (z : TestData P.D.p) :=
    orderHint P.D (Y.joined P.sep l.src) l.src z.2.1 z.2.2 f₀
  let x (a : α) := testData B P.sep y (w a).tape (edge (i a))
  apply runs_approx (x := x) g (c l)
  · refine C.eventually_on.mpr <| Eventually.of_forall fun a ha => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
    constructor
    · have ht := mem 0 (by simp) (w a).tape (edge (i a))
      rw [zero_smul, add_zero] at ht
      exact ht
    · dsimp only [g]
      rw [hk.valid.src, src_edge]
      rfl
  · intro z hz
    exact eventually_orderHint _ (test l z hz).src continuous_snd.fst.continuousAt
      continuous_snd.snd.continuousAt f₀
  · intro ε hε
    obtain ⟨_, _, u⟩ := hk.valid.uniform
    obtain ⟨z, hz, hm⟩ := test_approx u hk.predictable (hk.predictable.frame frame).1
      hw hi.edge hb hε
    exact ⟨z, hz.on _, Eventually.of_forall hm⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout

/-!
## Limits at a fixed design

Framework for runtime geometry proofs. We work with convergence
along ultrafilters; in particular to make estimates uniform over
all schedules and leg numbers, we can let these vary arbitrarily,
extract the limits we want by compactness, and for quantities of
interest compute their limits and see that they don't vanish.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout
open Filter Set Topology
open Three (Knobs Dim hierarchy)
open scoped RealInnerProductSpace FastNormed FastBox

public section

/-! ### Passing to ultrafilters and extracting limits -/

section

variable {α β : Type} {F : Filter α}

lemma byLimits {G : Filter β} {p : α → β → Prop}
    (h : ∀ {γ : Type} (u : Ultrafilter γ) (x : γ → α) (y : γ → β),
      Tendsto x u F → Tendsto y u G → ∀ᶠ i in u, p (x i) (y i)) :
    ∀ᶠ a in F, ∀ᶠ b in G, p a b := by
  apply Eventually.curry (p := fun z => p z.1 z.2)
  apply mem_iff_ultrafilter.mpr
  intro u hu
  exact h u _ _ (tendsto_fst.mono_left hu) (tendsto_snd.mono_left hu)

lemma anyValue {p : α → β → Prop} (h : ∀ x : α → β, ∀ᶠ a in F, p a (x a)) :
    ∀ᶠ a in F, ∀ b, p a b := by
  by_cases ne : Nonempty β
  · filter_upwards [h (fun a => select fun b => ¬ p a b)] with a ha b
    exact of_not_not fun hn => select_spec (P := fun b => ¬ p a b) ⟨b, hn⟩ ha
  exact Eventually.of_forall fun _ b => False.elim (ne ⟨b⟩)

variable {u : Ultrafilter α}

lemma given {p q : α → Prop} (h : (∀ᶠ a in u, p a) → ∀ᶠ a in u, q a) :
    ∀ᶠ a in u, p a → q a := by
  rcases u.mem_or_compl_mem {a | p a} with hp | hp
  · exact (h hp).mono fun _ hq _ => hq
  · exact (show ∀ᶠ a in u, ¬ p a from hp).mono fun _ ha h' => False.elim (ha h')

lemma limit_exists [NormedAddCommGroup β] [ProperSpace β] {x : α → β} {C : ℝ}
    (h : ∀ᶠ a in u, ‖x a‖ ≤ C) :
    ∃ b, Tendsto x u (𝓝 b) := by
  obtain ⟨b, -, hb⟩ := limit_in (x := x) (u := u) (isCompact_closedBall 0 C)
    (h.mono fun _ ha => mem_closedBall_zero_iff.mpr ha)
  exact ⟨b, hb⟩

variable {x C : α → ℝ} {z : ℝ}

lemma upper (hc : Tendsto C F atTop) (h : Tendsto x F (𝓝 z)) :
    ∀ᶠ a in F, x a ≤ C a := by
  obtain ⟨t, ht⟩ := exists_gt z
  filter_upwards [h.eventually (ge_mem_nhds ht), hc.eventually (eventually_ge_atTop t)]
    with _ h1 h2 using h1.trans h2

lemma lower (hc : Tendsto C F atTop) (h : Tendsto x F (𝓝 z)) (hz : 0 < z) :
    ∀ᶠ a in F, (C a)⁻¹ ≤ x a :=
  (hc.inv_tendsto_atTop.eventually_lt h hz).mono fun _ h' => h'.le

lemma sandwich (hc : Tendsto C F atTop) (h : Tendsto x F (𝓝 z)) (hz : 0 < z) :
    ∀ᶠ a in F, x a ∈ Icc (C a)⁻¹ (C a) :=
  (lower hc h hz).and (upper hc h)

end

/-! ### Fixing the design -/

variable {P : Problem} {k : Knobs}

@[expose] def Ready (P : Problem) (k : Knobs) : Prop :=
  P.BlueprintsAt k (P.blueprint k) ∧ (P.blueprint k).frame (P.poseRow k).1 (P.poseRow k).2

lemma ready (hb : P.Blueprints) (hp : P.Posed) :
    ∀ᶠ k in hierarchy, Ready P k :=
  hb.and hp.frame

/-- Focus on queries in a design, with pose parameter in range and
large center index. -/
@[expose] def focus (P : Problem) (k : Knobs) : Filter P.Query :=
  comap (fun q => q.x.c) atTop ⊓
    𝓟 {q | q.k = k ∧ |q.x.poseVar| ≤ 1}

lemma focus_pair : ∀ᶠ q in focus P k, q.k = k ∧ |q.x.poseVar| ≤ 1 :=
  le_principal_iff.mp inf_le_right

lemma focus_c : Tendsto (fun q => q.x.c) (focus P k) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma focus_prev : Tendsto Problem.Query.prev (focus P k) (focus P k) :=
  tendsto_inf.mpr
    ⟨tendsto_comap_iff.mpr focus_c, tendsto_principal.mpr focus_pair⟩

lemma focus_outer {p : P.Outer → P.Query → Prop} (hp : P.Posed)
    (h : ∀ᶠ o in P.outer, ∀ᶠ q in focus P o.k, p o q) :
    ∀ᶠ q in P.queries, p q.o q := by
  simp only [focus, eventually_inf_principal, eventually_comap, mem_ofPred] at h
  filter_upwards [P.at_c h, P.query_x.eventually hp.range] with q hq hu
  exact hq q rfl ⟨rfl, hu⟩

lemma of_focus {p : Knobs → P.Query → Prop} (hb : P.Blueprints) (hp : P.Posed)
    (h : ∀ k, Ready P k → ∀ᶠ q in focus P k, p k q) :
    ∀ᶠ q in P.queries, p q.k q :=
  focus_outer (p := fun o => p o.k) hp (P.outer_k.eventually ((ready hb hp).mono h))

/-! ### Uniformly available limits -/

variable {α : Type} {u : Ultrafilter α}

lemma gain_limit {w : α → Song P.r}
    (h : ∀ᶠ a in u, (w a).toTheme = P.theme k) (e : α → Edge) :
    ∃ g : Gain, g.Pos ∧ ∀ᶠ a in u, (w a).step (e a) = g := by
  obtain ⟨i, hi⟩ := limit_finite u fun a => ((e a).side, (w a).entry (e a))
  have ev : ∀ᶠ a in u, (w a).step (e a) = P.stepGain k i := by
    filter_upwards [h, hi] with a ha hai
    rw [← hai]
    unfold Song.step Song.out Problem.stepGain
    rw [ha]
    cases (e a).side <;> rfl
  obtain ⟨a, ha⟩ := ev.exists
  exact ⟨_, by rw [← ha]; exact (w a).step_pos _, ev⟩

namespace Ready

variable (hk : Ready P k)

local notation "B" => P.blueprint k

include hk

lemma coherent : ∃ C, (B).Coherent P.sep (P.theme k) C := by
  obtain ⟨_, _, h⟩ := hk.1.valid.uniform
  exact ⟨_, h.coherent (Metric.mem_closedBall_self h.radius.le)⟩

lemma pos (c) : 0 < (B).h c := by
  refine lt_of_lt_of_le ?_ (hk.1.valid.width c).1
  positivity

lemma thin : Tendsto (B).h atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1.valid.rate.1.le hk.1.valid.rate.2)
    (fun c => (hk.pos c).le) (fun c => (hk.1.valid.width c).2)

lemma test_limit {s : α → ℝ} (hs : ∀ᶠ a in u, |s a| ≤ 1) (t : α → Tape P.r)
    (e : α → Edge) :
    ∃ l τ R T, l.GoodTest P.sep τ R T ∧
      (∀ᶠ a in u, (B).leg (e a) = l) ∧
      Tendsto (fun a => testData B P.sep
        ((P.poseRow k).1 + s a • (P.poseRow k).2) (t a) (e a)) u (𝓝 (τ, R, T)) := by
  obtain ⟨K, c, test, mem⟩ := hk.1.strong.clears hk.2
  obtain ⟨l, hl⟩ := limit_finite u fun a => (B).leg (e a)
  have ev : ∀ᶠ a in u, testData B P.sep
      ((P.poseRow k).1 + s a • (P.poseRow k).2) (t a) (e a) ∈ K l := by
    filter_upwards [hs, hl] with a ha h
    rw [← h]; exact mem _ ha _ _
  obtain ⟨⟨τ, R, T⟩, hx, t⟩ := limit_in (c l) ev
  exact ⟨_, _, _, _, test l _ hx, hl, t⟩

lemma full_limit (u : Ultrafilter α) (t : α → Tape P.r) (e : α → Edge) :
    ∃ A, Tendsto (fun a => (B).full P.sep (t a) (e a) .future) u (𝓝 A) := by
  obtain ⟨_, h⟩ := hk.coherent
  exact limit_exists (Eventually.of_forall fun _ => h.full _ _ _)

lemma tail_limit (u : Ultrafilter α) (t : α → Tape P.r) (e : α → Edge) :
    ∃ A, Tendsto (fun a => (B).tail P.sep (t a) (e a) .future) u (𝓝 A) := by
  obtain ⟨_, h⟩ := hk.coherent
  exact limit_exists (Eventually.of_forall fun _ => h.tail _ _ _)

lemma continuous_z {y v} (frame : (B).frame y v) : Continuous ((B).z y v) := by
  rw [funext (hk.1.valid.affine frame)]
  exact continuous_const.add (continuous_id.smul continuous_const)

end Ready

/-! ### Coordinate helpers -/

lemma gap_inj {p : ℕ} {m : Mass (StationIx p)} {i R T}
    (h : VisitTest m i R T) :
    Function.Injective (fun j => SiteRow.gap j R) := by
  have ne j : SiteRow.gap (Y.other i j) R ≠ SiteRow.gap i R :=
    sub_ne_zero.mp (h.rel_ne j)
  intro j k
  induction j using Y.cases_other i <;> induction k using Y.cases_other i
  · exact fun _ => rfl
  · exact fun eq => (ne _ eq.symm).elim
  · exact fun eq => (ne _ eq).elim
  · exact fun eq => congrArg (Y.other i) (h.rel_dist (congrArg abs (sub_left_inj.mpr eq)))

variable (D : Dim)

lemma d0 : 0 < D.d := by have := D.hd; omega

lemma d1 : 1 < D.d := by have := D.hd; omega

abbrev i0 := (⟨0, d0 D⟩ : Fin D.d)
abbrev i1 := (⟨1, d1 D⟩ : Fin D.d)
abbrev e0 := axis D.d 0
abbrev e1 := axis D.d 1

lemma norm_e0 : ‖e0 D‖ = 1 := norm_axis (d0 D)

end
end OAI.MathematicalPhysics.NewtonianGravity.One.Layout
