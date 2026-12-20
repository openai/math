module

public import OAI.NumberTheory.EllipticRank.LEX.Declare

/-! Prices at the start trace. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

variable {P : Flow.Ports} {s : Finset E.Root} {v : E.Mode}

namespace Chart

/-- All chart symbols at specified times. -/
def feed (c : E.Chart) (t : E.Spot → ℝ) : Exact E.Ω :=
  ∑ p ∈ c, Test.exact (t p) p.sym

lemma scoped_feed (c : E.Chart) (t) : Scoped c (c.feed t) :=
  Scoped.sum_iff.mpr fun _ m => Scoped.exact_iff.mpr (Uses.spot m)

lemma ready_feed (c : E.Chart) (v : E.Mode) {u : ℝ} (T)
    {t : E.Spot → ℝ} (h : ∀ p ∈ c, u ≤ t p) :
    c.q v u (widen (c.feed t) + T) =
      c.atQ v t T + ∑ p ∈ c, (t p - u)*p.e := by
  rw [add_comm]
  simpa [feed] using ready c v u T h

lemma read_le_feed (c : E.Chart) (d) : tap c.read d ≤ c.feed (fun _ => d) :=
  Test.exact_le.mpr fun _ _ a => funext fun p => a.eq (Test.le_sum
    (T := fun p => Test.exact d p.sym) p.2)

/-- Anything using only ordinary support in chart can be read from feed. -/
lemma le_feed {c : E.Chart} {X : Exact E.Ω} (h : Scoped c X) (d) :
    X.stamp d ≤ c.feed (fun _ => d) := by
  induction X using Test.plain_induction with
  | zero => exact Test.nonneg

  | exact =>
    exact Test.exact_le.mpr fun _ _ a => Scoped.exact_iff.mp h fun _ m =>
      a.eq (Test.le_sum (T := fun p => Test.exact d p.sym) m)
  | add _ _ i j =>
    rw [Test.add_stamp]
    obtain ⟨g,k⟩ := Scoped.add_iff.mp h
    exact Test.add_le.mpr ⟨i g,j k⟩

@[simp] lemma roots_feed (s : Finset E.Root) (d) :
    (roots s).feed (fun _ => d) = rootsTest s d := by
  unfold feed roots
  rw [Finset.sum_map]; rfl

@[simp] lemma feed_stamp (c : E.Chart) (t) (d) :
    (c.feed t).stamp d = c.feed (fun _ => d) := by simp [feed]

lemma sum_roots_e (s : Finset E.Root) :
    ∑ p ∈ roots s, p.e = ∑ r ∈ s, r.e := by
  rw [roots,Finset.sum_map]; rfl

lemma roots_inc (s : Finset E.Root) (v : E.Mode) {w : ℝ} (h : 0 ≤ w) (z T) :
    (roots s).inc v w z T = (roots s).q v (-w) T := by
  have e : (roots s).lead w z = (roots s).feed (fun _ => -w) := by
    unfold lead feed roots
    rw [Finset.sum_map,Finset.sum_map]; rfl
  rw [inc,e,ready_feed _ _ _ (fun _ _ => show -(2*w) ≤ -w by linarith),
    atQ_const,add_sub_assoc,add_eq_left]
  unfold tax roots
  rw [sub_eq_zero,Finset.sum_map,Finset.sum_map]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [show -w - -(2*w) = w by ring]
  rfl

end Chart

@[simp] lemma rootsTest_stamp (s : Finset E.Root) (d b) :
    (rootsTest s d).stamp b = rootsTest s b := by simp [rootsTest]

lemma scoped_rootsTest (s : Finset E.Root) (d) :
    Scoped (Chart.roots s) (rootsTest s d) := by
  simpa using (Chart.roots s).scoped_feed (fun _ => d)

lemma Scoped.based {T : Test P E.Ω} {c : E.Chart} {s : Set E.Root}
    (h : Scoped c T) (g : c.Sound) (w : c.Within s) : Based s T :=
  fun _ m => ⟨_,g,w,h _ m⟩

lemma Scoped.roots_based {T : Test P E.Ω} (h : Scoped (Chart.roots s) T) :
    Based s T := h.based (Chart.sound_roots _) (Chart.within_roots _)

namespace Trace

@[simp] lemma roots_start (s : Finset E.Root) : (start s).roots = s := rfl
@[simp] lemma rows_start (s : Finset E.Root) : (start s).rows = [] := rfl
@[simp] lemma earned_start (s : Finset E.Root) : (start s).earned = 0 := rfl
@[simp] lemma credit_start (s : Finset E.Root) (v) : (start s).credit v = 0 := by
  cases v <;> rfl
@[simp] lemma frozen_start (s : Finset E.Root) (κ) : (start s).frozen κ = 0 := rfl
@[simp] lemma fee_start (s : Finset E.Root) (κ) :
    (start s).fee κ = (start s).w κ * ∑ r ∈ s, r.e := by simp [fee,feesAt]

lemma bill_start (s : Finset E.Root) (c : E.Chart) (v T κ) :
    (start s).bill c v T κ =
      c.inc v ((start s).w κ) ((start s).z κ) T - (start s).w κ * ∑ r ∈ s, r.e := by
  simp [bill]

lemma start_limit {T : Test (E.port v) E.Ω} (h : Scoped (Chart.roots s) T) (t : E.Spot → ℝ) :
    (start s).Limit v (widen ((Chart.roots s).feed t) + T)
      ((Chart.roots s).atQ v t T + ∑ p ∈ Chart.roots s, t p * p.e) := by
  have g : (start s).Holds (Chart.roots s) := ⟨Chart.sound_roots _, by simp⟩
  refine (g.limit_iff ((Scoped.widen_iff.mpr (Chart.scoped_feed _ t)).add h)).mpr ?_
  apply tendsto_const_nhds.congr'
  obtain ⟨b,low⟩ := ((Chart.roots s).finite_toSet.image t).bddBelow
  filter_upwards [(start s).far_pos, (start s).far_w.eventually (eventually_ge_atTop (-b))]
    with κ pos l
  rw [bill_start,Chart.roots_inc _ _ pos.1.le,
    Chart.ready_feed _ _ _ (fun _ m => (neg_le.mp l).trans (low (Set.mem_image_of_mem _ m)))]
  simp only [sub_neg_eq_add,add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,Chart.sum_roots_e]
  ring

lemma start_q {T : Test (E.port v) E.Ω} (h : Scoped (Chart.roots s) T) (t : E.Spot → ℝ) :
    (start s).q v (widen ((Chart.roots s).feed t) + T) =
      (Chart.roots s).atQ v t T + ∑ p ∈ Chart.roots s, t p * p.e :=
  (start_limit h t).q_eq

lemma start_q_roots {T : Test (E.port v) E.Ω} (h : Scoped (Chart.roots s) T) (d) :
    (start s).q v (widen (rootsTest s d) + T) =
      (Chart.roots s).q v d T + d * ∑ r ∈ s, r.e := by
  simpa [← Finset.mul_sum, Chart.sum_roots_e] using start_q h (fun _ => d)

lemma price_roots (s : Finset E.Root) (d) (v) :
    (start s).q v (widen (rootsTest s d)) = d * ∑ r ∈ s, r.e := by
  simpa using start_q_roots (s := s) (v := v) Scoped.zero d

lemma good_roots (s : Finset E.Root) (d) : (start s).Good (rootsTest s d) where
  supported := by simp [Supported]
  based := (scoped_rootsTest s d).roots_based
  base v := by
    simpa using start_limit (s := s) (v := v) Scoped.zero (fun _ => 0)

lemma knows_roots (τ : E.Trace) {A} (h : Scoped (Chart.roots s) A) (d) :
    τ.Knows A (rootsTest s d) :=
  .blind (by simpa using Chart.le_feed h 0)

lemma live_uses {τ : E.Trace} {A : Exact E.Ω} {c : E.Chart}
    {F : Type} {f : E.Ω → F} (h : Uses c f)
    (l : ∀ p ∈ c, τ.Live A p.sym) : τ.Live A f :=
  (Knows.sum l).down (Test.exact_le.mpr fun _ _ a =>
    h fun _ m => a.eq (Test.le_sum (T := fun p => Test.exact 0 p.sym) m))

lemma live_spot (τ : E.Trace) {c : E.Chart} (g : c.Sound) (w : c.Within s)
    (d) (p) (m : p ∈ c) : τ.Live (rootsTest s d) p.sym := by
  induction p using (measure (Spot.level (E := E))).wf.induction with
  | h p ih =>
    cases p with
    | root r =>
      exact τ.knows_roots (Scoped.exact_iff.mpr (Uses.spot (Chart.mem_roots.mpr (w _ m)))) d
    | key a =>
      obtain ⟨leg,arg⟩ := g a m
      have free : τ.Live (tap a.arg) a.pad :=
        Knows.mk' (fun _ b => Based.exact_iff.mpr ((Based.exact_iff.mp b).pad leg))
          (τ.may_pad (g.charts.mono fun _ l => l m))
      let c' := c.filter fun p => p.level ≤ a.n
      have u : Uses c' a.arg := arg.level fun _ t l => Finset.mem_filter.mpr ⟨t,l⟩
      refine free.trans (live_uses u fun p m' => ?_)
      obtain ⟨t,l⟩ := Finset.mem_filter.mp m'
      exact ih p (Nat.lt_succ_of_le l) t

lemma live_on (τ : E.Trace) {F : Type} {f : E.Ω → F}
    (h : On s f) (d) : τ.Live (rootsTest s d) f := by
  obtain ⟨_,g,w,u⟩ := h
  exact live_uses u (τ.live_spot g w d)

lemma knows_based (τ : E.Trace) {A} (h : Based s A) (d) : τ.Knows A (rootsTest s d) := by
  induction A using Test.plain_induction with
  | zero => exact .zero
  | exact => exact (τ.live_on (Based.exact_iff.mp h) d).tap _
  | add _ _ i j =>
    obtain ⟨l,r⟩ := Based.add_iff.mp h
    exact (i l).add (j r)

lemma good_start {A} (h : Based s A) (l : rootsTest s 0 ≤ A.stamp 0) :
    (start s).Good A :=
  (good_roots s 0).transfer ((start s).knows_based h _) (.blind (by simpa))

lemma valid_start {T} (h : Based s T) (l : widen (rootsTest s 0) ≤ T.stamp 0) :
    (start s).Valid v T :=
  (good_roots s 0).contains ((start s).knows_based (Based.solid_iff.mpr h) _) (by simpa)

lemma good_feed (s : Finset E.Root) (t) :
    (start s).Good ((Chart.roots s).feed t) :=
  good_start (Chart.scoped_feed _ _).roots_based (by simp)

end Trace

@[simp] lemma rootsTest_empty (d) : rootsTest (E := E) ∅ d = 0 := by simp [rootsTest]
@[simp] lemma rootsTest_singleton (r : E.Root) (d) : rootsTest {r} d = tap r.sym d := by
  simp [rootsTest,tap]

lemma rootsTest_union [DecidableEq E.Root] {t} (g : Disjoint s t) (d) :
    rootsTest (s ∪ t) d = rootsTest s d + rootsTest t d := Finset.sum_union g

lemma rootsTest_insert [DecidableEq E.Root] {r} (m : r ∉ s) (d) :
    rootsTest (insert r s) d = tap r.sym d + rootsTest s d := Finset.sum_insert m

namespace Trace
lemma good_nil : (nil E).Good 0 := by simpa [nil] using good_roots (E := E) ∅ 0

lemma good_single (r : E.Root) (d) : (start {r}).Good (tap r.sym d) := by
  simpa using good_roots {r} d

lemma price_single (r : E.Root) (d) (v) :
    (start {r}).q v (widen (tap r.sym d)) = d * r.e := by
  simpa using price_roots {r} d v

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
