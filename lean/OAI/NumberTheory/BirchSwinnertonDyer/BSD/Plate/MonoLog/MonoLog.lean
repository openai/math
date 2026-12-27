module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiDiff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order

/-!
# Factoring a holomorphic germ with zeros on a union of coordinate hyperplanes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace MonoLog
open Set Metric Filter
open scoped Topology

variable {I J : Type} [Finite I] [Fintype J] {x : J → ℂ}

/-- A connected ball cannot be covered by finitely many proper zero loci. -/
private theorem cover (F : I → (J → ℂ) → ℂ) (h : ∀ i, AnalyticAt ℂ (F i) x)
    (hc : ∀ᶠ y in 𝓝 x, ∃ i, F i y = 0) :
    ∃ i, F i =ᶠ[𝓝 x] 0 := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨r,r0,b⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_all.mpr fun i => (h i).eventually_analyticAt).and hc)
  have a (i) : AnalyticOnNhd ℂ (F i) (ball x r) := fun _ hy => (b hy).1 i
  let s y := Finset.univ.filter fun i => F i y = 0
  have hn : ∃ n, ∃ y ∈ ball x r, (s y).card = n := ⟨_,_,mem_ball_self r0,rfl⟩
  obtain ⟨y,hy,m⟩ := Nat.find_spec hn
  obtain ⟨i,h0⟩ := (b hy).2
  refine ⟨i, ?_⟩
  have ey : F i =ᶠ[𝓝 y] 0 := by
    have step (j) : ∀ᶠ z in 𝓝 y, F j z = 0 → F j y = 0 := by
      by_cases e : F j y = 0
      · exact .of_forall fun _ _ => e
      · exact ((a j y hy).continuousAt.eventually_ne e).mono fun _ h e => (h e).elim
    filter_upwards [isOpen_ball.mem_nhds hy,eventually_all.mpr step] with z hz g
    have sub : s z ⊆ s y := by simpa [s,Finset.subset_iff] using g
    have : i ∈ s z := (Finset.eq_of_subset_of_card_le sub
      (m.trans_le (Nat.find_min' hn ⟨z,hz,rfl⟩))).symm ▸ by simp [s,h0]
    exact (Finset.mem_filter.mp this).2
  exact ((a i).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_ball ..).isPreconnected) hy ey).eventuallyEq_of_mem (ball_mem_nhds x r0)

/-- Minimum modulus criterion for a root on a disk. -/
private theorem root (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (a : AnalyticOnNhd ℂ f (closedBall 0 r)) (h : ∀ t ∈ sphere 0 r, ‖f 0‖ < ‖f t‖) :
    ∃ t ∈ closedBall 0 r, f t = 0 := by
  by_contra! hn
  have h0 := mem_closedBall_self (x := (0:ℂ)) hr.le
  have hd : DiffContOnCl ℂ (fun t => (f t)⁻¹) (closedBall 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact fun t ht => ((a t ht).inv (hn _ ht)).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,b⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_closedBall ⟨_,h0⟩ hd
  rw [frontier_closedBall (hr := hr.ne')] at ht
  refine (show ‖(f 0)⁻¹‖ ≤ ‖(f t)⁻¹‖ from b (subset_closure h0)).not_gt ?_
  simpa using one_div_lt_one_div_of_lt (norm_pos_iff.mpr (hn _ h0)) (h t ht)

private abbrev line (x : J → ℂ) (t : ℂ) := x + t • 1

private theorem line_a (x : J → ℂ) (t) : AnalyticAt ℂ (line x) t :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

variable {p : I → J} (x0 : ∀ i, x (p i) = 0)

def Off (p : I → J) (x : J → ℂ) (f : (J → ℂ) → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, (∀ i, y (p i) ≠ 0) → f y ≠ 0

variable {f : (J → ℂ) → ℂ}

include x0

omit [Finite I] in
/-- For any nearby y the parallel line through y also meets the zero locus;
thus one of the coordinate-hyperplane projections is a zero there. -/
private theorem nearby (hf : AnalyticAt ℂ f x) (ho : Off p x f) (hx : f x = 0) :
    ∀ᶠ y in 𝓝 x, ∃ i, f (line y (-y (p i))) = 0 := by
  have c : Continuous (Function.uncurry (line (J := J))) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have t := c.tendsto (x,0)
  rw [show Function.uncurry line (x,0) = x from by simp [line]] at t
  obtain ⟨r,r0,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (t.eventually (hf.eventually_analyticAt.and ho))
  rw [← closedBall_prod_same] at b
  have tube : ∀ᶠ y in 𝓝 x, ∀ t ∈ sphere (0:ℂ) r,
      ‖f (line y 0)‖ < ‖f (line y t)‖ := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun t ht => ?_
    obtain ⟨a,g⟩ := @b (x,t) ⟨mem_closedBall_self r0.le,sphere_subset_closedBall ht⟩
    simp only [show ∀ y : J → ℂ, line y 0 = y from by simp [line]]
    have h1 : ContinuousAt (f ∘ Prod.fst) (x,t) := ContinuousAt.comp hf.continuousAt continuousAt_fst
    refine h1.norm.eventually_lt
      (a.continuousAt.comp c.continuousAt).norm ?_
    change ‖f x‖ < _
    rw [hx,norm_zero]
    refine norm_pos_iff.mpr (g fun i => ?_)
    have : t ≠ 0 := fun h => (r0.ne (by simpa [mem_sphere,h] using ht))
    simpa [line,x0] using this
  filter_upwards [closedBall_mem_nhds x r0,tube] with y hy h
  have hy' : AnalyticOnNhd ℂ (f ∘ line y) (closedBall 0 r) :=
    fun t ht => AnalyticAt.comp (@b (y,t) ⟨hy,ht⟩).1 (line_a y t)
  obtain ⟨t,ht,e⟩ := root _ r0 hy' h
  have : ¬ ∀ i, line y t (p i) ≠ 0 :=
    fun k => (@b (y,t) ⟨hy,ht⟩).2 k e
  push Not at this
  obtain ⟨i,h⟩ := this
  simp [line] at h
  exact ⟨i, by rw [show -y (p i) = t by linear_combination -h]; exact e⟩

private theorem divide (hf : AnalyticAt ℂ f x) (ho : Off p x f) (hx : f x = 0) :
    ∃ i g, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, f y = y (p i) * g y := by
  let P i (y : J → ℂ) := line y (-y (p i))
  have hP i : AnalyticAt ℂ (P i) x :=
    analyticAt_id.add
      (((ContinuousLinearMap.proj (p i) : (J → ℂ) →L[ℂ] ℂ).analyticAt _).neg.smul analyticAt_const)
  have xP i : P i x = x := by simp [P,line,x0]
  obtain ⟨i,hi⟩ := cover (fun i => f ∘ P i)
    (fun i => AnalyticAt.comp (by rwa [xP]) (hP i)) (nearby x0 hf ho hx)
  obtain ⟨d,a,e⟩ := analytic_diDiff hf
  have l := analyticAt_id.prod (hP i)
  have ad : AnalyticAt ℂ (fun y => d (y,P i y)) x :=
    AnalyticAt.comp (by simpa [xP]) l
  refine ⟨i,fun y => d (y,P i y) 1,
    ((ContinuousLinearMap.apply ℂ ℂ (1:J→ℂ)).analyticAt _).comp ad, ?_⟩
  filter_upwards [hi,l.continuousAt.eventually (by simpa only [id_eq,xP] using e)] with y h k
  change f (P i y) = 0 at h
  dsimp only [id_eq] at k
  rw [h,sub_zero,show y-P i y = y (p i) • 1 by simp [P,line],map_smul] at k
  exact k

omit [Finite I] in
private theorem finite_order (ho : Off p x f) :
    analyticOrderAt (f ∘ line x) 0 ≠ ⊤ := by
  rw [Ne,analyticOrderAt_eq_top]
  intro he
  have t : Tendsto (line x) (𝓝 0) (𝓝 x) := by
    simpa [line] using (line_a x 0).continuousAt.tendsto
  obtain ⟨z,hz,h,e⟩ := ((show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) ((t.eventually ho).and he))).exists
  exact h (fun i => by simpa [line,x0] using (show z ≠ 0 from hz)) e

/-- A holomorphic germ nonzero off the coordinate hyperplanes through x
is a unit times a monomial in these coordinates. Elimination form. -/
theorem elim (hf : AnalyticAt ℂ f x) (ho : Off p x f)
    (P : ((J → ℂ) → ℂ) → Prop)
    (unit : ∀ f, AnalyticAt ℂ f x → f x ≠ 0 → P f)
    (step : ∀ f i g, AnalyticAt ℂ f x → AnalyticAt ℂ g x → Off p x g →
      (∀ᶠ y in 𝓝 x, f y = y (p i) * g y) → P g → P f) :
    P f := by
  suffices ∀ n, ∀ a, analyticOrderAt (a ∘ line x) 0 = n →
      AnalyticAt ℂ a x → Off p x a → P a from this _ f rfl hf ho
  intro n
  induction n using (wellFounded_lt (α := ℕ∞)).induction
  rename_i n ih
  intro a hn ha ao
  by_cases e : a x = 0
  swap; · exact unit a ha e
  obtain ⟨i,g,hg,d⟩ := divide x0 ha ao e
  have go : Off p x g := (d.and ao).mono fun y h k z =>
    h.2 k (h.1.trans (by rw [z,mul_zero]))
  refine step a i g ha hg go d (ih _ ?_ g rfl hg go)
  have u : AnalyticAt ℂ (g ∘ line x) 0 := AnalyticAt.comp (by simpa [line]) (line_a x 0)
  have v : a ∘ line x =ᶠ[𝓝 0] id * (g ∘ line x) := by
    have t : Tendsto (line x) (𝓝 0) (𝓝 x) := by
      simpa [line] using (line_a x 0).continuousAt.tendsto
    filter_upwards [t.eventually d] with z hz
    simpa [line,x0] using hz
  rw [← hn,analyticOrderAt_congr v,analyticOrderAt_mul analyticAt_id u,analyticOrderAt_id,add_comm]
  exact (ENat.lt_add_one_iff (finite_order x0 go)).mpr le_rfl

end MonoLog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
