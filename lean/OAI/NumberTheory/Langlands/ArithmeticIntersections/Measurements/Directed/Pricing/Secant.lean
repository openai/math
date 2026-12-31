module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.RankCut
import OAI.Probability.Langlands.Call

/-!
# Call secant bound by raw rank

Obtain this first at flat racks, then transfer the bound through convexity.
No horizontal-specific structure is required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Probability.Langlands

open Filter Real
open scoped Ac Topology

open _root_.MeasureTheory

private lemma call_lip (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (h : a ≤ b) :
    callPayoff μ a - callPayoff μ b ≤ μ.real Set.univ * (b-a) := by
  by_cases ha : Integrable (fun x => max (x-a) 0) μ
  · have hb : Integrable (fun x => max (x-b) 0) μ := by
      apply ha.mono' (by fun_prop)
      exact .of_forall fun _ => (by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
        exact max_le_max (by linarith) le_rfl)
    rw [callPayoff,callPayoff, ← integral_sub ha hb,
      ← smul_eq_mul, ← integral_const]
    apply integral_mono (ha.sub hb) (integrable_const _)
    intro x
    exact (sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (x-b) 0])
      (add_nonneg (sub_nonneg.mpr h) (le_max_right ..))))
  · rw [callPayoff, integral_undef ha]
    exact (sub_nonpos.mpr (callPayoff_nonneg μ b)).trans
      (mul_nonneg measureReal_nonneg (sub_nonneg.mpr h))

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable (w : World I C H) {A B : Rack I C H}

private lemma flat_secant {f} (s : w.Safe A B f) (a : A.Flat) (b : B.Flat)
    {r : I → ℝ} {m}
    (rank : ∀ᶠ i in w.t.fl, Through w.k (f i) (r i))
    (hr : Tendsto (fun i => r i * exp (-A.energy i)) w.t.fl (𝓝 m))
    {x y} (h : x ≤ y) :
    w.b.call A B f x - w.b.call A B f y ≤ m * (y-x) := by
  have ob := w.law.observation
  apply le_of_tendsto_of_tendsto ((w.law.scan s a b x).sub (w.law.scan s a b y))
    ((hr.comp ob.tendsto).mul_const (y-x))
  filter_upwards [ob.tendsto.eventually ((s.src.dress.and s.tgt.dress).and rank)]
    with j hj
  let i := w.b.obs.proj j
  let μ := (w.b.obs.read j).law (A.dress i) (B.dress i) (f i)
  have law := ob.reads j
  have : IsFiniteMeasure μ := law.finite hj.1.1 hj.1.2 _
  have u : μ.real Set.univ ≤ r i := by
    obtain ⟨_,hr,_,_,e⟩ := hj.2
    change f i = _ at e
    unfold μ
    rw [e]
    exact (law.mass hj.1.1 hj.1.2 ..).trans hr
  dsimp only [Function.comp_apply]
  rw [← mul_sub]
  have hn := w.t.N_pos i
  have he := mul_le_mul_of_nonneg_left h hn.le
  refine (mul_le_mul_of_nonneg_left ((call_lip μ he).trans
    (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr he))) (div_nonneg (exp_nonneg _) hn.le)).trans ?_
  apply le_of_eq
  change _ = r i * exp (-A.energy i) * (y-x)
  field_simp
  ring

private lemma convex_secant {f g : ℝ → ℝ} {c m : ℝ}
    (cf : ConvexOn ℝ Set.univ f) (h : ∀ z, f z ≤ c + g z)
    (k : ∀ x y, x ≤ y → g x - g y ≤ m * (y-x))
    {x y} (le : x ≤ y) :
    f x - f y ≤ m * (y-x) := by
  have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l' := (l.mul_const (c+g y-f y)).add_const (m*(y-x))
  rw [zero_mul,zero_add] at l'
  refine ge_of_tendsto l' ?_
  filter_upwards [self_mem_nhdsWithin, l.eventually (gt_mem_nhds one_pos)]
    with t ht ht'
  change 0 < t at ht
  let z := y-(y-x)/t
  have e : t*(y-z) = y-x := by
    rw [show y-z = (y-x)/t from sub_sub_cancel ..]
    field_simp
  have a := cf.2 (Set.mem_univ z) (Set.mem_univ y) ht.le
    (sub_nonneg.mpr (show t < 1 from ht').le) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul, show t*z+(1-t)*y = x by linarith] at a
  have ez : z ≤ y := sub_le_self _ (div_nonneg (sub_nonneg.mpr le) ht.le)
  rw [← e]
  linarith [mul_le_mul_of_nonneg_left (h z) ht.le, mul_le_mul_of_nonneg_left (k z y ez) ht.le]

omit [Tensor C] [QLinear C] in
private lemma flat (A : Rack I C H) : (A.move (fun _ => (0:H))).Flat := by
  induction A using Rack.ind with
  | one | vert => exact trivial
  | hor => rfl
  | pair _ _ a b => exact ⟨a,b⟩

namespace World

/-- Lower bound on call secants, from raw rank. -/
lemma secant_rank {f} (s : w.Safe A B f)
    {r : I → ℝ} {m}
    (rank : ∀ᶠ i in w.t.fl, Through w.k (f i) (r i))
    (hr : Tendsto (fun i => r i * exp (-A.energy i)) w.t.fl (𝓝 m))
    {x y} (h : x ≤ y) :
    w.b.call A B f x - w.b.call A B f y ≤ m * (y-x) := by
  let U := A.move (fun _ => (0:H))
  let V := B.move (fun _ => (0:H))
  have p : w.Safe A U (fun _ => aid _) := ⟨s.src,s.src,rfl,temp_id ..⟩
  have q : w.Safe V B (fun _ => aid _) := ⟨s.tgt,s.tgt,rfl,temp_id ..⟩
  have t : w.Safe U V f := ⟨s.src,s.tgt,s.balance,s.temp⟩
  let c := w.b.call A U (fun _ => aid _) 0 + w.b.call V B (fun _ => aid _) 0
  refine convex_secant (c := c) (w.law.convex s) ?_
    (fun _ _ => flat_secant w t (flat A) (flat B) rank hr) h
  intro z
  have k := (w.law.seq p (t.seq q) 0 (z+0)).trans (add_le_add le_rfl (w.law.seq t q z 0))
  have e : (fun i => aid (A.obj i) ≫ₐ f i ≫ₐ aid _) = f := by
    funext i
    rw [Mor.aid_seq, Mor.seq_aid]
  rw [e,zero_add,add_zero,add_comm (w.b.call U V f z), ← add_assoc] at k
  exact k

lemma rank_cut {f} (s : w.Safe A B f) {r : I → ℝ} {z}
    (rank : ∀ᶠ i in w.t.fl, Through w.k (f i) (r i))
    (small : ExpBound w.t r A.energy z)
    {x} (pos : 0 < w.b.call A B f x) :
    0 ≤ z := by
  by_contra! h
  exact pos.not_ge (ge_of_tendsto (w.law.tendsto s) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    have e := w.secant_rank s rank (small.vanishes h) hy
    rwa [zero_mul, sub_nonpos] at e))

lemma zero_of_cut {f} (s : w.Safe A B f) {r : I → ℝ} {z}
    (rank : ∀ᶠ i in w.t.fl, Through w.k (f i) (r i))
    (small : ExpBound w.t r A.energy z) (h : z < 0) (x) :
    w.b.call A B f x = 0 :=
  le_antisymm (le_of_not_gt fun pos => h.not_ge (w.rank_cut s rank small pos)) (w.law.nonneg s x)

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
