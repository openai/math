module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil
public import OAI.NumberTheory.Langlands.Jensen.Relay
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Stability of a fixed stencil -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter Topology BLine

variable {K : LabelKit} {p : Nat.Primes}

local notation "Gr" => Tilt p (Cp p)

variable {A : Lab K}

/-- Prints the given sample family faithfully for the norm and pair tests. -/
structure Prints {X : Type} [MetricSpace X] [Zero X]
    (s : Script K) (x : Gr → s.samples.Draw p A) (f : Gr → X) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  norm (z) : dist (f z) 0 ^ 2 = w * (x z).sq
  pair {y z r} : s.test .always ((x y).term s.shots) ((x z).term s.shots) r →
    dist (f y) (f z) ^ 2 = w * r

variable {s : Script K}

theorem Play.GoodAt.prints {X : Lab K → Type}
    [∀ B, MetricSpace (X B)] [∀ B, Zero (X B)]
    {P : Play s p X} {rate w}
    (h : P.GoodAt (fun _ => dist) rate w .always)
    (hw : 0 ≤ w) (hz : ∀ B, P.anchor B 0 = 0) (x : Gr → s.samples.Draw p A) :
    Prints s x (fun z => (x z).eval (X := X) P.sample) w := by
  have n : ∀ B (i : s.samples.Draw p B),
      dist (i.eval (X := X) P.sample) 0 ^ 2 = w * i.sq := by
    intro B i
    cases i with
    | mk i => simpa [hz, Samples.Draw.eval, Samples.Draw.sq] using h (.sample i 0)
  refine ⟨hw, fun _ => n _ _, ?_⟩
  intro y z r hr
  have ev : ∀ B (i : s.samples.Draw p B),
      P.eval (i.term s.shots) = i.eval (X := X) P.sample :=
    fun _ i => by cases i; rfl
  simpa only [ev] using h (.test hr)

variable {d : Stencil s.samples}
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {x : Tilt p (Cp p) → s.samples.Draw p A}

variable (hd : d.Valid s) (hV : IsOpen V) (hS : V ⊆ S.region) (hx : x ∈ d p S V A)
include hd hV hS hx

theorem Stencil.Valid.equi_prints (B : ℝ) (z : Gr) (hz : pt z ∈ V) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ {X : Type} [MetricSpace X] [Zero X] {f : Gr → X} {w},
      Prints s x f w → w ≤ B → dist (f y) (f z) < ε := by
  let D := max B 1
  have hD : 0 < D := lt_max_of_lt_right one_pos
  filter_upwards [(hd hV hS x hx).2 z hz (ε^2 / D) (by positivity)] with y hy
  intro X _ _ f w hp hw
  obtain ⟨r,hr,ht⟩ := hy
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [hp.pair ht]
  by_cases hr' : r < 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.nonneg hr'.le).trans_lt (by positivity)
  · exact (mul_le_mul_of_nonneg_right (hw.trans (le_max_left B 1)) (not_lt.mp hr')).trans_lt
      ((lt_div_iff₀' hD).mp hr)

theorem Stencil.Valid.bound_prints (B : ℝ) :
    ∃ D, ∀ {X : Type} [MetricSpace X] [Zero X] {f : Gr → X} {w},
      Prints s x f w → w ≤ B → ∀ z, pt z ∈ V → dist (f z) 0 ≤ D := by
  obtain ⟨M,hM⟩ := (hd hV hS x hx).1
  use Real.sqrt (B * max M 0)
  intro X _ _ f w hp hw z hz
  apply Real.le_sqrt_of_sq_le
  rw [hp.norm]
  exact mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left M 0)) hp.nonneg |>.trans
    (mul_le_mul_of_nonneg_right hw (le_max_right M 0))

theorem Stencil.Valid.continuous_prints {X : Type} [MetricSpace X] [Zero X]
    {f : Gr → X} {w} (hp : Prints s x f w)
    (z) (hz : pt z ∈ V) : ContinuousAt f z := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hd.equi_prints hV hS hx w z hz ε hε] with _ h
  exact h hp le_rfl

theorem Stencil.Valid.stable_prints {I : Type*} {F : Filter I} {C : I → Ac.{0}}
    [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {T : ∀ i, LMS (C i)} {R : ∀ i, Row (C i)}
    {f : ∀ i, Gr → T i (R i)} (B : ℝ) (hp : ∀ᶠ i in F, ∃ w ≤ B, Prints s x (f i) w) :
    Jensen.StableAlong F V f where
  equi z hz := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hp.prod_mk (hd.equi_prints hV hS hx B z hz ε hε)] with ⟨i,y⟩ h
    obtain ⟨⟨w,hw,hp'⟩,hy⟩ := h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rdist_nonneg ..)]
    apply lt_of_le_of_lt (BTMetric.rdist_le_dist ..)
    rw [(T i).mass, Real.sqrt_one, one_mul, dist_comm]
    exact hy hp' hw
  bound q hq := by
    obtain ⟨D,hD⟩ := hd.bound_prints hV hS hx B
    have e : ∀ᶠ z in q.cn, pt z ∈ V := tendsto_pt_cn q (hV.mem_nhds hq)
    use D
    filter_upwards [hp.prod_mk e] with ⟨i,z⟩ h
    obtain ⟨⟨w,hw,hp'⟩,hz⟩ := h
    apply le_trans (BTMetric.rdist_le_dist ..)
    rw [(T i).mass, Real.sqrt_one, one_mul]
    exact hD hp' hw z hz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
