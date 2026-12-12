module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelClear
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic

/-!
# Semialgebraic approach
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG Geo _root_.AlgebraicGeometry.PSpace
namespace ProjectiveModel
variable {X ι : Type} [Var X] [Fintype ι] (B : ProjectiveModel X ι) {x : X} {i : ι} {U : Set X}

variable {Y : Type} [SACoord Y]

structure Sweep (U : Set X) (q : Y → X) (r : Y → ℝ) : Prop where
  zo : ZO U
  chart : ∃ i, ∀ x ∈ U, B.v x i ≠ 0
  mem (y) : q y ∈ U
  read {f : X → ℂ} : (∀ x ∈ U, MorphAt f x) → SA univ (f ∘ q) ∧ Soft ⊤ r (f ∘ q)

namespace Sweep
variable {B} {q : Y → X} {r : Y → ℝ} [CManifold X]
lemma approach [PreconnectedSpace X] [NeBot (comap q (𝓝 x))]
    (h : B.Sweep U q r) {f : X → ℂ} (e : ∀ᶠ y in znhds x, y ∈ U → MorphAt f y) :
    Soft (comap q (𝓝 x)) r (f ∘ q) ∧
      ∃ g, SA univ g ∧ g =ᶠ[comap q (𝓝 x)] f ∘ q := by
  have t : Tendsto q (comap q (𝓝 x)) (znhds x) := tendsto_comap.mono_right nhds_le_znhds
  obtain ⟨y,hy⟩ := (t.eventually e).exists
  obtain ⟨d,-,s,hs,ns,w⟩ := B.basis e
  obtain ⟨i,hi⟩ := h.chart
  obtain ⟨n,k⟩ := B.clear_open h.zo hi hs (B.mer_of (hy (h.mem y))) (fun a ha n => w a n ha)
  let g (y : Y) := (s (q y) / B.v (q y) i ^ d)⁻¹
  have sa : SA univ g := (h.read (fun y hy => B.untwist hs (hi y hy))).1.inv
  have b : Soft (comap q (𝓝 x)) r g := by
    simp only [g,inv_div]
    exact .of_tendsto ((B.divide (B.twist_v d i) hs ns).holAt.continuousAt.tendsto.comp tendsto_comap)
  have eq : (fun y => g y ^ n * ((s (q y) / B.v (q y) i ^ d) ^ n * f (q y))) =ᶠ[comap q (𝓝 x)] f ∘ q := by
    filter_upwards [t.eventually (B.zopen hs ns)] with y ny
    simp only [g,inv_pow]
    exact inv_mul_cancel_left₀ (pow_ne_zero n (div_ne_zero ny (pow_ne_zero d (hi _ (h.mem y))))) _
  exact ⟨((b.pow n).mul ((h.read k).2.mono le_top)).congr eq,
    _,(sa.pow n).mul (h.read k).1,eq⟩

-- basis: x CP chart j, detect q via g_j = v_j/v_i.
lemma basis (h : B.Sweep U q r) {P : Y → Prop} (p : ∀ᶠ y in comap q (𝓝 x), P y) :
    ∃ W, SA univ W ∧ (∀ᶠ y in comap q (𝓝 x), W y) ∧ ∀ y, W y → P y := by
  obtain ⟨j,hj⟩ := B.some x
  have : Nonempty ι := ⟨j⟩
  let a z k := B.v z k / B.v z j
  have hol : HolAt a x := regAt_pi.mpr (B.ratio hj)
  have rep z (n : B.v z j ≠ 0) : Rep (B.j z) (a z) := by
    rw [show a z = normVec j (B.j z) from funext (B.v_div n)]
    exact (B.chart.mpr n).rep
  have ne := CP.rep_ne_zero (rep x hj)
  have e z (n : a z ≠ 0) : B.j z = CP.proj (a z) := by
    have t : B.v z j ≠ 0 := fun eq => n (funext fun _ => by simp [a,eq])
    exact (rep z t).unique (CP.rep_proj n)
  rw [B.emb.isEmbedding.isInducing.nhds_eq_comap,comap_comap,e x ne,eventually_comap] at p
  obtain ⟨r',pos,w⟩ := Metric.eventually_nhds_iff.mp ((eventually_ne_nhds ne).and
    ((CP.regAt_proj (k := .hol) ne).continuousAt.eventually p))
  have sa : SA univ (a ∘ q) := by
    obtain ⟨i,hi⟩ := h.chart
    have b k : SA univ (fun y => B.v (q y) k / B.v (q y) i) := by
      apply (h.read (f := fun z => B.v z k / B.v z i) ?_).1
      intro z hz
      simpa only [pow_one] using B.untwist (B.twist_v 1 k) (hi z hz)
    exact SA.pi fun k => ((b k).div (b j)).congr fun y =>
      div_div_div_cancel_right₀ (hi _ (h.mem y)) _ _
  exact ⟨fun y => dist (a (q y)) (a x) < r',
    (sa.dist SA.const_univ).lt SA.const_univ,
    hol.continuousAt.tendsto.comp tendsto_comap |>.eventually (Metric.ball_mem_nhds _ pos),
    fun y hy => (w hy).2 y (e _ (w hy).1)⟩

end Sweep
end ProjectiveModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
