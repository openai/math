module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Web
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Schwarz

/-!
# A finite-spanning argument

A family of vectors, one per point on a compact space, is presented
locally in analytic curves (up to a scalar factor). Under uniform
bounds and disk sizes, they span a finite-dimensional space. If
connected, vectors in any small open patch suffice; also Taylor
coefficients at any one point.

Applied to gluing obstructions for principal parts, this substitutes
for more general cohomological results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open RS Set Filter Topology Metric


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma Wheel.fn_zero [CompleteSpace E] {r : ℝ} (p : Wheel E r) : p.fn 0 = p.c 0 := by
  apply (p.hasSum (z := 0) (by simpa using p.pos)).unique
  rw [show (fun n => (0:ℂ)^n • p.c n) = (fun n => if n = 0 then p.c 0 else 0) by
    funext n; cases n <;> simp]
  exact hasSum_ite_eq _ _

structure Loom (X : Type*) (E : Type*) [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  r : ℝ
  pos : 0 < r
  c : X → ℂ → X
  center : ∀ x, Tendsto (c x) (𝓝 0) (𝓝 x)
  inner : ∀ t : ℝ, 0 < t → t ≤ r → ∃ δ : ℝ, 0 < δ ∧
    ∀ x, ball x δ ⊆ c x '' ball 0 t
  q : X → Wheel E r
  bounded : ∃ C : ℝ, ∀ x, ‖(q x).c 0‖ ≤ C
  ride : ∃ C : ℝ, 0 < C ∧ ∀ x z, ‖z‖ < r →
    ∃ d : ℂ, d ≠ 0 ∧ ‖d‖ ≤ C ∧ (q x).fn z = d • (q (c x z)).c 0

namespace Loom

variable [MetricSpace X] (p : Loom X E)

def node (x : X) := (p.q x).c 0

def space : Submodule ℂ E := Submodule.span ℂ (range p.node)

lemma node_mem (x : X) : p.node x ∈ p.space := Submodule.subset_span (mem_range_self x)

lemma fn_mem (V : Submodule ℂ E) (x : X) (z : ℂ) (hz : ‖z‖ < p.r) :
    (p.q x).fn z ∈ V ↔ p.node (p.c x z) ∈ V := by
  obtain ⟨_,_,h⟩ := p.ride
  obtain ⟨_,hd,_,he⟩ := h x z hz
  rw [he, V.smul_mem_iff hd]
  rfl

variable [CompleteSpace E]

variable [ConnectedSpace X] [CompactSpace X]

instance : FiniteDimensional ℂ p.space := by
  obtain ⟨K,hK,hk⟩ := p.ride
  let t := min p.r (p.r/(4*K))
  have hr := p.pos
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,hcov⟩ := p.inner t ht (min_le_left ..)
  obtain ⟨s,_,hfin,hs⟩ := isCompact_univ.finite_cover_balls (X:=X) hδ
  let V : Submodule ℂ E := Submodule.span ℂ (p.node '' s)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hfin.image _)
  have : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  let L := residual V
  let S := ⨆ x, ‖L (p.node x)‖
  have hS x : ‖L (p.node x)‖ ≤ S := by
    refine le_ciSup (f := fun x => ‖L (p.node x)‖) ?_ x
    obtain ⟨C,hC⟩ := p.bounded
    refine ⟨C, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact (norm_residual V _).trans (hC y)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS (Classical.arbitrary X))
  have hSd : S ≤ S/2 := by
    apply ciSup_le
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    obtain ⟨z,hzt,rfl⟩ := hcov x (mem_ball'.mpr hxy)
    have hz := ball_subset_ball (min_le_left ..) hzt
    let f := fun z => L ((p.q x).fn z)
    have hzero : f z = 0 := (residual_eq_zero V _).mpr
      ((p.fn_mem V x z (by simpa using hz)).mpr (Submodule.subset_span
        (mem_image_of_mem _ hy)))
    have hd : DifferentiableOn ℂ f (ball 0 p.r) := by
      intro w hw
      exact (L.differentiableAt.comp w
        ((p.q x).analyticAt (by simpa using hw)).differentiableAt).differentiableWithinAt
    have hb w (hw : w ∈ ball (0:ℂ) p.r) : ‖f w‖ ≤ K*S := by
      obtain ⟨d,_,hb,he⟩ := hk x w (by simpa using hw)
      unfold f
      rw [he, map_smul, norm_smul]
      exact mul_le_mul hb (hS _) (norm_nonneg _) hK.le
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K*S+K*S)
      hd (fun w hw => (dist_le_norm_add_norm ..).trans
        (add_le_add (hb _ hw) (hb _ (mem_ball_self hr)))) hz
    rw [hzero, dist_zero_left] at h
    have he : f 0 = L (p.node x) := congrArg L (p.q x).fn_zero
    rw [he] at h
    refine h.trans ?_
    calc
      _ ≤ (K*S+K*S)/p.r * (p.r/(4*K)) :=
        mul_le_mul_of_nonneg_left ((mem_ball.mp hzt).le.trans (min_le_right ..)) (by positivity)
      _ = S/2 := by field_simp; ring
  apply Submodule.finiteDimensional_of_le (S₂:=V)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact (residual_eq_zero V _).mp (norm_le_zero_iff.mp ((hS x).trans (by linarith)))

lemma coeff_mem (x : X) (n : ℕ) : (p.q x).c n ∈ p.space := by
  apply Wheel.c_mem _ _ p.space.closed_of_finiteDimensional
  filter_upwards [ball_mem_nhds (0:ℂ) p.pos] with z hz
  exact (p.fn_mem _ x z (by simpa using hz)).mpr (p.node_mem _)

omit [CompactSpace X] in
private lemma propagate (V : Submodule ℂ E) (hV : IsClosed (V : Set E)) (x : X)
    (hx : ∀ n, (p.q x).c n ∈ V) : p.space ≤ V := by
  let s := {x | ∀ n, (p.q x).c n ∈ V}
  obtain ⟨δ,hδ,h⟩ := p.inner _ p.pos le_rfl
  have hg x (hx : x ∈ s) y (hy : y ∈ ball x δ) : p.node y ∈ V := by
    obtain ⟨z,hz,rfl⟩ := h x hy
    simp only [mem_ball, dist_zero_right] at hz
    exact (p.fn_mem _ x z hz).mp ((p.q x).fn_mem _ hV hx hz)
  have step x (hx : x ∈ s) : ball x δ ⊆ s := by
    intro y hy n
    apply Wheel.c_mem _ _ hV
    filter_upwards [ball_mem_nhds (0:ℂ) p.pos,
      (p.center y).eventually (isOpen_ball.mem_nhds hy)] with z hz hy
    exact (p.fn_mem _ _ _ (by simpa using hz)).mpr (hg _ hx _ hy)
  have hc : IsClopen s := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro x hx
      exact ⟨δ,hδ,fun _ hy hy' => hx (step _ hy' (mem_ball'.mpr hy))⟩
    · exact Metric.isOpen_iff.mpr fun y hy => ⟨δ,hδ,step y hy⟩
  have he := hc.eq_univ ⟨x,hx⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y,rfl⟩
  exact (show y ∈ s by rw [he]; trivial) 0

lemma span_coeff (x : X) : Submodule.span ℂ (range (p.q x).c) = p.space := by
  let V := Submodule.span ℂ (range (p.q x).c)
  have hle : V ≤ p.space := Submodule.span_le.mpr (range_subset_iff.mpr (p.coeff_mem x))
  have := Submodule.finiteDimensional_of_le hle
  exact le_antisymm hle (p.propagate V V.closed_of_finiteDimensional x
    (fun _ => Submodule.subset_span (mem_range_self _)))

lemma span_open {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    Submodule.span ℂ (p.node '' U) = p.space := by
  let V := Submodule.span ℂ (p.node '' U)
  have hle : V ≤ p.space := Submodule.span_mono (image_subset_range ..)
  have := Submodule.finiteDimensional_of_le hle
  obtain ⟨x,hx⟩ := hne
  refine le_antisymm hle (p.propagate V V.closed_of_finiteDimensional x ?_)
  apply Wheel.c_mem _ _ V.closed_of_finiteDimensional
  filter_upwards [ball_mem_nhds (0:ℂ) p.pos, (p.center x).eventually (ho.mem_nhds hx)]
    with z hz hu
  exact (p.fn_mem _ x z (by simpa using hz)).mpr
    (Submodule.subset_span (mem_image_of_mem _ hu))

variable {ι : Type*}

/-- A finite basis certificate among an indexed family. -/
structure Pick (a : ι → E) (d : Finset ι) : Prop where
  free (b : ι → ℂ) : (∑ i ∈ d, b i • a i) = 0 → ∀ i ∈ d, b i = 0
  writes {u} : u ∈ p.space → ∃ b : ι → ℂ, (∑ i ∈ d, b i • a i) = u

private lemma pick {a : ι → E} {U : Set ι}
    (ha : Submodule.span ℂ (a '' U) = p.space) :
    ∃ d : Finset ι, ↑d ⊆ U ∧ p.Pick a d := by
  classical
  obtain ⟨b,hb,_,hg,hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ a)
    (empty_subset U)
  have hm i (h : i ∈ b) : a i ∈ p.space := by
    rw [← ha]
    exact Submodule.subset_span (mem_image_of_mem _ (hb h))
  have hfin : b.Finite := by
    have h : LinearIndependent ℂ (fun i : b => (⟨a i, hm _ i.2⟩ : p.space)) :=
      LinearIndependent.of_comp p.space.subtype hi
    exact h.finite
  lift b to Finset ι using hfin
  refine ⟨b,hb,linearIndepOn_finset_iff.mp hi,?_⟩
  intro u hu
  have hle : p.space ≤ Submodule.span ℂ (a '' (b : Set ι)) :=
    ha ▸ (Submodule.span_le.mpr hg)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).mp (hle hu)
  use fun i => if h : i ∈ b then c ⟨i,h⟩ else 0
  rw [← Finset.sum_attach]
  simpa using hc

lemma pick_open {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ d : Finset X, ↑d ⊆ U ∧ p.Pick p.node d :=
  p.pick (p.span_open ho hne)

lemma pick_coeff (x : X) : ∃ d, p.Pick (p.q x).c d := by
  obtain ⟨d,_,h⟩ := p.pick (U:=univ) (a:=(p.q x).c) (by rw [image_univ, p.span_coeff])
  exact ⟨_, h⟩

end Loom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
