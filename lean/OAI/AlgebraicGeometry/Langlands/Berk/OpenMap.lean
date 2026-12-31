module

public import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve
public import OAI.AlgebraicGeometry.Langlands.Berk.Levels
public import OAI.AlgebraicGeometry.Langlands.CompletedResidueFields
import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-! # Inner images; openness at classical points -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A] [IsAlgClosed K]

variable (K) in
theorem classical_of_zero (h : IsCurve A) {x : Berk A} {a} (ha : a ≠ 0) (hx : x a = 0) :
    ∃ z : A →ₐ[K] K, x = pt z := by
  have := h.1
  have : a ∈ RingHom.ker (val K x) := show val K x a = 0 from
    norm_eq_zero.mp ((x.norm_val K a).trans hx)
  obtain ⟨z,hz⟩ := Affinoid.exists_pt_of_maximal K _
    (Ring.DimensionLEOne.maximalOfPrime (fun e => ha ((show a ∈ (⊥ : Ideal A) from e ▸ this)))
      (RingHom.ker_isPrime (val K x)))
  refine ⟨z,?_⟩
  ext b
  have : b - algebraMap K A (z b) ∈ RingHom.ker (val K x) := by
    rw [← hz, RingHom.mem_ker]; simp
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  rw [← x.norm_val K, this, norm_val, x.apply_algebraMap K]
  rfl

theorem line_local {t : A} {b : BLine.Box K} {x : Berk A} (hx : x ∈ inner K A)
    (h : ∀ᶠ y in 𝓝 x, line K t y ∈ b.set) :
    line K t x ∈ interior b.set := by
  obtain ⟨V,hV,⟨B,f,hf⟩,hv⟩ := Affinoid.exists_region K h
  have e (y : Berk B) : line K t (map f y) = line K (f t) y := by
    ext a
    change y (f _) = y _
    rw [map_sub, f.commutes]
  obtain ⟨y,rfl⟩ := hf.surj (mem_of_mem_nhds hV)
  rw [e]
  refine line_mem_interior (fun y => ?_) (mem_inner_dom hf hx hV)
  rw [← e]
  exact hv (hf.mem y)

theorem Chart.open_map (c : Chart K A) (h : IsCurve A) {t : A}
    (ht : ∀ a, t - algebraMap K A a ≠ 0)
    {x : K} (hx : BLine.pt x ∈ c.e.source) :
    𝓝 (c.point x t) ≤ Filter.map (fun y => c.point y t) (𝓝 x) := by
  refine le_map_iff.mpr (fun U hU => ?_)
  rw [← BLine.cn_pt] at hU
  obtain ⟨W,hW,hWU⟩ := hU
  obtain ⟨b,hx',hb⟩ := BLine.exists_box (inter_mem hW (c.e.open_source.mem_nhds hx))
  have hs {y} (hy : y ∈ b.set) := (hb hy).2
  have cl (a : K) {y} (hy : y ∈ b.set) (hz : line K t (c.e y) a = 0) :
      ∃ z, y = BLine.pt z ∧ c.point z t = a := by
    obtain ⟨z,he⟩ := classical_of_zero K h (ht a) hz
    have he' := c.e.left_inv (hs hy)
    have hz' := c.e.map_source (hs hy)
    rw [he] at hz' he'
    rw [c.symm_pt hz'] at he'
    rw [he,line_pt] at hz
    refine ⟨_,he'.symm,?_⟩
    rw [c.point_coord hz']
    exact dist_eq_zero.mp hz
  let w := c.point x t
  obtain ⟨y,hy,hm⟩ := b.bd.exists_min_image (fun y => line K t (c.e y) w)
    ⟨_,b.mem_bd.mpr (Or.inl rfl)⟩
  let r := line K t (c.e y) w
  have hr : 0 < r := by
    refine lt_of_le_of_ne ((line K t _).nonneg _) (Ne.symm ?_)
    intro hzero
    obtain ⟨z,rfl,-⟩ := cl w (b.bd_subset hy) hzero
    have : BLine.pt z ∈ frontier b.set := b.frontier_set.symm ▸ hy
    exact this.2 (b.pt_mem_interior (b.bd_subset hy))
  filter_upwards [Metric.ball_mem_nhds w hr] with a ha
  change dist a w < r at ha
  by_contra hna
  let u (z : A →ₐ[K] K) := Real.log ‖z (t - algebraMap K A a)‖
  have hp {y} (hy : y ∈ b.set) : 0 < line K t (c.e y) a := by
    refine lt_of_le_of_ne ((line K t _).nonneg _) (Ne.symm ?_)
    intro hzero
    obtain ⟨z,rfl,hz⟩ := cl a hy hzero
    exact hna ⟨z,hWU (hb hy).1,hz⟩
  have hh : BLine.HarmOn b.set (u ∘ c.point) := fun _ hy =>
    (c.harm_iff (hs hy)).mp (.log _ (hp hy))
  have eq {y} (hy : y ∈ b.set) : BLine.extend (u ∘ c.point) y =
      Real.log (line K t (c.e y) a) := by
    rw [← c.extend_eq (hs hy)]
    exact Covered.log ⟨c, c.e.map_source (hs hy)⟩ (hp hy)
  have hx'' := interior_subset hx'
  have hle := (BLine.harmOn_const (Real.log r)).box_le hh (fun z hz => by
    rw [BLine.extend_const, eq (b.bd_subset hz)]
    exact Real.log_le_log hr ((le_max_iff.mp ((hm z hz).trans ((line K t _).le_max w a))).resolve_right ha.not_ge)
    ) _ hx''
  rw [BLine.extend_const, eq hx'', Real.log_le_log_iff hr (hp hx''), c.map_pt hx,
    line_pt] at hle
  rw [dist_comm] at ha
  exact ha.not_ge hle

end OAI.AlgebraicGeometry.Langlands.Berk
