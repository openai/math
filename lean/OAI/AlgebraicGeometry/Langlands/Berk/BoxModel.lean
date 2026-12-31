module

public import OAI.AlgebraicGeometry.Langlands.Berk.RatDense
public import OAI.AlgebraicGeometry.Langlands.Berk.Levels
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-! # A box as an affinoid -/

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A]

variable (K)

/-- Projection to the Berkovich line by a coordinate function. -/
def line (t : A) (x : Berk A) : BLine K where
  toFun a := x (t - algebraMap K A a)
  nonneg _ := apply_nonneg x _
  le_max a b := by
    rw [dist_eq_norm, ← x.apply_algebraMap K, map_sub (algebraMap K A)]
    simpa using x.isNonarchimedean K (t - algebraMap K A b)
      (algebraMap K A b - algebraMap K A a)
  dist_le a b := by
    rw [dist_eq_norm, ← x.apply_algebraMap K, map_sub]
    have h := x.isNonarchimedean K (-(t - algebraMap K A a)) (t - algebraMap K A b)
    rwa [map_neg_eq_map, neg_sub,sub_add_sub_cancel] at h

theorem continuous_line (t : A) : Continuous (line K t) :=
  continuous_induced_rng.mpr (continuous_pi fun _ => continuous_eval _)

structure BoxModel (t : A) (b : BLine.Box K) : Prop where
  dense : RatDense (aeval t : K[X] →ₐ[K] A)
  classic : range (fun z : A →ₐ[K] K => z t) = BLine.pt ⁻¹' b.set

omit [IsUltrametricDist K] in
@[elab_as_elim]
theorem split_induction [IsAlgClosed K] {P : K[X] → Prop} (p)
    (const : ∀ a, P (C a))
    (linear : ∀ a, P (X - C a))
    (mul : ∀ p q, P p → P q → P (p*q)) : P p := by
  induction IsAlgClosed.splits p using Submonoid.closure_induction with
  | mem _ h =>
    rcases h with ⟨_,rfl⟩ | ⟨a,rfl⟩
    · exact const _
    · simpa using linear (-a)
  | one => simpa using const 1
  | mul => apply mul <;> assumption

variable {K} [IsAlgClosed K] {t : A} {b : BLine.Box K}

theorem BoxModel.injective (h : BoxModel K t b) : Function.Injective (line K t) := by
  intro x y e
  apply h.dense.ext_berk
  intro p
  induction p using split_induction with
  | const => simp
  | linear a =>
    rw [map_sub (aeval t : K[X] →ₐ[K] A),aeval_X,aeval_C]
    exact congrArg (fun z : BLine K => z a) e
  | mul _ _ hp hq => rw [map_mul,map_mul,map_mul,hp,hq]

variable [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

omit [IsAlgClosed K] in
theorem line_pt (t : A) (z : A →ₐ[K] K) :
    line K t (pt z) = BLine.pt (z t) := by
  ext a
  change ‖z (t - _)‖ = dist (z t) a
  rw [map_sub,z.commutes,Algebra.algebraMap_self_apply,dist_eq_norm]

namespace BoxModel

theorem coord_injective (h : BoxModel K t b) :
    Function.Injective (fun z : A →ₐ[K] K => z t) :=
  fun z w e => pt_injective (h.injective (by rw [line_pt,line_pt]; exact congrArg _ e))

theorem mem (h : BoxModel K t b) (x) : line K t x ∈ b.set := by
  refine (denseRange_pt (K := K)).induction_on x
    (b.isCompact.isClosed.preimage (continuous_line K t)) ?_
  intro z
  rw [line_pt]
  exact show z t ∈ BLine.pt ⁻¹' b.set from h.classic ▸ ⟨z,rfl⟩

theorem range_line (h : BoxModel K t b) : range (line K t) = b.set := by
  refine Subset.antisymm (range_subset_iff.mpr h.mem)
    (b.subset_closure_interior.trans (closure_minimal ?_ (isCompact_range (continuous_line K t)).isClosed))
  intro y hy
  by_contra hn
  obtain ⟨_,⟨ha,hn'⟩,a,rfl⟩ := mem_closure_iff.mp (BLine.denseRange_pt y)
    _ (isOpen_interior.inter (isCompact_range (continuous_line K t)).isClosed.isOpen_compl)
    ⟨hy,hn⟩
  have hm : a ∈ BLine.pt ⁻¹' b.set := show BLine.pt a ∈ b.set from interior_subset ha
  rw [← h.classic] at hm
  obtain ⟨z,rfl⟩ := hm
  exact hn' ⟨_,line_pt t z⟩

variable (h : BoxModel K t b)
include h

theorem nonempty : Nonempty (Berk A) := by
  have hn := b.outer_mem
  rw [← h.range_line] at hn
  exact ⟨hn.choose⟩

theorem points : Nonempty (A →ₐ[K] K) := by
  have := h.nonempty
  exact denseRange_pt.nonempty

def point : K → (A →ₐ[K] K) := by
  have := h.points
  exact Function.invFun (fun z => z t)

theorem point_apply {a} (ha : BLine.pt a ∈ b.set) : h.point a t = a := by
  have := h.points
  exact Function.invFun_eq (f := fun z : A →ₐ[K] K => z t)
    (show a ∈ range _ from h.classic.symm ▸ ha)

@[simp] theorem point_coord (z) : h.point (z t) = z := by
  apply h.coord_injective (h.point_apply _)
  rw [← line_pt]
  exact h.mem _

theorem point_image {a} (ha : BLine.pt a ∈ b.set) :
    line K t (pt (h.point a)) = BLine.pt a := by rw [line_pt,h.point_apply ha]

omit [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem inducing : IsInducing (line K t) :=
  ((continuous_line K t).isClosedEmbedding h.injective).isInducing

def back : BLine K → Berk A := by
  have := h.nonempty
  exact Function.invFun (line K t)

theorem line_back {y} (hy : y ∈ b.set) :
    line K t (h.back y) = y := by
  have := h.nonempty
  rw [← h.range_line] at hy
  exact Function.invFun_eq hy

@[simp] theorem back_line (x) : h.back (line K t x) = x :=
  h.injective (h.line_back (h.mem x))

variable {x : Berk A}

theorem tendsto_point (hx : line K t x ∈ interior b.set) :
    Tendsto h.point (line K t x).cn (x.cn K) := by
  refine tendsto_comap_iff.mpr (h.inducing.tendsto_nhds_iff.mpr
    ((BLine.tendsto_pt_cn _).congr' ?_))
  filter_upwards [BLine.tendsto_pt_cn _ (mem_interior_iff_mem_nhds.mp hx)]
    with a ha using (h.point_image ha).symm

omit h [IsAlgClosed K] in
theorem tendsto_coord : Tendsto (fun z => z t) (x.cn K) (line K t x).cn :=
  tendsto_comap_iff.mpr
    ((((continuous_line K t).tendsto x).comp (tendsto_pt_cn K x)).congr
      (fun z => line_pt t z))

private theorem harm_poly (hx : line K t x ∈ interior b.set) {p : K[X]}
    (hp : 0 < x (aeval t p)) :
    BLine.HarmAt (line K t x) (fun a => Real.log ‖h.point a (aeval t p)‖) := by
  induction p using split_induction with
  | const => simp; exact BLine.harmAt_const _
  | linear c =>
    rw [map_sub (aeval t : K[X] →ₐ[K] A),aeval_X,aeval_C] at hp ⊢
    have hp' : 0 < line K t x c := hp
    apply (BLine.harmAt_log_dist hp').congr
    filter_upwards [BLine.tendsto_pt_cn _ (mem_interior_iff_mem_nhds.mp hx)] with a ha
    rw [dist_eq_norm,map_sub,h.point_apply ha,(h.point a).commutes,Algebra.algebraMap_self_apply]
  | mul p q ihp ihq =>
    rw [map_mul,map_mul] at hp
    have hp₁ := pos_of_mul_pos_left hp (apply_nonneg _ _)
    have hp₂ := pos_of_mul_pos_right hp (apply_nonneg _ _)
    apply ((ihp hp₁).add (ihq hp₂)).congr
    filter_upwards [((tendsto_eval_cn _).comp (h.tendsto_point hx)) (lt_mem_nhds hp₁),
      ((tendsto_eval_cn _).comp (h.tendsto_point hx)) (lt_mem_nhds hp₂)] with a ha ha'
    rw [map_mul,map_mul,norm_mul]
    exact (Real.log_mul (ne_of_gt ha) (ne_of_gt ha')).symm

variable {u : (A →ₐ[K] K) → ℝ}

theorem harm_iff (hx : line K t x ∈ interior b.set) :
    HarmAt x u ↔ BLine.HarmAt (line K t x) (u ∘ h.point) := by
  constructor
  · intro hu
    induction hu with
    | const => exact BLine.harmAt_const _
    | log d hd =>
      obtain ⟨p,q,hp,hq,e⟩ := h.dense.log hd
      exact ((h.harm_poly hx hp).sub (h.harm_poly hx hq)).congr
        ((((tendsto_pt_cn K x).comp (h.tendsto_point hx)).eventually e).mono
          fun _ he => he.symm)
    | add _ _ ihu ihv => exact ihu.add ihv
    | const_mul _ _ ih => exact ih.const_mul _
    | congr _ e ih => exact ih.congr ((h.tendsto_point hx).eventually e)
  · rintro ⟨s,m,c,hpos,e⟩
    apply ((HarmAt.const c).add (HarmAt.sum fun a ha =>
      (HarmAt.log (t - algebraMap K A a) (hpos a ha)).const_mul (m a))).congr
    filter_upwards [tendsto_coord.eventually e] with z hz
    simpa [dist_eq_norm] using hz.symm

def chart : Chart K A where
  e := {
    toFun := h.back
    invFun := line K t
    source := interior b.set
    target := line K t ⁻¹' interior b.set
    open_source := isOpen_interior
    open_target := isOpen_interior.preimage (continuous_line K t)
    map_source' := fun _ hy => by
      simpa only [mem_preimage,h.line_back (interior_subset hy)]
    map_target' := fun _ hy => hy
    left_inv' := fun _ hy => h.line_back (interior_subset hy)
    right_inv' := fun _ _ => h.back_line _
    continuousOn_invFun := (continuous_line K t).continuousOn
    continuousOn_toFun := h.inducing.continuousOn_iff.mpr (continuousOn_id.congr
      fun _ hy => h.line_back (interior_subset hy))
  }
  point := h.point
  coord z := z t
  map_pt ha := h.injective ((h.line_back (interior_subset ha)).trans
    (h.point_image (interior_subset ha)).symm)
  symm_pt _ := line_pt _ _
  harm_iff {y u} hy := by
    have he := h.line_back (interior_subset hy)
    change HarmAt (h.back y) u ↔ _
    simpa only [he] using h.harm_iff (x := h.back y) (u := u) (by rw [he]; exact hy)

theorem covered (hx : line K t x ∈ interior b.set) : Covered K x := ⟨h.chart,hx⟩

theorem mem_inner (hx : line K t x ∈ interior b.set) : x ∈ inner K A :=
  (h.covered hx).mem_inner

theorem wpsh_iff (hx : line K t x ∈ interior b.set) :
    WPSHAt x u ↔ BLine.WPSHAt (line K t x) (u ∘ h.point) :=
  h.chart.wpsh_iff' hx

theorem wpsh (hu : WPSHOn (inner K A) u) :
    BLine.WPSHOn (interior b.set) (u ∘ h.point) := by
  intro y hy
  exact (h.chart.wpsh_iff hy).mp (hu _ (h.mem_inner (h.chart.e.map_source hy)))

end BoxModel

end OAI.AlgebraicGeometry.Langlands.Berk
