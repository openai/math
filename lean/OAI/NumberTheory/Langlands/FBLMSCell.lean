module

public import OAI.NumberTheory.Langlands.FBLMS
public import OAI.NumberTheory.Langlands.CForm

/-!
# The formal-bundle LMS row as a cell

`A.asCell` maps the row space homeomorphically to the cell.
`A.cellIso` is the inverse as an isometric equivalence (total units).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

universe u
open scoped Ac

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

private theorem iso_dense {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompleteSpace Y] [CompleteSpace Z] {f : X → Y} {g : X → Z}
    (hf : Isometry f) (hg : Isometry g) (df : DenseRange f) (dg : DenseRange g) :
    ∃ e : Y ≃ᵢ Z, ∀ x, e (f x) = g x := by
  let d := hf.isUniformInducing.isDenseInducing df
  have eqn := d.extend_eq hg.continuous
  have cont : Continuous (d.extend g) :=
    (uniformContinuous_uniformly_extend hf.isUniformInducing df hg.uniformContinuous).continuous
  have iso : Isometry (d.extend g) := by
    intro x y
    refine df.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    intro a b
    rw [eqn, eqn, hf, hg]
  have surj : Function.Surjective (d.extend g) :=
    fun y => closure_minimal (s := Set.range g) (by rintro _ ⟨x, rfl⟩; exact ⟨_, eqn x⟩)
      iso.isClosedEmbedding.isClosed_range (dg y)
  exact ⟨⟨Equiv.ofBijective _ ⟨iso.injective, surj⟩, iso⟩, eqn⟩

namespace Row
open FB

variable [GenericSeed.{u}] [LengthComplete C] [LMS.CompletionTheory.{u}] (A : Row (FB C))


theorem exists_cellIso :
    ∃ e : (LForm.base A.obj).Cell ≃ᵢ A.space, ∀ x,
      e ((LForm.baseChart A.obj).embed x) = ⟨A.point x⟩ := by
  let := BT.metricSpace (BL A.obj)
  refine iso_dense (Z := A.space) (g := fun x => ⟨A.point x⟩)
    (isometry_iff_dist_eq.mpr (LForm.baseChart A.obj).dist_embed)
    (isometry_iff_dist_eq.mpr ?_) (LForm.baseChart A.obj).dense_embed ?_
  · intro x y
    rw [Weight.dist_eq, coe_dimPos, A.dist_point, Real.sqrt_inv,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr A.dim_pos).ne']
    rfl
  · exact Weight.valUniformEquiv.symm.toHomeomorph.surjective.denseRange.comp A.dense_point
      Weight.uniformContinuous_mk.continuous

def cellIso : (LForm.base A.obj).Cell ≃ᵢ A.space := A.exists_cellIso.choose

theorem cellIso_embed (x : BL A.obj) :
    A.cellIso ((LForm.baseChart A.obj).embed x) = ⟨A.point x⟩ :=
  A.exists_cellIso.choose_spec x

def asCell : system C A ≃ₜ (LForm.base A.obj).Cell :=
  Weight.valUniformEquiv.symm.toHomeomorph.trans A.cellIso.symm.toHomeomorph

@[simp] theorem asCell_point (x : BL A.obj) :
    A.asCell (A.point x) = (LForm.baseChart A.obj).embed x :=
  A.cellIso.symm_apply_eq.mpr (A.cellIso_embed x).symm


@[simp] theorem asCell_zero : A.asCell 0 = 0 := by
  rw [← A.point_base, A.asCell_point, LForm.Chart.embed_base]

theorem dist_asCell (x y : system C A) :
    dist (A.asCell x) (A.asCell y) = √(A.dim) * dist x y :=
  (A.cellIso.symm.dist_eq ⟨x⟩ ⟨y⟩).trans (Weight.dist_eq ..)

theorem rk_asCell (x : system C A) :
    rk (A.asCell x) = A.dim * rk x := by
  refine A.dense_point.induction_on x (isClosed_eq ?_ ?_) fun v => ?_
  · exact BTMetric.continuous_rk.comp A.asCell.continuous
  · exact continuous_const.mul BTMetric.continuous_rk
  · rw [A.asCell_point, LForm.Chart.rk_embed, A.rk_point,
      mul_inv_cancel_left₀ A.dim_ne_zero]

theorem gap_asCell (x y : system C A) :
    gap (A.asCell x) (A.asCell y) = A.dim * gap x y := by
  refine A.dense_point.induction_on₂ (isClosed_eq ?_ ?_) ?_ x y
  · exact BTMetric.continuous_gap.comp ((A.asCell.continuous.comp continuous_fst).prodMk
      (A.asCell.continuous.comp continuous_snd))
  · exact continuous_const.mul BTMetric.continuous_gap
  · intro a b
    rw [A.asCell_point, A.asCell_point, LForm.Chart.gap_embed, A.gap_point,
      mul_inv_cancel_left₀ A.dim_ne_zero]

theorem asCell_shift (x : system C A) (t : ℝ) :
    A.asCell (shift x t) = shift (A.asCell x) t := by
  refine A.dense_point.induction_on x (isClosed_eq ?_ ?_) fun a => ?_
  · exact A.asCell.continuous.comp (BTMetric.isometry_shift t).continuous
  · exact (BTMetric.isometry_shift t).continuous.comp A.asCell.continuous
  · rw [← A.point_shift, A.asCell_point, A.asCell_point, LForm.Chart.embed_shift]

@[simp] theorem asCell_le {x y : system C A} :
    A.asCell x ≤ A.asCell y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_asCell, mul_eq_zero_iff_left A.dim_ne_zero, gap_eq_zero]

def asCellOrder : system C A ≃o (LForm.base A.obj).Cell where
  toEquiv := A.asCell.toEquiv
  map_rel_iff' := A.asCell_le

theorem asCell_sup (x y : system C A) : A.asCell (x ⊔ y) = A.asCell x ⊔ A.asCell y :=
  A.asCellOrder.map_sup ..

theorem asCell_inf (x y : system C A) : A.asCell (x ⊓ y) = A.asCell x ⊓ A.asCell y :=
  A.asCellOrder.map_inf ..

end Row
end OAI.NumberTheory.Langlands
