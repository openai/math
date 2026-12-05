module

public import OAI.DifferentialTopology.Handles.NormalizePair
public import OAI.DifferentialTopology.SphereCharts

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} [Unique I]
variable {n m : ℕ} {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

lemma AdmissibleAttachingMaps.uniform_of_subsingleton
    (f : attachingChartDomain n m → M) (c : DiffeoOn f univ) :
    AdmissibleAttachingMaps ((fun _ => f) : UniformAttachingMaps I n m M) := by
  refine ⟨fun _ z _ => c.localDiffeoAt _ trivial,?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ d
  obtain rfl := Subsingleton.elim i j
  exact congr_arg (Sigma.mk i) ((continuousInjection_attachingCoordinates _ _).injective
    (c.injOn trivial trivial d))

variable {p q m : ℕ}
  (P : OrthogonalSplit (euclidean m) (euclidean (q+1)) (euclidean p))

/-- centerPair p q off puncture(s) mapped to m-1 sphere. -/
def overlapCoordinates (z : centerPair p q) :=
  P.productChart (z.1, (splitLastAxis p).reflect.projection z.2)

lemma entryMap_diffeoOn : DiffeoOn (entryMap (p := p) (q := q)) univ :=
  ⟨fun x _ => (InverseGerms.identity x.1).localDiffeoAt.prodMap ((splitLastAxis p).inverseGerms_stereographic _).localDiffeoAt,
    (Function.injective_id.prodMap (splitLastAxis p).stereographic_inj).injOn⟩

abbrev lowerAttachment (I : Type) (p q : ℕ) : UniformAttachingMaps I (q+1) p (centerPair p q) :=
  fun _ => entryMap

omit [Unique I] in
lemma lowerAttachment_coreSphere (i : I) y : coreSphere (lowerAttachment I p q) i y =
    (y, pole p) := by simp [coreSphere, lowerAttachment, entryMap]

lemma lowerAttachment_openExterior : openExterior (lowerAttachment I p q) = {z | z.2 ≠ pole p} := by
  ext z
  constructor
  · exact fun w e => w (mem_iUnion.mpr
      ⟨default, z.1, (lowerAttachment_coreSphere default _).trans (Prod.ext rfl e.symm)⟩)
  intro n h
  obtain ⟨i, y, j⟩ := mem_iUnion.mp h
  rw [lowerAttachment_coreSphere] at j
  exact n (congr_arg Prod.snd j.symm)

def oppositeEntry : attachingChartDomain (q+1) p → centerPair p q :=
    Prod.map id (splitLastAxis p).reflect.stereographic

lemma range_oppositeEntry :
    range (oppositeEntry (p := p) (q := q)) = openExterior (lowerAttachment I p q) := by
  rw [oppositeEntry, range_prodMap, (splitLastAxis p).reflect.range_stereographic, lowerAttachment_openExterior, (splitLastAxis p).reflect_reflect]
  ext z; exact (and_iff_right (show z.1 ∈ range id by simp))

lemma overlapCoordinates_south (z : attachingChartDomain (q+1) p) :
    overlapCoordinates P (oppositeEntry z) = P.productChart z := by
  simp [overlapCoordinates, oppositeEntry, Prod.map]

abbrev lowerDual (P : OrthogonalSplit (euclidean m) (euclidean (q+1)) (euclidean p)) (I : Type) :
    UniformAttachingMaps I p (q+1) (unitEuclideanSphere m) := fun _ => P.swap.productChart

lemma lowerDual_openExterior : openExterior (lowerDual P I) = range P.productChart := by
  rw [P.range_productChart]
  ext z
  apply not_congr
  constructor
  · intro d
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp d
    change (P.swap.equiv (P.swap.productChart (y, 0)).val).2 = 0
    simp [P.swap.lin_productChart]
  intro n
  have h := P.unit z
  have v : (P.swap.equiv z.val).1 ≠ 0 := by
    change (P.equiv z.val).2 ≠ 0
    intro e; simp [n, e] at h
  let : Nonempty (unitEuclideanSphere p) := ⟨normalize v⟩
  have eq := P.swap.productChart_un v
  let w := P.swap.inverseProductChart z
  refine mem_iUnion.mpr ⟨default, w.1, Eq.trans ?_ eq⟩
  change P.swap.productChart (w.1, 0) = _
  apply congr_arg P.swap.productChart
  refine Prod.ext rfl ?_
  change (0 : euclidean (q+1)) = ‖(P.swap.equiv z.val).1‖⁻¹ • (P.equiv z.val).1
  rw [n, smul_zero]

lemma oppositeEntry_localDiffeoAt (z : attachingChartDomain (q+1) p) :
    LocalDiffeoAt oppositeEntry z :=
  (InverseGerms.identity z.1).localDiffeoAt.prodMap ((splitLastAxis p).reflect.inverseGerms_stereographic _).localDiffeoAt

lemma lower_model :
    FramedSurgery (lowerAttachment I p q) (lowerDual P I) (overlapCoordinates P) := by
  let l : range oppositeEntry = openExterior (lowerAttachment I p q) := range_oppositeEntry
  refine ⟨AdmissibleAttachingMaps.uniform_of_subsingleton _ entryMap_diffeoOn, AdmissibleAttachingMaps.uniform_of_subsingleton _ P.swap.diffeoOn_productChart,?_,?_,?_⟩
  · refine ⟨fun z d => ?_,?_⟩
    · rw [← l] at d
      obtain ⟨z, rfl⟩ := d
      refine LocalDiffeoAt.descend_localDiffeoAt ?_ (oppositeEntry_localDiffeoAt z)
      rw [show overlapCoordinates P ∘ oppositeEntry = P.productChart from funext (overlapCoordinates_south P)]
      exact P.diffeoOn_productChart.localDiffeoAt _ trivial
    · rw [← l]; rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ e
      rw [overlapCoordinates_south, overlapCoordinates_south] at e
      rw [P.productChart_inj e]
  · rw [lowerDual_openExterior,← l,← range_comp,
      show overlapCoordinates P ∘ oppositeEntry = P.productChart from funext (overlapCoordinates_south P)]
  intro i x y r d
  have n := d.1
  change overlapCoordinates P (x, (splitLastAxis p).stereographic (r • y.val)) = P.swap.productChart (y, r • x.val)
  rw [overlapCoordinates, (splitLastAxis p).reflect_projection_stereographic]
  rw [inversion_smul, show sphereInversion y.val = y.val by simp [sphereInversion, y.unit], P.productChart_swap (inv_pos.mpr n), inv_inv]

abbrev upperAttachment (I : Type) (p q : ℕ) : UniformAttachingMaps I (p+1) q (centerPair p q) :=
  fun _ => exitMap

variable (Q : OrthogonalSplit (euclidean m) (euclidean (p+1)) (euclidean q))
lemma upper_model :
    FramedSurgery (upperAttachment I p q) (lowerDual Q I) (overlapCoordinates Q ∘ Prod.swap) := by
  have e : IsDiffeomorphism ⇑(Homeomorph.prodComm (unitEuclideanSphere (p+1)) (unitEuclideanSphere (q+1))) :=
    ⟨fun _ => (inverseGerms_fn _).localDiffeoAt, (Homeomorph.prodComm _ _).bijective⟩
  exact (lower_model Q).cast e (IsAmbientIsotopyEnd.refl univ).diffeo

lemma model_framedNormalForm {s} :
    FramedNormalForm (lowerAttachment I p q) (upperAttachment I p q) s := by
  intro _ _ x y z w _ _
  exact ⟨fun e => ⟨Subsingleton.elim _ _, (Prod.mk.inj e).2.symm, (Prod.mk.inj e).1⟩,
    fun h => Prod.ext h.2.2 h.2.1.symm⟩
end DifferentialTopology.Handles

end

end

end OAI
