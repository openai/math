module

public import OAI.DifferentialTopology.Handles.HandleModels
public import OAI.DifferentialTopology.OrientedSpheres

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {p q : ℕ} {I : Type} [Unique I] {m : ℕ}

def oppositeStereographicProduct (p q) : euclidean q × euclidean p → centerPair p q :=
  Prod.map (splitLastAxis q).reflect.stereographic (splitLastAxis p).reflect.stereographic

lemma diffeoOn_oppositeStereographicProduct : DiffeoOn (oppositeStereographicProduct p q) univ :=
  ⟨fun _ _ => ((splitLastAxis q).reflect.inverseGerms_stereographic _).localDiffeoAt.prodMap ((splitLastAxis p).reflect.inverseGerms_stereographic _).localDiffeoAt,
    ((splitLastAxis q).reflect.stereographic_inj.prodMap (splitLastAxis p).reflect.stereographic_inj).injOn⟩

omit [Unique I] in
lemma upperAttachment_coreSphere (i : I) x : coreSphere (upperAttachment I p q) i x =
    (pole q, x) := by simp [coreSphere, upperAttachment, exitMap]

lemma upperAttachment_openExterior :
    openExterior (upperAttachment I p q) = {z | z.1 ≠ pole q} := by
  ext z
  constructor
  · exact fun w e => w (mem_iUnion.mpr
      ⟨default, z.2, (upperAttachment_coreSphere default _).trans (Prod.ext e.symm rfl)⟩)
  intro n h
  obtain ⟨i, y, j⟩ := mem_iUnion.mp h
  rw [upperAttachment_coreSphere] at j
  exact n (congr_arg Prod.fst j.symm)

lemma oppositeStereographicProduct_eq :
    oppositeStereographicProduct p q '' univ = openExterior (lowerAttachment I p q) ∩ openExterior (upperAttachment I p q) := by
  rw [oppositeStereographicProduct, image_univ, lowerAttachment_openExterior, upperAttachment_openExterior, range_prodMap]
  rw [(splitLastAxis q).reflect.range_stereographic, (splitLastAxis p).reflect.range_stereographic,
    (splitLastAxis p).reflect_reflect, (splitLastAxis q).reflect_reflect]
  ext x
  exact and_comm

variable (P : OrthogonalSplit (euclidean m) (euclidean (q+1)) (euclidean p))
  (Q : OrthogonalSplit (euclidean m) (euclidean (p+1)) (euclidean q))

/-- A diffeomorphism between the model endpoints compatible with both rewrites
across an arbitrary compact in the common domain. -/
lemma exchange_overlap_coordinates
    (n : 1 < m)
    {K : Set (centerPair p q)}
    (k : IsCompact K)
    (d : K ⊆ openExterior (lowerAttachment I p q) ∩ openExterior (upperAttachment I p q)) :
    ∃ e : unitEuclideanSphere m ≃ₜ unitEuclideanSphere m, IsDiffeomorphism ⇑e ∧
      ∀ z ∈ K, e (overlapCoordinates P z) = overlapCoordinates Q z.swap := by
  have b := oppositeStereographicProduct_eq (I := I) (p := p) (q := q)
  obtain ⟨a, s, t⟩ := (diffeoOn_oppositeStereographicProduct (p := p) (q := q)).exists_partialHomeomorph isOpen_univ
  have i : K ⊆ a.target := by rwa [← a.image_source_eq_target, s, t, b]
  obtain ⟨r, c⟩ :=
    (k.image_of_continuousOn (a.continuousOn_symm.mono i)).isBounded.subset_closedBall 0
  let D := closedBall (0 : euclidean q × euclidean p) (max 0 r)
  have F := (lower_model (I := I) P).diffeoOn
  have G := (upper_model (I := I) Q).diffeoOn
  have m (x) : oppositeStereographicProduct p q x ∈ openExterior (lowerAttachment I p q) ∩ openExterior (upperAttachment I p q) :=
    b ▸ show oppositeStereographicProduct p q x ∈ oppositeStereographicProduct p q '' univ from ⟨x, trivial, rfl⟩
  have i₀ : 0 ∈ D := mem_closedBall_self (le_max_left _ _)
  have v := (diffeoOn_oppositeStereographicProduct (p := p) (q := q)).mono (subset_univ D)
  obtain ⟨e, h, l⟩ := unitSphere_star (K := D) (isCompact_closedBall _ _)
    ((convex_closedBall _ _).starConvex i₀) i₀
    (v.join F fun x _ => (m x).1)
    (v.join G fun x _ => (m x).2)
    (by simpa using n)
  refine ⟨e, h, fun z hz => ?_⟩
  have u := closedBall_subset_closedBall (le_max_right 0 r) (c (mem_image_of_mem _ hz))
  have u' := (l.filter_mono (nhds_le_nhdsSet u)).eq_of_nhds
  simp only [comp_apply,← t, a.right_inv (i hz)] at u'
  exact u'
end DifferentialTopology.Handles

end

end

end OAI
