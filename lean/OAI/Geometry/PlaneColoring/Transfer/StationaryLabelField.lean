module

public import OAI.Geometry.PlaneColoring.Basic
public import OAI.Geometry.PlaneColoring.Transfer.RegularCoverOfField
public import OAI.Geometry.PlaneColoring.BorelTransfer

/-!
The stationary label field satisfies the unit-edge constraint almost surely
at each fixed angle. Restricting to points of lattice covariance gives the
equivariant field used to construct a stationary law on regular covers.
-/

@[expose] public section

noncomputable section
open _root_.MeasureTheory Filter _root_.Topology Set

namespace OAI.Geometry.PlaneColoring.Transfer

/-- Strictify lattice covariance. At each x keep the field only when
all lattice translates agree. Then use Fubini. -/
lemma law_from_ae_field {A : Type*} [MeasurableSpace A] {C : A → ℂ → Fin 6}
    (μ : Measure A) [IsProbabilityMeasure μ]
    (T : Site → A → A) (hadd : ∀ z w a, T z (T w a) = T (z+w) a)
    (hzero : ∀ a, T 0 a = a) (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (hc : Measurable (Function.uncurry C))
    (hw : ∀ x t, ∀ᵐ a ∂μ, C a x ≠ C a (x + step t))
    (hs : ∀ z x, ∀ᵐ a ∂μ, C (T z a) x = C a (x + Site.vec z)) :
    Cover.HasLaw := by
  classical
  let ok (a) (x) := ∀ z, C (T z a) (x - Site.vec z) = C a x
  let D (a) (x) := if ok a x then C a x else 0
  have hm : Measurable (Function.uncurry D) := by
    have h : MeasurableSet {p : A × ℂ | ok p.1 p.2} := by
      simp only [ok, ofPred_forall]
      exact MeasurableSet.iInter fun z => measurableSet_eq_fun
        (hc.comp (((hT z).measurable.comp measurable_fst).prodMk
          (measurable_snd.sub measurable_const))) hc
    exact Measurable.ite h hc measurable_const
  have he (x) : ∀ᵐ a ∂μ, D a x = C a x := by
    have h : ∀ᵐ a ∂μ, ok a x :=
      ae_all_iff.mpr fun z => by simpa using hs z (x - Site.vec z)
    exact h.mono fun _ ha => ite_eq_left ha
  have hcov (a x z) (h : ok a (x + Site.vec z)) :
      ok (T z a) x ∧ C (T z a) x = C a (x + Site.vec z) := by
    have hz := h z
    rw [add_sub_cancel_right] at hz
    refine ⟨?_, hz⟩
    intro w
    have hw := h (w+z)
    rw [map_add, add_sub_add_right_eq_sub] at hw
    rw [hadd]
    exact hw.trans hz.symm
  refine law_from_field hm ?_ hT ?_
  · have hp : ∀ᵐ p ∂edgeMeasure, ∀ᵐ a ∂μ, D a p.1 ≠ D a (p.1 + step p.2) :=
      .of_forall fun p => by
        filter_upwards [he p.1, he (p.1 + step p.2), hw p.1 p.2] with a h₁ h₂ h₃
        rwa [h₁,h₂]
    have hq : MeasurableSet {q : (ℂ × ℝ) × A |
        D q.2 q.1.1 ≠ D q.2 (q.1.1 + step q.1.2)} :=
      (measurableSet_eq_fun (hm.comp (measurable_snd.prodMk measurable_fst.fst))
        (hm.comp (measurable_snd.prodMk (edge_end.measurable.comp measurable_fst)))).compl
    exact (Measure.ae_ae_comm hq).mp hp
  · intro z a x
    unfold D
    by_cases h : ok a (x + Site.vec z)
    · obtain ⟨h₁,h₂⟩ := hcov a x z h
      rw [ite_eq_left h₁, ite_eq_left h]
      exact h₂
    · have h' : ¬ok (T z a) x := by
        intro h'
        have h'' := (hcov (T z a) (x + Site.vec z) (-z) (by simpa using h')).1
        exact h (by simpa [hadd,hzero] using h'')
      rw [ite_eq_right h', ite_eq_right h]

open OAI.PlaneFiveColor.LabelModel OAI.PlaneFiveColor.Spectral
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors

private def site (z : Site) : E := ⟨Site.vec z, by
  apply mem_algebraicClosure_iff.mpr
  apply (algebraic_complex_iff_coordinates _).mpr
  exact ⟨(isAlgebraic_natCast 3).mul (isAlgebraic_intCast _),
    (isAlgebraic_natCast 3).mul (isAlgebraic_intCast _)⟩⟩

/-- The field also has lattice covariance, inherited from its L² orbit. -/
lemma law_from_labels (ω : Space 6) : Cover.HasLaw := by
  obtain ⟨H, hm, hr⟩ := exists_measurable_label_representative 6 ω
  let C (a) (x) := positiveSelect H (x,a)
  refine law_from_ae_field (C := C) (measure 6 ω) (fun z => trans 6 (site z)) ?_ ?_
    (fun z => trans_preserving 6 ω (site z))
    ((positiveSelect_measurable H hm).comp (measurable_snd.prodMk measurable_fst)) ?_ ?_
  · intro z w a
    have h : site (z+w) = site z + site w := Subtype.ext (map_add Site.vec z w)
    rw [trans_add, h]
  · intro a
    have h : site 0 = 0 := Subtype.ext (map_zero Site.vec)
    rw [h, trans_zero]
  · intro x t
    let u : Circle := ⟨step t, by change dist _ 0 = _; rw [dist_zero_right, norm_step]⟩
    exact ae_positiveSelect_ne hr.sum_eq_one_ae (hr.mul_eq_zero_ae x u)
  · intro z x
    have he : ∀ᵐ a ∂measure 6 ω, ∀ i,
        H i (x, trans 6 (site z) a) = H i (x + Site.vec z,a) := by
      apply ae_all_iff.mpr
      intro i
      have hT := trans_preserving 6 ω (site z)
      have h := Lp.coeFn_compMeasurePreserving (fieldVector 6 ω i x) hT
      rw [← op_apply, fieldVector, op_orbitExtension _ (projected_continuous 6 ω i)] at h
      filter_upwards [hT.quasiMeasurePreserving.ae (hr i x), hr i (x + Site.vec z), h]
        with a ha hb he
      rw [ha, hb]
      exact congrArg Complex.re he.symm
    filter_upwards [he] with a ha
    apply positiveSelect_eq_of_support_eq
    simp only [positiveSupport, ha]

/-- A proper six-coloring of the Euclidean plane induces a stationary law on covers. -/
theorem hasLaw_of_properColoring (h : Problem160.ProperColoring 6) : Cover.HasLaw := by
  obtain ⟨c, hc⟩ := h
  let e := Complex.orthonormalBasisOneI.repr
  apply law_from_labels
  refine ⟨fun x => c (e (x : ℂ)), fun x y hxy => hc _ _ ?_⟩
  rw [e.dist_map, dist_eq_norm]
  exact hxy

end OAI.Geometry.PlaneColoring.Transfer
