module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OAI

@[expose] public section

open Set Function Filter Topology Module MeasureTheory Measure
open scoped NNReal Topology ContDiff

noncomputable section

namespace AlgebraicTopology.GeneralPosition

/-!
# Parametric transversality, sparse dimension range

Fixed and countable-family exceptional sets removed simultaneously a.e. in any
finite-dimensional perturbation parameter space. Tailored to pair, triple and rank
conditions when generic intersections have dimension zero or less.

The passage from a submersion to a slice uses a local inverse chart.
The case of *equal* dimension (2+2 intersection in dim4) uses Sard
`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`. Since the critical parameter
locus lives on the same dimension chart now, shrinking around one base point does not
produce null images. Need det-zero at every bad parameter.
-/

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
variable [MeasurableSpace Θ] [BorelSpace Θ]
variable (μ : Measure Θ) [IsAddHaarMeasure μ]

/-- Sard's lemma, domain equal dimension but different model. -/
lemma image_critical_null_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = finrank ℝ Θ) {f : E → Θ} {s : Set E}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (crit : ∀ x ∈ s, ¬ Surjective (fderiv ℝ f x)) : μ (f '' s) = 0 := by
  let e : Θ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hE.symm
  have a : μ ((f ∘ e) '' (e ⁻¹' s)) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => (fderiv ℝ f (e x)).comp e.toContinuousLinearMap)
      (fun x hx => (((hf _ hx).hasFDerivAt).comp x e.hasFDerivAt).hasFDerivWithinAt) (by
        intro x hx
        by_contra hn
        apply crit _ hx
        have u := Module.End.isUnit_iff ((fderiv ℝ f (e x)).comp e.toContinuousLinearMap).toLinearMap
        have h := (u.mp ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))).2
        intro y
        obtain ⟨z, hz⟩ := h y
        exact ⟨e z, hz⟩)
  rwa [image_comp, image_preimage_eq _ e.surjective] at a

lemma image_smooth_null_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E < finrank ℝ Θ) {f : E → Θ} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) : μ (f '' s) = 0 := by
  have d : dimH (f '' s) < finrank ℝ Θ :=
    lt_of_le_of_lt (b := dimH s) (dimH_image_le_of_locally_lipschitzOn <| by
      intro x hx
      obtain ⟨L, U, hU, h⟩ := (hf x hx).exists_lipschitzOnWith
      exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, h⟩)
      (lt_of_le_of_lt ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E))
        (Nat.cast_lt.mpr hE))
  refine measure_zero_of_dimH_lt (d := (finrank ℝ Θ : ℝ≥0)) ?_ ?_
  · simp only [NNReal.coe_natCast]
    exact absolutelyContinuous_isAddHaarMeasure _ _
  simpa using d

omit [BorelSpace Θ] [μ.IsAddHaarMeasure] in
lemma measure_of_projection_of_local {B : Set (J × Θ)}
    (h : ∀ z ∈ B, ∃ U ∈ 𝓝 z, μ (Prod.snd '' (U ∩ B)) = 0) :
    μ (Prod.snd '' B) = 0 := by
  choose U v w using fun x : B => h x x.2
  obtain ⟨S, c, m⟩ := countable_cover_nhds (fun x : B =>
    show Subtype.val ⁻¹' (U x) ∈ 𝓝 x from continuous_subtype_val.continuousAt (v x))
  have := c.to_subtype
  refine measure_mono_null (t := ⋃ x : S, Prod.snd '' (U x.1 ∩ B)) ?_
    (measure_iUnion_null fun x : S => w x.1)
  rintro _ ⟨z, g, rfl⟩
  obtain ⟨x, s, u⟩ := mem_iUnion₂.mp (show (⟨z, g⟩ : B) ∈ _ from
    Eq.mpr (congrArg ((⟨z, g⟩ : B) ∈ ·) m) trivial)
  exact mem_iUnion.mpr ⟨⟨x, s⟩, _, ⟨u, g⟩, rfl⟩

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J] [FiniteDimensional ℝ M] [MeasurableSpace Θ]
    [BorelSpace Θ] in
/-- Algebra behind parametric transversality: full rank in ambient and
parameter directions within the level set forces full rank along the slice. -/
lemma full_slice (A : J × Θ →L[ℝ] M) (ha : Surjective A)
    (h : ∀ θ : Θ, ∃ v : J × Θ, A v = 0 ∧ v.2 = θ) :
    Surjective (A.comp (ContinuousLinearMap.inl ℝ J Θ)) := by
  intro y
  obtain ⟨⟨x, θ⟩, rfl⟩ := ha y
  obtain ⟨⟨x', θ'⟩, hv, rfl⟩ := h θ
  refine ⟨x-x', ?_⟩
  change A (x-x', (0 : Θ)) = _
  rw [show (x-x', (0 : Θ)) = (x, θ') - (x', θ') from (by simp), map_sub, hv, sub_zero]

/-- Local chart proof. Use a single critical set for multiple coincident sheets.
`hø`: on neighbouring bad points, `g` is the same witness AND those points are
nontransverse for `g`.

Typical `g(a,b,theta)=sheet(theta,a)-sheet(theta,b)`. For obstruction dimension
strict (e.g. triples here), slice rank is automatically insufficient.
-/
lemma local_measure {B : Set (J × Θ)} {g : J × Θ → M} {z : J × Θ}
    (h : ContDiffAt ℝ 1 g z) (ha : Surjective (fderiv ℝ g z))
    (h' : ∀ᶠ w in 𝓝 z, w ∈ B → g w = g z ∧ Surjective (fderiv ℝ g w) ∧
      ¬ Surjective ((fderiv ℝ g w).comp (ContinuousLinearMap.inl ℝ J Θ)))
    (dJ : finrank ℝ J ≤ finrank ℝ M) :
    ∃ U ∈ 𝓝 z, μ (Prod.snd '' (U ∩ B)) = 0 := by
  classical
  let A := (fderiv ℝ g z).toLinearMap
  let E := ↥(LinearMap.ker A)
  have d : finrank ℝ M + finrank ℝ E = finrank ℝ (J × Θ) := by
    have e := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Surjective A from ha)] at e
    simpa using e
  obtain ⟨p0,j0⟩ := LinearMap.exists_extend (LinearMap.id : E →ₗ[ℝ] E)
  let p : J × Θ →L[ℝ] E := p0.toContinuousLinearMap
  let q := A.prod p0
  have k : Injective q := by
    intro a b e
    let m : E := ⟨a-b, by
      rw [LinearMap.mem_ker, map_sub, show A a = A b from congrArg Prod.fst e, sub_self]⟩
    have w : m = 0 := by
      rw [← LinearMap.id_apply (R := ℝ) m, ←j0]
      change p0 (a-b) = _
      rw [map_sub, show p0 a = p0 b from congrArg Prod.snd e, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val w)
  let c := (LinearEquiv.ofBijective q ⟨k, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod (M := M), d])).mp k⟩).toContinuousLinearEquiv
  let : CompleteSpace (J × Θ) := FiniteDimensional.complete ℝ _
  let o := h.prodMk p.contDiff.contDiffAt
  have a : HasFDerivAt (fun t => (g t, p t)) c.toContinuousLinearMap z :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.prodMk p.hasFDerivAt
  let j := o.toOpenPartialHomeomorph _ a one_ne_zero
  let t : E → J × Θ := fun x => j.symm (g z, x)
  let f : E → Θ := fun x => (t x).2
  have l : ContDiffAt ℝ 1 t (p z) := ((o.to_localInverse a one_ne_zero).comp (p z)
    (f := fun t => (g z, t)) (contDiffAt_const.prodMk contDiffAt_id))
  let U : Set (J×Θ) := { w | w ∈ B → g w = g z ∧ Surjective (fderiv ℝ g w) ∧
      ¬ Surjective ((fderiv ℝ g w).comp (ContinuousLinearMap.inl ℝ J Θ))} ∩ j.source ∩
      {w | ContDiffAt ℝ 1 t (p w)} ∩ {w | ContDiffAt ℝ 1 g w}
  have hu : U ∈ 𝓝 z := inter_mem
    (inter_mem (inter_mem h' (j.open_source.mem_nhds
      (o.mem_toOpenPartialHomeomorph_source a one_ne_zero)))
    (show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 t (p w) from
      p.continuous.continuousAt.eventually (l.eventually (by simp)))) (h.eventually (by simp))
  refine ⟨U, hu, ?_⟩
  let s : Set E := p '' (U ∩ B)
  have hj {w} (hw : w ∈ U ∩ B) : t (p w) = w := by
    dsimp only [t]
    rw [← show g w = g z from hw.1.1.1.1 hw.2 |>.1]
    exact j.left_inv hw.1.1.1.2
  have lf : ∀ x ∈ s, ContDiffAt ℝ 1 f x := by
    rintro _ ⟨w, hw, rfl⟩
    exact (show ContDiffAt ℝ 1 t _ from hw.1.1.2).snd
  apply measure_mono_null (t := f '' s)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, mem_image_of_mem _ hw, congrArg Prod.snd (hj hw)⟩
  rw [finrank_prod] at d
  rcases lt_or_eq_of_le dJ with he | he
  · exact image_smooth_null_lt μ (by omega) lf
  apply image_critical_null_eq μ (by omega) (fun x hx => (lf x hx).differentiableAt one_ne_zero)
  rintro _ ⟨w, hw, rfl⟩ hf
  apply (hw.1.1.1.1 hw.2).2.2
  have htj : DifferentiableAt ℝ t (p w) := (show ContDiffAt ℝ 1 t _ from hw.1.1.2).differentiableAt one_ne_zero
  have dg : DifferentiableAt ℝ g (t (p w)) := by rw [hj hw]; exact (show ContDiffAt ℝ 1 g _ from hw.1.2).differentiableAt one_ne_zero
  apply full_slice _ (hw.1.1.1.1 hw.2).2.1
  intro θ
  obtain ⟨e, he⟩ := hf θ
  refine ⟨fderiv ℝ t (p w) e, ?_, ?_⟩
  · have eqconst : g ∘ t =ᶠ[𝓝 (p w)] fun _ => g z := by
      have hj' : (g z, p w) ∈ j.target :=
        (show g w = g z from (hw.1.1.1.1 hw.2).1) ▸ j.map_source hw.1.1.1.2
      have hk : ∀ᶠ u : E in 𝓝 (p w), (g z,u) ∈ j.target :=
        (continuous_const.prodMk continuous_id).continuousAt
          (j.open_target.mem_nhds hj')
      filter_upwards [hk] with u hu
      exact congrArg Prod.fst (j.right_inv hu)
    have deq := eqconst.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ dg htj, fderiv_fun_const, hj hw] at deq
    exact congrArg (fun b : E →L[ℝ] M => b e) deq
  · rw [htj.hasFDerivAt.snd.fderiv] at he
    exact he

/-- Parametric transversality of projected subsets given ONE local witness at a time.
Useful stereographic, neighborhood-overlap and stratum-specific witnesses.
 Doesn't require countably many witnesses—second countable space automatically covers.
 For obstructions requiring a single criterion per point, `measure_projection_nonregular`
 exposes common API. -/
theorem measure_projection_nonregular_local (dJ : finrank ℝ J ≤ finrank ℝ M) {B : Set (J × Θ)}
    (h : ∀ z ∈ B, ∃ g : J × Θ → M, ContDiffAt ℝ 1 g z ∧ Surjective (fderiv ℝ g z) ∧
      ∀ᶠ w in 𝓝 z, w ∈ B → g w = g z ∧ Surjective (fderiv ℝ g w) ∧
        ¬ Surjective ((fderiv ℝ g w).comp (ContinuousLinearMap.inl ℝ J Θ))) :
    μ (Prod.snd '' B) = 0 := by
  apply measure_of_projection_of_local
  intro z hz
  obtain ⟨g, hl, ha, h'⟩ := h z hz
  exact local_measure μ hl ha h' dJ

theorem measure_projection_nonregular (dJ : finrank ℝ J ≤ finrank ℝ M) {B : Set (J × Θ)}
    (g : J × Θ → M)
    (h : ∀ z ∈ B, ContDiffAt ℝ 1 g z ∧ g z = 0 ∧ Surjective (fderiv ℝ g z) ∧
      ¬ Surjective ((fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ J Θ))) :
    μ (Prod.snd '' B) = 0 := by
  apply measure_projection_nonregular_local μ dJ
  intro z hz
  refine ⟨g, (h z hz).1, (h z hz).2.2.1, Filter.Eventually.of_forall ?_⟩
  exact fun w hw => ⟨(h w hw).2.1.trans (h z hz).2.1.symm, (h w hw).2.2⟩

theorem measure_projection_avoid (dJ : finrank ℝ J < finrank ℝ M) {B : Set (J × Θ)}
    (g : J × Θ → M)
    (h : ∀ z ∈ B, ContDiffAt ℝ 1 g z ∧ g z = 0 ∧ Surjective (fderiv ℝ g z)) :
    μ (Prod.snd '' B) = 0 := by
  apply measure_projection_nonregular μ dJ.le g
  intro z hz
  refine ⟨(h z hz).1, (h z hz).2.1, (h z hz).2.2, fun f => dJ.not_ge ?_⟩
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := ((fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ J Θ)).toLinearMap) f

omit [MeasurableSpace Θ] [BorelSpace Θ] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J]
    [FiniteDimensional ℝ M] in
lemma fderiv_slice {g : J × Θ → M} {z : J × Θ} (d : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun x => g (x, z.2)) z.1 = (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ J Θ) := by
  have i : HasFDerivAt (fun x : J => (x, z.2)) (ContinuousLinearMap.inl ℝ J Θ) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const (x := z.1) _)
  exact (d.hasFDerivAt.comp _ i).fderiv

/-- Special case of the parametric transversality theorem where generic intersections
have nonpositive dimension. Handles fixed locus exception: output is only regular at
hits **inside the requested set**, no differentiability outside whatsoever. -/
theorem ae_slices_regular (dJ : finrank ℝ J ≤ finrank ℝ M) (g : J × Θ → M)
    {s : Set (J × Θ)} (h : ∀ z ∈ s, g z = 0 → ContDiffAt ℝ 1 g z ∧ Surjective (fderiv ℝ g z)) :
    ∀ᵐ θ ∂μ, ∀ x, (x, θ) ∈ s → g (x, θ) = 0 → Surjective (fderiv ℝ (fun y => g (y, θ)) x) := by
  let B := {z : J × Θ | z ∈ s ∧ g z = 0 ∧
    ¬ Surjective (fderiv ℝ (fun x => g (x, z.2)) z.1)}
  have hB : μ (Prod.snd '' B) = 0 := by
    apply measure_projection_nonregular μ dJ g
    rintro ⟨x, θ⟩ ⟨hz, hg, hc⟩
    obtain ⟨d, u⟩ := h _ hz hg
    rw [fderiv_slice (d.differentiableAt one_ne_zero)] at hc
    exact ⟨d, hg, u, hc⟩
  filter_upwards [show ∀ᵐ θ ∂μ, θ ∉ Prod.snd '' B from compl_mem_ae_iff.mpr hB] with θ hθ
  intro x hx hg
  exact not_not.mp (fun hc => hθ ⟨(x, θ), ⟨hx, hg, hc⟩, rfl⟩)

end AlgebraicTopology.GeneralPosition

end

end

end OAI
