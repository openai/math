module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Hess
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Lip
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Properties of the generalized Hessian

For C¹,¹ germs on the Hermitian matrices, the Hessian at zero is
symmetric, linear in the germ, commutes with reindexing, captures
continuous mixed partial derivatives, and is an average of generic
limiting Hessians along PD filters.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Hess
open Set Topology Filter MeasureTheory
open scoped NNReal

variable {D E : Type} [Finite D] [Finite E] {U : Ultrafilter (HMat D)}
  {f g : HMat D → ℝ}

local notation "𝕌" => (U : Filter (HMat D))


lemma choice_generic : Generic (choice D) := by
  suffices h : ∃ U : Ultrafilter (HMat D), Generic U by
    rw [choice, dite_eq_left h]
    exact h.choose_spec
  borelize (HMat D)
  let μ : Measure (HMat D) := Measure.addHaar
  let S : Set (HMat D) := {Z | Z.PosDef}
  let l := 𝓝[S] 0 ⊓ ae μ
  have : l.NeBot := by
    refine inf_neBot_iff.mpr fun V hV W hW => ?_
    obtain ⟨v, hv, h0, hvV⟩ := mem_nhdsWithin.mp hV
    have hc : (0 : HMat D) ∈ closure S := by
      unfold S; rw [HMat.closure_posDef, mem_Ici]
    have h := (hv.inter HMat.isOpen_posDef).measure_pos μ (mem_closure_iff.mp hc v hv h0)
    by_contra h'
    exact h.ne' (measure_mono_null (show v ∩ S ⊆ Wᶜ from
      fun x hx hxW => h' ⟨x, hvV hx, hxW⟩) hW)
  have hl : (Ultrafilter.of l : Filter (HMat D)) ≤ 𝓝[S] 0 :=
    (Ultrafilter.of_le l).trans inf_le_left
  refine ⟨Ultrafilter.of l, hl.trans nhdsWithin_le_nhds, hl self_mem_nhdsWithin, ?_⟩
  intro m b ν hν
  have hm : m = borel (HMat D) := BorelSpace.measurable_eq
  subst m
  exact (Ultrafilter.of_le l).trans (inf_le_right.trans
    (Measure.absolutelyContinuous_isAddHaarMeasure μ ν).ae_le)


lemma Generic.select (h : Generic U) (e : E ≃ D) :
    Generic (U.map fun Z => Z.select e) := by
  let L : HMat D ≃L[ℝ] HMat E :=
    { HMat.selectL e with
      invFun := HMat.selectL e.symm
      left_inv := fun Z => by simp [HMat.select_select]
      right_inv := fun Z => by simp [HMat.select_select]
      continuous_toFun := (HMat.selectL e).continuous
      continuous_invFun := (HMat.selectL e.symm).continuous }
  constructor
  · change Tendsto L 𝕌 (𝓝 0)
    simpa only [map_zero] using (L.continuous.tendsto 0).mono_left h.near
  · exact h.pd.mono fun Z hZ => hZ.select e.injective
  · intro m b ν hν
    borelize (HMat D)
    let μ : Measure (HMat D) := Measure.addHaar
    have := L.isAddHaarMeasure_map μ
    have hL : Measure.QuasiMeasurePreserving L μ ν :=
      ⟨L.continuous.measurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
    exact hL.tendsto_ae.mono_left (h.haar μ)

lemma reindex_generic (n : ℕ) (e : D ≃ Fin n) : Generic (reindex n e) :=
  choice_generic.select e


section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : HMat D → F}

lemma Generic.rademacher (h : Generic U) (hp : ∃ s ∈ 𝓝 0, ∃ C, LipschitzOnWith C p s) :
    ∀ᶠ Z in 𝕌, DifferentiableAt ℝ p Z := by
  borelize (HMat D)
  obtain ⟨s, hs, C, hl⟩ := hp
  filter_upwards [hl.ae_differentiableWithinAt_of_mem.filter_mono (h.haar Measure.addHaar),
    (eventually_eventually_nhds.mpr hs).filter_mono h.near] with Z he hz
  exact (he hz.self_of_nhds).differentiableAt hz

lemma Generic.tendsto_fderiv (h : Generic U) (hp : ∃ s ∈ 𝓝 0, ∃ C, LipschitzOnWith C p s) :
    Tendsto (fderiv ℝ p) 𝕌 (𝓝 (limUnder 𝕌 (fderiv ℝ p))) := by
  obtain ⟨s, hs, C, hl⟩ := hp
  have hb : ∀ᶠ Z in 𝕌, fderiv ℝ p Z ∈ Metric.closedBall 0 (C : ℝ) := by
    filter_upwards [(eventually_eventually_nhds.mpr hs).filter_mono h.near] with Z hz
    exact (dist_zero_right (fderiv ℝ p Z)).le.trans (norm_fderiv_le_of_lipschitzOn ℝ hz hl)
  let := FiniteDimensional.proper_real (HMat D →L[ℝ] F)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall 0 C).ultrafilter_le_nhds
      (U.map (fderiv ℝ p)) (le_principal_iff.mpr hb)
  exact tendsto_nhds_limUnder ⟨x, hx⟩

end


namespace Reg

lemma tendsto_along (hf : Reg f) (h : Generic U) :
    Tendsto (fderiv ℝ (fderiv ℝ f)) 𝕌 (𝓝 (along f U)) :=
  h.tendsto_fderiv hf.lip

lemma tendsto_along_apply (hf : Reg f) (h : Generic U) (X Y : HMat D) :
    Tendsto (fun Z => fderiv ℝ (fderiv ℝ f) Z X Y) 𝕌 (𝓝 (along f U X Y)) := by
  have hc : Continuous (fun A : HMat D →L[ℝ] HMat D →L[ℝ] ℝ => A X Y) := by fun_prop
  exact (hc.tendsto _).comp (hf.tendsto_along h)

lemma along_symm (hf : Reg f) (h : Generic U) (X Y : HMat D) :
    along f U X Y = along f U Y X := by
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_along_apply h X Y)
    (hf.tendsto_along_apply h Y X) ?_
  filter_upwards [(eventually_eventually_nhds.mpr hf.diff).filter_mono h.near,
    h.rademacher hf.lip] with Z h1 h2
  exact second_derivative_symmetric_of_eventually (h1.mono fun _ hz => hz.hasFDerivAt)
    h2.hasFDerivAt X Y


set_option linter.unusedSectionVars false
lemma lipAt (hf : Reg f) : LipAt (fderiv ℝ f) 0 := hf.lip

lemma congr (hf : Reg f) (hfg : f =ᶠ[𝓝 0] g) : Reg g := by
  refine ⟨?_, hf.lipAt.congr hfg.fderiv⟩
  filter_upwards [hf.diff, hfg.eventuallyEq_nhds] with Z hz he using he.differentiableAt_iff.mp hz

lemma along_congr (hf : Reg f) (h : Generic U) (hfg : f =ᶠ[𝓝 0] g) :
    along f U = along g U :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_along h)
    ((hf.congr hfg).tendsto_along h) (hfg.fderiv.fderiv.filter_mono h.near)

private lemma fd_add (hf : Reg f) (hg : Reg g) :
    fderiv ℝ (f + g) =ᶠ[𝓝 0] fderiv ℝ f + fderiv ℝ g := by
  filter_upwards [hf.diff, hg.diff] with Z hz hz' using fderiv_add hz hz'

lemma add (hf : Reg f) (hg : Reg g) : Reg (f + g) :=
  ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.add h.2,
   (hf.lipAt.add hg.lipAt).congr (hf.fd_add hg).symm⟩


lemma along_add (hf : Reg f) (hg : Reg g) (h : Generic U) :
    along (f+g) U = along f U + along g U := by
  refine tendsto_nhds_unique_of_eventuallyEq ((hf.add hg).tendsto_along h)
    ((hf.tendsto_along h).add (hg.tendsto_along h)) ?_
  filter_upwards [((hf.fd_add hg).fderiv (𝕜 := ℝ)).filter_mono h.near,
    h.rademacher hf.lip, h.rademacher hg.lip] with Z he hf hg
  exact he.trans (fderiv_add hf hg)

lemma smul (hf : Reg f) (c : ℝ) : Reg (c • f) := by
  refine ⟨hf.diff.mono fun _ h => h.const_smul _, ?_⟩
  rw [fderiv_const_smul_field]
  exact (LipAt.const c).smul (p := fderiv ℝ f) hf.lipAt

lemma along_smul (hf : Reg f) (c : ℝ) (h : Generic U) :
    along (c • f) U = c • along f U := by
  refine tendsto_nhds_unique ((hf.smul c).tendsto_along h) ?_
  rw [fderiv_const_smul_field]
  erw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) c]
  exact (hf.tendsto_along h).const_smul _

lemma zero : Reg (0 : HMat D → ℝ) := by
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const _, ?_⟩
  rw [fderiv_zero]
  exact LipAt.const _


section
variable (L : HMat E →L[ℝ] HMat D)

private noncomputable def pre : (HMat D →L[ℝ] ℝ) →L[ℝ] HMat E →L[ℝ] ℝ :=
  L.precomp (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) ℝ

private lemma fd_comp (hf : Reg f) : ∀ᶠ Z in 𝓝 0,
    HasFDerivAt (f ∘ L) (pre L (fderiv ℝ f (L Z))) Z := by
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [ht.eventually hf.diff] with Z hz using hz.hasFDerivAt.comp Z L.hasFDerivAt

private lemma lip_pre (x) : LipAt (pre L) x := by
  refine LipschitzWith.lipAt (K := ‖L‖₊) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  erw [dist_eq_norm (pre L f) (pre L g), dist_eq_norm f g, ← map_sub, mul_comm]
  exact (f - g).opNorm_comp_le L

lemma comp (hf : Reg f) : Reg (f ∘ L) := by
  refine ⟨(hf.fd_comp L).mono fun _ h => h.differentiableAt, ?_⟩
  have hp := lip_pre L (fderiv ℝ f (L 0))
  exact (hp.comp_of_eq (hf.lipAt.comp_of_eq L.lipAt (map_zero L)) rfl).congr
    ((hf.fd_comp L).mono fun _ h => h.fderiv.symm)

lemma along_comp {V : Ultrafilter (HMat E)} (hf : Reg f)
    (h : Generic V) (h' : Generic (V.map L)) (X Y : HMat E) :
    along (f ∘ L) V X Y = along f (V.map L) (L X) (L Y) := by
  have ht : Tendsto L (V : Filter (HMat E)) (V.map L : Ultrafilter (HMat D)) := le_rfl
  refine tendsto_nhds_unique_of_eventuallyEq ((hf.comp L).tendsto_along_apply h X Y)
    ((hf.tendsto_along_apply h' _ _).comp ht) ?_
  have he : fderiv ℝ (f ∘ L) =ᶠ[𝓝 0] pre L ∘ fderiv ℝ f ∘ L :=
    (hf.fd_comp L).mono fun _ h => h.fderiv
  filter_upwards [ht.eventually (h'.rademacher hf.lip),
    (he.fderiv (𝕜 := ℝ)).filter_mono h.near] with Z hd he
  rw [he, ((pre L).hasFDerivAt.comp (g := pre L) Z (hd.hasFDerivAt.comp Z L.hasFDerivAt)).fderiv]
  rfl

end


end Reg

lemma mean_apply (f : HMat D → ℝ) (n : ℕ) [Fintype (D ≃ Fin n)] (X Y : HMat D) :
    mean f n X Y = (Nat.card (D ≃ Fin n) : ℝ)⁻¹ * ∑ e, along f (reindex n e) X Y := by
  simp only [mean, finsum_eq_sum_of_fintype, smul_apply,
    sum_apply, smul_eq_mul]

namespace Reg

lemma symm (hf : Reg f) (X Y : HMat D) : atZero f X Y = atZero f Y X := by
  let := Fintype.ofFinite (D ≃ Fin (Nat.card D))
  rw [atZero, mean_apply, mean_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => hf.along_symm (reindex_generic _ _) X Y

lemma atZero_congr (hf : Reg f) (hfg : f =ᶠ[𝓝 0] g) : atZero f = atZero g := by
  unfold atZero mean
  congr 1
  exact finsum_congr fun _ => hf.along_congr (reindex_generic _ _) hfg

lemma atZero_add (hf : Reg f) (hg : Reg g) : atZero (f+g) = atZero f + atZero g := by
  let := Fintype.ofFinite (D ≃ Fin (Nat.card D))
  simp_rw [atZero, mean, finsum_eq_sum_of_fintype,
    hf.along_add hg (reindex_generic _ _), Finset.sum_add_distrib, smul_add]

lemma atZero_smul (hf : Reg f) (c : ℝ) : atZero (c • f) = c • atZero f := by
  let := Fintype.ofFinite (D ≃ Fin (Nat.card D))
  simp_rw [atZero, mean, finsum_eq_sum_of_fintype, hf.along_smul c (reindex_generic _ _),
    ← Finset.smul_sum]
  rw [smul_comm]


lemma atZero_zero : atZero (0 : HMat D → ℝ) = 0 := by
  have h := (zero (D := D)).atZero_smul 0
  rw [zero_smul] at h
  refine h.trans ?_
  ext
  simp

lemma sum {ι : Type*} (s : Finset ι) {f : ι → HMat D → ℝ}
    (h : ∀ i ∈ s, Reg (f i)) : Reg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

lemma atZero_sum {ι : Type*} (s : Finset ι) {f : ι → HMat D → ℝ}
    (h : ∀ i ∈ s, Reg (f i)) : atZero (∑ i ∈ s, f i) = ∑ i ∈ s, atZero (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [atZero_zero]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Reg (f i) := fun i hi => h i (by simp [hi])
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (h a (by simp)).atZero_add (sum s hs), ih hs]


lemma select (hf : Reg f) (e : D ≃ E) : Reg (fun Z => f (Z.select e)) :=
  hf.comp (HMat.selectL e)

lemma atZero_select (hf : Reg f) (e : D ≃ E) (X Y : HMat E) :
    atZero (fun Z => f (Z.select e)) X Y = atZero f (X.select e) (Y.select e) := by
  unfold atZero
  rw [Nat.card_congr e]
  generalize Nat.card E = n
  let := Fintype.ofFinite (D ≃ Fin n)
  let := Fintype.ofFinite (E ≃ Fin n)
  let b : (E ≃ Fin n) ≃ (D ≃ Fin n) := Equiv.equivCongr e.symm (Equiv.refl _)
  rw [mean_apply, mean_apply, Nat.card_congr b]
  refine congrArg (_ * ·) (Fintype.sum_equiv b _ _ fun i => ?_)
  have he : (reindex n i).map (HMat.selectL e) = reindex n (b i) := by
    unfold reindex
    rw [Ultrafilter.map_map]
    congr 1
    funext Z
    exact HMat.select_select Z i e
  rw [← he]
  exact hf.along_comp (HMat.selectL e) (reindex_generic _ _) (he.symm ▸ reindex_generic _ _) X Y


/-- Agreement with continuous mixed second partials, one component at a time. -/
lemma atZero_eq_mixed (hf : Reg f) {X Y : HMat D} {d : HMat D → ℝ}
    (hd : ∀ᶠ Z in 𝓝 0, HasLineDerivAt ℝ (fun Z => fderiv ℝ f Z Y) (d Z) Z X)
    (hc : ContinuousAt d 0) : atZero f X Y = d 0 := by
  have H (U : Ultrafilter (HMat D)) (h : Generic U) : along f U X Y = d 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_along_apply h X Y)
      (hc.tendsto.mono_left h.near) ?_
    filter_upwards [hd.filter_mono h.near, h.rademacher hf.lip] with Z hd hf
    let L := ContinuousLinearMap.apply ℝ ℝ Y
    exact ((L.hasFDerivAt.comp Z hf.hasFDerivAt).hasLineDerivAt X).unique hd
  let := Fintype.ofFinite D
  let := Fintype.ofFinite (D ≃ Fin (Nat.card D))
  have : Nonempty (D ≃ Fin (Nat.card D)) := ⟨Finite.equivFin D⟩
  rw [atZero, mean_apply]
  simp_rw [H _ (reindex_generic _ _)]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card,
      inv_mul_cancel_left₀ (by positivity)]

end Reg
end OAI.NumberTheory.BSD.RADCOM.C10.Hess
