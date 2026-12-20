module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Resolution
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Alignment
public import OAI.NumberTheory.BSD.RADCOM.HMat.Borel
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Reconstruction of joint spectral label

Finitely many lens coordinates suffice to reconstruct the quaternionic
Hermitian mass in each channel. Joint scalar resolutions thus give a
random mass, with an optional extra label to carry along. The expected
mass after restricting to any flat recovers its deterministic mass.
(Here expected means unnormalized.)
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Scene S β I}

open MeasureTheory

/-! ## Finite lens reconstruction -/

private theorem finite_sep {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} (f : ι → V →ₗ[ℝ] ℝ) (sep : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ (s : Finset ι) (g : (s → ℝ) →ₗ[ℝ] V), ∀ x, g (fun i => f i x) = x := by
  classical
  let F (s : Finset ι) : V →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun i => f i)
  let K (s) := (F s).ker
  have mem {s x} : x ∈ K s ↔ ∀ i ∈ s, f i x = 0 := by
    rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := WellFoundedLT.exists_minimal inferInstance _ (Set.range_nonempty K)
  have ker : K s = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply sep
    intro i
    have h' : K s ≤ K (insert i s) := h (Set.mem_range_self _) (fun _ t => mem.mpr fun j hj =>
      mem.mp t j (Finset.mem_insert_of_mem hj))
    exact mem.mp (h' hx) i (Finset.mem_insert_self ..)
  obtain ⟨g,e⟩ := (F s).exists_leftInverse_of_injective ker
  exact ⟨s,g,fun x => DFunLike.congr_fun e x⟩

private def evalLens (l : Lens I) : HMat I →ₗ[ℝ] ℝ where
  toFun H := 2 * (H.quad l.x + l.c * ∑ i, H.quad (QMat.unitCol i))
  map_add' A B := by simp only [HMat.add_quad, Finset.sum_add_distrib]; ring
  map_smul' t A := by simp only [HMat.smul_quad, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]; ring

omit [DecidableEq I] in
private theorem finite_lens :
    ∃ (s : Finset (Lens I)) (recon : (s → ℝ) →L[ℝ] HMat I), ∀ (v : Mass I) a,
      recon (fun l => 2 * l.val.value v (FreeAbelianGroup.of a)) = v a := by
  have hs : ∀ H : HMat I, (∀ l, evalLens l H = 0) → H = 0 := by
    intro H h
    apply HMat.eq_zero_of_quad
    intro x
    have g := h ⟨x,1,one_pos⟩
    have f := h ⟨x,2,by norm_num⟩
    simp only [evalLens, LinearMap.coe_mk, AddHom.coe_mk] at g f
    linear_combination g - f / 2
  obtain ⟨s,g,e⟩ := finite_sep evalLens hs
  refine ⟨s, g.toContinuousLinearMap, fun v a => ?_⟩
  simp only [Lens.value_apply, monoScore_of]
  exact e (v a)

namespace Scene

section
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V]

omit [C.Ab] [C.Linear KB] in
private theorem int_map {W : C.Ob} (J : Label W.End α) {f : α → V} (mf : Measurable f) :
    Integrable id (J.map f).law ↔ Integrable f J.law := by
  rw [J.law_map mf, integrable_map_measure measurable_id.aestronglyMeasurable mf.aemeasurable]
  rfl

omit [C.Linear KB] in
private theorem moment_map [NormedSpace ℝ V] [Nonempty α] {W : C.Ob} {J : Label W.End α} {K}
    (s : J.Stable K) {f : α → V} (mf : Measurable f) :
    ∫ y, y ∂((J.map f).sub K).law = ∫ x, f x ∂(J.sub K).law := by
  rw [← Label.map_sub s mf, Label.law_map _ mf]
  exact integral_map mf.aemeasurable measurable_id.aestronglyMeasurable

end

private theorem aligned_of_resolution {l a} {J}
    (h : Split.Resolution (D.scalar l a) J) : D.Aligned J where
  flat E := by
    obtain ⟨x,e,g⟩ := h.event E
    rw [← e]
    exact g
  stable hx := h.stable (x := ⟨_,hx.le⟩) hx

variable [MassTheorem] [SingleTheorem] [HiddenEI] [StrongTheory] [Split.Theorem]
variable (hc : D.Centered)
include hc

private theorem channel (a : Channel I) :
    ∃ J : Label D.W.End (HMat I), D.Aligned J ∧ Integrable id J.law ∧
      ∀ x, D.Flat x → ∫ H, H ∂(J.sub x).law = D.mass x a := by
  obtain ⟨s,g,e⟩ := finite_lens (I := I)
  choose R hR using fun i : s => hc.resolution i a
  obtain ⟨J,hJ,p⟩ := hc.pi R (fun i => aligned_of_resolution (hR i))
  have int : Integrable id J.law :=
    integrable_pi_iff.mpr fun i => (int_map J (measurable_pi_apply i)).mp
      (show Integrable id (J.coord i).law from (p i).symm ▸ (hR i).integrable)
  have mg := g.continuous.measurable
  refine ⟨_,hJ.map g,(int_map J mg).mpr (g.integrable_comp int), ?_⟩
  intro x hx
  have st := hJ.stable hx
  have ix := int.mono_measure (Label.law_sub_le st)
  rw [moment_map st mg]
  refine (g.integral_comp_comm ix).trans (Eq.trans (congrArg g ?_) (e (D.mass x) a))
  ext i
  rw [eval_integral (integrable_pi_iff.mp ix)]
  refine (moment_map st (measurable_pi_apply i)).symm.trans ?_
  change ∫ y, y ∂((J.coord i).sub x).law = _
  rw [p]
  exact ((hR i).integral (x := ⟨x,hx.le⟩) hx).symm

variable {α : Type} [MeasurableSpace α] [Nonempty α]

/-- Spectral label (with optional extra value). -/
public structure Spectral (D : Scene S β I) (J : Label D.W.End (Mass I × α)) : Prop
    extends D.Aligned J where
  integrable (a) : Integrable (fun r => r.1 a) J.law
  moment (a) {x} : D.Flat x → ∫ r, r.1 a ∂(J.sub x).law = D.mass x a

public theorem Centered.spectral [StandardBorelSpace α] {L : Label D.W.End α}
    (h : D.Aligned L) :
    ∃ J : Label D.W.End (Mass I × α), J.snd = L ∧ D.Spectral J := by
  choose R hR int mom using channel hc
  obtain ⟨M,hM,e⟩ := hc.pi R hR
  obtain ⟨J,hJ,p,t⟩ := hc.pair hM h
  let f (a) (r : Mass I × α) := r.1 a
  have mf (a) : Measurable (f a) := (measurable_pi_apply a).comp measurable_fst
  have eq (a) : J.map (f a) = R a := by
    rw [← e, ← p]
    exact (J.map_map (measurable_pi_apply a) measurable_fst).symm
  refine ⟨J,t,hJ,fun a => (int_map J (mf a)).mp ((eq a).symm ▸ int a), ?_⟩
  intro a x hx
  change ∫ r, f a r ∂(J.sub x).law = _
  rw [← moment_map (hJ.stable hx) (mf a), eq]
  exact mom a x hx

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
