module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.Comp
import OAI.RepresentationTheory.Langlands.RealForm
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsOps
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Passing a spectrum to a quotient group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory ProbabilityTheory Function

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (f : G →ₜ* H) (hf : Surjective f)

theorem HasRealType.comp {ρ : UDual H} (h : HasRealType ρ) :
    HasRealType (ρ.comp f hf) := by
  let σ := ρ.comp f hf
  obtain ⟨J, j2, add, smul, -, comm⟩ := h
  obtain ⟨u⟩ := ρ.rep_comp f hf
  let e : σ.Space ≃ₗ[ℂ] ρ.Space := u.toLinearEquiv
  have ee (g : G) (x) : e (σ.act g x) = ρ.act (f g) (e x) :=
    u.isIntertwining _ _ g x
  let C : σ.Space →ₗ⋆[ℂ] σ.Space := {
    toFun x := e.symm (J (e x))
    map_add' := by intros; simp [add]
    map_smul' := by intros; simp [smul]
  }
  have ec (x) : e (C x) = J (e x) := e.apply_symm_apply _
  have hi : Involutive C := fun x => e.injective (by rw [ec, ec, j2])
  obtain ⟨c, ci, cc⟩ := RealForm.of_conjugation σ.act σ.urep.inner_act_act C hi fun g x =>
    e.injective (by rw [ec, ee, ee, ec, comm])
  exact ⟨c, ci, map_add c, c.map_smulₛₗ, c.norm_map, cc⟩

private theorem pole_comp (ρ : UDual H) : poleCoeff (ρ.comp f hf) = poleCoeff ρ := by
  classical
  have eo : (1 : UDual H).comp f hf = 1 := UDual.ext (URep.Class.comp_one f)
  rw [poleCoeff_ite_of_iso _ 1 UDual.rep_one.symm, poleCoeff_ite_of_iso _ 1 UDual.rep_one.symm]
  simp_rw [← eo, (UDual.comp_injective f hf).eq_iff]

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem map_comm {μ : Measure G} {i : G → G} {j : H → H}
    (hi : Continuous i) (hj : Continuous j) (c : Semiconj f i j) :
    mapOrZero j (μ.map f) = (mapOrZero i μ).map f := by
  rw [mapOrZero_eq_map hj.measurable.aemeasurable, mapOrZero_eq_map hi.measurable.aemeasurable,
    Measure.map_map hj.measurable (map_continuous f).measurable,
    Measure.map_map (map_continuous f).measurable hi.measurable,
    show f ∘ i = j ∘ f from funext c]

include hf

theorem IsCentralMeasure.push {μ : Measure G} (h : IsCentralMeasure μ) :
    IsCentralMeasure (μ.map f) := by
  intro b
  obtain ⟨a,rfl⟩ := hf b
  rw [map_comm f (i := fun g => a * g * a⁻¹), h]
  · fun_prop
  · fun_prop
  · intro x
    simp

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem moment_push (μ : Measure G) (ρ : UDual H) :
    charMoment (μ.map f) ρ = charMoment μ (ρ.comp f hf) := by
  simp only [charMoment, UDual.dim_comp, UDual.char_comp]
  rw [integral_map (map_continuous f).measurable.aemeasurable
    (show Continuous ρ.char from ρ.urep.continuous_char).aestronglyMeasurable]

theorem traceCoeff_push (h : Nat.Primes → Measure G) (ρ : UDual H) :
    traceCoeff (fun p => (h p).map f) ρ = traceCoeff h (ρ.comp f hf) := by
  funext q
  unfold traceCoeff
  rw [map_comm f (i := (· ^ q.2.val)), moment_push f hf]
  · fun_prop
  · fun_prop
  · exact fun x => map_pow f x _

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

theorem modeMeasure_push (ρ : UDual H) :
    modeMeasure S (fun p => (h p).map f) ρ = modeMeasure S h (ρ.comp f hf) := by
  unfold modeMeasure
  rw [traceCoeff_push f hf, pole_comp]

theorem modeResidual_push (ρ : UDual H) :
    modeResidual S (fun p => (h p).map f) ρ = modeResidual S h (ρ.comp f hf) := by
  unfold modeResidual
  rw [traceCoeff_push f hf, pole_comp]

theorem HasResidualLaw.push {ω : Kernel ℝ G} (k : HasResidualLaw S h ω) :
    HasResidualLaw S (fun p => (h p).map f) (ω.map f) where
  prob := by
    let := k.prob
    constructor
    intro x
    rw [Kernel.map_apply _ (map_continuous f).measurable]
    exact (Measure.isProbabilityMeasure_map_iff (map_continuous f).measurable.aemeasurable).mpr inferInstance
  central x := by
    rw [Kernel.map_apply _ (map_continuous f).measurable]
    exact (k.central x).push f hf
  variation ρ t := by
    simp only [Kernel.map_apply _ (map_continuous f).measurable, modeResidual_push f hf,
      moment_push f hf]
    exact k.variation _ _

theorem HasResolvent.push {D : UDual G → ℝ} {d : ℝ} (k : HasResolvent D d) :
    HasResolvent (fun ρ => D (ρ.comp f hf)) d where
  le _ := k.le _
  exists_measure a ha := by
    obtain ⟨μ,hp,hc,hi,hm⟩ := k.exists_measure a ha
    refine ⟨μ.map f, (Measure.isProbabilityMeasure_map_iff (map_continuous f).measurable.aemeasurable).mpr inferInstance,
      hc.push f hf, ?_, fun ρ => by rw [moment_push f hf]; exact hm _⟩
    rw [map_comm f continuous_inv continuous_inv (fun x => map_inv f x), hi]

theorem IsSpectrum.push (k : IsSpectrum S h) :
    IsSpectrum S (fun p => (h p).map f) where
  sparse := k.sparse
  scalar := k.scalar
  prob p := by
    let := k.prob p
    exact (Measure.isProbabilityMeasure_map_iff (map_continuous f).measurable.aemeasurable).mpr inferInstance
  central p hp := (k.central p hp).push f hf
  pair ρ := by
    rw [modeMeasure_push f hf, modeResidual_push f hf, traceCoeff_push f hf,
      ← pole_comp f hf ρ]
    exact k.pair _
  ne_zero ρ := by
    rw [modeMeasure_push f hf]
    exact k.ne_zero _
  mass ρ t := by
    rw [modeMeasure_push f hf, ← ρ.dim_comp f hf]
    exact k.mass _ _
  mass_zero ρ hr := by
    rw [modeMeasure_push f hf, ← ρ.dim_comp f hf]
    exact k.mass_zero _ (hr.comp f hf)
  reflection ρ σ hc := by
    rw [modeMeasure_push f hf, modeMeasure_push f hf]
    exact k.reflection _ _ fun g => by simpa using hc (f g)
  residual := by
    obtain ⟨ω,hω⟩ := k.residual
    exact ⟨_, hω.push f hf⟩
  resolvent B hb := by
    simpa only [modeMeasure_push f hf, pole_comp] using (k.resolvent B hb).push f hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections
