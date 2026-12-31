module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.GroupTheory.Langlands.GC.Tate.Absolute
public import OAI.GroupTheory.Langlands.Global
import OAI.GroupTheory.Langlands.GC.Tate.Combine
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia

/-!
# Completing Tate vanishing using Frobenius density
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Tate

open NumberTheory.Langlands

open Set _root_.Filter

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]

/-- Vanishing on all degree-one lifts implies vanishing. -/
private theorem local_zero {F : Type} [NontriviallyNormedField F] [LocalFld F]
    [IsUltrametricDist F] (f : AbsGal F →ₜ* Q)
    (h : ∀ τ, AbsGal.degree F τ = Multiplicative.ofAdd 1 → f τ = 1) (σ : AbsGal F) :
    f σ = 1 := by
  let d := fun τ => (AbsGal.degree F τ).toAdd
  have hφ := h _ (AbsGal.degree_aFrob F)
  have hk : IsClosed {τ | f τ = 1} := isClosed_eq f.continuous continuous_const
  have hc : IsClosed (d '' {τ | f τ = 1}) :=
    (hk.isCompact.image (show Continuous d from (AbsGal.degree F).continuous)).isClosed
  have : d σ ∈ d '' {τ | f τ = 1} := by
    refine ZHat.denseRange_natCast.induction_on (d σ) hc ?_
    intro n
    exact ⟨AbsGal.aFrob F ^ n, by simp [hφ], by simp [d]⟩
  obtain ⟨τ, ht, e⟩ := this
  have e' : AbsGal.degree F τ = AbsGal.degree F σ := by
    simpa [d] using e
  simpa [mem_ofPred.mp ht, hφ] using
    h (τ⁻¹ * σ * AbsGal.aFrob F) (by rw [map_mul, map_mul, map_inv, e']; simp)

private theorem frobenius [PNT.FrobeniusDensity] {K : Type} [Field K] [NumberField K]
    (π : AbsGal K →ₜ* Q) : Probe π := by
  classical
  have hop : IsOpen {g | π g = 1} := (isOpen_discrete ({1} : Set Q)).preimage π.continuous
  constructor
  · let U : OpenSubgroup (AbsGal K) := ⟨π.ker, hop⟩
    let A := {v : FinPlace K | ∀ σ ∈ AbsGal.inertia v.Comp, v.loc.galMap σ ∈ U}
    have hA : Aᶜ.Finite := FinPlace.eventually_inertia U
    filter_upwards [eventually_ge_atTop (hA.toFinset.image FinPlace.toPlace)] with S hS
    have he (v : FinPlace K) (hv : v.toPlace ∉ S) : v ∈ A := by
      by_contra he
      exact hv (hS <| Finset.mem_image_of_mem _ <| hA.mem_toFinset.mpr he)
    exact ⟨GS.lift S π he, GS.lift_pi S π he⟩
  · intro C hc h x hx
    by_contra hx'
    obtain ⟨v, g, hv⟩ :=
      (PNT.FrobeniusDensity.frequently (hop.sdiff hc) ⟨x, hx, hx'⟩).exists
    have hs : Split π v.toPlace := by
      apply local_zero (π.comp v.loc.galMap)
      intro τ he
      have : π (g * v.loc.galMap τ * g⁻¹) = 1 := (hv τ he).1
      simpa using this
    exact (hv _ (AbsGal.degree_aFrob _)).2 (h v hs g _)

theorem absolute_of [GlobalPT] [PNT.FrobeniusDensity] : Absolute :=
  fun _ _ _ => vanishes_of_probe (fun _ _ _ _ _ => frobenius)

end OAI.GroupTheory.Langlands.GC.Tate
