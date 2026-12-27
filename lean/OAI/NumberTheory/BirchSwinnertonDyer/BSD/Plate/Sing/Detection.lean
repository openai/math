module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow

/-!
# Detection of forms by cubical integrals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


namespace Sing
open Stage Filter Set MeasureTheory
open scoped Topology


variable {n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem lim_avg {a : (Room E).Form} (ha : ∀ x, (Room E).Good a x)
    (v : Fin n → E) :
    Tendsto (fun r : ℝ => (r^n)⁻¹ •
      boxIntegral ((boxRoom n).pull (Room E)
        (r • (Pi.basisFun ℝ _).constr ℝ v : (Fin n → ℝ) →ₗ[ℝ] E) a))
      (𝓝[≠] 0) (𝓝 (Blade.alt n (a 0) v)) := by
  let I := (Pi.basisFun ℝ _).constr ℝ v
  let f (r : ℝ) := ∫ t in Icc 0 1, Blade.alt n (a (r • I t)) v
  have hf : Continuous f := by
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    have cv : Continuous (fun x => Blade.alt n (a x) v) := by
      simp only [Blade.alt_apply]
      exact continuous_iff_continuousAt.mpr fun x => ((ha x).eval _).continuousAt
    exact cv.comp (continuous_fst.smul (I.continuous_of_finiteDimensional.comp continuous_snd))
  have e : f 0 = Blade.alt n (a 0) v := by
    change (∫ t in Icc 0 1, Blade.alt n ((show E → Blade E from a) ((0:ℝ) • I t)) v) = _
    simp [Measure.real,Real.volume_Icc_pi]
    rfl
  rw [← e]
  apply ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  symm
  rw [inv_smul_eq_iff₀ (pow_ne_zero _ hr),boxIntegral]
  unfold f
  rw [← integral_smul]

  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  erw [pull_apply, D_linear, ← Blade.alt_apply, Blade.alt_pull]
  have e' : (r • I) ∘ Pi.basisFun ℝ _ = fun i => r • v i :=
    funext fun i => congrArg (r • ·) ((Pi.basisFun ℝ _).constr_basis ℝ v i)
  erw [e', AlternatingMap.map_smul_univ]
  simp [I]

private theorem detect_room {a b : (Room E).Form}
    (ha : ∀ x, (Room E).Good a x) (hb : ∀ x, (Room E).Good b x)
    (h : ∀ g : (Fin n → ℝ) →ₗ[ℝ] E,
      boxIntegral ((boxRoom n).pull (Room E) g a) =
      boxIntegral ((boxRoom n).pull (Room E) g b)) :
    (Room E).part n a 0 = (Room E).part n b 0 := by
  apply Blade.alt_ext
  intro m v
  rw [part_apply,part_apply,Blade.alt_part,Blade.alt_part]
  split
  · have : n = m := by omega
    subst m
    apply tendsto_nhds_unique (lim_avg ha v)
    simp_rw [h]
    exact lim_avg hb v
  · rfl
end

variable {X : Type} [TopologicalSpace X] {M : Stage X}

/-- If two forms have the same integrals on cubes with values near a point,
they agree there in that degree. -/
theorem detect {x : X} {a b : M.Form} (ha : M.Good a x) (hb : M.Good b x)
    {U : Set X} (hU : U ∈ 𝓝 x)
    (h : ∀ g, (boxRoom n).Smooth M g → range g ⊆ U →
      boxIntegral ((boxRoom n).pull M g a) = boxIntegral ((boxRoom n).pull M g b)) :
    M.part n a x = M.part n b x := by
  obtain ⟨f,w,e,s⟩ := M.exists_window (inter_mem hU (ha.eventually.and hb.eventually))
  change (∀ _ : _, _ → _ ∧ _) at s
  have eq : M.part n a (f 0) = M.part n b (f 0) := by
    rw [← (w.localIso 0).pull_eq_iff,pull_part,pull_part]
    apply detect_room
    · exact fun y => (s _ ⟨y,rfl⟩).2.1.pull (w.smooth y)
    · exact fun y => (s _ ⟨y,rfl⟩).2.2.pull (w.smooth y)
    · intro g
      simp only [(smooth_linear g).pull_pull w.smooth]
      apply h _ ((smooth_linear g).trans w.smooth)
      rintro _ ⟨y,rfl⟩
      exact (s _ ⟨_,rfl⟩).1
  rwa [e] at eq

open Shape in
theorem integrate_injective (M : Stage X) : Function.Injective (integrate M) := by
  intro a b e
  refine Subtype.ext (funext fun x => Blade.alt_ext fun n v => ?_)
  let α := integrateRaw M a
  let β := integrateRaw M b
  have : smQ M ℂ (α - β) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr e
  obtain ⟨U,hU,h⟩ := cq_eq_zero.mp this x
  have heq : M.part n a.val x = M.part n b.val x := by
    refine detect (M.dR_good ..) (M.dR_good ..) hU fun g hg s => ?_
    rw [← integrateRaw_sCube _ hg,← integrateRaw_sCube _ hg]
    apply sub_eq_zero.mp
    exact rZeroOn_sm_iff.mp h _ g hg (fun y _ => s ⟨y,rfl⟩)
  have := congrArg (fun c => Blade.alt n c v) heq
  simpa [part_apply,Blade.alt_part] using this

end Sing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
