module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHL
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntCompose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calculus of high regularity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : X d → E} {x : X d} {J K : ℕ∞}

theorem hlAt_iff : HLAt J f x ↔ ∀ᶠ y in 𝓝 x, ∀ j : ℕ, (j : ℕ∞) ≤ J → HAt j f y := /-impl-/ by
  induction J with
  | top =>
    simp only [hlAt_top, le_top, forall_const, cAt_top_iff_hAt]
  | coe j =>
    rw [hlAt_coe]
    constructor
    · intro h
      exact h.eventually.mono fun _ h k hk => h.of_le (by exact_mod_cast hk)
    · exact fun h => h.self_of_nhds _ le_rfl

omit [FiniteDimensional ℝ E] in
theorem HLAt.eventually (hf : HLAt J f x) : ∀ᶠ y in 𝓝 x, HLAt J f y := by
  induction J with
  | top => exact eventually_eventually_nhds.mpr hf
  | coe j =>
    obtain ⟨t, ht, h⟩ := hf
    exact (eventually_eventually_nhds.mpr ht).mono fun y hy => ⟨t, hy, h⟩

theorem HLAt.continuousAt (hf : HLAt J f x) : ContinuousAt f x := /-impl-/
  ((hlAt_iff.mp hf).self_of_nhds 0 (by simp)).continuousAt

theorem HLAt.cAt (hf : HLAt J f x) (h : K + d + 1 ≤ J) : CAt K f x := /-impl-/ by
  induction J with
  | top =>
    exact (hlAt_top.mp hf).self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)
  | coe j =>
    induction K with
    | top => simp at h
    | coe k =>
      exact (hlAt_coe.mp hf).cAt (by norm_cast at h; omega)

theorem HLAt.of_le (hf : HLAt J f x) (h : K ≤ J) : HLAt K f x :=
  hlAt_iff.mpr ((hlAt_iff.mp hf).mono fun _ hy j hj => hy j (hj.trans h))

theorem HLAt.congr {g : X d → E} (hf : HLAt J f x) (h : g =ᶠ[𝓝 x] f) : HLAt J g x := /-impl-/ by
  rw [hlAt_iff] at hf ⊢
  filter_upwards [hf, h.eventuallyEq_nhds] with y hf h j hj using (hf j hj).congr h.symm

theorem hlAt_of_cAt (hf : ∀ᶠ y in 𝓝 x, CAt J f y) : HLAt J f x := /-impl-/ by
  induction J with
  | top => exact hf
  | coe j => exact hf.self_of_nhds.hAt

theorem hlAt_const {a : E} : HLAt J (fun _ => a) x :=
  hlAt_of_cAt <| Eventually.of_forall fun _ => contDiffAt_const

theorem hlAt_id : HLAt J id x :=
  hlAt_of_cAt <| Eventually.of_forall fun _ => contDiffAt_id

theorem HLAt.clm (hf : HLAt J f x) (A : E →L[ℝ] F) : HLAt J (fun y => A (f y)) x := /-impl-/ by
  rw [hlAt_iff] at hf ⊢
  exact hf.mono fun y h j hj => (h j hj).clm A

theorem HLAt.prodMk {g : X d → F} (hf : HLAt J f x) (hg : HLAt J g x) :
    HLAt J (fun y => (f y, g y)) x := /-impl-/ by
  rw [hlAt_iff] at hf hg ⊢
  filter_upwards [hf, hg] with y h h' j hj using (h j hj).prod (h' j hj)

theorem HLAt.add {g : X d → E} (hf : HLAt J f x) (hg : HLAt J g x) :
    HLAt J (fun y => f y + g y) x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem HLAt.sub {g : X d → E} (hf : HLAt J f x) (hg : HLAt J g x) :
    HLAt J (fun y => f y - g y) x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

theorem HLAt.const_smul (c : ℝ) (hf : HLAt J f x) : HLAt J (fun y => c • f y) x :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

theorem hlAt_pi {ι : Type} [Fintype ι] {f : X d → ι → E} :
    HLAt J f x ↔ ∀ i, HLAt J (fun y => f y i) x := /-impl-/ by
  constructor
  · exact fun h i => h.clm (ContinuousLinearMap.proj i)
  · intro h
    simp only [hlAt_iff] at h ⊢
    filter_upwards [eventually_all.mpr h] with y h j hj using hAt_pi.mpr fun i => h i j hj

theorem hlAt_sum {ι : Type} {s : Finset ι} {f : ι → X d → E}
    (h : ∀ i ∈ s, HLAt J (f i) x) :
    HLAt J (fun y => ∑ i ∈ s, f i y) x := /-impl-/ by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction f (fun g => HLAt J g x) (fun _ _ => HLAt.add) hlAt_const h

/-- Smooth function of an `H^J` field. -/
theorem HLAt.post {g : E → F} (hf : HLAt J f x) (hJ : (d : ℕ∞) + 4 ≤ J)
    (hg : ∀ᶠ z in 𝓝 (f x), CAt ⊤ g z) : HLAt J (g ∘ f) x := /-impl-/ by
  induction J with
  | top =>
    refine hlAt_top.mpr ?_
    filter_upwards [hlAt_top.mp hf, hf.continuousAt.eventually hg] with y h h' using h'.comp y h
  | coe j =>
    exact (hlAt_coe.mp hf).postcomp (by norm_cast at hJ; omega)
      (hg.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top))

theorem HLAt.smul {g : X d → ℝ} (hg : HLAt J g x) (hf : HLAt J f x)
    (hJ : (d : ℕ∞) + 4 ≤ J) : HLAt J (fun y => g y • f y) x :=
  (hg.prodMk hf).post (g := fun p : ℝ × E => p.1 • p.2) hJ <|
    Eventually.of_forall fun _ => (contDiff_fst.smul contDiff_snd).contDiffAt

/-- Composition with a local diffeomorphism of the same regularity. -/
theorem HLAt.comp {φ : X d → X d} (hf : HLAt J f (φ x)) (hφ : HLAt J φ x)
    (hJ : (d : ℕ∞) + 4 ≤ J) (hd : (jac φ x).det ≠ 0) : HLAt J (f ∘ φ) x := /-impl-/ by
  induction J with
  | top =>
    refine hlAt_top.mpr ?_
    filter_upwards [hlAt_top.mp hφ, hφ.continuousAt.eventually (hlAt_top.mp hf)]
      with y h h' using h'.comp y h
  | coe j =>
    exact (hlAt_coe.mp hf).comp (hlAt_coe.mp hφ)
      (fun a b h => Mat.mv_injective hd (by rw [jac_mv, jac_mv]; exact h))
      (by norm_cast at hJ; omega)

theorem hlAt_succ_iff (hf : CAt 1 f x) :
    HLAt (J+1) f x ↔ ∀ i, HLAt J (pd i f) x := /-impl-/ by
  simp only [hlAt_iff]
  have hev := hf.eventually (by simp)
  constructor
  · intro h i
    filter_upwards [hev, h] with y hy h j hj
    exact (hAt_succ_iff hy).mp
      (h (j+1) (by push_cast; exact add_le_add_left hj _)) i
  · intro h
    filter_upwards [hev, eventually_all.mpr h] with y hy h j hj
    cases j with
    | zero => exact CAt.hAt (hy.of_le (by norm_cast))
    | succ j =>
      exact (hAt_succ_iff hy).mpr fun i => h i j (by simpa using hj)

theorem HLAt.pd (hf : HLAt J f x) (hJ : (d : ℕ∞) + 4 ≤ J)
    (h : K + 1 ≤ J) (i : Fin d) : HLAt K (pd i f) x := by
  have hc : CAt 1 f x := hf.cAt (le_trans (by rw [add_comm 1, add_assoc]; gcongr; decide) hJ)
  exact (hlAt_succ_iff hc).mp (hf.of_le h) i

theorem ae_hlAt_slice (J : ℕ∞) (f : X (d+1) → E) :
    ∀ᵐ t : ℝ, ∀ x, HLAt J f (X.cons t x) → HLAt J (f ∘ X.cons t) x := /-impl-/ by
  induction J with
  | coe j => exact ae_hAt_slice j f
  | top =>
    apply Eventually.of_forall
    intro t x h
    have hc : ContDiff ℝ ↑(⊤ : ℕ∞) (X.cons t : X d → _) :=
      X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)
    refine hlAt_top.mpr ?_
    filter_upwards [hc.continuous.continuousAt.eventually (hlAt_top.mp h)]
      with y hy using hy.comp y hc.contDiffAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
