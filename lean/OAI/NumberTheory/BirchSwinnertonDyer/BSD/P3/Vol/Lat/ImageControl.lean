module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Lat

variable {P : Probe.{u}} [P.Saturated]

section Ocost

variable {X Y : Lat P} {f : X ⟶ Y} (I : Image f)

theorem Image.ocost_proj (t : ℝ) : ocost I.proj.arch t = ocost f.arch t := by
  erw [I.proj_arch, Ban.ocost_preimage, Ban.ocost_preimage, I.ball_eq,
    ← Part.preimage_comp, I.proj_incl_hom]

theorem Image.ocost_incl : ocost I.incl.arch 0 = 0 := by
  erw [I.incl_arch, Ban.ocost_eq_zero_iff, Real.exp_zero,
    Part.image_le_iff_le_preimage, I.ball_eq]

end Ocost

variable {J : Type*} {u : J → ℝ}

section Tame

variable {X Y : J → Lat P} {f : ∀ i, X i ⟶ Y i} (I : ∀ i, Image (f i))

theorem Tame.image_proj (hf : Tame u f) : Tame u (fun i ↦ (I i).proj) :=
  hf.of_le (fun _ _ ↦ (Image.ocost_proj ..).le)
    (fun _ _ _ ↦ (Image.denom_nsmul_proj ..).le)

theorem Tame.image_incl : Tame u (fun i ↦ (I i).incl) :=
  .of_integral (.of_ocost_zero (fun _ ↦ Image.ocost_incl _)) (fun _ ↦ Image.integral_incl _)

end Tame

section Bounds

variable {X Y : Lat P} (f : X ⟶ Y) (a b : ℝ)

theorem dcost_le_of_mono [Mono f.arch.hom] :
    X.dcost (Real.exp a) ≤ f.denom + ocost f.arch (b - a) + Y.dcost (Real.exp b) := by
  have hb := Part.preimage_image_of_mono ⊥ f.arch.hom
  rw [Part.image_bot] at hb
  rw [dcost, Ban.dcost, ← hb, ← h_image]
  refine (h_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  refine (h_inf_le ..).trans (add_le_add ?_ ?_)
  · rw [h_image]
    exact h_mono_left inf_le_left _
  · rw [Ban.ocost_scaled _ _ (Real.exp_pos a), ← Real.exp_add, sub_add_cancel]
    exact h_mono_left (Part.image_mono _ inf_le_right) _

theorem ccost_le_of_epi [Epi f.arch.hom] :
    Y.ccost (Real.exp b) ≤ X.ccost (Real.exp a) + (f.denom + ocost f.arch (b - a)) := by
  rw [ccost, Ban.ccost, ← Part.image_top f.arch.hom]
  refine (h_triangle _ _ _).trans (add_le_add (h_image_le ..) ?_)
  rw [Part.image_add, Ban.ocost_scaled _ _ (Real.exp_pos a), ← Real.exp_add, sub_add_cancel]
  refine (h_add_add_le ..).trans (add_le_add ?_ le_rfl)
  rw [h_image]
  exact le_rfl

omit [P.Saturated] in
theorem mono_nsmul_arch [Mono f.arch.hom] {n : ℕ} (hn : 0 < n) :
    Mono (n • f).arch.hom := by
  suffices e : (n • f).arch ≫ ((n : ℝ)⁻¹ • 𝟙 _) = f.arch from
    mono_of_mono_fac (show _ ≫ _ = _ from congrArg Ban.Hom.hom e)
  rw [nsmul_arch, Linear.comp_smul, Category.comp_id, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

omit [P.Saturated] in
theorem epi_nsmul_arch [Epi f.arch.hom] {n : ℕ} (hn : 0 < n) :
    Epi (n • f).arch.hom := by
  suffices e : ((n : ℝ)⁻¹ • 𝟙 _) ≫ (n • f).arch = f.arch from
    epi_of_epi_fac (show _ ≫ _ = _ from congrArg Ban.Hom.hom e)
  rw [nsmul_arch, Linear.smul_comp, Category.id_comp, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

end Bounds

section Family

variable {X Y Z : J → Lat P}

/-- Combined denominator + archimedean estimate after multiplying
by the common denominator. -/
theorem Tame.bound_nsmul {f : ∀ i, X i ⟶ Y i} (hf : Tame u f) :
    ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (Q t) ∧
        ∀ i, |u i| ≤ t →
          (m • f i).denom + ocost (m • f i).arch (Q t) ≤ err t := by
  obtain ⟨A, hA⟩ := hf.denom
  obtain ⟨B, hB⟩ := hf.arch_bound
  refine ⟨(A + B).comp (Growth.id + 1), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  simp [ht0]
  obtain ⟨m, hm, hb, hf⟩ := hA (t+1) (by linarith)
  refine ⟨m, hm, hb.trans (Real.exp_le_exp.mpr (by linarith [B.nonneg (t+1)])),
    fun i hi ↦ ?_⟩
  refine le_trans (add_le_add (hf i (by linarith)) ?_) (add_err_le t)
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  refine le_trans (ocost_smul _ _ ?_) (hB (t+1) (by linarith) i (by linarith))
  rw [Real.exp_add, Real.norm_natCast]
  gcongr

/-- Control from tame incoming/outgoing arrows. -/
theorem Controlled.sandwich {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (hx : Controlled u X) (hz : Controlled u Z) (hf : Tame u f) (hg : Tame u g)
    (he : ∀ i, Epi (f i).arch.hom) (hm : ∀ i, Mono (g i).arch.hom) : Controlled u Y := by
  apply Controlled.mk
  · obtain ⟨A, hA⟩ := hz
    obtain ⟨B, hB⟩ := hg.bound_nsmul
    refine ⟨(A + B).comp (Growth.id + 1), fun t ht i hi ↦ ?_⟩
    obtain ⟨m, hm', -, hb⟩ := hB (t+1) (by linarith)
    have := mono_nsmul_arch (g i) hm'
    refine (dcost_le_of_mono (m • g i) _ (-A (t+1))).trans ?_
    refine le_trans (add_le_add ?_ (hA _ (by linarith) i (by linarith)).1) (add_err_le t)
    simpa [show 0 ≤ t by linarith] using hb i (by linarith)
  · obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hf.bound_nsmul
    refine ⟨(A + B).comp (Growth.id + 1), fun t ht i hi ↦ ?_⟩
    obtain ⟨m, hm', -, hb⟩ := hB (t+1) (by linarith)
    have := epi_nsmul_arch (f i) hm'
    refine (ccost_le_of_epi (m • f i) (A (t+1)) _).trans ?_
    refine le_trans (add_le_add (hA _ (by linarith) i (by linarith)).2 ?_) (add_err_le t)
    simpa [show 0 ≤ t by linarith] using hb i (by linarith)

theorem Controlled.image {f : ∀ i, X i ⟶ Y i}
    (hx : Controlled u X) (hy : Controlled u Y) (hf : Tame u f)
    (I : ∀ i, Image (f i)) : Controlled u (fun i ↦ (I i).lat) :=
  hx.sandwich hy (hf.image_proj I) (.image_incl I)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

end Family
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
