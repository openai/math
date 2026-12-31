module

public import OAI.NumberTheory.Langlands.Arch.Rect.Total
public import OAI.NumberTheory.Langlands.ProjBasic
import OAI.NumberTheory.Langlands.Arch.Rect.Insert
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.Arch.Rect.Bounds
import OAI.Analysis.Langlands.VectorIntegral

/-!
# Compact projection of D-integrals
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory MGL HilbRep
open scoped Matrix.Norms.Elementwise

section

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def PWAvg (a : G → ℂ) (F : G → X → ℂ) (x : X) : ℂ :=
  ∫ k, a k * F k x ∂haarProb G

lemma dual_PWAvg {a : G → ℂ} (ha : Continuous a)
    {F : G → X → ℂ} (hf : Continuous F) (L : (X → ℂ) →L[ℂ] ℂ) :
    L (PWAvg a F) = ∫ k, a k * L (F k) ∂haarProb G := by
  have c : Continuous (fun k => a k • F k) := ha.smul hf
  have i : LCIntegrable (fun k => a k • F k) (haarProb G) :=
    ⟨c.comp_aestronglyMeasurable continuous_id.aestronglyMeasurable, fun p hp => (hp.comp c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩
  obtain ⟨y,h⟩ := i.exists_integral
  have e (x : X) : y x = PWAvg a F x := h.clm (ContinuousLinearMap.proj x)
  simpa [← funext e] using h.clm (L.restrictScalars ℝ)

variable {F : G → X → ℂ} (hf : Continuous F)
  (fd : (Submodule.span ℂ (Set.range F)).FG)

include hf fd

lemma pw_mem {a : G → ℂ} (ha : Continuous a) :
    PWAvg a F ∈ Submodule.span ℂ (Set.range F) := by
  let E := Submodule.span ℂ (Set.range F)
  have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr fd
  apply E.closed_of_finiteDimensional.closure_subset
  refine mem_closure_of_annihilator E _ (fun L hz => ?_)
  have h (k) : L (F k) = 0 := hz _ (Submodule.subset_span ⟨_,rfl⟩)
  simp [dual_PWAvg ha hf L,h]

lemma pw_total (U : Submodule ℂ (X → ℂ))
    (h : ∀ (τ : UDual G) i j, PWAvg (τ.matrixWeight i j) F ∈ U)
    (g) : F g ∈ U := by
  let E := Submodule.span ℂ (Set.range F) ⊓ U
  have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr (fd.of_le inf_le_left)
  suffices F g ∈ E from this.2
  apply E.closed_of_finiteDimensional.closure_subset
  refine mem_closure_of_annihilator E _ (fun L hz => ?_)
  refine eq_zero_of_integral_matrixWeight (L.continuous.comp hf) (fun τ i j => ?_) g
  have ha := τ.continuous_matrixWeight i j
  exact (dual_PWAvg ha hf L).symm.trans (hz _ ⟨pw_mem hf fd ha, h τ i j⟩)

end

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

public section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {m : ℕ}

local notation "G" => MGL (m+1) K
local notation "C" => maxK (m+1) K

@[expose] def kav (a : C → ℂ) (Y : G → ℂ) : G → ℂ :=
  fun g => ∫ k, a k * Y (g*k.val) ∂haarProb C

lemma kav_coeff {π : HilbRep G} {a : C → ℂ} (ha : Continuous a)
    (T : π.Smooth →L[ℂ] ℂ) (v : π.Smooth) :
    kav a (coeff T v) = coeff T (π.sCompactOp C a v) := by
  funext g
  simp only [kav,coeff_apply,map_mul]
  exact (π.map_sCompactOp C ha v (T.comp (π.sρ g))).symm

variable (χ : LocalChar K) {ψ : AddCharacter K}

section

variable [Bounds] (hψ : ψ ≠ 1) {b : ℝ} {W : MGL m K → ℂ} (w : Input m ψ b W)

include hψ w

private lemma rotate_clm (Φ : Test m K) :
    ∃ L : Test m K →L[ℂ] (G → ℂ),
      (∀ Ψ, L Ψ = D ψ Ψ W χ) ∧
      ∀ k : C, zeta m χ k.val • L (pull 1 k.val Φ) = fun g => D ψ Φ W χ (g*k.val) := by
  choose L h using D_clm χ (estimates m hψ) (quant m hψ) w
  have e Ψ : ContinuousLinearMap.pi L Ψ = D ψ Ψ W χ := funext fun g => h g Ψ
  refine ⟨_,e,fun k => ?_⟩
  rw [e]
  exact funext (D_pull χ ψ Φ W k.val)

private lemma rotate_cont (Φ : Test m K) :
    Continuous (fun k : C => fun g => D ψ Φ W χ (g*k.val)) := by
  obtain ⟨L,-,e⟩ := rotate_clm χ hψ w Φ
  rw [← funext e]
  exact ((continuous_twist ..).comp continuous_subtype_val).smul
    (L.continuous.comp (continuous_pull continuous_const continuous_subtype_val continuous_const))

/-- D on finite tests passes between K-averages and the function itself. -/
lemma kav_finite (Φ : Test m K)
    (fd : (Submodule.span ℂ (Set.range (fun k : C => pull 1 k.val Φ))).FG)
    (U : Submodule ℂ (G → ℂ)) :
    ((∀ k : C, D ψ (pull 1 k.val Φ) W χ ∈ U) →
      ∀ a : C → ℂ, Continuous a → kav a (D ψ Φ W χ) ∈ U) ∧
    ((∀ (τ : UDual C) i j, kav (τ.matrixWeight i j) (D ψ Φ W χ) ∈ U) →
      D ψ Φ W χ ∈ U) := by
  obtain ⟨L,hL,e⟩ := rotate_clm χ hψ w Φ
  let F := fun k : C => fun g => D ψ Φ W χ (g*k.val)
  have hf : (Submodule.span ℂ (Set.range F)).FG := by
    apply (fd.map L.toLinearMap).of_le
    rw [Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    unfold F
    rw [← e]
    exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨k,rfl⟩, rfl⟩
  have c : Continuous F := rotate_cont χ hψ w Φ
  constructor
  · intro h a ha
    have le : Submodule.span ℂ (Set.range F) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      unfold F
      rw [← e,hL]
      exact U.smul_mem _ (h k)
    exact le (pw_mem c hf ha)
  · intro h
    simpa [F] using pw_total c hf U h 1

end

omit [MeasurableSpace K] [BorelSpace K] in
private lemma pull_bound (n : ℕ) :
    ∃ (N : ℕ) (R : ℝ), 0 < R ∧ ∀ (k : C) (Φ : Test m K),
      schwartzBound n (pull 1 k.val Φ) ≤ R * schwartzBound N Φ := by
  let p (k : C) := (schwartzBound n).comp
    ((pull 1 k.val).restrictScalars ℝ).toLinearMap
  have c : Continuous (fun z : Test m K × C => p z.2 z.1) :=
    (continuous_schwartzBound n).comp (continuous_pull continuous_const
      (continuous_subtype_val.comp continuous_snd) continuous_fst)
  exact compact_seminorm_bound p c

open Filter _root_.Topology

lemma kav_tendsto [Bounds] (hψ : ψ ≠ 1) (b : ℝ) :
    ∃ N, ∀ (W : MGL m K → ℂ), Input m ψ b W →
      ∀ a : C → ℂ, Continuous a →
      ∀ (f : ℕ → Test m K) (Φ : Test m K),
        Tendsto (fun n => schwartzBound N (Φ - f n)) atTop (𝓝 0) →
        Tendsto (fun n => kav a (D ψ (f n) W χ)) atTop (𝓝 (kav a (D ψ Φ W χ))) := by
  obtain ⟨n,h⟩ := (quant m hψ).bound_dAbs b χ
  obtain ⟨N,R,hR,pb⟩ := pull_bound (m:=m) (K:=K) n
  refine ⟨N,fun W w a ha f Φ ht => tendsto_pi_nhds.mpr fun g => ?_⟩
  obtain ⟨B,hB,bnd⟩ := h W w g
  obtain ⟨L,hL⟩ := D_clm χ (estimates m hψ) (quant m hψ) w g
  let q (k : C) := a k * zeta m χ k.val
  have cq : Continuous q := ha.mul ((continuous_twist ..).comp continuous_subtype_val)
  have iq : Integrable q (haarProb C) :=
    cq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M := ∫ k, ‖q k‖ ∂haarProb C
  have i (Ψ) : Integrable (fun k : C => a k * D ψ Ψ W χ (g*k.val)) (haarProb C) :=
    (ha.mul ((continuous_apply g).comp (rotate_cont χ hψ w Ψ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht' : Tendsto (fun j => M * (B * (R * schwartzBound N (Φ - f j)))) atTop (𝓝 0) := by
    simpa using ((ht.const_mul R).const_mul B).const_mul M
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ht'
  rw [dist_comm, dist_eq_norm, kav, kav, ← integral_sub (i _) (i _)]
  dsimp only [M]
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (iq.norm.mul_const _) (Eventually.of_forall fun k => ?_)
  rw [← D_pull, ← D_pull, ← mul_assoc, ← mul_assoc, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← hL, ← hL, ← map_sub, ← map_sub, hL]
  exact (norm_D_le ..).trans ((bnd _).trans (mul_le_mul_of_nonneg_left (pb k _) hB))

end
end OAI.NumberTheory.Langlands.Arch.Rect
