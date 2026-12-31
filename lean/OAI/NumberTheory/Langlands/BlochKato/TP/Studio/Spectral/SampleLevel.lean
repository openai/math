module

import OAI.NumberTheory.Langlands.UDual.Schur
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pick
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleComp
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamSize
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidOp

/-!
# Samples of finite-level profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Spectral

open MeasureTheory.Langlands

open ArithmeticIntersections _root_.MeasureTheory TimeGroup
open scoped Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev signal (p : Seam G) : TimeGroup G → ℂ := fun z => p.bal z
abbrev probe (p : Seam G) (t : ℝ) (g : G) := pick (traceAt g p.bal) t

def modes (K : OpenNormalSubgroup G) : Set (UDual G) :=
  {ρ | ∀ k ∈ K, ρ.ρ k = 1}

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem signal_int (p : Seam G) : Integrable (signal p) (kappa G) :=
  p.integrable_bal.ofReal

theorem probe_int (p : Seam G) (t : ℝ) : Integrable (probe p t) (haarProb G) :=
  integrable_time_angFT (signal_int _) _

theorem sample_eq (p : Seam G) (ρ : UDual G) (t : ℝ) :
    sample (signal p) ρ t = ρ.fourier (probe p t) :=
  sample_eq_fourier_angFT (signal_int _) _ _

private theorem matrix_trick {ι : Type} [Fintype ι] [DecidableEq ι] {M A : Matrix ι ι ℂ}
    (ne : M ≠ 0) (h : ∀ B, M*B*A=M*B) : A = 1 := by
  obtain ⟨i,j,nz⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! g
    exact ne (Matrix.ext g)
  rw [← sub_eq_zero]
  ext k l
  let B := Matrix.single j k (1:ℂ)
  have e : M * B * (A-1) = 0 := by rw [mul_sub,h,mul_one,sub_self]

  simpa [Matrix.mul_apply, B, Matrix.single, ite_and, nz] using congrArg (fun X => X i l) e

variable {K : OpenNormalSubgroup G} {p : Seam G} {ρ : UDual G} {t : ℝ}

theorem localizes (h : sample (signal p) ρ t ≠ 0)
    (fac : ∀ g k, k ∈ K → probe p t (g*k) = probe p t g) : ρ ∈ modes K := by
  rw [sample_eq] at h
  let M := ρ.fourier (probe p t)
  have right (k : G) (hk : k ∈ K) : ρ.ρ k * M = M := by
    unfold M
    rw [← ρ.fourier_mul_right (probe_int _ _), show (fun g => probe p t (g*k)) = _ from
      funext fun g => fac g k hk]
  intro k hk
  apply matrix_trick (M := M) h
  intro B
  apply ρ.poly_injective
  ext g : 1
  rw [← ρ.poly_mul_left, show k*g = g*(g⁻¹*k*g) by simp [← mul_assoc],
    ρ.poly_mul_right, ← mul_assoc, right _ (K.isNormal'.conj_mem' k hk g)]

theorem mode (hp : p.Level K) (h : sample (signal p) ρ t ≠ 0) : ρ ∈ modes K :=
  localizes h (fun g k hk =>
    congrArg (fun f => pick f t) (funext fun _ => hp.bal _ g k hk))

theorem nonconst (h : sample (signal p) ρ t ≠ 0) (d : ℂ) (e : ∀ g, probe p t g = d) :
    (∀ g, ρ.ρ g = 1) ∧ d ≠ 0 := by
  refine ⟨fun g => localizes (K := coarse G) h (fun _ _ _ => by simp [e]) g trivial, ?_⟩
  rintro rfl
  exact h (by rw [sample_eq, show probe p t = 0 from funext e, ρ.fourier_zero])

theorem finite (K : OpenNormalSubgroup G) : (modes K).Finite := by
  classical
  let U (g : G) := {x | g⁻¹*x ∈ K}
  obtain ⟨S,cover⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => K.isOpen'.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, by simp [U]⟩)
  let f (r : modes K) := r.1.poly 1
  let v (r : modes K) : S → ℂ := fun x => f r x
  have h : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro t c e r hr
    have z : ∑ s ∈ t, c s • f s = 0 := by
      ext x
      obtain ⟨g,hg,hx⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
      have eq (s : modes K) : f s x = v s ⟨g,hg⟩ := by
        conv_lhs => rw [← mul_inv_cancel_left g x]
        unfold f
        rw [s.1.poly_mul_right,s.2 _ hx,one_mul]
      simpa only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, eq, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply, ContinuousMap.zero_apply] using congrFun e ⟨g,hg⟩
    apply_fun r.1.fourierCLM at z
    rw [map_sum, Finset.sum_eq_single_of_mem r hr, map_zero, map_smul,
      UDual.fourierCLM_apply, UDual.fourier_poly] at z
    · let : Nonempty (Fin r.1.dim) := ⟨⟨0,r.1.dim_pos⟩⟩
      exact (smul_eq_zero.mp z).resolve_right one_ne_zero
    · intro s _ ne
      unfold f
      rw [map_smul, UDual.fourierCLM_apply,
        r.1.fourier_poly_ne (Subtype.coe_injective.ne ne.symm), smul_zero]
  exact Set.finite_coe_iff.mp h.finite

theorem sample_decay (p : Seam G) (ρ : UDual G) (t : ℝ) :
    ‖sample (signal p) ρ t‖ ≤ (16 * p.size (1/4) 1) / (1 + |t|) * √ρ.dim := by
  rw [sample_eq]
  apply (ρ.norm_fourier_le _).trans
  gcongr
  apply le_trans (b := ∫ _ : G, (16 * p.size (1/4) 1) / (1 + |t|) ∂haarProb G) _ (by simp)
  apply integral_mono (probe_int p t).norm (integrable_const _)
  intro g
  have bd := (p.size_bound (by norm_num : (1:ℝ)/4 ≤ 4) 1 g).complex.lt_decay
    (z := Complex.I*t) (by norm_num : (0:ℝ) < 1/4) (tilt_le_cone (by simp))
  rw [pow_one,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul] at bd
  change max 1 |t| * ‖probe p t g‖ ≤ _ at bd
  rw [le_div_iff₀ (by positivity)]
  nlinarith [le_max_left (1:ℝ) |t|, le_max_right (1:ℝ) |t|, norm_nonneg (probe p t g)]

end Spectral

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
