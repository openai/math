module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticPhase
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.FieldData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.TwistSpec

/-! # Bridge to the standalone phase statements -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
open Common BSDSpec.Abelian
open BSDSpec.Quintic

attribute [local instance] qAlg

private theorem alpha_eq : Fourier.α fieldData = traceRoot := by
  unfold Fourier.α fieldData
  change 3 * B ℚ 0 + 4 * orbit.rot 1 (B ℚ 0) -
    4 * orbit.rot 3 (B ℚ 0) - 3 * orbit.rot 4 (B ℚ 0) = A ℚ 0
  simp [orbit.push,A]

public theorem d_eq' (j) : Fourier.d fieldData j = d j := by
  rw [Fourier.d,alpha_eq,d,fft]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← alpha_coe,z_val]
  rfl

private theorem fourierOK : Fourier.FourierOK fieldData := by
  refine ⟨ζ_exp,?_,?_,finrank_Hk,?_⟩
  · rw [alpha_eq]
    change IsIntegral ℤ (A ℚ 0 : ℂ)
    rw [A_coe]
    exact alpha_integral 0
  · rw [alpha_eq,traceRoot_trace]
  · simp only [d_eq']
    exact fourier_basis

variable (ι : H →ₐ[ℚ] AlgebraicClosure ℚ)

private theorem characters : Fourier.Characters fieldData (rep ι) := by
  constructor
  · refine ⟨ι.toRingHom, fun g => ?_⟩
    obtain ⟨r,hr⟩ := rot.surjective (GalAbs.quotient ι g)
    refine ⟨r, fun a => ?_, fun j v => ?_⟩
    · change _ = ι (rot r a)
      rw [hr]
      exact (GalAbs.quotient_apply ι g a).symm
    · change (omega ^ j.val) (GalAbs.quotient ι g) * v = _
      rw [← hr, omega_pow, ← neg_mul, z_val]
      rfl
  · intro j hj
    obtain ⟨g,hg⟩ := GalAbs.quotient_surjective ι (rot 1)
    refine ⟨g,?_⟩
    change ((omega ^ j.val) (GalAbs.quotient ι g) * 1).im ≠ 0
    rw [mul_one,hg]
    exact omega_nonreal hj
  · have : NumberField H := {}
    exact fun _ => openKer_pull_quotient _ _

variable {ι}

public theorem Four.spec {A : AV ℚ} {v h : ℝ}
    (p : Four ι A v h) :
    BSDSpec.Quintic.Phase fieldData A.spec v h := by
  obtain ⟨L,con,d,-,hp⟩ := p
  refine ⟨?_,fourierOK,rep ι,characters ι,L,fun j => ?_, fun j hj => (d j hj).1,
    fun j hj => ?_, @hp.ne,hp.independent,@hp.conjugate,hp.norm_ratio,hp.angles,@hp.ratio⟩
  · exact A.spec_isAV.eulerOk
  · have ht := (characters ι).artin j
    refine ⟨_,(P7.isTwist_iff A _ ht _).mpr rfl,
      converges_ofCovariant _ (A.twistEuler_good .one ht), (con j).1,fun s hs => ?_⟩
    exact ((con j).2 s hs).trans (L_ofCovariant _ s).symm
  · rw [(d j hj).2, d_eq', scale]
    push_cast
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
