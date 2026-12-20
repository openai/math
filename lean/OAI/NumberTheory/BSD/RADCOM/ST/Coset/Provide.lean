module

public import OAI.NumberTheory.BSD.RADCOM.ST.CosetService
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Reconstruct
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Transport
import OAI.NumberTheory.BSD.RADCOM.ST.Sigma
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Topology

/-!
# Coset splitting results
-/

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open PhaseRF Filter
open scoped Quaternion

variable [EvalTheory] [KernelTheory] [CheapService]
  {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
  (h : F.Seeded R) (full : F.fam.IsRF S)
section
include h full

public theorem coset [LocalTheory] (U : Ultrafilter ℝ) (hU : U.toFilter ≤ atTop)
    (H : Subgroup (Z G)) (hH : IsClosed (H : Set (Z G))) (hs : (R.σ U).support ⊆ H) :
    ∀ x, R.α x ∈ H := by
  have := compactSpace_coset (R.σ_time hU) H hs
  let c := (QuotientGroup.mk : Z G → Z G ⧸ H)
  have hc : Continuous c := QuotientGroup.continuous_mk
  have inv y (hy : y ∈ (R.σ U).support) z : c (z/y) = c z := by
    symm
    apply QuotientGroup.eq.mpr
    rw [div_eq_mul_inv, inv_mul_cancel_left]
    exact H.inv_mem (hs hy)
  obtain ⟨z,hz⟩ := witness h hc fun _ ha => split h hU full hc inv ha.measurableSet
  intro x
  have := QuotientGroup.eq.mp (hz x)
  rwa [inv_mul_cancel_left] at this

public theorem hasTurns {H : QGroup} (s : CosetGauge G H)
    (mem : ∀ p ω, (R.h p ω : ℍ) ∈ H) : F.HasTurns s := by
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  have hs := R.support_σ_phase hU (CosetGauge.sub_closed G H) mem
  let c := fun z : Z G => (QuotientGroup.mk z.g : G ⧸ CosetGauge.sub G H)
  have hc : Continuous c := QuotientGroup.continuous_mk.comp Z.continuous_g
  have inv y (hy : y ∈ (R.σ U).support) z : c (z/y) = c z := by
    symm
    apply QuotientGroup.eq.mpr
    rw [Z.g_div, div_eq_mul_inv, inv_mul_cancel_left]
    exact (CosetGauge.sub G H).inv_mem (hs hy)
  obtain ⟨f,hf,e⟩ := s.factor
  intro m hm
  change Integral F (s.event m)
  have : s.event m = c ⁻¹' (f ⁻¹' m) := by ext; simp [c, e, CosetGauge.event]
  rw [this]
  exact split h hU full hc inv (hf hm)
end

public theorem provide [LocalTheory] : CosetService where
  hasTurns h full := hasTurns h full
  coset h full := coset h full

end OAI.NumberTheory.BSD.RADCOM.ST.Coset
