module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Local

/-! # Slope bounds from local concentration -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open Set Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Near each point, slopes on blocks concentrate at point value. -/
structure Profile (μ : Set X → SLaw) (f : X → ℝ) : Prop where
  continuous : Continuous f
  add {J K} : MeasurableSet J → MeasurableSet K → Disjoint J K →
    μ (J ∪ K) = μ J + μ K
  concentrated (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ J ⊆ U, MeasurableSet J → 0 < (μ J).mass →
      (μ J).dev (f x) ≤ (μ J).mass * ε

namespace Profile

variable {μ : Set X → SLaw} {f : X → ℝ}
  (h : Profile μ f)
include h

lemma empty : μ ∅ = 0 := by
  have e := congrArg SLaw.mass (h.add .empty .empty (by simp))
  simpa using e

variable [CompactSpace X] [OpensMeasurableSpace X] {J : Set X}

private lemma zero (hJ : MeasurableSet J) (p : SLaw → ℝ)
    (nonneg : 0 ≤ p (μ J)) (z : p 0 = 0) (add : ∀ a b, p (a+b) = p a + p b)
    (bound : ∀ x ∈ closure J, ∀ a, p a ≤ a.dev (f x)) : p (μ J) = 0 := by
  have key (ε : ℝ) (hε : 0 < ε) : p (μ J) ≤ (μ J).mass * ε := by
    refine of_local_measurable isClosed_closure.isCompact hJ subset_closure
      (fun K => p (μ K) ≤ (μ K).mass * ε) ?_ ?_ ?_
    · simp [h.empty, z]
    · intro _ _ ha hb d a b
      rw [h.add ha hb d, add, SLaw.mass_add, add_mul]
      exact add_le_add a b
    · intro x hx
      obtain ⟨U,u,l⟩ := h.concentrated x hε
      refine ⟨U,u,fun K hK _ sub => ?_⟩
      rcases (μ K).mass_nonneg.eq_or_lt with e|pos
      · simp [(μ K).mass_eq_zero.mp e.symm,z]
      · exact (bound x hx _).trans (l K sub hK pos)
  have closed := isClosed_le continuous_const (continuous_const.mul continuous_id)
    (f := fun _ : ℝ => p (μ J)) (g := fun ε => (μ J).mass * ε)
  have z' := closure_minimal (s := Ioi 0) (fun ε hε => key ε hε) closed
  rw [closure_Ioi] at z'
  have k : p (μ J) ≤ (μ J).mass * 0 := z' self_mem_Ici
  rw [mul_zero] at k
  exact k.antisymm nonneg

lemma call (hJ : MeasurableSet J) (t : ℝ) (ht : ∀ x ∈ J, f x ≤ t) : (μ J).call t = 0 :=
  h.zero hJ (fun a => a.call t) ((μ J).call_nonneg t) (SLaw.call_zero _) (fun _ _ => SLaw.call_add ..)
    fun _ hx a => (a.call_antitone
      (closure_minimal ht (isClosed_le h.continuous continuous_const) hx)).trans
        (a.call_le_dev _)

lemma put (hJ : MeasurableSet J) (t : ℝ) (ht : ∀ x ∈ J, t ≤ f x) : (μ J).put t = 0 :=
  h.zero hJ (fun a => a.put t) ((μ J).put_nonneg t) (SLaw.put_zero _) (fun _ _ => SLaw.put_add ..)
    fun _ hx a => (a.put_monotone
      (closure_minimal ht (isClosed_le continuous_const h.continuous) hx)).trans
        (a.put_le_dev _)

end Profile
end OAI.NumberTheory.BSD.RADCOM.C12
