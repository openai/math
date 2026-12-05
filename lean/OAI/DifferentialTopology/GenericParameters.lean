module

public import OAI.DifferentialTopology.SmoothApproximation
public import Mathlib.MeasureTheory.Function.Jacobian

namespace OAI

@[expose] public section

/-! A filter of generic parameters. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {S : Type}
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
open MeasureTheory

/-- The filter of generic parameters. -/
def genericParameters (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] : Filter S := by
 letI := borel S
 letI : BorelSpace S := ⟨rfl⟩
 exact ae (Measure.addHaar (G := S))

instance : CountableInterFilter (genericParameters S) := by
 unfold genericParameters
 let : MeasurableSpace S := borel S
 infer_instance

instance genericParameters_compactOpenNhds (x : S) : (𝓝 x ⊓ genericParameters S).NeBot := by
 let := borel S
 let : BorelSpace S := ⟨rfl⟩
 refine ⟨fun e =>?_⟩
 obtain ⟨U, u, V, v, h⟩ := mem_inf_iff.mp (show ∅ ∈ 𝓝 x ⊓ genericParameters S from e.symm ▸ (mem_bot))
 obtain ⟨r, b, j⟩ := Metric.mem_nhds_iff.mp u
 have q : ball x r ⊆ Vᶜ := fun t m n => (by
    have : t ∈ U ∩ V := ⟨j m, n⟩; rwa[←h] at this)
 let μ := Measure.addHaar (G := S)
 have l : μ Vᶜ = 0 := mem_ae_iff.mp v
 exact lt_irrefl _ ((measure_ball_pos μ _ b).trans_le ((measure_mono q).trans l.le))

instance : (genericParameters S).NeBot := neBot_of_le (inf_le_right (a := 𝓝 (0 : S)))

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]

lemma genericParameters_local {p : S → X → Prop}
    (a :∀ z : S×X,
       ∃U∈𝓝 z, ∀ᶠs in genericParameters S, ∀x,(s,x)∈U→p s x):
    ∀ᶠs in genericParameters S,∀x,p s x:=by
 choose U h k using a
 obtain ⟨r, m, w⟩ := TopologicalSpace.countable_cover_nhds h
 filter_upwards[(eventually_countable_ball m
    (p := fun s z _ =>∀ x, (s, x) ∈ U z → p s x)).2 (fun z _ => k z)] with s d
 intro x
 have q : (s, x) ∈⋃ z ∈ r, U z := by rw [w]; trivial
 obtain ⟨z, b, i⟩ := mem_iUnion₂.mp q
 exact d z b _ i

lemma genericParameters_avoid (B : Set (S×X))
    (a:∀z∈B,∃U∈𝓝[B] z, ∀ᶠs in genericParameters S, ∀x,(s,x)∉U) :
    ∀ᶠs in genericParameters S,∀x,(s,x)∉B:=by
 classical
 let U (z) := if h : z ∈ B then (a z h).choose else ∅
 obtain ⟨r, v, m, w⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := B) (f := U)
    (fun z t => show U z ∈ 𝓝[B] z by
       simpa [U, t] using (a z t).choose_spec.1)
 filter_upwards[(eventually_countable_ball m
    (p := fun s z _ =>∀ x, (s, x) ∉ U z)).2 (fun z l => by simpa[U, v l] using (a z (v l)).choose_spec.2)] with s d
 intro x c
 obtain ⟨z, b, i⟩ := mem_iUnion₂.mp (w c)
 exact d z b _ i

lemma clm_det_zero (h:S→L[ℝ] S)(q:¬Surjective ⇑h):h.det=0:=
   LinearMap.det_eq_zero_iff_ker_ne_bot.2
     (fun e => q ((LinearMap.injective_iff_surjective).1 (LinearMap.ker_eq_bot.mp e)))

lemma generic_regular_values (g : S → S) :
    ∀ᶠs in genericParameters S,∀x,g x=s→SmoothAt g x→SurjectiveDifferential g x:=by
 let := borel S
 let : BorelSpace S := ⟨rfl⟩
 let A := {x : S| SmoothAt g x ∧ ¬SurjectiveDifferential g x}
 have h:∀ᶠs in genericParameters S,s∉g '' A := by
    have y (x : S) (p : x ∈ A) : HasFDerivWithinAt g (differential g x) A x := by
       have m := p.1.hasFDerivAt_ambientMap; rw[ambientMap_vector] at m; exact m.hasFDerivWithinAt
    apply mem_ae_iff.mpr
    change Measure.addHaar ((g '' A)ᶜ)ᶜ = 0; rw[compl_compl]
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      _ y fun x d => clm_det_zero _ (fun z => d.2 (SurjectiveDifferential.iff_surjective_of_vectorTarget.2 z))
 exact h.mono fun s p x e t => by_contra fun c => p ⟨_, ⟨t, c⟩, e⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma genericParameters_flat (g : E → S) (n : finrank ℝ E ≤ finrank ℝ S) :
    ∀ᶠs in genericParameters S,∀x,g x=s→SmoothAt g x→SurjectiveDifferential g x:=by
 obtain ⟨M, c⟩ := finrank_le_iff_exists_linearMap.mp n
 obtain ⟨l, r⟩ := split_left M c
 filter_upwards[generic_regular_values (g ∘ l)] with _ d
 intro x m a
 have b : SmoothAt g (l (M x)) := by rw [r]; exact a
 have h := d (M x) ((congrArg g (r x)).trans m)
                   ((SmoothAt.lin _ _).thenComp b)
 apply SurjectiveDifferential.iff_surjective_of_vectorTarget.2
 intro v
 obtain ⟨y, e⟩ := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp h v
 rw [differential_apply_comp (SmoothAt.lin _ _) b, r x] at e
 exact ⟨_, e⟩

end DifferentialTopology

end

end

end OAI
