module

public import OAI.DifferentialTopology.Transversality

/-! Transversality of two maps after perturbation. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {Q X Y Z S : Type}
 [TopologicalSpace Q] [SmoothRetract Q] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

lemma transverseCoincidence_big {f g : Q×X → Y} {q : Q} {x : X}
    (a : SmoothAt f (q, x)) (b : SmoothAt g (q, x))
    (d : TransverseCoincidence (fun z => f (z, x)) (fun z => g (z, x)) q) :
    TransverseCoincidence f g (q, x) := by
 refine ⟨d.sameImage, a, b, fun w l =>?_⟩
 obtain ⟨v, m⟩ := d.surjectiveDifference _ l
 exact ⟨(v, 0), by rwa[←differential_apply_left a,←differential_apply_left b]⟩

variable {n:X→S→L[ℝ] Ambient Y}(f:X→Y)(d:PerturbationFamily n)(b:X→ℝ)

include d in
lemma genericParameters_in (i j : Q → X) :
    ∀ᶠs in genericParameters S, ∀z:Q, SmoothAt i z→SmoothAt j z→
        i z ≠ j z → (b (i z) ≠ 0 ∨ b (j z) ≠ 0) →
        RegularPerturbation f n b s (i z) → RegularPerturbation f n b s (j z) →
        perturbedMap f n b s (i z) = perturbedMap f n b s (j z) →
        localDim z ≤ localDim (perturbedMap f n b s (i z)) →
        TransverseCoincidence (perturbedMap f n b s ∘ i) (perturbedMap f n b s ∘ j) z := by
 let g (v : S×Q) := perturbedMap f n b v.1 (i v.2)
 let h (v : S×Q) := perturbedMap f n b v.1 (j v.2)
 filter_upwards[generic_transverseCoincidence_slices g h] with s A z u v e r c p l m
 apply A z m
 have a : SmoothAt g (s, z) := ((SmoothAt.fst _).mk ((SmoothAt.snd _).thenComp u)).thenComp c.smoothAt
 have h0 : SmoothAt h (s, z) := ((SmoothAt.fst _).mk ((SmoothAt.snd _).thenComp v)).thenComp p.smoothAt
 apply transverseCoincidence_big a h0
 change TransverseCoincidence (fun t => perturbedMap f n b t (i z)) (fun t => perturbedMap f n b t (j z)) s
 rcases r with r|r
 · refine ⟨l, c.smoothAt.left, p.smoothAt.left, fun w t =>?_⟩
   obtain ⟨w, q0, q, _⟩ := c.exists_direction_at_three_points d r t (j z) (j z)
   exact ⟨w, by rw[q0, p.trivialTransport (q e), sub_zero]⟩
 apply TransverseCoincidence.swap
 refine ⟨l.symm, p.smoothAt.left, c.smoothAt.left, fun w t =>?_⟩
 obtain ⟨w, q0, q, _⟩ := p.exists_direction_at_three_points d r t (i z) (i z)
 exact ⟨w, by rw[q0, c.trivialTransport (q e.symm), sub_zero]⟩

include d in
lemma genericParameters_out (i : Q → X) (j : Q → Y) :
    ∀ᶠs in genericParameters S,∀z:Q,SmoothAt i z→SmoothAt j z→
        b (i z) ≠ 0 → RegularPerturbation f n b s (i z) →
        perturbedMap f n b s (i z) = j z →
        localDim z ≤ localDim (perturbedMap f n b s (i z)) →
        TransverseCoincidence (perturbedMap f n b s ∘ i) j z := by
 let g (v : S×Q) := perturbedMap f n b v.1 (i v.2)
 filter_upwards[generic_transverseCoincidence_slices g (j ∘ Prod.snd)] with s A z u v r c l m
 apply A z m
 have a : SmoothAt g (s, z) := ((SmoothAt.fst _).mk ((SmoothAt.snd _).thenComp u)).thenComp c.smoothAt
 apply transverseCoincidence_big a ((SmoothAt.snd _).thenComp v)
 change TransverseCoincidence _ (fun _ => j z) _
 refine ⟨l, a.left, SmoothAt.const _ _, fun w t =>?_⟩
 obtain ⟨w, e⟩ := c.opens d r _ t
 exact ⟨w, by rw [differential_apply_const s (j z), sub_zero]; exact e⟩

include d in
lemma genericParameters_self :
    ∀ᶠs in genericParameters S, ∀x y:X, x≠y→(b x≠0∨ b y≠0)→
       RegularPerturbation f n b s x → RegularPerturbation f n b s y →
       perturbedMap f n b s x = perturbedMap f n b s y →
       localDim x + localDim y ≤ localDim (perturbedMap f n b s x) →
       TransverseAt (perturbedMap f n b s) (perturbedMap f n b s) x y := by
 filter_upwards[genericParameters_in f d b (Q := X×X) Prod.fst Prod.snd]
   using fun s h x y e v c p l m => TransverseCoincidence.transverse
     (h (x, y) (SmoothAt.fst _) (SmoothAt.snd _) e v c p l (by rw[localDim_split]; exact m))

include d in
lemma genericParameters_transverseAt (g : Z → Y) :
    ∀ᶠs in genericParameters S,∀x,∀y:Z,b x≠0→RegularPerturbation f n b s x→SmoothAt g y→
        perturbedMap f n b s x = g y → localDim x + localDim y ≤ localDim (perturbedMap f n b s x) → TransverseAt (perturbedMap f n b s) g x y := by
 filter_upwards[genericParameters_out f d b (Q := X×Z) Prod.fst (g ∘ Prod.snd)]
    using fun s h x y v c p l n => TransverseCoincidence.transverse
      (h (x, y) (SmoothAt.fst _) ((SmoothAt.snd _).thenComp p) v c l (by rw [localDim_split]; exact n))

lemma genericParameters_time {n:Q×X→S→L[ℝ]Ambient Y}
    (f : Q×X → Y) (d : PerturbationFamily n) (b : Q×X → ℝ) :
    ∀ᶠs in genericParameters S,∀q:Q,∀x y:X,x≠y→
        (b (q, x) ≠ 0 ∨ b (q, y) ≠ 0) → RegularPerturbation f n b s (q, x) → RegularPerturbation f n b s (q, y) →
        localDim (q, x)+localDim y < localDim (perturbedMap f n b s (q, x)) →
        perturbedMap f n b s (q, x) ≠ perturbedMap f n b s (q, y) := by
 let j (z : (Q×X)×X) := (z.1.1, z.2)
 filter_upwards[genericParameters_in f d b (Q := (Q×X)×X) Prod.fst j] with s A q x y e r c p m l
 rw [←localDim_split ((q, x), y)] at m
 exact m.not_ge (A ((q, x), y) (SmoothAt.fst _) (by unfold j; fun_prop)
     (by simp[j, e]) r c p l m.le).size_le

end DifferentialTopology

end

end

end OAI
