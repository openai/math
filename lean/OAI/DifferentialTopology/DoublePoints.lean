module

public import OAI.DifferentialTopology.GenericImmersions

/-! Transversality of the coincidence equation for maps with a common parameter. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z S E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure TransverseCoincidence (f g : X → Y) (x : X) : Prop where
 sameImage : f x = g x
 smoothLeft : SmoothAt f x
 smoothRight : SmoothAt g x
 surjectiveDifference : ∀ w ∈ tangentSpace (f x),∃ v, differential f x v - differential g x v = w

variable {f g : X → Y} {x : X} {h : Y → Z}

lemma TransverseCoincidence.swap (a : TransverseCoincidence f g x) : TransverseCoincidence g f x := by
 refine ⟨a.sameImage.symm, a.smoothRight, a.smoothLeft,?_⟩
 rw [←a.sameImage]
 intro w l
 obtain ⟨v, e⟩ := a.surjectiveDifference _ (neg_mem l)
 exact ⟨v, by rw[←neg_sub, e, neg_neg]⟩

lemma TransverseCoincidence.join (a : TransverseCoincidence f g x) (b : SmoothAt h (f x))
    (c : SurjectiveDifferential h (f x)) :
    TransverseCoincidence (h ∘ f) (h ∘ g) x := by
 have d : SmoothAt h (g x) := a.sameImage ▸ b
 refine ⟨congrArg h a.sameImage, a.smoothLeft.thenComp b, a.smoothRight.thenComp d,?_⟩
 intro w m
 obtain ⟨u, e⟩ := c _ m
 obtain ⟨v, t⟩ := a.surjectiveDifference _ (tangentSpace_eq.2 (tangentProjection_tangentProjection _ u))
 exact ⟨v, by rw [differential_apply_comp a.smoothLeft b, differential_apply_comp a.smoothRight d,←a.sameImage,←map_sub, t, b.differential_project, e]⟩
lemma TransverseCoincidence.recover (a : TransverseCoincidence (h ∘ f) (h ∘ g) x)
    (e : f x = g x) (c : SmoothAt f x) (d : SmoothAt g x) (b : ImmersionAt h (f x)) : TransverseCoincidence f g x := by
 refine ⟨e, c, d,?_⟩
 intro w l
 obtain ⟨v, t⟩ := a.surjectiveDifference _ (b.smoothAt.differential_mem_tangentSpace w)
 use v
 rw [differential_apply_comp c b.smoothAt, differential_apply_comp d (e ▸ b.smoothAt),←e] at t
 exact sub_eq_zero.1 (b.injectiveDifferential _ (sub_mem (sub_mem (c.differential_mem_tangentSpace _) (e.symm ▸ d.differential_mem_tangentSpace v)) l)
     (by rw[map_sub, map_sub, t, sub_self]))

lemma transverseCoincidence_euclid {f g : X → E} (a : SmoothAt f x) (b : SmoothAt g x)
    (e : f x = g x) :
    TransverseCoincidence f g x ↔ SurjectiveDifferential (fun u => f u-g u) x := by
 constructor
 · intro d w m
   obtain ⟨v, t⟩ := d.surjectiveDifference w (mem_tangentSpace_vector ..)
   exact ⟨v, by rwa [differential_apply_sub a b]⟩
 intro d
 refine ⟨e, a, b, fun w m =>?_⟩
 obtain ⟨v, t⟩ := d w (mem_tangentSpace_vector ..)
 exact ⟨v, (differential_apply_sub a b _).symm.trans t⟩

lemma TransverseCoincidence.size_le (d : TransverseCoincidence f g x) : localDim
    (f x) ≤ localDim x := by
 obtain ⟨p, q, i⟩ := inverseGerms_coordinate (f x)
 have b := d.join i.smoothAt i.localDiffeoAt.surjectiveDifferential
 have t := ((transverseCoincidence_euclid b.smoothLeft b.smoothRight b.sameImage).1 b).localDim_le (b.smoothLeft.sub b.smoothRight)
 rw[localDim_eq_finrank] at t; exact t

lemma transverseCoincidence_loc (f g : S×X → Y) (p : Y → E) :
    ∀ᶠs in genericParameters S, ∀x:X, LocalDiffeoAt p (f (s,x))→
       localDim x ≤ localDim (f (s, x)) → TransverseCoincidence f g (s, x) →
       TransverseCoincidence (fun u => f (s, u)) (fun u => g (s, u)) x := by
 filter_upwards [generic_regular_slices (fun t => p (f t)-p (g t))] with s A
 intro x i m a
 have e := a.join i.smoothAt i.surjectiveDifferential
 have d : localDim x ≤ finrank ℝ E := by
    rw [i.same, localDim_eq_finrank] at m; exact m
 have H : SurjectiveDifferential (fun u => p (f (s, u))-p (g (s, u))) x :=
    A x d (by rw[a.sameImage, sub_self]) (e.smoothLeft.sub e.smoothRight) ((transverseCoincidence_euclid e.smoothLeft e.smoothRight e.sameImage).1 e)
 exact ((transverseCoincidence_euclid e.smoothLeft.right e.smoothRight.right e.sameImage).2 H).recover a.sameImage a.smoothLeft.right a.smoothRight.right i.toImmersionAt

lemma generic_transverseCoincidence_slices (f g : S×X → Y) :
    ∀ᶠs in genericParameters S, ∀x:X,
       localDim x ≤ localDim (f (s, x)) → TransverseCoincidence f g (s, x) →
       TransverseCoincidence (fun u => f (s, u)) (fun u => g (s, u)) x := by
 let B := {z : S×X|localDim z.2 ≤ localDim (f z) ∧ TransverseCoincidence f g z ∧
    ¬TransverseCoincidence (fun u => f (z.1, u)) (fun u => g (z.1, u)) z.2}
 have h := genericParameters_avoid B (by
    rintro z ⟨_, a, _⟩
    obtain ⟨p, q, i⟩ := inverseGerms_coordinate (f z)
    refine ⟨B ∩ _, inter_mem_nhdsWithin _ (a.smoothLeft.continuousAt.eventually i.localDiffeoAt.near),
            (transverseCoincidence_loc f g p).mono ?_⟩
    rintro s A x ⟨⟨m, c, n⟩, l⟩
    exact n (A _ l m c))
 exact h.mono fun s A x m c => by_contra fun n => A _ ⟨m, c, n⟩

lemma transverseCoincidence_strict (f g : S×X → Y) :
    ∀ᶠs in genericParameters S, ∀x:X,
       localDim x < localDim (f (s, x)) →¬TransverseCoincidence f g (s, x) :=
 (generic_transverseCoincidence_slices f g).mono fun _ A x h n => h.not_ge (A x h.le n).size_le

end DifferentialTopology

end

end

end OAI
