module

public import OAI.DifferentialTopology.GenericParameters

/-! A parameterized form of Sard's theorem for the zero level of a family of maps. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X S E F : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma SurjectiveDifferential.congrNear {Y : Type} [TopologicalSpace Y][SmoothRetract Y]
    {f g : X → Y} {x : X}
    (a:SurjectiveDifferential f x)(e:g=ᶠ[𝓝 x]f):SurjectiveDifferential g x:=by
 intro v m
 rw [differential_congrNear e]; rw[e.eq_of_nhds] at m; exact a v m

lemma SurjectiveDifferential.rev
    {Y Z : Type}[TopologicalSpace Y][SmoothRetract Y][TopologicalSpace Z][SmoothRetract Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (h : SurjectiveDifferential (g ∘ f) x) (a : SmoothAt f x) (b : SmoothAt g (f x)) : SurjectiveDifferential g (f x) := by
 intro v m; obtain ⟨u, t⟩ := h v m
 rw[differential_apply_comp a b] at t; exact ⟨_, t⟩

lemma inverseGerms_fn {X Y : Type}[TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
    (u : X×Y) : InverseGerms Prod.swap Prod.swap u := by
 refine ⟨⟨?_,?_, Eventually.of_forall fun _ => rfl⟩, Eventually.of_forall fun _ => rfl⟩
 · exact (SmoothAt.snd _).mk (SmoothAt.fst _)
 exact (SmoothAt.snd _).mk (SmoothAt.fst _)

variable {f : S×X → F} {g : S×X → E} {h : F×E → S×X} {z : S×X}

lemma regular_slice_of_chart (d : InverseGerms (fun v => (f v, g v)) h z)
    (t : SurjectiveDifferential (fun v => (h (f z, v)).1) (g z)) :
    SurjectiveDifferential (fun u => f (z.1, u)) z.2 := by
 have e : h (f z, g z) = z := d.toLeftInverseGerm.leftInverse_apply
 have a : SmoothAt f z := d.smoothAt.thenComp (SmoothAt.fst _)
 let k : F×E → S := Prod.fst ∘ h
 have y : SmoothAt k (f z, g z) := d.inverseSmoothAt.thenComp (SmoothAt.fst _)
 have r : SurjectiveDifferential (Prod.swap ∘ track k) (f z, g z) :=
   ((track_surjectiveDifferential y).2 t).join y.track (inverseGerms_fn _).smoothAt (inverseGerms_fn _).localDiffeoAt.surjectiveDifferential
 have q : SurjectiveDifferential (track f ∘ h) (f z, g z) :=
   r.congrNear (d.rightInverseNear.mono fun _ i => Prod.ext rfl (congrArg Prod.fst i))
 have b : SurjectiveDifferential (track f) z := e ▸ q.rev d.inverseSmoothAt (e.symm ▸ a.track)
 exact (track_surjectiveDifferential a).1 b

lemma sard_patch (a : LocalDiffeoAt (fun v => (f v, g v)) z)
    (m : localDim z.2 ≤ finrank ℝ F) :
    ∃U∈𝓝 z,∀ᶠs in genericParameters S,∀x,(s,x)∈U→f (s,x)=0→SurjectiveDifferential (fun u=>f (s,u)) x:=by
 have d : finrank ℝ E ≤ finrank ℝ S := by
    have e := a.same
    simp only[localDim_split, localDim_eq_finrank, Module.finrank_prod] at e
    omega
 obtain ⟨h, n⟩ := a.inverseGerms
 refine ⟨_, n.near,?_⟩
 filter_upwards [genericParameters_flat (fun u => (h (0, u)).1) d] with s H x b q
 change InverseGerms _ _ _ at b
 apply regular_slice_of_chart b
 have a : SmoothAt (fun u => (h (u)).1) (f (s, x), g (s, x)) := b.inverseSmoothAt.thenComp (SmoothAt.fst _)
 have v := a.right
 have e := congrArg Prod.fst b.toLeftInverseGerm.leftInverse_apply
 simp only at e
 rw [q] at *
 exact H _ e v

/-- Sard with (zero-set) submersion hypothesis, equal or deficient dimensions. -/
lemma generic_regular_slices (f : S×X → F) :
    ∀ᶠs in genericParameters S, ∀x,localDim x ≤ finrank ℝ F → f (s,x)=0→SmoothAt f (s,x)→SurjectiveDifferential f (s,x)→SurjectiveDifferential (fun u=>f (s,u)) x:=by
 let B := {p : S×X|localDim p.2 ≤ finrank ℝ F ∧ f p = 0 ∧ SmoothAt f p ∧ SurjectiveDifferential f p ∧ ¬ SurjectiveDifferential (fun u => f (p.1, u)) p.2}
 have d := genericParameters_avoid B (by
    rintro z ⟨n, l, c, r, u⟩
    obtain ⟨g, t⟩ := r.slice c
    obtain ⟨U, v, a⟩ := sard_patch t n
    refine ⟨B ∩ U, inter_mem_nhdsWithin _ v, a.mono ?_⟩
    rintro s P x ⟨⟨_, q, _, _, e⟩, w⟩
    exact e (P _ w q))
 exact d.mono fun _ p x n l c r => by_contra fun h => p _ ⟨n, l, c, r, h⟩

lemma generic_slices_avoid_zero (f : S×X → F) :
    ∀ᶠs in genericParameters S,∀x,localDim x<finrank ℝ F→SmoothAt f (s,x)→SurjectiveDifferential f (s,x)→f (s,x)≠0:=by
 filter_upwards [generic_regular_slices f] with _ a x m c h e
 have b := (a _ m.le e c h).localDim_le c.right
 rw[localDim_eq_finrank] at b
 exact m.not_ge b

end DifferentialTopology

end

end

end OAI
