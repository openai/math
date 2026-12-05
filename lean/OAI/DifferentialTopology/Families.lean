module

public import OAI.DifferentialTopology.LocalDiffeomorphisms

/-! Differentials of parameterized maps and their restrictions to slices. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f : X → Y}

/-- Add fiber coordinate to submersion. -/
lemma SurjectiveDifferential.slice (h : SurjectiveDifferential f x) (a : SmoothAt f x) :
    ∃l:X→LinearMap.ker a.tangentMap, LocalDiffeoAt (fun u=>(f u,l u)) x:=by
 have d:=LinearMap.finrank_range_add_finrank_ker a.tangentMap
 rw [LinearMap.range_eq_top.2 (a.surjective_tangentMap_iff.1 h), finrank_top] at d
 obtain ⟨r, e⟩ := split_left (LinearMap.ker a.tangentMap).subtype (by exact Subtype.val_injective)
 let l u := r (projectTangent x (embed u))
 have b : SmoothAt l x := by unfold l; fun_prop
 refine ⟨l, ImmersionAt.localDiffeoAt_of_dim_eq ⟨a.mk b,?_⟩ (by rw [localDim_split, localDim_eq_finrank]; exact d.symm)⟩
 intro v m w
 rw [differential_apply_mk a b] at w
 have o := congrArg Prod.fst w
 let p : tangentSpace x := ⟨v, m⟩
 let u : LinearMap.ker a.tangentMap := ⟨p, LinearMap.mem_ker.2 (Subtype.ext o)⟩
 have j : differential l x v = u := by
   have g : projectTangent x v = p := Subtype.ext (tangentSpace_eq.1 m)
   calc
    differential l x v = r (projectTangent x v) := by simp [differentialProc, l, tangentSpace_eq.1 m]
    _ = u := by rw[g]; exact e u
 rw[j, Prod.mk.injEq] at w
 exact congrArg (fun u => u.val.val) w.2

lemma SurjectiveDifferential.fst {g : X → Z} (a : SmoothAt f x) (b : SmoothAt g x)
    (h : SurjectiveDifferential (fun x => (f x, g x)) x) :
    SurjectiveDifferential f x := by
 intro v m
 obtain ⟨w, e⟩ := h (v, 0) (tangentSpace_split.mpr ⟨m, zero_mem _⟩)
 rw [differential_apply_mk a b] at e; exact ⟨_, congrArg Prod.fst e⟩
lemma SurjectiveDifferential.snd {g : X → Z} (a : SmoothAt f x) (b : SmoothAt g x)
    (h : SurjectiveDifferential (fun x => (f x, g x)) x) :
    SurjectiveDifferential g x := by
 intro v m
 obtain ⟨w, e⟩ := h (0, v) (tangentSpace_split.mpr ⟨zero_mem _, m⟩)
 rw [differential_apply_mk a b] at e; exact ⟨_, congrArg Prod.snd e⟩

lemma SurjectiveDifferential.near (h:SurjectiveDifferential f x)(a:SmoothAt f x) :
    ∀ᶠ u in 𝓝 x, SurjectiveDifferential f u:=by
 obtain ⟨l, z⟩ := h.slice a
 filter_upwards [z.near] with u p
 exact p.surjectiveDifferential.fst (p.smoothAt.thenComp (SmoothAt.fst _)) (p.smoothAt.thenComp (SmoothAt.snd _))

section
variable {g : Z×X → Y} {z : Z}

/-- Keep the parameter. -/
def track (g : Z×X → Y) (w : Z×X) : Z×Y := (w.1, g w)
lemma SmoothAt.track {w : Z×X} (a : SmoothAt g w) : SmoothAt (DifferentialTopology.track g) w :=
    (SmoothAt.fst w).mk a

lemma SmoothAt.left (a : SmoothAt g (z, x)) : SmoothAt (fun u => g (u, x)) z :=
 by fun_prop
lemma SmoothAt.right (a : SmoothAt g (z, x)) : SmoothAt (fun u => g (z, u)) x :=
 a.comp ((const _ _).mk (id x))

lemma differential_apply_left (a : SmoothAt g (z, x)) (v : Ambient Z) :
    differential (fun u => g (u, x)) z v = differential g (z, x) (v, 0) := by
 simp only [differentialProc]
 rw[←a.differential_project (v, 0), tangentProjection_mk]; simp
lemma differential_apply_right (a : SmoothAt g (z, x)) (v : Ambient X) :
    differential (fun u => g (z, u)) x v = differential g (z, x) (0, v) := by
 simp only [differentialProc]
 rw[←a.differential_project (0, v), tangentProjection_mk]; simp

lemma differential_apply_track (a : SmoothAt g (z, x)) (v : Ambient (Z×X)) :
    differential (track g) (z, x) v = (tangentProjection z v.1, differential g (z, x) v) := by
 unfold track; simp only [differentialProc]

lemma differential_apply_sum (a : SmoothAt g (z, x)) (v : Ambient (Z×X)) :
    differential g (z, x) v = differential (fun u => g (u, x)) z v.1 + differential (fun u => g (z, u)) x v.2 := by
 rw[differential_apply_left a, differential_apply_right a,←map_add]; simp

lemma track_injectiveDifferential (a : SmoothAt g (z, x)) :
    InjectiveDifferential (track g) (z, x) ↔ InjectiveDifferential (fun u => g (z, u)) x := by
 constructor
 · intro h v w d
   have m := h (0, v) (tangentSpace_split.mpr ⟨zero_mem _, w⟩) (by
     rw[differential_apply_track a]; exact Prod.ext (map_zero _) ((differential_apply_right a v).symm.trans d))
   exact congrArg Prod.snd m
 · intro h v q e
   obtain ⟨i, j⟩ := tangentSpace_split.mp q
   rw[differential_apply_track a, tangentSpace_eq.1 i] at e
   have o : v.1 = 0 := congrArg Prod.fst e
   refine Prod.ext o (h _ j ?_)
   rw[differential_apply_right a, ←o]; exact congrArg Prod.snd e

lemma track_surjectiveDifferential (a : SmoothAt g (z, x)) :
    SurjectiveDifferential (track g) (z, x) ↔ SurjectiveDifferential (fun u => g (z, u)) x := by
 constructor
 · intro h v d
   obtain ⟨u, w⟩ := h (0, v) (tangentSpace_split.mpr ⟨zero_mem _, d⟩)
   rw [differential_apply_track a] at w
   refine ⟨u.2, ?_⟩
   rw [differential_apply_right a, ←a.differential_project, tangentProjection_mk]
   have e : tangentProjection z u.1 = 0 := congrArg Prod.fst w
   simp only [←e]
   rw [tangentProjection_tangentProjection]
   simpa only [tangentProjection_mk] using (a.differential_project u).trans (congrArg Prod.snd w)
 · intro h v d
   obtain ⟨i, j⟩ := tangentSpace_split.mp d
   obtain ⟨w, e⟩ := h _ (sub_mem j (a.left.differential_mem_tangentSpace v.1))
   refine ⟨(v.1, w),?_⟩
   rw [differential_apply_track a, differential_apply_sum a]
   exact Prod.ext (tangentSpace_eq.1 i) (by simp [e])

lemma SmoothAt.d_left_smoothAt (a : SmoothAt g (z, x)) :
    SmoothAt (fun u : Z×X => differential (fun t => g (t, u.2)) u.1) (z, x) := by
 let A := ContinuousLinearMap.inl ℝ (Ambient Z) (Ambient X)
 apply SmoothAt.congrOfEqOnNhd (f := fun u => (differential g u).comp A)
 · fun_prop
 filter_upwards [a.eventually] with u p
 cases u; apply ContinuousLinearMap.ext
 exact differential_apply_left p

lemma SmoothAt.d_right_smoothAt (a : SmoothAt g (z, x)) :
    SmoothAt (fun u : Z×X => differential (fun t => g (u.1, t)) u.2) (z, x) := by
 let A := ContinuousLinearMap.inr ℝ (Ambient Z) (Ambient X)
 apply SmoothAt.congrOfEqOnNhd (f := fun u => (differential g u).comp A)
 · fun_prop
 filter_upwards [a.eventually] with u p
 cases u; apply ContinuousLinearMap.ext
 exact differential_apply_right p

lemma track_smoothAt : SmoothAt (track g) (z, x) ↔ SmoothAt g (z, x) :=
 ⟨fun a => a.thenComp (SmoothAt.snd _),.track⟩
lemma ImmersionAt.track (a : ImmersionAt (fun u => g (z, u)) x) (b : SmoothAt g (z, x)) :
    ImmersionAt (DifferentialTopology.track g) (z, x) :=
 ⟨b.track, (track_injectiveDifferential b).2 a.injectiveDifferential⟩

lemma LocalDiffeoAt.track (a : LocalDiffeoAt (fun u => g (z, u)) x) (b : SmoothAt g (z, x)) :
    LocalDiffeoAt (DifferentialTopology.track g) (z, x) :=
 ⟨a.toImmersionAt.track b, (track_surjectiveDifferential b).2 a.surjectiveDifferential⟩
lemma ImmersionAt.of_track (a : ImmersionAt (DifferentialTopology.track g) (z, x)) :
    ImmersionAt (fun u => g (z, u)) x :=
 ⟨(track_smoothAt.1 a.smoothAt).right, (track_injectiveDifferential (track_smoothAt.1 a.smoothAt)).1 a.injectiveDifferential⟩
lemma LocalDiffeoAt.of_track (a : LocalDiffeoAt (DifferentialTopology.track g) (z, x)) :
    LocalDiffeoAt (fun u => g (z, u)) x :=
 ⟨a.toImmersionAt.of_track, (track_surjectiveDifferential (track_smoothAt.1 a.smoothAt)).1 a.surjectiveDifferential⟩
end

end DifferentialTopology

end

end

end OAI
