module

public import OAI.DifferentialTopology.Calculus

/-!
The tangent space of a smooth retract is the image of the differential of its retraction. Rank
conditions can be tested on this subspace.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f : X → Y} {g : Y → Z}
open FiniteDimensional

/-- Tangent space. -/
def tangentSpace (x : X) : Submodule ℝ (Ambient X) := (tangentProjection x).range
@[simp] lemma tangentSpace_eq {v : Ambient X} : v ∈ tangentSpace x ↔ tangentProjection x v = v := by
 constructor
 · rintro ⟨t, rfl⟩; exact tangentProjection_tangentProjection x t
 · exact fun a => ⟨v, a⟩
lemma SmoothAt.differential_mem_tangentSpace (a : SmoothAt f x) (v : Ambient X) :
    differential f x v ∈ tangentSpace (f x) := tangentSpace_eq.mpr (a.project_differential v)

lemma tangentSpace_split {x : X} {y : Y} {p : Ambient (X×Y)} :
    p ∈ tangentSpace (x, y) ↔ p.1 ∈ tangentSpace x ∧ p.2 ∈ tangentSpace y := by
 rw[tangentSpace_eq, tangentSpace_eq, tangentSpace_eq, tangentProjection_mk]; exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun ⟨a, b⟩ => Prod.ext a b⟩
lemma mem_tangentSpace_vector (x : E) (v : E) : v ∈ tangentSpace x :=
    tangentSpace_eq.2 (tangentProjection_apply_vector x v)
lemma tangentSpace_vector (x : E) : tangentSpace x =⊤ :=
 top_unique (fun z _ => mem_tangentSpace_vector x z)
def localDim (x : X) : ℕ := finrank ℝ (tangentSpace x)
def HasDimension (X : Type) [TopologicalSpace X] [SmoothRetract X] (n : ℕ) : Prop :=∀ x :
    X, localDim x = n

def tangentPair (x:X)(y:Y) : tangentSpace (x,y) ≃ₗ[ℝ] tangentSpace x × tangentSpace y where
 toFun p := (⟨p.val.1, (tangentSpace_split.mp p.property).1⟩, ⟨p.val.2, (tangentSpace_split.mp p.property).2⟩)
 invFun u := ⟨(u.1.val, u.2.val), tangentSpace_split.mpr ⟨u.1.property, u.2.property⟩⟩
 left_inv _ := rfl
 right_inv _ := rfl
 map_add' _ _ := rfl
 map_smul' _ _ := rfl

lemma localDim_split (u : X×Y) : localDim u = localDim u.1+localDim u.2 :=
 (tangentPair u.1 u.2).finrank_eq.trans finrank_prod
lemma localDim_eq_finrank (x : E) :
    localDim x = finrank ℝ E := by unfold localDim; rw[tangentSpace_vector]; exact finrank_top ..

lemma HasDimension.prod {n m : ℕ} (a : HasDimension X n) (b : HasDimension Y m) : HasDimension
    (X×Y) (n+m) := by
 intro p; rw [localDim_split, a _, b _]

lemma HasDimension.flat : HasDimension E (finrank ℝ E) := localDim_eq_finrank

def projectTangent (x:X): Ambient X →L[ℝ] tangentSpace x:=
 (tangentProjection x).codRestrict (tangentSpace x) (fun _ => tangentSpace_eq.2 (tangentProjection_tangentProjection _ _))

def SmoothAt.tangentMap (a:SmoothAt f x): tangentSpace x →ₗ[ℝ] tangentSpace (f x):=
 ((differential f x).toLinearMap.codRestrict _ a.differential_mem_tangentSpace).comp (tangentSpace x).subtype

@[simp] lemma tangentMap_apply (a : SmoothAt f x) (v : tangentSpace x) :
    (a.tangentMap v).val = differential f x v.val := rfl

def SurjectiveDifferential (f : X → Y) (x : X) :=
    ∀ w ∈ tangentSpace (f x), ∃ v, differential f x v = w
def InjectiveDifferential (f : X → Y) (x : X) := ∀ v ∈ tangentSpace x, differential f x v = 0 → v = 0

lemma SmoothAt.surjective_tangentMap_iff (a : SmoothAt f x) :
    SurjectiveDifferential f x ↔ Surjective a.tangentMap := by
 constructor
 · intro h w; obtain ⟨v, q⟩ := h w.val w.property
   refine ⟨projectTangent _ v, Subtype.ext ?_⟩; exact (a.differential_project v).trans q
 · intro h w l; obtain ⟨v, q⟩ := h ⟨w, l⟩; exact ⟨v.val, congrArg Subtype.val q⟩

lemma SmoothAt.injective_tangentMap_iff (a : SmoothAt f x) :
    InjectiveDifferential f x ↔ Injective a.tangentMap := by
 constructor
 · intro h u v d
   apply Subtype.ext; rw [←sub_eq_zero]
   exact h _ (u-v).property (show differential f x (u.val - v.val) = 0 by
     rw [map_sub, show differential f x u.val = differential f x v.val from congrArg Subtype.val d, sub_self])
 · intro h w l e
   exact congrArg Subtype.val (@h ⟨w, l⟩ 0 ((Subtype.ext e).trans (map_zero _).symm))

lemma injective_iff_surjective_of_dim_eq (a : SmoothAt f x) (s : localDim x = localDim (f x)) :
    InjectiveDifferential f x ↔ SurjectiveDifferential f x :=
 a.injective_tangentMap_iff.trans ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank s).trans a.surjective_tangentMap_iff.symm)
lemma SurjectiveDifferential.localDim_le (h : SurjectiveDifferential f x) (a : SmoothAt f x) :
    localDim (f x) ≤ localDim x :=
 LinearMap.finrank_le_finrank_of_surjective (a.surjective_tangentMap_iff.mp h)
lemma InjectiveDifferential.localDim_le (h : InjectiveDifferential f x) (a : SmoothAt f x) :
    localDim x ≤ localDim (f x) :=
 LinearMap.finrank_le_finrank_of_injective (a.injective_tangentMap_iff.mp h)
lemma InjectiveDifferential.tangentProjection_eq_zero (h : InjectiveDifferential f x)
    (a : SmoothAt f x) {v : Ambient X} (e : differential f x v = 0) :
    tangentProjection x v = 0 := h _ (tangentSpace_eq.2 (tangentProjection_tangentProjection ..)) ((a.differential_project _).trans e)
lemma InjectiveDifferential.of_leftInverse {M : Ambient Y → Ambient X}
    (h :∀ v, M (differential f x v) = tangentProjection x v) : InjectiveDifferential f x := by
 intro v m b
 rw [←tangentSpace_eq.1 m,←h]
 calc
  _ = M (differential f x 0) := by rw[b, map_zero]
  _ = 0 := (h _).trans (map_zero _)

omit [FiniteDimensional ℝ E] in
lemma split_left (f:E→ₗ[ℝ] F)(h:Injective f): ∃g:F→L[ℝ] E, ∀ v,g (f v)=v:=by
 obtain ⟨g, e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
 exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun e⟩

omit [FiniteDimensional ℝ E] in
lemma split_right (f:E→ₗ[ℝ] F)(h:Surjective f): ∃g:F→L[ℝ] E, ∀ v,f (g v)=v:=by
 obtain ⟨g, e⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
 exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun e⟩

lemma InjectiveDifferential.split (h : InjectiveDifferential f x) (a : SmoothAt f x) :
    ∃M: Ambient Y→L[ℝ] Ambient X, ∀v, M (differential f x v)=tangentProjection x v:=by
 obtain ⟨g, p⟩ := split_left a.tangentMap (a.injective_tangentMap_iff.mp h)
 refine ⟨(tangentSpace x).subtypeL ∘L g ∘L projectTangent (f x),?_⟩
 intro v
 have m : projectTangent (f x) (differential f x v) = a.tangentMap (projectTangent x v) := Subtype.ext <|
    (a.project_differential v).trans (a.differential_project v).symm
 show (g (projectTangent (f x) (differential f x v))).val = _
 rw [m, p]; rfl

lemma SurjectiveDifferential.split (h : SurjectiveDifferential f x) (a : SmoothAt f x) :
    ∃M: Ambient Y→L[ℝ] Ambient X, ∀v, differential f x (M v)=tangentProjection (f x) v:=by
 obtain ⟨g, p⟩ := split_right a.tangentMap (a.surjective_tangentMap_iff.mp h)
 exact ⟨(tangentSpace x).subtypeL ∘L g ∘L projectTangent (f x),fun v=> congrArg Subtype.val (p (projectTangent _ v))⟩

lemma InjectiveDifferential.iff_injective_of_vectorSource {u : E} {f : E → Y} :
    InjectiveDifferential f u ↔ Injective (differential f u) := by
 constructor
 · intro h v w e
   apply sub_eq_zero.mp
   exact h _ (mem_tangentSpace_vector ..) ((map_sub _ _ _).trans (sub_eq_zero.mpr e))
 · intro h v _ e; exact h (e.trans (map_zero _).symm)

lemma SurjectiveDifferential.iff_surjective_of_vectorTarget {f : X → E} :
    SurjectiveDifferential f x ↔ Surjective (differential f x) :=
 ⟨fun a v => a v (mem_tangentSpace_vector ..), fun h v _ => h v⟩

lemma SurjectiveDifferential.join (a : SmoothAt f x) (b : SmoothAt g (f x))
    (h : SurjectiveDifferential f x) (j : SurjectiveDifferential g (f x)) :
    SurjectiveDifferential (g ∘ f) x := by
 intro w l
 obtain ⟨v, e⟩ := j w l
 obtain ⟨u, q⟩ := h (tangentProjection (f x) v) (tangentSpace_eq.2 (tangentProjection_tangentProjection ..))
 exact ⟨u, by rw [differential_apply_comp a b u, q, b.differential_project, e]⟩

lemma InjectiveDifferential.join (a : SmoothAt f x) (b : SmoothAt g (f x))
    (h : InjectiveDifferential f x) (j : InjectiveDifferential g (f x)) :
    InjectiveDifferential (g ∘ f) x := by
 intro v m p; rw[differential_apply_comp a b v] at p
 exact h _ m (j _ (a.differential_mem_tangentSpace v) p)

end DifferentialTopology

end

end

end OAI
