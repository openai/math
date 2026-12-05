module

public import OAI.DifferentialTopology.SmoothRetracts

/-!
The differential of a map between smooth retracts is taken in their ambient vector spaces.
Tangent projections give its restriction to the tangent spaces.
-/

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

variable {x : X} {f : X → Y} {g : Y → Z}

/-- Ambient expression: tangent map precomposed by projection. -/
def differential (f:X→Y)(x:X): Ambient X →L[ℝ] Ambient Y := fderiv ℝ (ambientMap f) (embed x)
/-- Tangent projection. -/
def tangentProjection (x : X) := differential id x

lemma SmoothAt.hasFDerivAt_ambientMap (a : SmoothAt f x) :
    HasFDerivAt (ambientMap f) (differential f x) (embed x) :=
 (a.smoothAmbient.contDiffAt.differentiableAt (by simp)).hasFDerivAt
lemma differential_eq_fderiv (f : E → F) (x : E) :
    differential f x = fderiv ℝ f x := by rw [differential, ambientMap_vector]; rfl
lemma differential_comp (a : SmoothAt f x) (b : SmoothAt g (f x)) : differential (g ∘ f) x =
    (differential g (f x)).comp (differential f x) := by
 have : Nonempty X := ⟨x⟩
 rw [differential, ambientMap_comp]
 exact ((show HasFDerivAt (ambientMap g) _ (ambientMap f (embed x)) by rw [ambientMap_embed]; exact b.hasFDerivAt_ambientMap).comp (embed x) a.hasFDerivAt_ambientMap).fderiv
lemma differential_apply_comp (a : SmoothAt f x) (b : SmoothAt g (f x)) (w : Ambient X) :
    differential (g ∘ f) x w = differential g (f x) (differential f x w) := by rw [differential_comp a b]; rfl
lemma differential_apply_app (a : SmoothAt f x) (b : SmoothAt g (f x)) (w : Ambient X) :
    differential (fun z => g (f z)) x w = differential g (f x) (differential f x w) := differential_apply_comp a b w

lemma differential_apply_id (x : X) (v : Ambient X) :
    differential id x v = tangentProjection x v := rfl
lemma tangentProjection_eq_id (x : E) : tangentProjection x = ContinuousLinearMap.id ℝ E := by
 rw [tangentProjection, differential_eq_fderiv]; exact (hasFDerivAt_id ..).fderiv
lemma tangentProjection_apply_vector (x : E) (v : E) :
    tangentProjection x v = v := by rw [tangentProjection_eq_id]; rfl

lemma SmoothAt.differential_project (a : SmoothAt f x) (v : Ambient X) :
    differential f x (tangentProjection x v) = differential f x v := (differential_apply_comp (SmoothAt.id x) a v).symm
lemma SmoothAt.project_differential (a : SmoothAt f x) (v : Ambient X) :
    tangentProjection (f x) (differential f x v) = differential f x v := (differential_apply_comp a (SmoothAt.id (f x)) v).symm
@[simp] lemma tangentProjection_tangentProjection (x : X) (v : Ambient X) :
    tangentProjection x (tangentProjection x v) = tangentProjection x v := (SmoothAt.id x).differential_project v

lemma differential_congrNear {h:X→Y} (a : h =ᶠ[𝓝 x] f) : differential h x=differential f x:=by
 have : Nonempty X := ⟨x⟩
 apply EventuallyEq.fderiv_eq
 filter_upwards [(tendsto_retract x).eventually a] with u p; rw [ambientMap_apply, ambientMap_apply, p]

@[fun_prop] lemma SmoothAt.differential_smooth (a : SmoothAt f x) : SmoothAt (differential f) x := by
 have p : SmoothNear (fderiv ℝ (ambientMap f)) (embed x) := by
   filter_upwards [a.smoothAmbient] with _ h; exact h.fderiv_right (by simp)
 exact (SmoothAt.smooth_embed x).thenComp (smoothAt_iff.mpr p)
@[fun_prop] lemma SmoothAt.tangentProjection_smooth (x : X) : SmoothAt tangentProjection x := (SmoothAt.id x).differential_smooth

lemma differential_mk {g : X → Z} (a : SmoothAt f x) (b : SmoothAt g x) : differential
    (fun x => (f x, g x)) x = (differential f x).prod (differential g x) := by
 have : Nonempty X := ⟨x⟩; have e : (ambientMap (fun x => (f x, g x))) = (fun x => (ambientMap f x, ambientMap g x)) := by rw [ambientMap_eq_comp (fun x => (f x, g x)), ambientMap_eq_comp f, ambientMap_eq_comp g]; rfl
 rw[differential, e, (a.hasFDerivAt_ambientMap.prodMk b.hasFDerivAt_ambientMap).fderiv]

lemma differential_split {h : W → Z} (a : SmoothAt f x) {w : W} (b : SmoothAt h w) :
    differential (Prod.map f h) (x, w) = (differential f x).prodMap (differential h w) := by
 have : Nonempty X := ⟨x⟩; have : Nonempty W := ⟨w⟩
 have e : ambientMap (Prod.map f h) = Prod.map (ambientMap f) (ambientMap h) := by
   rw[ambientMap_eq_comp (Prod.map f h), ambientMap_eq_comp f, ambientMap_eq_comp h]; rfl
 rw [differential, e]; exact (a.hasFDerivAt_ambientMap.prodMap (embed x, embed w) b.hasFDerivAt_ambientMap).fderiv

lemma tangentProjection_split {y : Y} : tangentProjection (x, y) = (tangentProjection x).prodMap
    (tangentProjection y) :=
 differential_split (SmoothAt.id x) (SmoothAt.id y)

lemma differential_apply_mk {g : X → Z} (a : SmoothAt f x) (b : SmoothAt g x) (v : Ambient X) :
    differential (fun u => (f u, g u)) x v = (differential f x v, differential g x v) := by rw [differential_mk a b]; rfl
lemma tangentProjection_fst (u : X×Y) (v : Ambient (X×Y)) :
    (tangentProjection u v).1 = tangentProjection u.1 v.1 := by cases u; rw[tangentProjection_split]; rfl
lemma tangentProjection_snd (u : X×Y) (v : Ambient (X×Y)) :
    (tangentProjection u v).2 = tangentProjection u.2 v.2 := by cases u; rw[tangentProjection_split]; rfl
lemma tangentProjection_mk (u : X×Y) (v : Ambient (X×Y)) : tangentProjection u v =
    (tangentProjection u.1 v.1, tangentProjection u.2 v.2) :=
    Prod.ext (tangentProjection_fst ..) (tangentProjection_snd ..)

/-- Projections out of a pair-valued map. -/
lemma differential_apply_pi₁ {h : X → Y×Z} (a : SmoothAt h x) (v : Ambient X) :
    differential (fun z => (h z).1) x v = (differential h x v).1 :=
 congrArg Prod.fst (differential_apply_mk (a.thenComp (SmoothAt.fst _)) (a.thenComp (SmoothAt.snd _)) v).symm
lemma differential_apply_pi₂ {h : X → Y×Z} (a : SmoothAt h x) (v : Ambient X) :
    differential (fun z => (h z).2) x v = (differential h x v).2 :=
 congrArg Prod.snd (differential_apply_mk (a.thenComp (SmoothAt.fst _)) (a.thenComp (SmoothAt.snd _)) v).symm

lemma differential_apply_fst (u : X×Y) (v : Ambient (X×Y)) :
    differential Prod.fst u v = tangentProjection u.1 v.1 := (differential_apply_pi₁ (SmoothAt.id u) v).trans (tangentProjection_fst ..)
lemma differential_apply_snd (u : X×Y) (v : Ambient (X×Y)) :
    differential Prod.snd u v = tangentProjection u.2 v.2 := (differential_apply_pi₂ (SmoothAt.id u) v).trans (tangentProjection_snd ..)

lemma differential_const (x : X) (y : Y) : differential (fun _ : X => y) x = 0 := by
 have : Nonempty X := ⟨x⟩; rw [differential, ambientMap_eq_comp]; exact (hasFDerivAt_const (𝕜 := ℝ) (embed y) (embed x)).fderiv
lemma differential_apply_const (x : X) (y : Y) (v : Ambient X) : differential
    (fun _ : X => y) x v = 0 := by rw [differential_const]; rfl

lemma differential_comp_embed (f : X → Y) (x : X) :
    differential (fun u => embed (f u)) x = differential f x := by
 have : Nonempty X := ⟨x⟩; rw [differential, differential, ambientMap_eq_comp, ambientMap_eq_comp]; rfl
lemma d_embed (x:X)(v:Ambient X) : differential
    (embed (X:=X)) x v=tangentProjection x v:=congrArg (fun k: Ambient X→L[ℝ] Ambient X=>k v)
    (differential_comp_embed id x)
lemma d_retract [Nonempty X] (x : X) (v : Ambient X) :
    differential retract (embed x) v = tangentProjection x v := by
 rw [←differential_comp_embed (retract (X := X)) (embed x), tangentProjection, differential_eq_fderiv, differential, ambientMap_eq_comp]; rfl

end DifferentialTopology

/-- Ambient derivative computations. -/
register_simp_attr tangent_differential

end

end

end OAI
