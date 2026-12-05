module

public import OAI.DifferentialTopology.LinearIsomorphisms
public import OAI.DifferentialTopology.Embeddings

/-!
A thickening extends an immersion to a chart in the normal directions. Differentiating in those
directions gives the normal frame and its transition maps.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z E F H : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {x : X} {f : X → Y} {g h : Y → X}
lemma InverseGerms.unique (a:InverseGerms f g x)(b:LeftInverseGerm f h x): g =ᶠ[𝓝 (f x)] h:=by
 have c := a.inverseSmoothAt.continuousAt.tendsto; rw [a.leftInverse_apply] at c
 filter_upwards [c.eventually b.leftInverseNear, a.rightInverseNear] with y i j
 exact i.symm.trans (congrArg h j)

open Classical in
/-- Differential of the local inverse. -/
def inverseDifferential (f:X→Y)(x:X) : Ambient Y→L[ℝ]Ambient X:=
 if h :∃ g, InverseGerms f g x then differential h.choose (f x) else 0

lemma InverseGerms.inverseDifferential_eq (a : InverseGerms f g x) :
    inverseDifferential f x = differential g (f x) := by
 have b := a.localDiffeoAt.inverseGerms
 rw[inverseDifferential, dite_eq_left b, differential_congrNear (b.choose_spec.unique a.toLeftInverseGerm)]

lemma LocalDiffeoAt.inv_left (a : LocalDiffeoAt f x) (v : Ambient X) : inverseDifferential f x
    (differential f x v) = tangentProjection x v :=
 let ⟨_, d⟩ := a.inverseGerms; by rw[d.inverseDifferential_eq, d.differential_comp_eq]
lemma LocalDiffeoAt.inv_right (a : LocalDiffeoAt f x) (v : Ambient Y) : differential f x
    (inverseDifferential f x v) = tangentProjection (f x) v :=
 let ⟨_, d⟩ := a.inverseGerms; by rw[d.inverseDifferential_eq,←d.flip.differential_comp_eq, d.leftInverse_apply]

lemma LocalDiffeoAt.inv_tangentProjection (a : LocalDiffeoAt f x) (v : Ambient Y) :
    inverseDifferential f x (tangentProjection (f x) v) = inverseDifferential f x v :=
 let ⟨_, d⟩ := a.inverseGerms; by rw[d.inverseDifferential_eq, d.inverseSmoothAt.differential_project]

lemma LocalDiffeoAt.smoothAt_inverseDifferential (a : LocalDiffeoAt f x) : SmoothAt
    (inverseDifferential f) x := by
 obtain ⟨g, e⟩ := a.inverseGerms
 refine (e.smoothAt.thenComp e.inverseSmoothAt.differential_smooth).congrOfEqOnNhd ?_
 filter_upwards[e.near] with _ p using p.inverseDifferential_eq

lemma LocalDiffeoAt.inv_flat {x : E} {f : E → F} (a : LocalDiffeoAt f x) :
    inverseDifferential f x = (differential f x).inverse := by
 apply ContinuousLinearMap.ext; intro v; apply a.iso.injective
 rw[a.inv_right, a.iso.self_apply_inverse, tangentProjection_apply_vector]

lemma LocalDiffeoAt.inv_comp {b : Y → Z} (a : LocalDiffeoAt f x) (c : LocalDiffeoAt b (f x)) :
    inverseDifferential (b∘f) x=inverseDifferential f x ∘L inverseDifferential b (f x):=by
 obtain ⟨g, d⟩ := a.inverseGerms; obtain ⟨h, l⟩ := c.inverseGerms
 rw[d.inverseDifferential_eq, l.inverseDifferential_eq, (d.join l).inverseDifferential_eq]
 simp only [comp_apply]; rw[differential_comp l.inverseSmoothAt (g := g) (by rw[l.leftInverse_apply]; exact d.inverseSmoothAt), l.leftInverse_apply]
end

section
/-- A thickening extends the immersion germ in the normal directions. -/
structure ThickeningAt (j : X×E → Y) (f : X → Y) (x : X) : Prop where
 localDiffeoAt : LocalDiffeoAt j (x, 0)
 agreesOnZero : (fun u=>j (u,0)) =ᶠ[𝓝 x] f

variable {x : X} {f : X → Y} {j : X×E → Y}
namespace ThickeningAt
variable (a : ThickeningAt j f x)
include a
lemma apply_zero : j (x, 0) = f x := a.agreesOnZero.eq_of_nhds
lemma smoothAt : SmoothAt j (x, 0) := a.localDiffeoAt.smoothAt
lemma same : localDim x+finrank ℝ E = localDim
    (f x) := by rw[←a.apply_zero,←a.localDiffeoAt.same, localDim_split, localDim_eq_finrank]
lemma near : ∀ᶠu in 𝓝 x, ThickeningAt j f u:= by
 filter_upwards[((continuousAt_id.prodMk continuousAt_const).tendsto).eventually a.localDiffeoAt.near,
     eventually_eventually_nhds.2 a.agreesOnZero] with _ b c using ThickeningAt.mk b c

lemma congrNear {k:X×E→Y} (e:k =ᶠ[𝓝 (x,0)] j): ThickeningAt k f x:=
 ⟨a.localDiffeoAt.congrNear e, (e.comp_tendsto (continuousAt_id.prodMk continuousAt_const)).trans a.agreesOnZero⟩
lemma first {g:X→Y} (e:f =ᶠ[𝓝 x] g): ThickeningAt j g x:=
 ⟨a.localDiffeoAt, a.agreesOnZero.trans e⟩

lemma immersionAt : ImmersionAt f x :=
 ((show LeftInverseGerm (fun x => (x, (0 : E))) Prod.fst x from
   ⟨by fun_prop, by fun_prop, EventuallyEq.rfl⟩).immersionAt.join a.localDiffeoAt.toImmersionAt).congrNear a.agreesOnZero.symm

lemma join {r : Y → Z} (b : LocalDiffeoAt r (f x)) : ThickeningAt (r ∘ j) (r ∘ f) x :=
 ⟨a.localDiffeoAt.join (a.apply_zero.symm ▸ b), by filter_upwards[a.agreesOnZero] with _ i using congrArg r i⟩
end ThickeningAt

lemma thickeningAt_diffeoOn {K : Set X} (a :∀ x ∈ K, ThickeningAt j f x) (i : InjOn f K) :
    DiffeoOn j (K ×ˢ {0}) := by
 refine ⟨?_,?_⟩
 · rintro ⟨x, _⟩ ⟨m, rfl⟩; exact (a x m).localDiffeoAt
 · rintro ⟨x, _⟩ ⟨m, rfl⟩ ⟨y, _⟩ ⟨n, rfl⟩ q
   rw[(a x m).apply_zero, (a y n).apply_zero] at q
   exact Prod.ext (i m n q) rfl

def normalCoordinate (j:X×E→Y)(x:X): Ambient Y→L[ℝ] E:= .snd ℝ _ E ∘L inverseDifferential j (x,0)
lemma normalCoordinate_eq (j : X×E → Y) (x : X) (v : Ambient Y) : normalCoordinate j x v =
    (inverseDifferential j (x, 0) v).2 := rfl
def verticalDifferential (j:X×E→Y)(x:X): E→L[ℝ] Ambient Y:=differential (fun u=> j (x,u)) 0
lemma verticalDifferential_eq (s : SmoothAt j (x, 0)) (v : E) :
    verticalDifferential j x v = differential j (x, 0) (0, v) := differential_apply_right s v

namespace ThickeningAt
variable (a : ThickeningAt j f x)
include a
lemma der (v : Ambient (X×E)) : differential j
    (x, 0) v = differential f x v.1 + verticalDifferential j x v.2 := by
 rw[differential_apply_sum a.smoothAt, differential_congrNear a.agreesOnZero]; rfl
lemma normalCoordinate_tangentProjection (v : Ambient Y) : normalCoordinate j x
    (tangentProjection (f x) v) = normalCoordinate j x v := by
 rw[normalCoordinate_eq,←a.apply_zero, a.localDiffeoAt.inv_tangentProjection]; rfl
lemma normalCoordinate_differential (v : Ambient (X×E)) : normalCoordinate j x
    (differential j (x, 0) v) = v.2 := by
 rw [normalCoordinate_eq, a.localDiffeoAt.inv_left, tangentProjection_mk]; exact tangentProjection_apply_vector ..
lemma normalCoordinate_verticalDifferential (v : E) : normalCoordinate j x
    (verticalDifferential j x v) = v := by
 rw[verticalDifferential_eq a.smoothAt, a.normalCoordinate_differential]
lemma normalCoordinate_base (v : Ambient X) : normalCoordinate j x (differential f x v) = 0 := by
 rw[←differential_congrNear a.agreesOnZero, differential_apply_left a.smoothAt, a.normalCoordinate_differential]
lemma normalCoordinate_smoothAt : SmoothAt (normalCoordinate j) x := by
 have s := a.localDiffeoAt.smoothAt_inverseDifferential
 unfold normalCoordinate; fun_prop

lemma span (v : Ambient Y) : ∃ u w, tangentProjection
    (f x) v = differential f x u + verticalDifferential j x w := by
 rw[←a.apply_zero,←a.localDiffeoAt.inv_right, a.der]; exact ⟨_, _, rfl⟩
end ThickeningAt

lemma SmoothAt.verticalDifferential_smoothAt (s : SmoothAt j (x, 0)) : SmoothAt
    (verticalDifferential j) x :=
 s.d_right_smoothAt.left

variable {k : X×F → Y}

/-- Normal coordinates in k of the vertical vectors of j. -/
def frameTransition (j:X×E→Y)(k:X×F→Y)(x:X):
    E→L[ℝ] F:=normalCoordinate k x ∘L verticalDifferential j x
lemma frameTransition_eq (j : X×E → Y) (k : X×F → Y) (x : X) (v : E) :
    frameTransition j k x v = normalCoordinate k x (verticalDifferential j x v) := rfl

namespace ThickeningAt
variable (a : ThickeningAt j f x) (b : ThickeningAt k f x)
include a
include b
lemma frameTransition_smoothAt : SmoothAt (frameTransition j k) x := by
 have s := a.smoothAt.verticalDifferential_smoothAt; have t := b.normalCoordinate_smoothAt
 unfold frameTransition; fun_prop
omit b in
lemma frameTransition_self : frameTransition j j x = 1 :=
    ContinuousLinearMap.ext a.normalCoordinate_verticalDifferential

lemma frameTransition_normalCoordinate (v : Ambient Y) :
    frameTransition j k x (normalCoordinate j x v) = normalCoordinate k x v := by
 rw [← b.normalCoordinate_tangentProjection v,←a.normalCoordinate_tangentProjection v]
 obtain ⟨u, w, h⟩ := a.span v
 rw[h, map_add, map_add (normalCoordinate k x), a.normalCoordinate_base, b.normalCoordinate_base, a.normalCoordinate_verticalDifferential]
 simp only [zero_add]; rfl

lemma frameTransition_vert {l : X×H → Y} (v : H) :
    frameTransition j k x (frameTransition l j x v) = frameTransition l k x v := a.frameTransition_normalCoordinate b _

lemma frameTransition_comp (l : X×H → Y) :
    frameTransition j k x ∘L frameTransition l j x=frameTransition l k x:=ContinuousLinearMap.ext (a.frameTransition_vert b)

lemma frameTransition_dual (v : F) : frameTransition j k x (frameTransition k j x v) = v :=
    (a.frameTransition_vert (l := k) b v).trans (b.normalCoordinate_verticalDifferential _)

lemma invert : (frameTransition j k x).IsInvertible := make_iso
 ⟨LeftInverse.injective (b.frameTransition_dual a), RightInverse.surjective (a.frameTransition_dual b)⟩

lemma frameTransition_inverse :
    (frameTransition j k x).inverse = frameTransition k j x :=
 ContinuousLinearMap.ext fun v => (a.invert b).injective
   (((a.invert b).self_apply_inverse _).trans (a.frameTransition_dual b v).symm)

omit b
lemma relative (s:SmoothAt k (x,0))(e:(fun u=>k (u,0)) =ᶠ[𝓝 x] f)
    (h : (frameTransition k j x).IsInvertible) : ThickeningAt k f x := by
 obtain ⟨d, t⟩ := h
 refine ⟨ImmersionAt.localDiffeoAt_of_dim_eq ⟨s,?_⟩ (by
     rw[localDim_split, localDim_eq_finrank, show k (x, 0) = f x from e.eq_of_nhds,←a.same, d.toLinearEquiv.finrank_eq]),
    e⟩
 intro v m p
 rw[differential_apply_sum s, differential_congrNear e] at p
 have z := congrArg (normalCoordinate j x) p
 rw[map_add, map_zero, a.normalCoordinate_base, zero_add] at z
 have u : v.2 = 0 :=
    ContinuousLinearMap.IsInvertible.injective (f := frameTransition k j x)
        ⟨d, t⟩ (z.trans (map_zero _).symm)
 rw[u, map_zero, add_zero] at p
 exact Prod.ext (a.immersionAt.injectiveDifferential _ (tangentSpace_split.mp m).1 p) u

lemma normalCoordinate_join {r : Y → Z} (p : LocalDiffeoAt r (f x)) (v : Ambient Y) :
    normalCoordinate (r ∘ j) x (differential r (f x) v) = normalCoordinate j x v := by
 rw[normalCoordinate_eq, a.localDiffeoAt.inv_comp (a.apply_zero.symm ▸ p), ContinuousLinearMap.comp_apply,
   a.apply_zero, p.inv_left,←normalCoordinate_eq, a.normalCoordinate_tangentProjection]

include b in
lemma after {r : Y → Z} (p : LocalDiffeoAt r (f x)) : frameTransition (r ∘ j)
    (r ∘ k) x = frameTransition j k x := by
 apply ContinuousLinearMap.ext; intro v
 rw[frameTransition_eq, verticalDifferential_eq (a.join p).smoothAt, differential_apply_comp a.smoothAt (g := r) (a.apply_zero.symm ▸ p.smoothAt), a.apply_zero,
    b.normalCoordinate_join p, frameTransition_eq, verticalDifferential_eq a.smoothAt]
end ThickeningAt
end

end DifferentialTopology

end

end

end OAI
