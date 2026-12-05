module

public import OAI.DifferentialTopology.Thickenings
public import OAI.DifferentialTopology.ProjectionTransport

namespace OAI

@[expose] public section

/-! Normal projection families for immersions. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f : X → Y}

/-- A projection onto a complement of the image of the differential in the tangent space. -/
structure NormalProjection (M:Ambient Y→L[ℝ] Ambient Y) (f:X→Y)(x:X):Prop where
 immersionAt : ImmersionAt f x
 annihilatesDifferential : ∀ v, M (differential f x v) = 0
 factorsThroughTangent : ∀ v, M (tangentProjection (f x) v) = M v
 decomposition : ∀ v,∃ u, tangentProjection (f x) v = differential f x u + M v

namespace NormalProjection
variable {M:Ambient Y→L[ℝ] Ambient Y}(a:NormalProjection M f x)
include a
lemma tangent (v : Ambient Y) : M v ∈ tangentSpace (f x) := by
 obtain ⟨u, e⟩ := a.decomposition v
 rw[tangentSpace_eq]
 rw[eq_sub_of_add_eq' e.symm]
 rw [map_sub, tangentProjection_tangentProjection, a.immersionAt.smoothAt.project_differential]

lemma projection : IsProjection M := by
 intro v
 conv => rhs; rw[←a.factorsThroughTangent v]
 obtain ⟨u, e⟩ := a.decomposition v
 rw[e, map_add, a.annihilatesDifferential, zero_add]

lemma range_sub : M.range ≤ tangentSpace (f x) := by rintro _ ⟨t, rfl⟩; exact a.tangent _

/-- Dimension bookkeeping. -/
def tangentNormalMap : tangentSpace x × M.range →ₗ[ℝ] tangentSpace (f x):=
 .coprod a.immersionAt.smoothAt.tangentMap (Submodule.inclusion a.range_sub)

lemma tangentNormalMap_eq (u : tangentSpace x × M.range) :
    (a.tangentNormalMap u).val = differential f x u.1.val + u.2.val := rfl

lemma tangentNormalMap_iso : Bijective a.tangentNormalMap := by
 constructor
 · rw[←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
   rintro ⟨u, ⟨_, v, rfl⟩⟩ h
   have p := congrArg Subtype.val h; rw[tangentNormalMap_eq] at p
   have c := congrArg M p
   change M (differential f x u.val + M v) = M 0 at c
   rw[map_add, a.annihilatesDifferential, a.projection v, zero_add, map_zero] at c
   change differential f x u.val + M v = 0 at p
   rw[c, add_zero] at p
   exact Prod.ext (Subtype.ext (a.immersionAt.injectiveDifferential _ u.prop p)) (Subtype.ext c)

 intro v
 obtain ⟨u, d⟩ := a.decomposition v.val
 rw[tangentSpace_eq.1 v.prop] at d
 refine ⟨(projectTangent x u, ⟨M v.val, _, rfl⟩), Subtype.ext ?_⟩
 rw[tangentNormalMap_eq]
 show differential f x (tangentProjection x u) + _ = _
 rw [a.immersionAt.smoothAt.differential_project]; exact d.symm

lemma same : localDim x+finrank ℝ M.range = localDim (f x) := by
 unfold localDim; rw [←(LinearEquiv.ofBijective _ a.tangentNormalMap_iso).finrank_eq, finrank_prod]

lemma injectiveProjection (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (d : localDim x+finrank ℝ E = localDim (f x)) :
    ∃n:E→L[ℝ] Ambient Y,InjectiveAfterProjection M n:=
 injectiveAfterProjection_exists a.projection (Nat.add_left_cancel (a.same.trans d.symm))

end NormalProjection

section
abbrev leftInverses (f:X→Y)(x:X):Set (Ambient Y→L[ℝ] Ambient X):=
 {M | ∀ v, M (differential f x v) = tangentProjection x v}

lemma convex_leftInverses : Convex ℝ (leftInverses f x) := by
 intro m u n i r t _ _ q v
 rw [add_apply, smul_apply, smul_apply, u v, i v,←add_smul, q, one_smul]

def normalProjection (f:X→Y)(x:X)(m:Ambient Y→L[ℝ] Ambient X):Ambient Y→L[ℝ]Ambient Y:=
 tangentProjection (f x)-differential f x ∘L m ∘L tangentProjection (f x)

lemma normalProjection_leftInverses
    (a:ImmersionAt f x){m:Ambient Y→L[ℝ] Ambient X}(e:m∈leftInverses f x):
    NormalProjection (normalProjection f x m) f x := by

 have g (v) : normalProjection f x m v = tangentProjection (f x) v-differential f x (m (tangentProjection (f x) v)) := rfl
 exact ⟨a, (fun v => by rw[g, a.smoothAt.project_differential, e v, a.smoothAt.differential_project, sub_self]),
   fun v => by rw [g, g v, tangentProjection_tangentProjection], fun v => ⟨m (tangentProjection (f x) v), by rw[g, add_sub_cancel]⟩⟩

variable {K : Set X}

lemma normalProjection_over (k : IsCompact K)
    (a:∀x∈K, ImmersionAt f x): ∃m:X→Ambient Y→L[ℝ]Ambient Y,∀x∈K, SmoothAt m x∧NormalProjection (m x) f x:=by
 obtain ⟨h, s, e⟩ := exists_smooth_selection k (P := fun x => leftInverses f x) (fun _ _ => convex_leftInverses) (by
   intro x i
   obtain ⟨g, d⟩ := (a x i).exists_leftInverseGerm
   exact ⟨differential g ∘ f, d.smoothAt.thenComp d.inverseSmoothAt.differential_smooth,
      (d.near.mono fun _ c => c.differential_comp_eq).filter_mono nhdsWithin_le_nhds⟩)
 refine ⟨fun x => normalProjection f x (h x), fun x i => ⟨?_, normalProjection_leftInverses (a x i) (e x i)⟩⟩
 have t := (a _ i).smoothAt
 have u := s x
 unfold normalProjection tangentProjection
 fun_prop
end

section

def ambientExtension (f:X→Y)(n:X→E→L[ℝ] Ambient Y)(v:X×E):Ambient Y:=
 embed (f v.1)+n v.1 v.2
/-- Local addition with a vertical frame. -/
def normalExtension (f:X→Y)(n:X→E→L[ℝ] Ambient Y)(v:X×E):Y:=
 retract (h := ⟨f v.1⟩) (ambientExtension f n v)
omit [TopologicalSpace X] [SmoothRetract X] [FiniteDimensional ℝ E] in
@[simp] lemma normalExtension_zero (f:X→Y)(n:X→E→L[ℝ] Ambient Y)(x:X): normalExtension f n (x,0)=f x:= by simp [normalExtension,ambientExtension]

variable {n:X→E→L[ℝ]Ambient Y}

lemma SmoothAt.normalExtension (s : SmoothAt f x) (t : SmoothAt n x) : SmoothAt
    (DifferentialTopology.normalExtension f n) (x, 0) := by
 have : Nonempty Y := ⟨f x⟩
 have e : SmoothAt (ambientExtension f n) (x, 0) := by unfold ambientExtension; fun_prop
 exact e.thenComp (g := retract) (by simpa[ambientExtension] using SmoothAt.smooth_retract (f x))

omit [TopologicalSpace X] [SmoothRetract X] in
lemma verticalDifferential_normalExtension (f:X→Y)(n:X→E→L[ℝ] Ambient Y)(x:X)(v:E) :
   verticalDifferential (normalExtension f n) x v = tangentProjection (f x) (n x v) := by
 have : Nonempty Y := ⟨f x⟩
 have p : SmoothAt (fun u : E => embed (f x)+n x u) 0 := by fun_prop
 show differential (retract ∘ fun u : E => embed (f x)+n x u) _ _ = _
 rw[differential_apply_comp p (by simpa using SmoothAt.smooth_retract (f x))]
 simp [differentialProc, d_retract]

lemma NormalProjection.thickening_normalExtension {M:Ambient Y→L[ℝ] Ambient Y}
    (a:NormalProjection M f x)
    (m : SmoothAt n x) (s : localDim x+finrank ℝ E = localDim (f x)) (w : InjectiveAfterProjection M (n x)) :
    ThickeningAt (DifferentialTopology.normalExtension f n) f x := by
 have z := a.immersionAt.smoothAt.normalExtension m
 refine ⟨ImmersionAt.localDiffeoAt_of_dim_eq ⟨z,?_⟩ (by rw[localDim_split, localDim_eq_finrank, normalExtension_zero]; exact s),
             Filter.Eventually.of_forall (normalExtension_zero f n)⟩
 intro v d e
 rw[differential_apply_sum z, show (fun u : X => DifferentialTopology.normalExtension f n (u, 0)) = f from funext (normalExtension_zero f n),
    ←verticalDifferential, verticalDifferential_normalExtension] at e
 have q := congrArg M e
 rw[map_add, map_zero, a.annihilatesDifferential, a.factorsThroughTangent, zero_add] at q
 rw[w.free q, map_zero, map_zero, add_zero] at e
 exact Prod.ext (a.immersionAt.injectiveDifferential v.1 (tangentSpace_split.mp d).1 e) (w.free q)
end

section
lemma immersionAt_thickening (a : ImmersionAt f x) (E : Type)
    [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (s : localDim x+finrank ℝ E = localDim (f x)) :
    ∃ j : X×E → Y, ThickeningAt j f x := by
 obtain ⟨l, d⟩ := a.injectiveDifferential.split a.smoothAt
 have c := normalProjection_leftInverses (m := l) a d
 obtain ⟨n, w⟩ := c.injectiveProjection _ s
 exact ⟨_, c.thickening_normalExtension (.const _ n) s w⟩

variable (E) {K : Set X}

/-- Thicken an immersed contractible compactum.
(No condition that the contraction is smooth.) -/
lemma frame_thickeningAt (k : IsCompact K) (a :∀ x ∈ K, ImmersionAt f x)
    (s :∀ x ∈ K, localDim x+finrank ℝ E = localDim (f x)) (p : HomotopicOn (fun _ => x) id K K) :
    ∃ j : X×E → Y,∀ y ∈ K, ThickeningAt j f y := by
 rcases K.eq_empty_or_nonempty with e|⟨y, i⟩
 · exact ⟨fun z => f z.1, fun _ i => by simp [e] at i⟩

 obtain ⟨m, t⟩ := normalProjection_over k a
 have c : ContinuousOn m K := fun _ j => (t _ j).1.continuousAt.continuousWithinAt
 have l : x ∈ K := p.maps i
 obtain ⟨n, r⟩ := (t _ l).2.injectiveProjection _ (s _ l)
 obtain ⟨u, d⟩ := HasProjectedFrame.smoothAt k c (HasProjectedFrame.slide (E := E) k
      (fun _ j => (t _ j).2.projection) c p ⟨fun _ => n, continuousOn_const, fun _ _ => r⟩)
 exact ⟨_, fun z j => (t z j).2.thickening_normalExtension (d z j).1 (s z j) (d z j).2⟩

end

end DifferentialTopology

end

end

end OAI
