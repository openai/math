module

public import OAI.DifferentialTopology.TangentSpaces

/-!
Local inverses of smooth maps between retracts. An injective differential gives a local left
inverse, and equal dimensions give a local diffeomorphism.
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

variable {x : X} {f f': X → Y} {g g': Y → X} {h : Y → Z} {k : Z → Y}

/-- Smoothness and injectivity of the differential on tangent vectors at x. -/
structure ImmersionAt (f : X → Y) (x : X) : Prop where
 smoothAt : SmoothAt f x
 injectiveDifferential : InjectiveDifferential f x
/-- An immersion with surjective differential at x. -/
structure LocalDiffeoAt (f : X → Y) (x : X) : Prop extends ImmersionAt f x where
 surjectiveDifferential : SurjectiveDifferential f x

lemma ImmersionAt.localDiffeoAt_of_dim_eq (a : ImmersionAt f x)
    (e : localDim x = localDim (f x)) : LocalDiffeoAt f x :=
 ⟨a, (injective_iff_surjective_of_dim_eq a.smoothAt e).mp a.injectiveDifferential⟩
lemma LocalDiffeoAt.same (a : LocalDiffeoAt f x) : localDim x = localDim (f x) :=
 le_antisymm (a.injectiveDifferential.localDim_le a.smoothAt) (a.surjectiveDifferential.localDim_le a.smoothAt)

lemma ImmersionAt.join (a : ImmersionAt f x) (b : ImmersionAt h (f x)) : ImmersionAt (h ∘ f) x :=
 ⟨a.smoothAt.thenComp b.smoothAt, InjectiveDifferential.join a.smoothAt b.smoothAt a.injectiveDifferential b.injectiveDifferential⟩
lemma LocalDiffeoAt.join (a : LocalDiffeoAt f x) (b : LocalDiffeoAt h (f x)) : LocalDiffeoAt
    (h ∘ f) x :=
 ⟨a.toImmersionAt.join b.toImmersionAt, SurjectiveDifferential.join a.smoothAt b.smoothAt a.surjectiveDifferential b.surjectiveDifferential⟩

structure LeftInverseGerm (f : X → Y) (g : Y → X) (x : X) : Prop where
 smoothAt : SmoothAt f x
 inverseSmoothAt : SmoothAt g (f x)
 leftInverseNear : (g∘f) =ᶠ[𝓝 x] id

structure InverseGerms (f : X → Y) (g : Y → X) (x : X) : Prop extends LeftInverseGerm f g x where
 rightInverseNear : (f∘g) =ᶠ[𝓝 (f x)] id

lemma LeftInverseGerm.leftInverse_apply (a : LeftInverseGerm f g x) : g (f x) = x :=
    a.leftInverseNear.eq_of_nhds
lemma LeftInverseGerm.differential_comp_eq (a : LeftInverseGerm f g x) (v : Ambient X) :
    differential g (f x) (differential f x v) = tangentProjection x v := by
 rw [←differential_apply_comp a.smoothAt a.inverseSmoothAt, differential_congrNear a.leftInverseNear, differential_apply_id]
lemma LeftInverseGerm.near (a:LeftInverseGerm f g x): ∀ᶠ v in 𝓝 x, LeftInverseGerm f g v:= by
 filter_upwards[a.smoothAt.eventually, a.smoothAt.continuousAt.eventually a.inverseSmoothAt.eventually,
    eventually_eventually_nhds.mpr a.leftInverseNear] with u s t e
 exact ⟨s, t, e⟩
lemma LeftInverseGerm.immersionAt (a : LeftInverseGerm f g x) : ImmersionAt f x :=
 ⟨a.smoothAt, InjectiveDifferential.of_leftInverse (M := differential g (f x)) a.differential_comp_eq⟩
lemma LeftInverseGerm.surjectiveDifferential (a : LeftInverseGerm f g x) :
    SurjectiveDifferential g (f x) := by
 intro w l; rw [a.leftInverse_apply] at l
 exact ⟨differential f x w, (a.differential_comp_eq w).trans (tangentSpace_eq.1 l)⟩

lemma LeftInverseGerm.join (a : LeftInverseGerm f g x) (b : LeftInverseGerm h k (f x)) :
    LeftInverseGerm (h ∘ f) (g ∘ k) x := by
 refine ⟨a.smoothAt.thenComp b.smoothAt, b.inverseSmoothAt.thenComp (by rw[b.leftInverse_apply]; exact a.inverseSmoothAt),?_⟩
 filter_upwards [a.leftInverseNear, a.smoothAt.continuousAt.eventually b.leftInverseNear] with u i j
 exact (congrArg g j).trans i

lemma LeftInverseGerm.flip (a:LeftInverseGerm f g x)(r:(f∘g) =ᶠ[𝓝 (f x)] id) :
    LeftInverseGerm g f (f x):=
 ⟨a.inverseSmoothAt, by rw[a.leftInverse_apply]; exact a.smoothAt, r⟩
lemma InverseGerms.flip (a : InverseGerms f g x) : InverseGerms g f (f x) :=
 ⟨a.toLeftInverseGerm.flip a.rightInverseNear, by rw[a.toLeftInverseGerm.leftInverse_apply]; exact a.leftInverseNear⟩
lemma InverseGerms.localDiffeoAt (a : InverseGerms f g x) : LocalDiffeoAt f x := by
 have t := a.flip.toLeftInverseGerm.surjectiveDifferential; rw[a.toLeftInverseGerm.leftInverse_apply] at t; exact ⟨a.toLeftInverseGerm.immersionAt, t⟩
lemma InverseGerms.near (a:InverseGerms f g x): ∀ᶠ u in 𝓝 x, InverseGerms f g u:=by
 filter_upwards [a.toLeftInverseGerm.near, a.smoothAt.continuousAt.eventually a.flip.toLeftInverseGerm.near] with _ b c; exact ⟨b, c.leftInverseNear⟩
lemma InverseGerms.join (a : InverseGerms f g x) (b : InverseGerms h k (f x)) : InverseGerms
    (h ∘ f) (g ∘ k) x :=
 ⟨a.toLeftInverseGerm.join b.toLeftInverseGerm, (b.flip.toLeftInverseGerm.join (by rw [b.toLeftInverseGerm.leftInverse_apply]; exact a.flip.toLeftInverseGerm)).leftInverseNear⟩
lemma InverseGerms.identity (x : X) : InverseGerms id id x :=
 ⟨⟨.id _,.id _, Eventually.of_forall fun _ => rfl⟩, Eventually.of_forall fun _ => rfl⟩

lemma LocalDiffeoAt.id (x : X) : LocalDiffeoAt id x := (InverseGerms.identity x).localDiffeoAt
lemma LocalDiffeoAt.of_local_inverse {x : E} {f : E → F} (a : RegularAt f x) : LocalDiffeoAt f x := by
 obtain ⟨s, B, d⟩ := a
 have e : differential f x = B := (differential_eq_fderiv ..).trans d.fderiv
 exact ⟨⟨smoothAt_iff.2 s, InjectiveDifferential.iff_injective_of_vectorSource.mpr (by rw [e]; exact B.injective)⟩,
    SurjectiveDifferential.iff_surjective_of_vectorTarget.mpr (by rw [e]; exact B.surjective)⟩

lemma LocalDiffeoAt.flat {x : E} {f : E → F} (a : LocalDiffeoAt f x) : RegularAt f x := by
 let L := (differential f x)
 have : Bijective ⇑L := ⟨InjectiveDifferential.iff_injective_of_vectorSource.1 a.injectiveDifferential, SurjectiveDifferential.iff_surjective_of_vectorTarget.1 a.surjectiveDifferential⟩
 refine ⟨smoothAt_iff.mp a.smoothAt, LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective _ this),?_⟩
 have v := a.smoothAt.hasFDerivAt_ambientMap; rw [ambientMap_vector] at v; exact v

lemma exists_euclidean_inverseGerms {f : E → F} {x : E} (d : SmoothNear f x)
    (u:∃e:E≃L[ℝ]F,HasFDerivAt f (↑e:E→L[ℝ] F) x):
    ∃ g, InverseGerms f g x := by
 have p : RegularAt f x := ⟨d, u⟩
 have b : RegularEmbedding f {x} :=
    ⟨by rintro _ rfl; exact p,
     by rintro _ rfl _ rfl; simp⟩
 obtain ⟨e, q, _, r, rfl⟩ := b.partialHomeomorph_of_compact isCompact_singleton
 have m := q (mem_singleton x)
 have t := e.map_source m
 exact ⟨e.symm, ⟨smoothAt_iff.2 d, smoothAt_iff.2 (r.regularAt _ t).smoothNear,
        e.eventually_left_inverse m⟩, e.symm.eventually_left_inverse t⟩

lemma SmoothAt.exists_of_differential_eq_id {u : E → E} {v : E} (b : SmoothAt u v)
    (z :∀ w : E, differential u v w = w) :
    ∃ g, InverseGerms u g v := by
 refine exists_euclidean_inverseGerms (smoothAt_iff.1 b) ⟨ContinuousLinearEquiv.refl ℝ E,?_⟩
 have q : differential u v = (ContinuousLinearMap.id ℝ E) := by ext; apply z
 have h := b.hasFDerivAt_ambientMap; rw [ambientMap_vector, q] at h; exact h

lemma ImmersionAt.exists_leftInverseGerm (a : ImmersionAt f x) : ∃ g, LeftInverseGerm f g x := by
 obtain ⟨l, e⟩ := a.injectiveDifferential.split a.smoothAt
 have : Nonempty X := ⟨x⟩
 let B (u : Ambient X) := l (ambientMap f u)+u-ambientMap (id (α := X)) u
 have u : SmoothAt (ambientMap f) (embed x) := smoothAt_iff.2 a.smoothAt.smoothAmbient
 have v : SmoothAt (ambientMap (id (α := X))) (embed x) := smoothAt_iff.2 (SmoothAt.id x).smoothAmbient
 have s : SmoothAt B (embed x) := by unfold B; fun_prop
 have w : ∀ q, differential B (embed x) q = q := by
    intro q
    simp [differentialProc, B, tangentProjection_eq_id]
    rw [differential_eq_fderiv, differential_eq_fderiv]; change l (differential f x q) + q - tangentProjection x q = q; rw[e, add_sub_cancel_left]
 obtain ⟨p, r⟩ := s.exists_of_differential_eq_id w
 have h (y : X) : B (embed y) = l (embed (f y)) := by simp [B]
 refine ⟨(retract ∘ p) ∘ l ∘ embed, a.smoothAt, ?_, ?_⟩
 · apply ((SmoothAt.smooth_embed _).thenComp (SmoothAt.lin l _)).thenComp
   simp only [comp_apply,← h]; refine r.inverseSmoothAt.thenComp ?_; rw [r.toLeftInverseGerm.leftInverse_apply]; exact .smooth_retract _
 filter_upwards [(continuous_embed X).continuousAt.eventually r.leftInverseNear] with y z
 rw [comp_apply] at z ⊢
 simp only [comp_apply,← h, z, SmoothRetract.retract_embed, id]

lemma LeftInverseGerm.inverseGerms_of_dim_eq (a : LeftInverseGerm f g x)
    (e : localDim x = localDim (f x)) : InverseGerms f g x := by
 have u : ImmersionAt g (f x) :=
   ⟨a.inverseSmoothAt, (injective_iff_surjective_of_dim_eq a.inverseSmoothAt (a.leftInverse_apply.symm ▸ e.symm)).2 a.surjectiveDifferential⟩
 obtain ⟨h, r⟩ := u.exists_leftInverseGerm
 have v: h=ᶠ[𝓝 x] f := by
   filter_upwards [a.smoothAt.continuousAt.eventually r.leftInverseNear, a.leftInverseNear] with w l k
   change h (g (f w)) = _ at l
   exact (congrArg h k.symm).trans l
 use a
 rw [←a.leftInverse_apply] at v
 filter_upwards [a.inverseSmoothAt.continuousAt.eventually v, r.leftInverseNear] with _ j k
 exact j.symm.trans k
lemma LocalDiffeoAt.inverseGerms (a : LocalDiffeoAt f x) :∃ g, InverseGerms f g x :=
 let ⟨g, r⟩ := a.toImmersionAt.exists_leftInverseGerm
 ⟨g, r.inverseGerms_of_dim_eq a.same⟩
lemma LocalDiffeoAt.near (a:LocalDiffeoAt f x) : ∀ᶠ u in 𝓝 x, LocalDiffeoAt f u:=
 let ⟨_, r⟩ := a.inverseGerms; r.near.mono fun _ s => s.localDiffeoAt
lemma ImmersionAt.near (a:ImmersionAt f x) : ∀ᶠ u in 𝓝 x, ImmersionAt f u:=
 let ⟨_, r⟩ := a.exists_leftInverseGerm; r.near.mono fun _ s => s.immersionAt

lemma inverseGerms_coordinate (x : X) : ∃ (p : X → tangentSpace x),∃ q, InverseGerms p q x := by
 let p (y : X) := projectTangent x (embed y)
 have s : ImmersionAt p x := by
   constructor
   · unfold p; fun_prop
   · intro v m a
     rw [tangentSpace_eq] at m
     have z : differential p x v = projectTangent x (tangentProjection x v) := by
       unfold p; simp [differentialProc]
     rw[z] at a
     have e := congrArg Subtype.val a
     change tangentProjection _ (tangentProjection x v) = 0 at e
     rwa [m, m] at e
 exact ⟨p, (s.localDiffeoAt_of_dim_eq (localDim_eq_finrank (p x)).symm).inverseGerms⟩

lemma LocalDiffeoAt.lin (M:E≃L[ℝ] F)(u:E) : LocalDiffeoAt M u:=
    LocalDiffeoAt.of_local_inverse (RegularAt.equiv M)
lemma has_chart (x : X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : localDim x = finrank ℝ E) : ∃ (p : X → E),∃ q, InverseGerms p q x := by
 obtain ⟨r, v, a⟩ := inverseGerms_coordinate x
 obtain ⟨b⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq s
 let l := b.toContinuousLinearEquiv
 exact ⟨l ∘ r, (a.localDiffeoAt.join (LocalDiffeoAt.lin l _)).inverseGerms⟩

lemma SurjectiveDifferential.exists_sectionGerm (h : SurjectiveDifferential f x)
    (a : SmoothAt f x) :∃ g : Y → X, g (f x) = x ∧ LeftInverseGerm g f (f x) := by
 have : Nonempty X := ⟨x⟩
 obtain ⟨l, d⟩ := h.split a
 let r (y : Y) : Ambient X := l (embed y-embed (f x))+embed x
 have e : r (f x) = embed x := by simp [r]
 let g := (retract (X := X)) ∘ r
 have c : g (f x) = x := by simp [g, e]
 have b : SmoothAt (retract (X := X)) (r (f x)) := e.symm ▸ .smooth_retract x
 have s : SmoothAt r (f x) := by unfold r; fun_prop
 have q : SmoothAt g (f x) := s.thenComp b
 have u : ImmersionAt (f ∘ g) (f x) := by
    have i : SmoothAt f (g (f x)) := c.symm ▸ a
    refine ⟨q.thenComp i, fun v m z =>?_⟩
    rw [differential_apply_comp q i, c, differential_apply_comp s b, e, d_retract, a.differential_project] at z
    have w : differential r (f x) v = l v := by unfold r; simp [differentialProc, tangentSpace_eq.1 m]
    rwa [w, d, tangentSpace_eq.1 m] at z
 obtain ⟨p, a'⟩ := (u.localDiffeoAt_of_dim_eq (by rw[comp_apply, c])).inverseGerms
 have w : p (f x) = f x :=
    (congrArg (p ∘ f) c.symm).trans a'.toLeftInverseGerm.leftInverse_apply
 have i := a'.flip.toLeftInverseGerm
 rw [comp_apply, c] at i
 exact ⟨g ∘ p, (congrArg g w).trans c, i.smoothAt.thenComp (w.symm ▸ q), by simpa [w, c] using a, i.leftInverseNear⟩

lemma SurjectiveDifferential.image_mem_nhds {U : Set X} (h : SurjectiveDifferential f x)
    (a : SmoothAt f x) (n : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
 obtain ⟨g, d, b⟩ := h.exists_sectionGerm a
 have i := b.smoothAt.continuousAt.tendsto; rw[d] at i
 filter_upwards[b.leftInverseNear, i n] with y e m; exact ⟨_, m, e⟩
lemma LocalDiffeoAt.image_mem_nhds {U : Set X} (a : LocalDiffeoAt f x) (n : U ∈ 𝓝 x) :
    f '' U ∈ 𝓝 (f x) := a.surjectiveDifferential.image_mem_nhds a.smoothAt n
lemma ImmersionAt.congrNear (a:ImmersionAt f x)(e:f'=ᶠ[𝓝 x]f) : ImmersionAt f' x:=
 ⟨a.smoothAt.congrOfEqOnNhd e, show InjectiveDifferential f' x by unfold InjectiveDifferential; rw [differential_congrNear e]; exact a.injectiveDifferential⟩
lemma LocalDiffeoAt.congrNear (a:LocalDiffeoAt f x)(e:f'=ᶠ[𝓝 x]f):LocalDiffeoAt f' x:=
 (a.toImmersionAt.congrNear e).localDiffeoAt_of_dim_eq ((congrArg localDim e.eq_of_nhds).symm ▸ a.same)

lemma InverseGerms.congrNear
    (a:InverseGerms f g x)(e:f' =ᶠ[𝓝 x] f)(d:g'=ᶠ[𝓝 (f x)] g):InverseGerms f' g' x:=by
 have s := a.smoothAt.congrOfEqOnNhd e
 refine ⟨⟨s, (e.eq_of_nhds.symm ▸ a.inverseSmoothAt.congrOfEqOnNhd d),?_⟩,?_⟩
 · filter_upwards[e, a.smoothAt.continuousAt.eventually d, a.leftInverseNear] with _ i j k
   rw[comp_apply, i, j]; exact k
 rw[e.eq_of_nhds]
 have z := a.inverseSmoothAt.continuousAt.tendsto; rw[a.toLeftInverseGerm.leftInverse_apply] at z
 filter_upwards[d, z.eventually e, a.rightInverseNear] with _ i j k
 rw[comp_apply, i, j]; exact k

lemma LeftInverseGerm.prodMap {l : Z → W} {j : W → Z} {z : Z}
    (a : LeftInverseGerm f g x) (b : LeftInverseGerm l j z) : LeftInverseGerm (Prod.map f l) (Prod.map g j) (x, z) := by
 refine ⟨a.smoothAt.split b.smoothAt, a.inverseSmoothAt.split b.inverseSmoothAt,?_⟩
 filter_upwards [(continuousAt_fst (p := (x, z))).eventually a.leftInverseNear,
     (continuousAt_snd (p := (x, z))).eventually b.leftInverseNear] with u m n
 exact Prod.ext m n
lemma InverseGerms.prodMap {l : Z → W} {j : W → Z} {z : Z}
    (a : InverseGerms f g x) (b : InverseGerms l j z) : InverseGerms (Prod.map f l) (Prod.map g j) (x, z) :=
 ⟨a.toLeftInverseGerm.prodMap b.toLeftInverseGerm, (a.flip.toLeftInverseGerm.prodMap b.flip.toLeftInverseGerm).leftInverseNear⟩
lemma LocalDiffeoAt.prodMap {l : Z → W} {z : Z}
    (a : LocalDiffeoAt f x) (b : LocalDiffeoAt l z) : LocalDiffeoAt (Prod.map f l) (x, z) :=
 let ⟨_, h⟩ := a.inverseGerms; let ⟨_, k⟩ := b.inverseGerms; (h.prodMap k).localDiffeoAt
lemma ImmersionAt.prodMap {l : Z → W} {z : Z}
    (a : ImmersionAt f x) (b : ImmersionAt l z) : ImmersionAt (Prod.map f l) (x, z) :=
 let ⟨_, h⟩ := a.exists_leftInverseGerm; let ⟨_, k⟩ := b.exists_leftInverseGerm; (h.prodMap k).immersionAt

end DifferentialTopology

end

end

end OAI
