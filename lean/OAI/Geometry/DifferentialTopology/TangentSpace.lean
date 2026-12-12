import OAI.Geometry.DifferentialTopology.SmoothRetract

/-!
The image of the derivative of a retraction is the tangent space. Injectivity and surjectivity on
these spaces control immersions and smooth local inverses.
-/

/-! Tangent linear algebra. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f : X→Y} {g : Y→Z}
open FiniteDimensional

/-- Tangent space. -/
def Tangent (x : X) : Submodule ℝ (Ambient X) := (tangentProj x).range

@[simp] lemma tangent_eq {v : Ambient X} : v ∈ Tangent x ↔ tangentProj x v = v := by
 constructor
 · rintro ⟨t, rfl⟩;exact tangentProj_tangentProj x t
 · exact fun a => ⟨v, a⟩

lemma SmoothAt.ambientDeriv_mem_tangent (a : SmoothAt f x) (v : Ambient X) :
    DifferentialTopology.ambientDeriv f x v ∈ Tangent (f x) :=
  tangent_eq.mpr (a.tangentProj_deriv v)

lemma tangent_split {x : X} {y : Y} {p : Ambient (X×Y)} :
    p ∈ Tangent (x, y) ↔ p.1 ∈ Tangent x ∧ p.2 ∈ Tangent y := by
 rw[tangent_eq, tangent_eq, tangent_eq, tangentProj_mk];exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun ⟨a, b⟩ => Prod.ext a b⟩

lemma tangent_low (x : E) (v : E) : v ∈ Tangent x := tangent_eq.2 (tangentProj_euclidean_apply x v)

lemma tangent_euclidean (x : E) : Tangent x=⊤:=
 top_unique (fun z _ => tangent_low x z)

def localDim (x : X) : ℕ := finrank ℝ (Tangent x)

def HasDimension (X : Type) [TopologicalSpace X] [SmoothRetract X] (n : ℕ) : Prop :=
  ∀x : X, localDim x = n

def tangentPair (x : X) (y : Y) : Tangent (x, y) ≃ₗ[ℝ] Tangent x × Tangent y where
 toFun p := (⟨p.val.1, (tangent_split.mp p.property).1⟩, ⟨p.val.2, (tangent_split.mp p.property).2⟩)
 invFun u := ⟨(u.1.val, u.2.val), tangent_split.mpr ⟨u.1.property, u.2.property⟩⟩
 left_inv _ := rfl
 right_inv _ := rfl
 map_add' _ _ := rfl
 map_smul' _ _ := rfl

lemma localDim_split (u : X×Y) : localDim u = localDim u.1+localDim u.2 :=
 (tangentPair u.1 u.2).finrank_eq.trans finrank_prod

lemma localDim_low (x : E) : localDim x = finrank ℝ E := by
  unfold localDim; rw[tangent_euclidean];exact finrank_top ..

def projectTangent (x : X) : Ambient X →L[ℝ] Tangent x :=
 (tangentProj x).codRestrict (Tangent x) (fun _ => tangent_eq.2 (tangentProj_tangentProj _ _))

def SmoothAt.tangentMap (a : SmoothAt f x) : Tangent x →ₗ[ℝ] Tangent (f x) :=
 ((DifferentialTopology.ambientDeriv f x).toLinearMap.codRestrict _ a.ambientDeriv_mem_tangent).comp (Tangent x).subtype

/-! Rank conditions on tangent spaces. -/
def SurjectiveDeriv (f : X→Y) (x : X) := ∀ w ∈ Tangent (f x), ∃v, DifferentialTopology.ambientDeriv f x v = w

def InjectiveDeriv (f : X→Y) (x : X) := ∀ v ∈ Tangent x, DifferentialTopology.ambientDeriv f x v = 0→v = 0

lemma SmoothAt.surjective_iff (a : SmoothAt f x) :
    SurjectiveDeriv f x ↔ Surjective a.tangentMap := by
 constructor
 · intro h w;obtain ⟨v, q⟩ := h w.val w.property
   refine ⟨projectTangent _ v, Subtype.ext ?_⟩;exact (a.deriv_tangentProj v).trans q
 · intro h w l;obtain ⟨v, q⟩ := h ⟨w, l⟩;exact ⟨v.val, congrArg Subtype.val q⟩

lemma SmoothAt.injective_iff (a : SmoothAt f x) : InjectiveDeriv f x ↔ Injective a.tangentMap := by
 constructor
 · intro h u v d
   apply Subtype.ext; rw [←sub_eq_zero]
   exact h _ (u-v).property (show DifferentialTopology.ambientDeriv f x (u.val - v.val) = 0 by
     rw [map_sub, show DifferentialTopology.ambientDeriv f x u.val = DifferentialTopology.ambientDeriv f x v.val from congrArg Subtype.val d, sub_self])
 · intro h w l e
   exact congrArg Subtype.val (@h ⟨w, l⟩ 0 ((Subtype.ext e).trans (map_zero _).symm))

lemma injectiveDeriv_iff_surjectiveDeriv (a : SmoothAt f x) (s : localDim x = localDim (f x)) :
    InjectiveDeriv f x ↔ SurjectiveDeriv f x :=
 a.injective_iff.trans ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank s).trans
     a.surjective_iff.symm)

lemma SurjectiveDeriv.localDim_le (h : SurjectiveDeriv f x) (a : SmoothAt f x) :
    localDim (f x) ≤ localDim x :=
 LinearMap.finrank_le_finrank_of_surjective (a.surjective_iff.mp h)

lemma InjectiveDeriv.localDim_le (h : InjectiveDeriv f x) (a : SmoothAt f x) :
    localDim x ≤ localDim (f x) :=
 LinearMap.finrank_le_finrank_of_injective (a.injective_iff.mp h)

lemma InjectiveDeriv.of_li {M : Ambient Y→Ambient X}
    (h : ∀ v, M (DifferentialTopology.ambientDeriv f x v) = tangentProj x v) : InjectiveDeriv f x := by
 intro v m b
 rw [←tangent_eq.1 m, ←h]
 calc
  _=M (DifferentialTopology.ambientDeriv f x 0):=by rw[b,map_zero]
  _ = 0 := (h _).trans (map_zero _)

omit [FiniteDimensional ℝ E] in
lemma split_left (f : E→ₗ[ℝ] F) (h : Injective f) : ∃g : F→L[ℝ] E, ∀ v, g (f v) = v := by
 obtain ⟨g, e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
 exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun e⟩

omit [FiniteDimensional ℝ E] in
lemma split_right (f : E→ₗ[ℝ] F) (h : Surjective f) : ∃g : F→L[ℝ] E, ∀ v, f (g v) = v := by
 obtain ⟨g, e⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
 exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun e⟩

lemma InjectiveDeriv.split (h : InjectiveDeriv f x) (a : SmoothAt f x) :
    ∃M : Ambient Y→L[ℝ] Ambient X, ∀v, M (DifferentialTopology.ambientDeriv f x v) = tangentProj x v := by
 obtain ⟨g, p⟩ := split_left a.tangentMap (a.injective_iff.mp h)
 refine ⟨(Tangent x).subtypeL ∘L g ∘L projectTangent (f x), ?_⟩
 intro v
 have m : projectTangent (f x) (DifferentialTopology.ambientDeriv f x v)= a.tangentMap (projectTangent x v):=Subtype.ext <|
    (a.tangentProj_deriv v).trans (a.deriv_tangentProj v).symm
 show (g (projectTangent (f x) (DifferentialTopology.ambientDeriv f x v))).val = _
 rw [m, p];rfl

lemma SurjectiveDeriv.exists_rightInverse (h : SurjectiveDeriv f x) (a : SmoothAt f x) :
    ∃M : Ambient Y→L[ℝ] Ambient X, ∀v, DifferentialTopology.ambientDeriv f x (M v) = tangentProj (f x) v := by
 obtain ⟨g, p⟩ := split_right a.tangentMap (a.surjective_iff.mp h)
 exact ⟨(Tangent x).subtypeL ∘L g ∘L projectTangent (f x), fun v => congrArg Subtype.val
     (p (projectTangent _ v))⟩

lemma InjectiveDeriv.iff_injective {u : E} {f : E→Y} :
    InjectiveDeriv f u ↔ Injective (DifferentialTopology.ambientDeriv f u) := by
 constructor
 · intro h v w e
   apply sub_eq_zero.mp
   exact h _ (tangent_low ..) ((map_sub _ _ _).trans (sub_eq_zero.mpr e))
 · intro h v _ e; exact h (e.trans (map_zero _).symm)

lemma SurjectiveDeriv.iff_surjective {f : X→E} :
    SurjectiveDeriv f x ↔ Surjective (DifferentialTopology.ambientDeriv f x) :=
 ⟨fun a v => a v (tangent_low ..), fun h v _ => h v⟩

lemma SurjectiveDeriv.comp (a : SmoothAt f x) (b : SmoothAt g (f x)) (h : SurjectiveDeriv f x)
    (j : SurjectiveDeriv g (f x)) :
    SurjectiveDeriv (g∘f) x := by
 intro w l
 obtain ⟨v, e⟩ := j w l
 obtain ⟨u, q⟩ := h (tangentProj (f x) v) (tangent_eq.2 (tangentProj_tangentProj ..))
 exact ⟨u, by rw [d_comp a b u, q, b.deriv_tangentProj, e]⟩

lemma InjectiveDeriv.compWith (a : SmoothAt f x) (b : SmoothAt g (f x)) (h : InjectiveDeriv f x)
    (j : InjectiveDeriv g (f x)) :
    InjectiveDeriv (g∘f) x := by
 intro v m p;rw[d_comp a b v] at p
 exact h _ m (j _ (a.ambientDeriv_mem_tangent v) p)

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f f' : X→Y} {g g' : Y→X} {h : Y→Z} {k : Z→Y}

/-- A smooth map with injective derivative on the tangent space at the given point. -/
structure ImmersionAt (f : X→Y) (x : X) : Prop where
 smoothAt : SmoothAt f x
 injectiveDeriv : InjectiveDeriv f x
/-- A smooth map whose derivative is an isomorphism on tangent spaces. -/
structure RegularAt (f : X→Y) (x : X) : Prop extends ImmersionAt f x where
 surjectiveDeriv : SurjectiveDeriv f x

lemma ImmersionAt.regular_of_dim (a : ImmersionAt f x) (e : localDim x = localDim (f x)) :
    DifferentialTopology.RegularAt f x :=
 ⟨a, (injectiveDeriv_iff_surjectiveDeriv a.smoothAt e).mp a.injectiveDeriv⟩

lemma RegularAt.dim_eq (a : DifferentialTopology.RegularAt f x) : localDim x = localDim (f x) :=
 le_antisymm (a.injectiveDeriv.localDim_le a.smoothAt) (a.surjectiveDeriv.localDim_le a.smoothAt)

lemma ImmersionAt.compWith (a : ImmersionAt f x) (b : ImmersionAt h (f x)) : ImmersionAt (h∘f) x :=
 ⟨a.smoothAt.compWith b.smoothAt, InjectiveDeriv.compWith a.smoothAt b.smoothAt a.injectiveDeriv
     b.injectiveDeriv⟩

lemma RegularAt.compWith (a : DifferentialTopology.RegularAt f x)
    (b : DifferentialTopology.RegularAt h (f x)) :
    DifferentialTopology.RegularAt (h∘f) x :=
 ⟨a.toImmersionAt.compWith b.toImmersionAt, SurjectiveDeriv.comp a.smoothAt b.smoothAt
     a.surjectiveDeriv b.surjectiveDeriv⟩

structure SmoothLeftInverseAt (f : X→Y) (g : Y→X) (x : X) : Prop where
 smoothAt : SmoothAt f x
 smooth_inverse : SmoothAt g (f x)
 left : (g∘f) =ᶠ[𝓝 x] id

structure SmoothInverseAt (f : X→Y) (g : Y→X) (x : X) : Prop extends SmoothLeftInverseAt f g x where
 right : (f∘g) =ᶠ[𝓝 (f x)] id

lemma SmoothLeftInverseAt.left_apply (a : SmoothLeftInverseAt f g x) : g (f x) = x :=
  a.left.eq_of_nhds

lemma SmoothLeftInverseAt.diff (a : SmoothLeftInverseAt f g x) (v : Ambient X) :
    DifferentialTopology.ambientDeriv g (f x) (DifferentialTopology.ambientDeriv f x v) = tangentProj x v := by
 rw [←d_comp a.smoothAt a.smooth_inverse, ambientDeriv_congr a.left, d_id]

lemma SmoothLeftInverseAt.eventually (a : SmoothLeftInverseAt f g x) :
    ∀ᶠ v in 𝓝 x, SmoothLeftInverseAt f g v := by
 filter_upwards[a.smoothAt.eventually, a.smoothAt.cont.eventually a.smooth_inverse.eventually,
    eventually_eventually_nhds.mpr a.left] with u s t e
 exact ⟨s, t, e⟩

lemma SmoothLeftInverseAt.immersionAt (a : SmoothLeftInverseAt f g x) : ImmersionAt f x :=
 ⟨a.smoothAt, InjectiveDeriv.of_li (M := DifferentialTopology.ambientDeriv g (f x)) a.diff⟩

lemma SmoothLeftInverseAt.surjectiveDeriv (a : SmoothLeftInverseAt f g x) :
    SurjectiveDeriv g (f x) := by
 intro w l; rw [a.left_apply] at l
 exact ⟨DifferentialTopology.ambientDeriv f x w, (a.diff w).trans (tangent_eq.1 l)⟩

lemma SmoothLeftInverseAt.compWith (a : SmoothLeftInverseAt f g x)
    (b : SmoothLeftInverseAt h k (f x)) :
    SmoothLeftInverseAt (h∘f) (g∘k) x := by
 refine ⟨a.smoothAt.compWith b.smoothAt, b.smooth_inverse.compWith (by rw[b.left_apply];exact a.smooth_inverse), ?_⟩
 filter_upwards [a.left, a.smoothAt.cont.eventually b.left] with u i j
 exact (congrArg g j).trans i

lemma SmoothLeftInverseAt.flip (a : SmoothLeftInverseAt f g x) (r : (f∘g) =ᶠ[𝓝 (f x)] id) :
    SmoothLeftInverseAt g f (f x) :=
 ⟨a.smooth_inverse, by rw[a.left_apply];exact a.smoothAt, r⟩

lemma SmoothInverseAt.flip (a : SmoothInverseAt f g x) : SmoothInverseAt g f (f x) :=
 ⟨a.toSmoothLeftInverseAt.flip a.right, by rw[a.toSmoothLeftInverseAt.left_apply];exact a.left⟩

lemma SmoothInverseAt.regularAt (a : SmoothInverseAt f g x) :
    DifferentialTopology.RegularAt f x := by
 have t := a.flip.toSmoothLeftInverseAt.surjectiveDeriv;rw[a.toSmoothLeftInverseAt.left_apply] at t;exact ⟨a.toSmoothLeftInverseAt.immersionAt, t⟩

lemma SmoothInverseAt.eventually (a : SmoothInverseAt f g x) :
    ∀ᶠ u in 𝓝 x, SmoothInverseAt f g u := by
 filter_upwards [a.toSmoothLeftInverseAt.eventually, a.smoothAt.cont.eventually a.flip.toSmoothLeftInverseAt.eventually] with _ b c; exact ⟨b, c.left⟩

lemma SmoothInverseAt.compWith (a : SmoothInverseAt f g x) (b : SmoothInverseAt h k (f x)) :
    SmoothInverseAt (h∘f) (g∘k) x :=
 ⟨a.toSmoothLeftInverseAt.compWith b.toSmoothLeftInverseAt, (b.flip.toSmoothLeftInverseAt.compWith (by rw [b.toSmoothLeftInverseAt.left_apply];exact a.flip.toSmoothLeftInverseAt)).left⟩

lemma SmoothInverseAt.id (x : X) : SmoothInverseAt id id x :=
 ⟨⟨.id _, .id _, Eventually.of_forall fun _ => rfl⟩, Eventually.of_forall fun _ => rfl⟩

lemma RegularAt.id (x : X) : DifferentialTopology.RegularAt id x := (SmoothInverseAt.id x).regularAt

lemma RegularAt.ofSmoothEuclidean {x : E} {f : E→F}
    (a : Manifold.LocalDiffeomorphism.RegularAt f x) :
    DifferentialTopology.RegularAt f x := by
 obtain ⟨s, B, d⟩ := a
 have e : DifferentialTopology.ambientDeriv f x = B := (ambientDeriv_low ..).trans d.fderiv
 exact ⟨⟨smoothAt_euclidean_iff.2 s, InjectiveDeriv.iff_injective.mpr (by rw [e];exact B.injective)⟩,
    SurjectiveDeriv.iff_surjective.mpr (by rw [e];exact B.surjective)⟩

lemma RegularAt.flat {x : E} {f : E→F} (a : DifferentialTopology.RegularAt f x) :
    Manifold.LocalDiffeomorphism.RegularAt f x := by
 let L := (DifferentialTopology.ambientDeriv f x)
 have : Bijective ⇑L :=
   ⟨InjectiveDeriv.iff_injective.1 a.injectiveDeriv, SurjectiveDeriv.iff_surjective.1
       a.surjectiveDeriv⟩
 refine ⟨smoothAt_euclidean_iff.mp a.smoothAt, LinearEquiv.toContinuousLinearEquiv
     (LinearEquiv.ofBijective _ this), ?_⟩
 have v := a.smoothAt.hasFDerivAt_ambientMap; rw [ambientMap_euclidean] at v;exact v

lemma euclideanRetract_inversion {f : E→F} {x : E} (d : SmoothNear f x)
    (u : ∃e : E≃L[ℝ]F, HasFDerivAt f (↑e : E→L[ℝ] F) x) :
    ∃g, SmoothInverseAt f g x := by
 have p : Manifold.LocalDiffeomorphism.RegularAt f x := ⟨d, u⟩
 have b : RegularEmbeddingOn f {x} :=
    ⟨by rintro _ rfl; exact p,
     by rintro _ rfl _ rfl; simp⟩
 obtain ⟨e, q, _, r, rfl⟩ := b.exists_openPartialHomeomorph_nhds isCompact_singleton
 have m := q (mem_singleton x)
 have t := e.map_source m
 exact ⟨e.symm, ⟨smoothAt_euclidean_iff.2 d, smoothAt_euclidean_iff.2 (r.regularAt _ t).smoothNear,
        e.eventually_left_inverse m⟩, e.symm.eventually_left_inverse t⟩

lemma SmoothAt.exists_smoothInverseAt_of_deriv_id {u : E→E} {v : E} (b : SmoothAt u v)
    (z : ∀w : E, DifferentialTopology.ambientDeriv u v w = w) :
    ∃g, SmoothInverseAt u g v := by
 refine euclideanRetract_inversion (smoothAt_euclidean_iff.1 b) ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
 have q:DifferentialTopology.ambientDeriv u v= (ContinuousLinearMap.id ℝ E):=by ext;apply z
 have h := b.hasFDerivAt_ambientMap; rw [ambientMap_euclidean, q] at h;exact h

lemma ImmersionAt.smoothLeftInverseAt (a : ImmersionAt f x) : ∃g, SmoothLeftInverseAt f g x := by
 obtain ⟨l, e⟩ := a.injectiveDeriv.split a.smoothAt
 have : Nonempty X := ⟨x⟩
 let B (u : Ambient X) := l (ambientMap f u)+u-ambientMap (id (α := X)) u
 have u : SmoothAt (ambientMap f) (embed x) := smoothAt_euclidean_iff.2 a.smoothAt.smooth_ambientMap
 have v : SmoothAt (ambientMap (id (α := X))) (embed x) :=
   smoothAt_euclidean_iff.2 (SmoothAt.id x).smooth_ambientMap
 have s : SmoothAt B (embed x):=by unfold B;fun_prop
 have w : ∀q, DifferentialTopology.ambientDeriv B (embed x) q = q := by
    intro q
    simp [ambientDerivProc, B, tangentProj_euclidean]
    rw [ambientDeriv_low, ambientDeriv_low];change l (DifferentialTopology.ambientDeriv f x q) + q - tangentProj x q = q;rw[e, add_sub_cancel_left]
 obtain ⟨p, r⟩ := s.exists_smoothInverseAt_of_deriv_id w
 have h (y:X) : B (embed y)=l (embed (f y)):=by simp [B]
 refine ⟨(retract∘p)∘ l ∘ embed, a.smoothAt, ?_, ?_⟩
 · apply ((SmoothAt.embed _).compWith (SmoothAt.lin l _)).compWith
   simp only [comp_apply, ← h]; refine r.smooth_inverse.compWith ?_; rw [r.toSmoothLeftInverseAt.left_apply];exact .retract _
 filter_upwards [(continuous_embed X).continuousAt.eventually r.left] with y z
 rw [comp_apply] at z ⊢
 simp only [comp_apply, ← h, z, SmoothRetract.retract_embed, id]

lemma SmoothLeftInverseAt.partner (a : SmoothLeftInverseAt f g x)
    (e : localDim x = localDim (f x)) :
    SmoothInverseAt f g x := by
 have u : ImmersionAt g (f x) :=
   ⟨a.smooth_inverse, (injectiveDeriv_iff_surjectiveDeriv a.smooth_inverse (a.left_apply.symm ▸ e.symm)).2 a.surjectiveDeriv⟩
 obtain ⟨h, r⟩ := u.smoothLeftInverseAt
 have v : h=ᶠ[𝓝 x] f := by
   filter_upwards [a.smoothAt.cont.eventually r.left, a.left] with w l k
   change h (g (f w)) = _ at l
   exact (congrArg h k.symm).trans l
 use a
 rw [←a.left_apply] at v
 filter_upwards [a.smooth_inverse.cont.eventually v, r.left] with _ j k
 exact j.symm.trans k

lemma RegularAt.smoothInverseAt (a : DifferentialTopology.RegularAt f x) :
    ∃g, SmoothInverseAt f g x :=
 let ⟨g, r⟩ := a.toImmersionAt.smoothLeftInverseAt
 ⟨g, r.partner a.dim_eq⟩

lemma RegularAt.eventually (a : DifferentialTopology.RegularAt f x) :
    ∀ᶠ u in 𝓝 x, DifferentialTopology.RegularAt f u :=
 let ⟨_, r⟩ := a.smoothInverseAt; r.eventually.mono fun _ s => s.regularAt

lemma ImmersionAt.eventually (a : ImmersionAt f x) : ∀ᶠ u in 𝓝 x, ImmersionAt f u :=
 let ⟨_, r⟩ := a.smoothLeftInverseAt; r.eventually.mono fun _ s => s.immersionAt

lemma smoothInverseAt_coordinate (x : X) : ∃(p : X→Tangent x), ∃ q, SmoothInverseAt p q x := by
 let p (y : X) := projectTangent x (embed y)
 have s : ImmersionAt p x := by
   constructor
   · unfold p; fun_prop
   · intro v m a
     rw [tangent_eq] at m
     have z : DifferentialTopology.ambientDeriv p x v = projectTangent x (tangentProj x v) := by
       unfold p; simp [ambientDerivProc]
     rw[z] at a
     have e := congrArg Subtype.val a
     change tangentProj _ (tangentProj x v) = 0 at e
     rwa [m, m] at e
 exact ⟨p, (s.regular_of_dim (localDim_low (p x)).symm).smoothInverseAt⟩

lemma RegularAt.lin (M : E≃L[ℝ] F) (u : E) : DifferentialTopology.RegularAt M u :=
  RegularAt.ofSmoothEuclidean (RegularAt.of_equiv M)

lemma has_chart (x : X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : localDim x = finrank ℝ E) :
    ∃(p : X→E), ∃ q, SmoothInverseAt p q x := by
 obtain ⟨r, v, a⟩ := smoothInverseAt_coordinate x
 obtain ⟨b⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq s
 let l := b.toContinuousLinearEquiv
 exact ⟨l ∘ r, (a.regularAt.compWith (RegularAt.lin l _)).smoothInverseAt⟩

lemma SurjectiveDeriv.exists_local_section (h : SurjectiveDeriv f x) (a : SmoothAt f x) :
    ∃g : Y→X, g (f x) = x ∧ SmoothLeftInverseAt g f (f x) := by
 have : Nonempty X := ⟨x⟩
 obtain ⟨l, d⟩ := h.exists_rightInverse a
 let r(y : Y) : Ambient X := l (embed y-embed (f x))+embed x
 have e:r (f x)=embed x:=by simp [r]
 let g := (retract (X := X)) ∘ r
 have c:g (f x)=x:=by simp [g,e]
 have b : SmoothAt (retract (X := X)) (r (f x)) := e.symm ▸ .retract x
 have s:SmoothAt r (f x):=by unfold r;fun_prop
 have q : SmoothAt g (f x) := s.compWith b
 have u : ImmersionAt (f ∘g) (f x) := by
    have i : SmoothAt f (g (f x)) := c.symm ▸ a
    refine ⟨q.compWith i, fun v m z => ?_⟩
    rw [d_comp q i, c, d_comp s b, e, d_retract, a.deriv_tangentProj] at z
    have w : DifferentialTopology.ambientDeriv r (f x) v=l v:=by unfold r; simp [ambientDerivProc,tangent_eq.1 m]
    rwa [w, d, tangent_eq.1 m] at z
 obtain ⟨p, a'⟩ := (u.regular_of_dim (by rw[comp_apply, c])).smoothInverseAt
 have w : p (f x) = f x :=
    (congrArg (p∘f) c.symm).trans a'.toSmoothLeftInverseAt.left_apply
 have i := a'.flip.toSmoothLeftInverseAt
 rw [comp_apply, c] at i
 exact ⟨g∘p, (congrArg g w).trans c, i.smoothAt.compWith
     (w.symm ▸ q), by simpa [w, c] using a, i.left⟩

lemma SurjectiveDeriv.image_mem_nhds {U : Set X} (h : SurjectiveDeriv f x) (a : SmoothAt f x)
    (n : U∈𝓝 x) :
    f '' U∈𝓝 (f x) := by
 obtain ⟨g, d, b⟩ := h.exists_local_section a
 have i := b.smoothAt.cont.tendsto;rw[d] at i
 filter_upwards[b.left, i n] with y e m; exact ⟨_, m, e⟩

lemma RegularAt.image_mem_nhds {U : Set X} (a : DifferentialTopology.RegularAt f x) (n : U∈𝓝 x) :
    f '' U∈𝓝 (f x) :=
  a.surjectiveDeriv.image_mem_nhds a.smoothAt n

lemma ImmersionAt.congr (a : ImmersionAt f x) (e : f'=ᶠ[𝓝 x]f) : ImmersionAt f' x :=
 ⟨a.smoothAt.congr e, show InjectiveDeriv f' x by unfold InjectiveDeriv; rw [ambientDeriv_congr e]; exact a.injectiveDeriv⟩

lemma RegularAt.congr (a : DifferentialTopology.RegularAt f x) (e : f'=ᶠ[𝓝 x]f) :
    DifferentialTopology.RegularAt f' x :=
 (a.toImmersionAt.congr e).regular_of_dim ((congrArg localDim e.eq_of_nhds).symm ▸ a.dim_eq)

lemma SmoothInverseAt.congr (a : SmoothInverseAt f g x) (e : f' =ᶠ[𝓝 x] f) (d : g'=ᶠ[𝓝 (f x)] g) :
    SmoothInverseAt f' g' x := by
 have s := a.smoothAt.congr e
 refine ⟨⟨s, (e.eq_of_nhds.symm ▸ a.smooth_inverse.congr d), ?_⟩, ?_⟩
 · filter_upwards[e, a.smoothAt.cont.eventually d, a.left] with _ i j k
   rw[comp_apply, i, j];exact k
 rw[e.eq_of_nhds]
 have z := a.smooth_inverse.cont.tendsto;rw[a.toSmoothLeftInverseAt.left_apply] at z
 filter_upwards[d, z.eventually e, a.right] with _ i j k
 rw[comp_apply, i, j];exact k

lemma SmoothLeftInverseAt.prodMap {l : Z→W} {j : W→Z} {z : Z}
    (a : SmoothLeftInverseAt f g x)(b : SmoothLeftInverseAt l j z) : SmoothLeftInverseAt
      (Prod.map f l) (Prod.map g j) (x, z) := by
 refine ⟨a.smoothAt.split b.smoothAt, a.smooth_inverse.split b.smooth_inverse, ?_⟩
 filter_upwards [(continuousAt_fst (p := (x, z))).eventually a.left,
     (continuousAt_snd (p := (x, z))).eventually b.left] with u m n
 exact Prod.ext m n

lemma SmoothInverseAt.prodMap {l : Z→W} {j : W→Z} {z : Z}
    (a : SmoothInverseAt f g x)(b : SmoothInverseAt l j z) : SmoothInverseAt (Prod.map f l)
      (Prod.map g j) (x, z) :=
 ⟨a.toSmoothLeftInverseAt.prodMap b.toSmoothLeftInverseAt,
     (a.flip.toSmoothLeftInverseAt.prodMap b.flip.toSmoothLeftInverseAt).left⟩

lemma RegularAt.prodMap {l : Z→W} {z : Z}
    (a : DifferentialTopology.RegularAt f x)(b : DifferentialTopology.RegularAt l z) :
      DifferentialTopology.RegularAt (Prod.map f l) (x, z) :=
 let ⟨_, h⟩ := a.smoothInverseAt;let ⟨_, k⟩ := b.smoothInverseAt;(h.prodMap k).regularAt

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f : X→Y}

/-- Add fiber coordinate to submersion. -/
lemma SurjectiveDeriv.exists_kernel_chart (h : SurjectiveDeriv f x) (a : SmoothAt f x) :
    ∃l : X→LinearMap.ker a.tangentMap, DifferentialTopology.RegularAt (fun u => (f u, l u)) x := by
 have d := LinearMap.finrank_range_add_finrank_ker a.tangentMap
 rw [LinearMap.range_eq_top.2 (a.surjective_iff.1 h), finrank_top] at d
 obtain ⟨r, e⟩ := split_left (LinearMap.ker a.tangentMap).subtype (by exact Subtype.val_injective)
 let l u := r (projectTangent x (embed u))
 have b : SmoothAt l x:= by unfold l;fun_prop
 refine ⟨l, ImmersionAt.regular_of_dim ⟨a.mk b, ?_⟩ (by rw [localDim_split, localDim_low];exact d.symm)⟩
 intro v m w
 rw [d_mk a b] at w
 have o := congrArg Prod.fst w
 let p : Tangent x := ⟨v, m⟩
 let u : LinearMap.ker a.tangentMap := ⟨p, LinearMap.mem_ker.2 (Subtype.ext o)⟩
 have j : DifferentialTopology.ambientDeriv l x v = u := by
   have g : projectTangent x v = p := Subtype.ext (tangent_eq.1 m)
   calc
    DifferentialTopology.ambientDeriv l x v = r (projectTangent x v):= by simp [ambientDerivProc,l,tangent_eq.1 m]
    _=u:=by rw[g]; exact e u
 rw[j, Prod.mk.injEq] at w
 exact congrArg (fun u => u.val.val) w.2

lemma SurjectiveDeriv.fst {g : X→Z} (a : SmoothAt f x) (b : SmoothAt g x)
    (h : SurjectiveDeriv (fun x => (f x, g x)) x) :
    SurjectiveDeriv f x := by
 intro v m
 obtain ⟨w, e⟩ := h (v, 0) (tangent_split.mpr ⟨m, zero_mem _⟩)
 rw [d_mk a b] at e; exact ⟨_, congrArg Prod.fst e⟩

lemma SurjectiveDeriv.eventually (h : SurjectiveDeriv f x) (a : SmoothAt f x) :
    ∀ᶠ u in 𝓝 x, SurjectiveDeriv f u := by
 obtain ⟨l, z⟩ := h.exists_kernel_chart a
 filter_upwards [z.eventually] with u p
 exact p.surjectiveDeriv.fst (p.smoothAt.compWith (SmoothAt.fst _))
   (p.smoothAt.compWith (SmoothAt.snd _))

variable {g : Z×X→Y} {z : Z}

/-- Keep the parameter. -/
def track (g : Z×X→Y) (w : Z×X) : Z×Y := (w.1, g w)

lemma SmoothAt.track {w : Z×X} (a : SmoothAt g w) : SmoothAt (track g) w := (SmoothAt.fst w).mk a

lemma SmoothAt.left (a : SmoothAt g (z, x)) : SmoothAt (fun u => g (u, x)) z :=
 by fun_prop

lemma SmoothAt.right (a : SmoothAt g (z, x)) : SmoothAt (fun u => g (z, u)) x :=
 a.comp ((away _ _).mk (id x))

lemma d_left (a : SmoothAt g (z, x)) (v : Ambient Z) :
    DifferentialTopology.ambientDeriv (fun u => g (u, x)) z v = DifferentialTopology.ambientDeriv g (z, x) (v, 0) := by
 simp only [ambientDerivProc]
 rw[←a.deriv_tangentProj (v, 0), tangentProj_mk];simp

lemma d_right (a : SmoothAt g (z, x)) (v : Ambient X) :
    DifferentialTopology.ambientDeriv (fun u => g (z, u)) x v = DifferentialTopology.ambientDeriv g (z, x) (0, v) := by
 simp only [ambientDerivProc]
 rw[←a.deriv_tangentProj (0, v), tangentProj_mk];simp

lemma d_track (a : SmoothAt g (z, x)) (v : Ambient (Z×X)) :
    DifferentialTopology.ambientDeriv (track g) (z, x) v = (tangentProj z v.1, DifferentialTopology.ambientDeriv g (z, x) v) := by
 unfold track; simp only [ambientDerivProc]

lemma d_sum (a : SmoothAt g (z, x)) (v : Ambient (Z×X)) :
    DifferentialTopology.ambientDeriv g (z, x) v = DifferentialTopology.ambientDeriv (fun u => g (u, x)) z v.1 +
      DifferentialTopology.ambientDeriv (fun u => g (z, u)) x v.2 := by
 rw[d_left a, d_right a, ←map_add];simp

lemma track_injectiveDeriv (a : SmoothAt g (z, x)) :
    InjectiveDeriv (track g) (z, x) ↔ InjectiveDeriv (fun u => g (z, u)) x := by
 constructor
 · intro h v w d
   have m := h (0, v) (tangent_split.mpr ⟨zero_mem _, w⟩) (by
     rw[d_track a];exact Prod.ext (map_zero _) ((d_right a v).symm.trans d))
   exact congrArg Prod.snd m
 · intro h v q e
   obtain ⟨i, j⟩ := tangent_split.mp q
   rw[d_track a, tangent_eq.1 i] at e
   have o : v.1 = 0 := congrArg Prod.fst e
   refine Prod.ext o (h _ j ?_)
   rw[d_right a, ←o];exact congrArg Prod.snd e

lemma track_surjectiveDeriv (a : SmoothAt g (z, x)) :
    SurjectiveDeriv (track g) (z, x) ↔ SurjectiveDeriv (fun u => g (z, u)) x := by
 constructor
 · intro h v d
   obtain ⟨u, w⟩ := h (0, v) (tangent_split.mpr ⟨zero_mem _, d⟩)
   rw [d_track a] at w
   exact ⟨u.2,by rw [d_right a, ←a.deriv_tangentProj,tangentProj_mk]
                 have e : tangentProj z u.1 = 0 := congrArg Prod.fst w
                 simp only [←e]
                 rw [tangentProj_tangentProj]
                 simpa only [tangentProj_mk] using (a.deriv_tangentProj u).trans (congrArg Prod.snd w)⟩
 · intro h v d
   obtain ⟨i, j⟩ := tangent_split.mp d
   obtain ⟨w, e⟩ := h _ (sub_mem j (a.left.ambientDeriv_mem_tangent v.1))
   refine ⟨(v.1, w), ?_⟩
   rw [d_track a, d_sum a]
   exact Prod.ext (tangent_eq.1 i) (by simp [e])

lemma SmoothAt.d_right_smoothAt (a : SmoothAt g (z, x)) :
    SmoothAt (fun u : Z×X => DifferentialTopology.ambientDeriv (fun t => g (u.1, t)) u.2) (z, x) := by
 let A := ContinuousLinearMap.inr ℝ (Ambient Z) (Ambient X)
 apply SmoothAt.congr (f := fun u => (DifferentialTopology.ambientDeriv g u).comp A)
 · fun_prop
 filter_upwards [a.eventually] with u p
 cases u; apply ContinuousLinearMap.ext
 exact d_right p

lemma track_smoothAt : SmoothAt (track g) (z, x) ↔ SmoothAt g (z, x) :=
 ⟨fun a => a.compWith (SmoothAt.snd _), .track⟩

lemma ImmersionAt.track (a : ImmersionAt (fun u => g (z, u)) x) (b : SmoothAt g (z, x)) :
    ImmersionAt (track g) (z, x) :=
 ⟨b.track, (track_injectiveDeriv b).2 a.injectiveDeriv⟩

lemma RegularAt.track (a : DifferentialTopology.RegularAt (fun u => g (z, u)) x)
    (b : SmoothAt g (z, x)) :
    DifferentialTopology.RegularAt (track g) (z, x) :=
 ⟨a.toImmersionAt.track b, (track_surjectiveDeriv b).2 a.surjectiveDeriv⟩

lemma ImmersionAt.ofTrack (a : ImmersionAt (DifferentialTopology.track g) (z, x)) :
    ImmersionAt (fun u => g (z, u)) x :=
 ⟨(track_smoothAt.1 a.smoothAt).right, (track_injectiveDeriv (track_smoothAt.1 a.smoothAt)).1
     a.injectiveDeriv⟩

lemma RegularAt.ofTrack (a : DifferentialTopology.RegularAt (DifferentialTopology.track g) (z, x)) :
    DifferentialTopology.RegularAt (fun u => g (z, u)) x :=
 ⟨a.toImmersionAt.ofTrack, (track_surjectiveDeriv (track_smoothAt.1 a.smoothAt)).1
     a.surjectiveDeriv⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {I X Y : Type}
 [TopologicalSpace I] [SmoothRetract I] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]
   [SmoothRetract Y]

lemma smoothRetract_discreteRetract (I : Type)[TopologicalSpace I][DiscreteTopology I][Countable
      I] :
   Nonempty (SmoothRetract I) := by
 obtain ⟨f, h⟩ := Countable.exists_injective_nat I
 let q {a : Nonempty I} : ℝ→I := fun x => invFun f ⌊x+1/2⌋₊
 have j (i : I)(a : Nonempty I) : ∀ᶠt in 𝓝 (f i : ℝ), @q a t = i := by
   filter_upwards[Ioo_mem_nhds (by linarith : (f i : ℝ)-1/2 < f i)
       (by linarith : (f i : ℝ) < f i+1/2)]
      with t m
   rcases m with ⟨m, n⟩
   have e:⌊t+1/2⌋₊=f i := (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by linarith⟩
   unfold q; rw[e, Function.leftInverse_invFun h]
 refine ⟨{Ambient := ℝ, embed := fun i => f i, retract := @q,
          retract_embed := fun i => (j i ⟨i⟩).self_of_nhds, isEmbedding := ?_, smooth_retraction := ?_}⟩
 · exact Nat.isClosedEmbedding_coe_real.isEmbedding.comp
       (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology h
          (fun _ _ => isOpen_discrete _)).isEmbedding
 · intro i;apply smoothAt_euclidean_iff.mp
   exact (SmoothAt.away _ (f i : ℝ)).congr ((j i ⟨i⟩).mono fun _ d => congrArg
       (fun k => (f k : ℝ)) d)

variable [DiscreteTopology I]

lemma smoothInverseAt_mk (i : I) (x : X) : SmoothInverseAt (fun x => (i, x)) Prod.snd x := by
 refine ⟨⟨(SmoothAt.away ..).mk (SmoothAt.id _), SmoothAt.snd _,
       Filter.Eventually.of_forall fun _ => rfl⟩, ?_⟩
 exact (continuousAt_fst.eventually (show ∀ᶠj in 𝓝 i, j = i by simp)).mono fun _ e => Prod.ext
   e.symm rfl

lemma hasDimension_discreteRetract : HasDimension I 0 := by
 intro i
 have k := (smoothInverseAt_mk i (0 : ℝ)).regularAt.dim_eq
 simp [localDim_split] at k;omega

@[implicit_reducible] def discreteRetract (I : Type)[TopologicalSpace I][DiscreteTopology
      I][Countable I] :
    SmoothRetract I :=
   Classical.choice (smoothRetract_discreteRetract I)

lemma discreteRetract_immersionAt {g : I×X→Y} {i : I} {x : X} :
    ImmersionAt g (i, x) ↔ ImmersionAt (fun u => g (i, u)) x := by
 constructor
 · exact (smoothInverseAt_mk i x).regularAt.toImmersionAt.compWith
 intro a
 exact ((smoothInverseAt_mk i x).flip.regularAt.toImmersionAt.compWith a).congr
    ((smoothInverseAt_mk i x).right.mono fun _ e => congrArg g e.symm)

end

end OAI.Geometry.DifferentialTopology

/-! The open set of isomorphisms. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def invertibles (E F : Type) [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup
      F][NormedSpace ℝ F] :
    Set (E→L[ℝ] F):={f|f.IsInvertible}

variable {M : E→L[ℝ] F}

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
@[simp] lemma mem_invertibles : M ∈ invertibles E F ↔ M.IsInvertible := .rfl

omit [FiniteDimensional ℝ F] in
lemma invertible_of_bijective (i : Bijective M) : M.IsInvertible :=
  ⟨(LinearEquiv.ofBijective _ i).toContinuousLinearEquiv, rfl⟩

lemma RegularAt.of_invertible {f : E→F} {x : E} (s : SmoothAt f x)
    (i : (DifferentialTopology.ambientDeriv f x).IsInvertible) :
    DifferentialTopology.RegularAt f x :=
 ⟨⟨s, InjectiveDeriv.iff_injective.2 i.injective⟩, SurjectiveDeriv.iff_surjective.2 i.surjective⟩

lemma RegularAt.invertible {f : E→F} {x : E} (a : DifferentialTopology.RegularAt f x) :
    (DifferentialTopology.ambientDeriv f x).IsInvertible :=
 invertible_of_bijective ⟨InjectiveDeriv.iff_injective.1 a.injectiveDeriv,
     SurjectiveDeriv.iff_surjective.1 a.surjectiveDeriv⟩

variable {L : E→L[ℝ] E}

lemma invertible_inj (h : Injective L) : L.IsInvertible :=
 invertible_of_bijective ⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h⟩

lemma invertible_surj (h : Surjective L) : L.IsInvertible :=
 invertible_inj ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr h)

lemma invertible_unit : L.IsInvertible ↔ IsUnit L :=
 ContinuousLinearMap.isUnit_iff_bijective.trans ⟨invertible_of_bijective,
     fun h => h.bijective⟩ |>.symm

lemma invertible_det : L.IsInvertible ↔ L.det ≠ 0 := by
 rw [invertible_unit, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
   LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

omit [FiniteDimensional ℝ E] in
lemma invertible_one (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E] :
    (1 : E→L[ℝ] E).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

lemma isOpen_invertible_endomorphisms : IsOpen (invertibles E E) :=
 show IsOpen {l:E→L[ℝ] E | l.IsInvertible} from by
   simp_rw [invertible_det]; exact isOpen_ne.preimage ContinuousLinearMap.continuous_det

omit [FiniteDimensional ℝ E] in
lemma invertibles_open : IsOpen (invertibles E F) := by
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨m, rfl⟩
 have t : Continuous (fun a:E→L[ℝ] F=>a ∘L m.symm.toContinuousLinearMap):=by fun_prop
 filter_upwards [t.continuousAt (x := m.toContinuousLinearMap)
     (isOpen_invertible_endomorphisms.mem_nhds
     (show (_ ∘L _) ∈ invertibles F F from ContinuousLinearMap.isInvertible_equiv.comp
       ContinuousLinearMap.isInvertible_equiv))]
 intro _ h
 exact ContinuousLinearMap.isInvertible_comp_equiv.mp h

lemma smoothAt_inv_invertible (h : M.IsInvertible) :
   SmoothAt (fun a : E→L[ℝ] F => a.inverse) M :=
 smoothAt_euclidean_iff.2 <| Eventually.mono (invertibles_open.mem_nhds h) fun _ t=> (mem_invertibles.mp t).contDiffAt_map_inverse

end

end OAI.Geometry.DifferentialTopology
