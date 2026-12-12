import OAI.Geometry.Manifold.LocalDiffeomorphism

/-!
Represent a space by an embedding in a finite-dimensional normed space and a smooth neighborhood
retraction. Ambient derivatives of maps between such spaces satisfy the chain rule.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

class SmoothRetract (X : Type) [TopologicalSpace X] where
 Ambient : Type
 [normedAddCommGroup : NormedAddCommGroup Ambient]
 [normedSpace : NormedSpace ℝ Ambient]
 [finiteDimensional : FiniteDimensional ℝ Ambient]
 embed : X→Ambient
 retract [h : Nonempty X] : Ambient→X
 retract_embed (x:X) : retract (h:=⟨x⟩) (embed x) = x
 isEmbedding : IsEmbedding embed
 smooth_retraction (x:X) : SmoothNear (embed ∘ retract (h:=⟨x⟩)) (embed x)

attribute [reducible] SmoothRetract.Ambient
attribute [implicit_reducible] SmoothRetract.normedAddCommGroup SmoothRetract.normedSpace
attribute [instance] SmoothRetract.normedAddCommGroup SmoothRetract.normedSpace SmoothRetract.finiteDimensional
attribute [simp] SmoothRetract.retract_embed
export SmoothRetract (Ambient embed retract)

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x:X}{f f':X→Y}{g:Y→Z}

@[reducible] instance euclideanRetract (E:Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : SmoothRetract E where
 Ambient:=E
 embed:=id
 retract:=id
 retract_embed _:=rfl
 isEmbedding := IsEmbedding.id
 smooth_retraction _:= SmoothNear.of_contDiff contDiff_id

@[reducible] instance prodRetract : SmoothRetract (X×Y) where
 Ambient:= Ambient X × Ambient Y
 embed:=Prod.map embed embed
 retract := by
    intro h
    have : Nonempty X:= h.map Prod.fst
    have : Nonempty Y:= h.map Prod.snd
    exact Prod.map retract retract
 retract_embed v:= Prod.ext (SmoothRetract.retract_embed v.1) (SmoothRetract.retract_embed v.2)
 isEmbedding:= SmoothRetract.isEmbedding.prodMap SmoothRetract.isEmbedding
 smooth_retraction v:=by
    let u:=(continuous_fst (X:=Ambient X) (Y:=Ambient Y)).continuousAt (x:=(embed v.1,embed v.2))
    let w:=(continuous_snd (X:=Ambient X) (Y:=Ambient Y)).continuousAt (x:=(embed v.1,embed v.2))

    filter_upwards [u.eventually (SmoothRetract.smooth_retraction v.1), w.eventually (SmoothRetract.smooth_retraction v.2)] with t h p
    exact (h.comp (f:=Prod.fst) t contDiffAt_fst).prodMk (p.comp (f:=Prod.snd) t contDiffAt_snd)

lemma eventually_continuousAt_retract [Nonempty X] (x:X) :
    ∀ᶠ u in 𝓝 (embed x),ContinuousAt (retract (X:=X)) u :=
 (SmoothRetract.smooth_retraction x).eventually_smoothNear.mono fun _ p=> SmoothRetract.isEmbedding.tendsto_nhds_iff.mpr p.continuousAt

lemma tendsto_retract [Nonempty X] (x:X) : Tendsto (retract (X:=X)) (𝓝 (embed x)) (𝓝 x):= by
 conv => rhs; rw [←SmoothRetract.retract_embed x]
 exact (eventually_continuousAt_retract x).self_of_nhds

lemma continuous_embed (X : Type) [TopologicalSpace X] [SmoothRetract X] : Continuous (embed (X:=X)) := SmoothRetract.isEmbedding.continuous

scoped instance (priority:=low) : MetrizableSpace X :=
 SmoothRetract.isEmbedding.metrizableSpace
scoped instance (priority:=low) : SecondCountableTopology X :=
 SmoothRetract.isEmbedding.secondCountableTopology
scoped instance (priority:=low) : LocallyCompactSpace X where
 local_compact_nhds x n h:= by
    have : Nonempty X:=⟨x⟩
    obtain ⟨s,q,p,k⟩:= LocallyCompactSpace.local_compact_nhds (embed x) _
     ((tendsto_retract x).eventually (p:=fun v=>v∈n) h |>.and (eventually_continuousAt_retract x))
    refine ⟨retract '' s,?_,?_, k.image_of_continuousOn (fun v d=> (p d).2.continuousWithinAt)⟩
    · filter_upwards [(continuous_embed X).continuousAt q] with y i
      exact ⟨embed y, i,SmoothRetract.retract_embed y⟩
    · rintro _ ⟨v,d,rfl⟩;exact (p d).1

open Classical in

/-- Extend the map by retracting its source and embedding its target. -/
def ambientMap (f:X→Y)(u:Ambient X) : Ambient Y :=
 if q : Nonempty X then embed (f (retract (h:=q) u)) else 0
lemma ambientMap_eq [Nonempty X] (f:X→Y) : ambientMap f=embed∘f∘retract:= funext fun _=> dite_eq_left ‹_›
lemma ambientMap_apply [Nonempty X] (f:X→Y) (u:Ambient X) :
    ambientMap f u=embed (f (retract u)):= dite_eq_left ‹_›
@[simp] lemma ambientMap_embed (f:X→Y)(x:X) : ambientMap f (embed x)=embed (f x):= by
 have := (show Nonempty X from ⟨x⟩); rw [ambientMap_apply, SmoothRetract.retract_embed]
lemma ambientMap_comp [Nonempty X] (f:X→Y)(g:Y→Z): ambientMap (g ∘ f)=ambientMap g ∘ ambientMap f:= by
 have :Nonempty Y:=Nonempty.map f ‹_›
 funext u; unfold comp; rw [ambientMap_apply f, ambientMap_embed]; exact ambientMap_apply (Y:=Z) _ _

/-- Smooth near this point. -/
@[fun_prop] def SmoothAt (f:X→Y)(x:X):Prop:= SmoothNear (ambientMap f) (embed x)
lemma ambientMap_euclidean (f:E→F) : ambientMap f = f := ambientMap_eq f
lemma smoothAt_euclidean_iff {x:E}{f:E→F} : SmoothAt f x ↔ SmoothNear f x:=by unfold SmoothAt; rw [ambientMap_euclidean];rfl

namespace SmoothAt
lemma smooth_ambientMap (a:SmoothAt f x) : SmoothNear (ambientMap f) (SmoothRetract.embed x):= a
lemma cont (a:SmoothAt f x) : ContinuousAt f x := by
 apply SmoothRetract.isEmbedding.tendsto_nhds_iff.mpr
 have e : ambientMap f ∘ SmoothRetract.embed=SmoothRetract.embed∘f:=funext fun y=>ambientMap_embed f y
 have d:= a.smooth_ambientMap.continuousAt.comp ((continuous_embed X).continuousAt (x:=x))
 rw [e] at d; exact d
lemma eventually (a:SmoothAt f x) : ∀ᶠ u in 𝓝 x,SmoothAt f u:= ((continuous_embed X).continuousAt.tendsto).eventually a.smooth_ambientMap.eventually_smoothNear

lemma congr (a:SmoothAt f x)(e : f' =ᶠ[𝓝 x] f) : SmoothAt f' x := by
 have : Nonempty X:=⟨x⟩
 refine a.smooth_ambientMap.congr ?_
 filter_upwards [(tendsto_retract x).eventually e] with u h
 rw [ambientMap_apply,ambientMap_apply,h]

@[fun_prop] lemma id (x:X) : SmoothAt id x := by
 have :Nonempty X:=⟨x⟩; unfold SmoothAt; rw [ambientMap_eq]; exact SmoothRetract.smooth_retraction x
@[fun_prop] lemma away (x:X) (y:Y) : SmoothAt (fun _:X=> y) x:= by
 have :Nonempty X:=⟨x⟩; unfold SmoothAt; rw [ambientMap_eq]; exact SmoothNear.of_contDiff (by unfold Function.comp;exact contDiff_const)
@[fun_prop] lemma compWith (a:SmoothAt f x)(b:SmoothAt g (f x)): SmoothAt (g ∘f) x:=by
 have : Nonempty X:=⟨x⟩
 unfold SmoothAt; rw [ambientMap_comp]; apply a.smooth_ambientMap.comp; rw [ambientMap_embed]; exact b
lemma comp (b:SmoothAt g (f x))(a:SmoothAt f x) : SmoothAt (fun x=>g (f x)) x:=a.compWith b

@[fun_prop] lemma mk {g:X→Z} (a:SmoothAt f x) (b:SmoothAt g x) : SmoothAt (fun x=>(f x,g x)) x:= by
 have :Nonempty X:=⟨x⟩; unfold SmoothAt at *; rw [ambientMap_eq] at *
 filter_upwards [a,b] with _ u v; exact u.prodMk v
@[fun_prop] lemma fst (q:X×Y) : SmoothAt Prod.fst q := by
 have :Nonempty X:=⟨q.1⟩; have :Nonempty Y:=⟨q.2⟩; unfold SmoothAt;rw [ambientMap_eq]
 filter_upwards [(continuous_fst.continuousAt (x:=SmoothRetract.embed q)).eventually (SmoothRetract.smooth_retraction q.1)] with y u
 exact u.comp y contDiffAt_fst
@[fun_prop] lemma snd (q:X×Y) : SmoothAt Prod.snd q := by
 have :Nonempty X:=⟨q.1⟩; have :Nonempty Y:=⟨q.2⟩; unfold SmoothAt;rw [ambientMap_eq]
 filter_upwards [(continuous_snd.continuousAt (x:=SmoothRetract.embed q)).eventually (SmoothRetract.smooth_retraction q.2)] with y u
 exact u.comp y contDiffAt_snd
lemma split {h:W→Z}{w:W}(a:SmoothAt f x)(b:SmoothAt h w) :
    SmoothAt (Prod.map f h) (x,w):=(a.comp (fst (x,w))).mk (b.comp (snd _))
@[fun_prop] lemma embed (x:X) : SmoothAt SmoothRetract.embed x := by
 have := show Nonempty X from ⟨x⟩; unfold SmoothAt; rw [ambientMap_eq]; exact SmoothRetract.smooth_retraction x

lemma of_embed_comp (a:SmoothAt (SmoothRetract.embed∘f) x) : SmoothAt f x:=by
 have :Nonempty X:=⟨x⟩; unfold SmoothAt at *; rw [ambientMap_eq] at *; exact a
lemma retract [Nonempty X] (x:X) : SmoothAt SmoothRetract.retract (SmoothRetract.embed x):= of_embed_comp (smoothAt_euclidean_iff.2 (SmoothRetract.smooth_retraction x))
lemma of_contDiff {f:E→F}{x:E} (a:ContDiff ℝ ∞ f) : SmoothAt f x:=smoothAt_euclidean_iff.2 (SmoothNear.of_contDiff a)
lemma contDiffAt {f:E→F}{x:E} (a:SmoothAt f x): ContDiffAt ℝ ∞ f x:=(smoothAt_euclidean_iff.1 a).contDiffAt
lemma of_contDiffOn {f:E→F}{x:E}{K:Set E} (a:ContDiffOn ℝ ∞ f K)(k: K∈𝓝 x) : SmoothAt f x:=
 smoothAt_euclidean_iff.2 (SmoothNear.of_contDiffOn a k)

end SmoothAt

end

end OAI.Geometry.DifferentialTopology

/-! The ambient derivative and its restriction to tangent spaces. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section
section

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x:X}{f:X→Y}{g:Y→Z}

def ambientDeriv (f:X→Y)(x:X): Ambient X →L[ℝ] Ambient Y := fderiv ℝ (ambientMap f) (embed x)
/-- Tangent projection. -/
def tangentProj (x:X) := ambientDeriv id x

lemma SmoothAt.hasFDerivAt_ambientMap (a:SmoothAt f x) :
    HasFDerivAt (ambientMap f) (ambientDeriv f x) (SmoothRetract.embed x):=
 (a.smooth_ambientMap.contDiffAt.differentiableAt (by simp)).hasFDerivAt
lemma ambientDeriv_low (f:E→F)(x:E) : ambientDeriv f x = fderiv ℝ f x:=by rw [ambientDeriv,ambientMap_euclidean]; rfl
lemma ambientDeriv_comp (a:SmoothAt f x)(b:SmoothAt g (f x)): ambientDeriv (g ∘ f) x= (ambientDeriv g (f x)).comp (ambientDeriv f x):=by
 have :Nonempty X:=⟨x⟩
 rw [ambientDeriv,ambientMap_comp]
 exact ((show HasFDerivAt (ambientMap g) _ (ambientMap f (embed x)) by rw [ambientMap_embed];exact b.hasFDerivAt_ambientMap).comp (embed x) a.hasFDerivAt_ambientMap).fderiv
lemma d_comp (a:SmoothAt f x)(b:SmoothAt g (f x)) (w:Ambient X) :
    ambientDeriv (g ∘ f) x w= ambientDeriv g (f x) (ambientDeriv f x w):=by rw [ambientDeriv_comp a b];rfl
lemma deriv_comp_apply (a:SmoothAt f x)(b:SmoothAt g (f x))(w:Ambient X) :
    ambientDeriv (fun z=>g (f z)) x w = ambientDeriv g (f x) (ambientDeriv f x w):= d_comp a b w

lemma d_id (x:X)(v:Ambient X) : ambientDeriv id x v=tangentProj x v:=rfl
lemma tangentProj_euclidean (x:E) : tangentProj x=ContinuousLinearMap.id ℝ E:=by
 rw [tangentProj,ambientDeriv_low];exact (hasFDerivAt_id ..).fderiv
lemma tangentProj_euclidean_apply (x:E) (v:E): tangentProj x v=v:=by rw [tangentProj_euclidean];rfl

lemma SmoothAt.deriv_tangentProj (a:SmoothAt f x)(v:Ambient X) :
    ambientDeriv f x (tangentProj x v)=ambientDeriv f x v:=(d_comp (SmoothAt.id x) a v).symm
lemma SmoothAt.tangentProj_deriv (a:SmoothAt f x)(v:Ambient X):
    tangentProj (f x) (ambientDeriv f x v)=ambientDeriv f x v:=(d_comp a (SmoothAt.id (f x)) v).symm
@[simp] lemma tangentProj_tangentProj (x:X) (v:Ambient X):
    tangentProj x (tangentProj x v)=tangentProj x v:=(SmoothAt.id x).deriv_tangentProj v

lemma ambientDeriv_congr {h:X→Y} (a : h =ᶠ[𝓝 x] f) : ambientDeriv h x=ambientDeriv f x:=by
 have :Nonempty X:=⟨x⟩
 apply EventuallyEq.fderiv_eq
 filter_upwards [(tendsto_retract x).eventually a] with u p; rw [ambientMap_apply,ambientMap_apply,p]

@[fun_prop] lemma SmoothAt.ambientDeriv (a:SmoothAt f x) : SmoothAt (ambientDeriv f) x:=by
 have p:SmoothNear (fderiv ℝ (ambientMap f)) (SmoothRetract.embed x):=by
   filter_upwards [a.smooth_ambientMap] with _ h;exact h.fderiv_right (by simp)
 exact (SmoothAt.embed x).compWith (smoothAt_euclidean_iff.mpr p)

lemma ambientDeriv_mk {g:X→Z} (a:SmoothAt f x) (b:SmoothAt g x) : ambientDeriv (fun x=>(f x,g x)) x=(ambientDeriv f x).prod (ambientDeriv g x):= by
 have :Nonempty X:=⟨x⟩; have e: (ambientMap (fun x=>(f x,g x)))=(fun x=>(ambientMap f x,ambientMap g x)):=by rw [ambientMap_eq (fun x=>(f x,g x)), ambientMap_eq f,ambientMap_eq g]; rfl
 rw[ambientDeriv,e,(a.hasFDerivAt_ambientMap.prodMk b.hasFDerivAt_ambientMap).fderiv]

lemma ambientDeriv_split {h:W→Z}(a:SmoothAt f x){w:W}(b:SmoothAt h w):
    ambientDeriv (Prod.map f h) (x,w) = (ambientDeriv f x).prodMap (ambientDeriv h w):=by
 have :Nonempty X:=⟨x⟩; have :Nonempty W:=⟨w⟩
 have e:ambientMap (Prod.map f h)= Prod.map (ambientMap f) (ambientMap h):=by
   rw[ambientMap_eq (Prod.map f h),ambientMap_eq f,ambientMap_eq h]; rfl
 rw [ambientDeriv,e]; exact (a.hasFDerivAt_ambientMap.prodMap (embed x,embed w) b.hasFDerivAt_ambientMap).fderiv

lemma tangentProj_split {y:Y}: tangentProj (x,y) = (tangentProj x).prodMap (tangentProj y):=
 ambientDeriv_split (SmoothAt.id x) (SmoothAt.id y)

lemma d_mk {g:X→Z} (a:SmoothAt f x) (b:SmoothAt g x)(v:Ambient X) :
    ambientDeriv (fun u=>(f u,g u)) x v=(ambientDeriv f x v,ambientDeriv g x v):=by rw [ambientDeriv_mk a b];rfl
lemma tangentProj_fst (u:X×Y)(v:Ambient (X×Y)) : (tangentProj u v).1=tangentProj u.1 v.1:=by cases u;rw[tangentProj_split];rfl
lemma tangentProj_snd (u:X×Y)(v:Ambient (X×Y)) : (tangentProj u v).2=tangentProj u.2 v.2:=by cases u;rw[tangentProj_split];rfl
lemma tangentProj_mk (u:X×Y)(v:Ambient (X×Y)) : tangentProj u v=(tangentProj u.1 v.1, tangentProj u.2 v.2):=Prod.ext (tangentProj_fst ..) (tangentProj_snd ..)

/-- Projections out of a pair-valued map. -/
lemma deriv_fst_comp {h:X→Y×Z}(a:SmoothAt h x)(v:Ambient X) :
    ambientDeriv (fun z=>(h z).1) x v=(ambientDeriv h x v).1:=
 congrArg Prod.fst (d_mk (a.compWith (SmoothAt.fst _)) (a.compWith (SmoothAt.snd _)) v).symm
lemma deriv_snd_comp {h:X→Y×Z}(a:SmoothAt h x)(v:Ambient X) :
    ambientDeriv (fun z=>(h z).2) x v=(ambientDeriv h x v).2:=
 congrArg Prod.snd (d_mk (a.compWith (SmoothAt.fst _)) (a.compWith (SmoothAt.snd _)) v).symm

lemma d_fst (u:X×Y)(v:Ambient (X×Y)) :
    ambientDeriv Prod.fst u v=tangentProj u.1 v.1:=(deriv_fst_comp (SmoothAt.id u) v).trans (tangentProj_fst ..)
lemma d_snd (u:X×Y)(v:Ambient (X×Y)) :
    ambientDeriv Prod.snd u v=tangentProj u.2 v.2:=(deriv_snd_comp (SmoothAt.id u) v).trans (tangentProj_snd ..)

lemma ambientDeriv_const (x:X)(y:Y) : ambientDeriv (fun _:X=> y) x=0:=by
 have :Nonempty X:=⟨x⟩;rw [ambientDeriv,ambientMap_eq];exact (hasFDerivAt_const (𝕜:=ℝ) (embed y) (embed x)).fderiv
lemma d_const (x:X)(y:Y)(v:Ambient X) : ambientDeriv (fun _:X=>y) x v=0:=by rw [ambientDeriv_const];rfl

lemma deriv_embed_apply (f:X→Y) (x:X) :
    ambientDeriv (fun u=>embed (f u)) x=ambientDeriv f x:=by
 have :Nonempty X:=⟨x⟩;rw [ambientDeriv,ambientDeriv,ambientMap_eq,ambientMap_eq];rfl
lemma d_embed (x:X)(v:Ambient X) : ambientDeriv (embed (X:=X)) x v=tangentProj x v:=congrArg (fun k: Ambient X→L[ℝ] Ambient X=>k v) (deriv_embed_apply id x)
lemma d_retract [Nonempty X] (x:X)(v:Ambient X) :
    ambientDeriv retract (embed x) v=tangentProj x v:=by
 rw [←deriv_embed_apply (retract (X:=X)) (embed x),tangentProj,ambientDeriv_low,ambientDeriv,ambientMap_eq];rfl

end

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X E F G : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

variable {x:X}{f:X→E}

@[fun_prop] lemma SmoothAt.add {p:X→E}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z=>p z + q z) x:=by
 apply (a.mk b).compWith (g:=fun v=>v.1 + v.2)
 apply SmoothAt.of_contDiff; fun_prop
lemma d_add {p:X→E}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    ambientDeriv (fun z=>p z + q z) x v=ambientDeriv p x v + ambientDeriv q x v:=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=>p z + q z)=(fun z=>ambientMap p z + ambientMap q z):=by rw [ambientMap_eq, ambientMap_eq p, ambientMap_eq q]; rfl
 rw [ambientDeriv,e]; have h:=(a.hasFDerivAt_ambientMap.fun_add b.hasFDerivAt_ambientMap).fderiv

 rw [h]; rfl

@[fun_prop] lemma SmoothAt.sub {p:X→E}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z=>p z - q z) x:=by
 apply (a.mk b).compWith (g:=fun v=>v.1 - v.2)
 apply SmoothAt.of_contDiff; fun_prop
lemma d_sub {p:X→E}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    ambientDeriv (fun z=>p z - q z) x v=ambientDeriv p x v - ambientDeriv q x v:=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=>p z - q z)=(fun z=>ambientMap p z - ambientMap q z):=by rw [ambientMap_eq, ambientMap_eq p, ambientMap_eq q]; rfl
 rw [ambientDeriv,e]; have h:=(a.hasFDerivAt_ambientMap.fun_sub b.hasFDerivAt_ambientMap).fderiv

 rw [h]; rfl

@[fun_prop] lemma SmoothAt.smul {p:X→ℝ}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z=>p z • q z) x:=by
 apply (a.mk b).compWith (g:=fun v=>v.1 • v.2)
 apply SmoothAt.of_contDiff; fun_prop
lemma d_smul {p:X→ℝ}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    ambientDeriv (fun z=>p z • q z) x v=p x • ambientDeriv q x v + ambientDeriv p x v • q x:=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=>p z • q z)=(fun z=>ambientMap p z • ambientMap q z):=by rw [ambientMap_eq, ambientMap_eq p, ambientMap_eq q]; rfl
 rw [ambientDeriv,e]; have h:=(a.hasFDerivAt_ambientMap.fun_smul b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed,ambientMap_embed] at h
 rw [h]; rfl

@[fun_prop] lemma SmoothAt.clm {p:X→E→L[ℝ] F}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z=>(p z) (q z)) x:=by
 apply (a.mk b).compWith (g:=fun v=>(v.1) (v.2))
 apply SmoothAt.of_contDiff; fun_prop
lemma d_clm {p:X→E→L[ℝ] F}{q:X→E}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    ambientDeriv (fun z=>(p z) (q z)) x v=(p x) (ambientDeriv q x v) + (ambientDeriv p x v) (q x):=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=>(p z) (q z))=(fun z=>(ambientMap p z) (ambientMap q z)):=by rw [ambientMap_eq, ambientMap_eq p, ambientMap_eq q]; rfl
 rw [ambientDeriv,e]; have h:=(a.hasFDerivAt_ambientMap.clm_apply b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed,ambientMap_embed] at h
 rw [h]; rfl

@[fun_prop] lemma SmoothAt.clm_comp {p:X→F→L[ℝ] G}{q:X→E→L[ℝ] F}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z=>(p z).comp (q z)) x:=by
 apply (a.mk b).compWith (g:=fun v=>(v.1).comp (v.2))
 apply SmoothAt.of_contDiff; fun_prop
lemma d_clm_comp {p:X→F→L[ℝ] G}{q:X→E→L[ℝ] F}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    ambientDeriv (fun z=>(p z).comp (q z)) x v=(p x).comp (ambientDeriv q x v)+(ambientDeriv p x v).comp (q x):=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=>(p z).comp (q z))=(fun z=>(ambientMap p z).comp (ambientMap q z)):=by rw [ambientMap_eq, ambientMap_eq p, ambientMap_eq q]; rfl
 rw [ambientDeriv,e]; have h:=(a.hasFDerivAt_ambientMap.clm_comp b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed,ambientMap_embed] at h
 rw [h]; rfl
variable {A:Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

@[fun_prop] lemma SmoothAt.mul {p:X→A}{q:X→A}(a:SmoothAt p x)(b:SmoothAt q x) :
    SmoothAt (fun z=>p z * q z) x:=by
 apply (a.mk b).compWith (g:=fun v=>v.1 * v.2)
 apply SmoothAt.of_contDiff; fun_prop
lemma d_mul {p:X→A}{q:X→A}(a:SmoothAt p x)(b:SmoothAt q x)(v:Ambient X) :
    ambientDeriv (fun z=>p z * q z) x v=p x * ambientDeriv q x v + q x * ambientDeriv p x v:=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=>p z * q z)=(fun z=>ambientMap p z * ambientMap q z):=by rw [ambientMap_eq, ambientMap_eq p, ambientMap_eq q]; rfl
 rw [ambientDeriv,e]; have h:=(a.hasFDerivAt_ambientMap.fun_mul b.hasFDerivAt_ambientMap).fderiv
 rw[ambientMap_embed,ambientMap_embed] at h
 rw [h]; rfl

@[fun_prop] lemma SmoothAt.neg (a:SmoothAt f x) : SmoothAt (fun z=> -f z) x:=
 a.compWith (g:=fun z=> -z) (SmoothAt.of_contDiff (by fun_prop))
lemma d_neg (a:SmoothAt f x)(v:Ambient X) :
    ambientDeriv (fun z=> -f z) x v= -ambientDeriv f x v:=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun z=> -f z)=(fun z=> -ambientMap f z):=by rw[ambientMap_eq,ambientMap_eq];rfl
 rw [ambientDeriv,e,a.hasFDerivAt_ambientMap.fun_neg.fderiv];rfl

@[fun_prop] lemma SmoothAt.lin (M:E →L[ℝ] F) (u:E) : SmoothAt M u:=SmoothAt.of_contDiff M.contDiff
lemma ambientDeriv_lin (M:E →L[ℝ] F) (u:E) : ambientDeriv M u=M:=by rw [ambientDeriv_low];exact M.hasFDerivAt.fderiv
lemma d_lin (M:E →L[ℝ] F)(u v:E) : ambientDeriv M u v=M v:=by rw [ambientDeriv_lin];try rfl

@[fun_prop] lemma SmoothAt.invertible (M:E ≃L[ℝ] F) (u:E) : SmoothAt M u:=SmoothAt.of_contDiff M.contDiff
lemma ambientDeriv_invertible (M:E ≃L[ℝ] F) (u:E) : ambientDeriv M u=↑M:=by rw [ambientDeriv_low];exact M.hasFDerivAt.fderiv
lemma d_invertible (M:E ≃L[ℝ] F)(u v:E) : ambientDeriv M u v=M v:=by rw [ambientDeriv_invertible];try rfl

open Lean Meta Mathlib.Meta.FunProp
private meta def derivativeOf? : Name → Option Name
 | ``SmoothAt.id => some ``d_id
 | ``SmoothAt.away => some ``d_const
 | ``SmoothAt.compWith => some ``deriv_comp_apply
 | ``SmoothAt.mk => some ``d_mk
 | ``SmoothAt.fst => some ``d_fst
 | ``SmoothAt.snd => some ``d_snd
 | ``SmoothAt.embed => some ``d_embed
 | ``SmoothAt.add => some ``d_add
 | ``SmoothAt.sub => some ``d_sub
 | ``SmoothAt.smul => some ``d_smul
 | ``SmoothAt.clm => some ``d_clm
 | ``SmoothAt.clm_comp => some ``d_clm_comp
 | ``SmoothAt.mul => some ``d_mul
 | ``SmoothAt.neg => some ``d_neg
 | ``SmoothAt.lin => some ``d_lin
 | ``SmoothAt.invertible => some ``d_invertible
 | _ => none

simproc_decl ambientDerivProc (_) := fun e => withConfig (fun _=> {}) do
  -- Applying the derivative to a vector.
  unless e.isAppOfArity ``DFunLike.coe 6 do return .continue
  let p := e.getArg! 4
  unless p.isAppOfArity ``ambientDeriv 8 do return .continue
  if e.hasExprMVar then return .continue
  if (p.getArg! 6).isFVar then return .continue
  withNewMCtxDepth do

    let env ← getEnv
    let s := {
      morTheorems        := morTheoremsExt.getState env
      transitionTheorems := transitionTheoremsExt.getState env }
    let ctx : Mathlib.Meta.FunProp.Context :=
        { config := {}
          disch := fun e => do tacticToDischarge (← `(tactic| assumption)) e
          constToUnfold := .ofArray defaultNamesToUnfold _}
    let (r?, _) ← funProp (Lean.mkAppN (mkConst ``SmoothAt) p.getAppArgs) ctx |>.run s

    let some r := r? | return .continue
    let f := r.proof.headBeta.consumeMData
    let some c := f.getAppFn.constName? | return .continue
    let n := (derivativeOf? c).getD (c ++ `ambientDerivRule)
    if !(env.contains n) then return .continue
    -- Each derivative theorem takes the same arguments plus the direction.
    let cert := Lean.mkAppN (mkConst n) (f.getAppArgs.push (e.getArg! 5))
    let some (_, lhs, rhs) := (← inferType cert).eq? | return .continue
    unless ← isDefEq lhs e do return .continue

    return .visit {expr:=rhs, proof? := some cert}

end

end OAI.Geometry.DifferentialTopology

/-! Smoothing norm and scalar operations. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped InnerProductSpace
variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {x:X} {g:X→E}

section Inv
variable {A:Type} [NormedField A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {t:X→A}

@[fun_prop] lemma SmoothAt.inv {z:A} (p:z≠0) :
    SmoothAt (fun v:A=>v⁻¹) z:=by
 apply smoothAt_euclidean_iff.mpr
 filter_upwards [eventually_ne_nhds p] with u q
 exact contDiffAt_inv ℝ q
lemma SmoothAt.inv.ambientDerivRule {z:A}(p:z≠0) (w:A) :
    DifferentialTopology.ambientDeriv (fun v:A=>v⁻¹) z w= -(w/(z^2)):=by
 rw [ambientDeriv_low,hasFDerivAt_inv' p |>.fderiv]
 simp only [neg_apply,ContinuousLinearMap.mulLeftRight_apply]
 rw [div_eq_mul_inv, ←inv_pow]
 ring

lemma SmoothAt.recip (a:SmoothAt t x)(p:t x≠0) : SmoothAt (fun y=> (t y)⁻¹) x := a.compWith (.inv p)

@[fun_prop] lemma SmoothAt.div {s:X→A} (a:SmoothAt s x) (b:SmoothAt t x)(p:t x≠0) :
    SmoothAt (fun y=>s y / t y) x := by
 simp_rw [div_eq_mul_inv]; exact a.mul (b.recip p)
lemma SmoothAt.div.ambientDerivRule {s:X→A} (a:SmoothAt s x) (b:SmoothAt t x)(p:t x≠0) (w:Ambient X) :
    DifferentialTopology.ambientDeriv (fun y=>s y/t y) x w=DifferentialTopology.ambientDeriv s x w/t x - s x * (DifferentialTopology.ambientDeriv t x w/(t x)^2):=by
 simp only [div_eq_mul_inv]
 simp [ambientDerivProc,div_eq_mul_inv,sub_eq_add_neg]
 ring
end Inv

section Pow
variable {A:Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {t:X→A}

@[fun_prop] lemma SmoothAt.pow (a:SmoothAt t x) (n:ℕ) :
    SmoothAt (fun y=>t y ^ n) x:= a.compWith (.of_contDiff (by fun_prop) (f:=fun y=>y^n))

end Pow

lemma SmoothAt.inner.ambientDerivRule {f:X→E} (a:SmoothAt f x)(b:SmoothAt g x) (w:Ambient X) :
    DifferentialTopology.ambientDeriv (fun y=>⟪f y,g y⟫_ℝ) x w=⟪f x,DifferentialTopology.ambientDeriv g x w⟫_ℝ+⟪DifferentialTopology.ambientDeriv f x w,g x⟫_ℝ:=by
 have : Nonempty X:=⟨x⟩
 have e:ambientMap (fun y=>⟪f y,g y⟫_ℝ)=(fun y=>⟪ambientMap f y,ambientMap g y⟫_ℝ):=by rw[ambientMap_eq,ambientMap_eq f,ambientMap_eq g];rfl
 rw[DifferentialTopology.ambientDeriv,e, (a.hasFDerivAt_ambientMap.inner ℝ b.hasFDerivAt_ambientMap).fderiv, ambientMap_embed, ambientMap_embed]
 exact fderivInnerCLM_apply ℝ _ _

@[fun_prop] lemma SmoothAt.norm_sq (a:SmoothAt g x) :
    SmoothAt (fun y=>‖g y‖ ^2) x:= a.compWith (.of_contDiff (contDiff_norm_sq ℝ))
lemma SmoothAt.norm_sq.ambientDerivRule (a:SmoothAt g x) (w:Ambient X) :
    DifferentialTopology.ambientDeriv (fun y=>‖g y‖ ^2) x w=2*⟪g x,DifferentialTopology.ambientDeriv g x w⟫_ℝ:=by
 simp_rw[←real_inner_self_eq_norm_sq]
 rw [SmoothAt.inner.ambientDerivRule a a,real_inner_comm (g x),two_mul]

@[fun_prop] lemma SmoothAt.sqrt {z:ℝ} (p:z≠0) :
    SmoothAt Real.sqrt z:=by
 apply smoothAt_euclidean_iff.mpr
 filter_upwards [eventually_ne_nhds p] with u q
 exact Real.contDiffAt_sqrt q

@[fun_prop] lemma SmoothAt.norm' {z:E} (p:z≠0) :
    SmoothAt (fun y:E=>‖y‖) z:=by
 apply smoothAt_euclidean_iff.mpr
 filter_upwards [eventually_ne_nhds p] with u q
 exact contDiffAt_norm ℝ q

end

end OAI.Geometry.DifferentialTopology
