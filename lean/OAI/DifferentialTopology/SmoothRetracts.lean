module

public import OAI.GeometricTopology.SmoothEmbedding.LocalRegularity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FunProp

/-! A smooth structure is represented by an embedding into a finite-dimensional real vector space and a smooth neighborhood retraction. Maps are extended to the ambient vector spaces before taking derivatives. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

/-- Smooth structure given by extrinsic representation and smooth
neighborhood retraction. Includes the empty manifold. -/
class SmoothRetract (X : Type) [TopologicalSpace X] where
 Ambient : Type
 [ambientGroup : NormedAddCommGroup Ambient]
 [ambientVectorSpace : NormedSpace ℝ Ambient]
 [finiteDimensional : FiniteDimensional ℝ Ambient]
 embed : X → Ambient
 retract [h : Nonempty X] : Ambient → X
 retract_embed (x : X) : retract (h := ⟨x⟩) (embed x) = x
 isEmbedding : IsEmbedding embed
 smoothProjection (x : X) : SmoothNear (embed ∘ retract (h := ⟨x⟩)) (embed x)

attribute [reducible] SmoothRetract.Ambient
attribute [implicit_reducible] SmoothRetract.ambientGroup SmoothRetract.ambientVectorSpace
attribute [instance] SmoothRetract.ambientGroup SmoothRetract.ambientVectorSpace SmoothRetract.finiteDimensional
attribute [simp] SmoothRetract.retract_embed
export SmoothRetract (Ambient embed retract)

variable {X Y Z W E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f f': X → Y} {g : Y → Z}

@[reducible] instance vectorRetract (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : SmoothRetract E where
 Ambient := E
 embed := id
 retract := id
 retract_embed _ := rfl
 isEmbedding := IsEmbedding.id
 smoothProjection _ := SmoothNear.of contDiff_id

@[reducible] instance prodRetract : SmoothRetract (X×Y) where
 Ambient := Ambient X × Ambient Y
 embed := Prod.map embed embed
 retract := by
    intro h
    have : Nonempty X := h.map Prod.fst
    have : Nonempty Y := h.map Prod.snd
    exact Prod.map retract retract
 retract_embed v := Prod.ext (SmoothRetract.retract_embed v.1) (SmoothRetract.retract_embed v.2)
 isEmbedding := SmoothRetract.isEmbedding.prodMap SmoothRetract.isEmbedding
 smoothProjection v := by
    let u := (continuous_fst (X := Ambient X) (Y := Ambient Y)).continuousAt (x := (embed v.1, embed v.2))
    let w := (continuous_snd (X := Ambient X) (Y := Ambient Y)).continuousAt (x := (embed v.1, embed v.2))

    filter_upwards [u.eventually (SmoothRetract.smoothProjection v.1), w.eventually (SmoothRetract.smoothProjection v.2)] with t h p
    exact (h.comp (f := Prod.fst) t contDiffAt_fst).prodMk (p.comp (f := Prod.snd) t contDiffAt_snd)

example : prodRetract (X := E) (Y := F) = vectorRetract (E×F) := rfl
lemma embed_vector (x : E) : embed x = x := rfl
lemma retract_vector (x : E) : retract (X := E) x = x := rfl

lemma embed_pair (c : X×Y) : embed c = (embed c.1, embed c.2) := rfl
lemma retract_pair [Nonempty X] [Nonempty Y] (c : Ambient (X×Y)) :
    retract (X := X×Y) c = (retract c.1, retract c.2) := rfl

lemma continuousAt_retract [Nonempty X] (x : X) :
    ∀ᶠ u in 𝓝 (embed x),ContinuousAt (retract (X:=X)) u :=
 (SmoothRetract.smoothProjection x).neighborhood.mono fun _ p => SmoothRetract.isEmbedding.tendsto_nhds_iff.mpr p.cont

lemma tendsto_retract [Nonempty X] (x : X) : Tendsto (retract (X := X)) (𝓝 (embed x)) (𝓝 x) := by
 conv => rhs; rw [←SmoothRetract.retract_embed x]
 exact (continuousAt_retract x).self_of_nhds

lemma continuous_embed (X : Type) [TopologicalSpace X] [SmoothRetract X] : Continuous
    (embed (X := X)) := SmoothRetract.isEmbedding.continuous

scoped instance (priority := low) : MetrizableSpace X :=
 SmoothRetract.isEmbedding.metrizableSpace
scoped instance (priority := low) : SecondCountableTopology X :=
 SmoothRetract.isEmbedding.secondCountableTopology
scoped instance (priority := low) : LocallyCompactSpace X where
 local_compact_nhds x n h := by
    have : Nonempty X := ⟨x⟩
    obtain ⟨s, q, p, k⟩ := LocallyCompactSpace.local_compact_nhds (embed x) _
     ((tendsto_retract x).eventually (p := fun v => v ∈ n) h |>.and (continuousAt_retract x))
    refine ⟨retract '' s,?_,?_, k.image_of_continuousOn (fun v d => (p d).2.continuousWithinAt)⟩
    · filter_upwards [(continuous_embed X).continuousAt q] with y i
      exact ⟨embed y, i, SmoothRetract.retract_embed y⟩
    · rintro _ ⟨v, d, rfl⟩; exact (p d).1

open Classical in
/-- The lift first projects to the source and finally goes into the
ambient of the target. -/
def ambientMap (f : X → Y) (u : Ambient X) : Ambient Y :=
 if q : Nonempty X then embed (f (retract (h := q) u)) else 0
lemma ambientMap_eq_comp [Nonempty X] (f : X → Y) : ambientMap f = embed ∘ f ∘ retract := funext fun _ => dite_eq_left ‹_›
lemma ambientMap_apply [Nonempty X] (f : X → Y) (u : Ambient X) :
    ambientMap f u = embed (f (retract u)) := dite_eq_left ‹_›
@[simp] lemma ambientMap_embed (f : X → Y) (x : X) : ambientMap f (embed x) = embed (f x) := by
 have := (show Nonempty X from ⟨x⟩); rw [ambientMap_apply, SmoothRetract.retract_embed]
lemma ambientMap_comp [Nonempty X] (f : X → Y) (g : Y → Z) : ambientMap
    (g ∘ f) = ambientMap g ∘ ambientMap f := by
 have : Nonempty Y := Nonempty.map f ‹_›
 funext u; unfold comp; rw [ambientMap_apply f, ambientMap_embed]; exact ambientMap_apply (Y := Z) _ _

/-- Smooth near this point. -/
@[fun_prop] def SmoothAt (f : X → Y) (x : X) : Prop := SmoothNear (ambientMap f) (embed x)
lemma ambientMap_vector (f : E → F) : ambientMap f = f := ambientMap_eq_comp f
lemma smoothAt_iff {x : E} {f : E → F} :
    SmoothAt f x ↔ SmoothNear f x := by unfold SmoothAt; rw [ambientMap_vector]; rfl

namespace SmoothAt
lemma smoothAmbient (a : SmoothAt f x) : SmoothNear (ambientMap f) (embed x) := a
lemma continuousAt (a : SmoothAt f x) : ContinuousAt f x := by
 apply SmoothRetract.isEmbedding.tendsto_nhds_iff.mpr
 have e : ambientMap f ∘ embed = embed ∘ f := funext fun y => ambientMap_embed f y
 have d := a.smoothAmbient.cont.comp ((continuous_embed X).continuousAt (x := x))
 rw [e] at d; exact d
lemma eventually (a:SmoothAt f x) : ∀ᶠ u in 𝓝 x,SmoothAt f u:=
    ((continuous_embed X).continuousAt.tendsto).eventually a.smoothAmbient.neighborhood

lemma congrOfEqOnNhd (a:SmoothAt f x)(e : f' =ᶠ[𝓝 x] f) : SmoothAt f' x := by
 have : Nonempty X := ⟨x⟩
 refine a.smoothAmbient.congr_eventuallyEq ?_
 filter_upwards [(tendsto_retract x).eventually e] with u h
 rw [ambientMap_apply, ambientMap_apply, h]

@[fun_prop] lemma id (x : X) : SmoothAt id x := by
 have : Nonempty X := ⟨x⟩; unfold SmoothAt; rw [ambientMap_eq_comp]; exact SmoothRetract.smoothProjection x
@[fun_prop] lemma const (x : X) (y : Y) : SmoothAt (fun _ : X => y) x := by
 have : Nonempty X := ⟨x⟩; unfold SmoothAt; rw [ambientMap_eq_comp]; exact SmoothNear.of (by unfold Function.comp; exact contDiff_const)
@[fun_prop] lemma thenComp (a : SmoothAt f x) (b : SmoothAt g (f x)) : SmoothAt (g ∘ f) x := by
 have : Nonempty X := ⟨x⟩
 unfold SmoothAt; rw [ambientMap_comp]; apply a.smoothAmbient.comp; rw [ambientMap_embed]; exact b
lemma comp (b : SmoothAt g (f x)) (a : SmoothAt f x) : SmoothAt (fun x => g (f x)) x := a.thenComp b

@[fun_prop] lemma mk {g : X → Z} (a : SmoothAt f x) (b : SmoothAt g x) : SmoothAt (fun x => (f x, g x)) x := by
 have : Nonempty X := ⟨x⟩; unfold SmoothAt at *; rw [ambientMap_eq_comp] at *
 filter_upwards [a, b] with _ u v; exact u.prodMk v
@[fun_prop] lemma fst (q : X×Y) : SmoothAt Prod.fst q := by
 have : Nonempty X := ⟨q.1⟩; have : Nonempty Y := ⟨q.2⟩; unfold SmoothAt; rw [ambientMap_eq_comp]
 filter_upwards [(continuous_fst.continuousAt (x := embed q)).eventually (SmoothRetract.smoothProjection q.1)] with y u
 exact u.comp y contDiffAt_fst
@[fun_prop] lemma snd (q : X×Y) : SmoothAt Prod.snd q := by
 have : Nonempty X := ⟨q.1⟩; have : Nonempty Y := ⟨q.2⟩; unfold SmoothAt; rw [ambientMap_eq_comp]
 filter_upwards [(continuous_snd.continuousAt (x := embed q)).eventually (SmoothRetract.smoothProjection q.2)] with y u
 exact u.comp y contDiffAt_snd
lemma split {h : W → Z} {w : W} (a : SmoothAt f x) (b : SmoothAt h w) :
    SmoothAt (Prod.map f h) (x, w) := (a.comp (fst (x, w))).mk (b.comp (snd _))
@[fun_prop] lemma smooth_embed (x : X) : SmoothAt embed x := by
 have := show Nonempty X from ⟨x⟩; unfold SmoothAt; rw [ambientMap_eq_comp]; exact SmoothRetract.smoothProjection x

lemma of_embed (a : SmoothAt (SmoothRetract.embed ∘ f) x) : SmoothAt f x := by
 have : Nonempty X := ⟨x⟩; unfold SmoothAt at *; rw [ambientMap_eq_comp] at *; exact a
lemma smooth_retract [Nonempty X] (x : X) : SmoothAt retract (SmoothRetract.embed x) :=
    of_embed (smoothAt_iff.2 (SmoothRetract.smoothProjection x))
lemma of_contDiff {f : E → F} {x : E} (a : ContDiff ℝ ∞ f) : SmoothAt f x :=
    smoothAt_iff.2 (SmoothNear.of a)
lemma contDiffAt {f : E → F} {x : E} (a : SmoothAt f x) : ContDiffAt ℝ ∞ f x :=
    (smoothAt_iff.1 a).contDiffAt
lemma of_contDiffOn {f : E → F} {x : E} {K : Set E} (a : ContDiffOn ℝ ∞ f K) (k : K ∈ 𝓝 x) :
    SmoothAt f x :=
 smoothAt_iff.2 (SmoothNear.on_open a k)
lemma if' (e : f = f') (a : SmoothAt f x) : SmoothAt f' x := e ▸ a
end SmoothAt

end DifferentialTopology

end

end

end OAI
