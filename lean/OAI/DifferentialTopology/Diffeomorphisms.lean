module

public import OAI.DifferentialTopology.SmoothApproximation

/-! Global diffeomorphisms of smooth retracts. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z W : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]

/-- A global diffeomorphism given by its forward map. -/
structure IsDiffeomorphism (g : X → Y) : Prop where
 localDiffeoAt : ∀ x, LocalDiffeoAt g x
 bijective : Bijective g

variable {g : X → Y} {f : Z → X}
lemma IsDiffeomorphism.diffeoOn (a : IsDiffeomorphism g) (K : Set X) : DiffeoOn g K :=
  ⟨fun _ _ => a.localDiffeoAt _, a.bijective.1.injOn⟩

lemma IsDiffeomorphism.identity (X : Type)[TopologicalSpace X][SmoothRetract X] :
    IsDiffeomorphism (id : X → X) :=
 ⟨fun x => (InverseGerms.identity x).localDiffeoAt, bijective_id⟩

lemma IsDiffeomorphism.isOpen (a : IsDiffeomorphism g) : IsOpenMap g :=
 isOpenMap_iff_nhds_le.2 (fun _ => le_map_iff.2 (fun _ => (a.localDiffeoAt _).image_mem_nhds))
def IsDiffeomorphism.toHomeomorph (a:IsDiffeomorphism g) : X≃ₜY:=
     Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective g a.bijective)
       (continuous_iff_continuousAt.2 fun x => (a.localDiffeoAt x).smoothAt.continuousAt) a.isOpen

lemma IsDiffeomorphism.inverseGerms (a : IsDiffeomorphism g) {u : Y → X} (b : LeftInverse u g)
    (x : X) : InverseGerms g u x := by
 obtain ⟨v, d⟩ := (a.localDiffeoAt x).inverseGerms
 exact d.congrNear Filter.EventuallyEq.rfl
   (d.rightInverseNear.mono fun _ e => (congrArg u e.symm).trans (b _))

lemma IsDiffeomorphism.flip (a : IsDiffeomorphism g) {u : Y → X} (b : LeftInverse u g) :
    IsDiffeomorphism u := by
 have h := b.rightInverse_of_surjective a.bijective.2
 refine ⟨fun y =>?_, h.injective, b.surjective⟩
 obtain ⟨x, rfl⟩ := a.bijective.2 y; exact (a.inverseGerms b _).flip.localDiffeoAt

lemma IsDiffeomorphism.smoothAt (a : IsDiffeomorphism g) (x : X) : SmoothAt g x :=
    (a.localDiffeoAt x).smoothAt
lemma IsDiffeomorphism.cont (a : IsDiffeomorphism g) : Continuous g := a.toHomeomorph.continuous

lemma IsDiffeomorphism.symm {g:X≃ₜY}(a:IsDiffeomorphism ⇑g):
    IsDiffeomorphism ⇑g.symm:=a.flip g.left_inv

lemma IsDiffeomorphism.join (a : IsDiffeomorphism f) (b : IsDiffeomorphism g) : IsDiffeomorphism
    (g ∘ f) :=
 ⟨fun _ => (a.localDiffeoAt _).join (b.localDiffeoAt _), b.bijective.comp a.bijective⟩

lemma IsDiffeomorphism.trans {e:X≃ₜY}{d:Y≃ₜZ}(a:IsDiffeomorphism ⇑e)(b:IsDiffeomorphism ⇑d):
    IsDiffeomorphism ⇑(e.trans d):=a.join b

lemma IsDiffeomorphism.prodMap (a : IsDiffeomorphism f) (b : IsDiffeomorphism g) :
    IsDiffeomorphism (Prod.map f g) :=
 ⟨fun _ => (a.localDiffeoAt _).prodMap (b.localDiffeoAt _), a.bijective.prodMap b.bijective⟩

lemma IsDiffeomorphism.of_track {h : Z×X → Y} (a : IsDiffeomorphism (track h)) (z : Z) :
    IsDiffeomorphism (fun x => h (z, x)) where
 localDiffeoAt x := (a.localDiffeoAt _).of_track
 bijective := by
   constructor
   · intro x y e; exact Prod.mk.inj (a.bijective.1 (show track h (z, x) = track h (z, y) from Prod.ext rfl e)) |>.2
   intro y; obtain ⟨⟨w, x⟩, e⟩ := a.bijective.2 (z, y)
   obtain ⟨rfl, q⟩ := Prod.mk.inj e; exact ⟨_, q⟩

lemma IsDiffeomorphism.track {h : Z×X → Y} (b :∀ z, IsDiffeomorphism (fun x => h (z, x)))
    (a :∀ x, SmoothAt h x) :
    IsDiffeomorphism (track h) where
 localDiffeoAt _:=LocalDiffeoAt.track ((b _).localDiffeoAt _) (a _)
 bijective := by
   constructor
   · rintro ⟨z, x⟩ ⟨w, y⟩ e; obtain ⟨rfl, q⟩ := Prod.mk.inj e; exact Prod.ext rfl ((b z).bijective.1 q)
   rintro ⟨z, y⟩; obtain ⟨x, e⟩ := (b z).bijective.2 y; exact ⟨(z, x), Prod.ext rfl e⟩

end DifferentialTopology

end

end

end OAI
