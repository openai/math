import OAI.CategoryTheory.BigradedDG.Cochain

/-!
Total cohomology retains both gradings. Homogeneous classes have cycle representatives, and equal
classes admit homogeneous primitives for their difference.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-!
## Classes and their representatives

Use total cohomology, including both gradings and with no support condition on the complex
and no completion on the cohomology. Show that equalities of classes really give chain
boundaries in the correct degrees. We use single choice functions both for representatives
of homogeneous elements and for witnesses.
-/

abbrev Cohomology (X : Cochain) : Type := X.coh.V

variable {X Y Z : Cochain}

def Homogeneous (g : Degree) (x : Cohomology X) : Prop := x ∈ X.coh.G g

namespace Homogeneous

variable {g : Degree} {x y : Cohomology X}

lemma zero : Homogeneous g (0 : Cohomology X) := Submodule.zero_mem _

lemma add (a : Homogeneous g x) (b : Homogeneous g y) : Homogeneous g (x+y) :=
  Submodule.add_mem _ a b

lemma sub (a : Homogeneous g x) (b : Homogeneous g y) : Homogeneous g (x-y) :=
  Submodule.sub_mem _ a b

lemma smul (c : ℂ) (a : Homogeneous g x) : Homogeneous g (c • x) := Submodule.smul_mem _ _ a

structure Representative (g : Degree) (x : Cohomology X) where
  val : X
  degree : val ∈ X.G g
  closed : X.d val = 0
  class_eq : X.cl val closed = x

def representative (a : Homogeneous g x) : Representative g x :=
  Classical.choice (by
    obtain ⟨v, h, k, e⟩ := X.surj_G a
    exact ⟨⟨v, h, k, e⟩⟩)

end Homogeneous

structure Primitive (g : Degree) (x y : X) where
  val : X
  degree : val ∈ X.G (g-step)
  boundary : X.d val = x - y

def primitiveOfEq {g : Degree} {x y : X}
    (gx : x ∈ X.G g) (gy : y ∈ X.G g)
    {cx : X.d x = 0} {cy : X.d y = 0} (e : X.cl x cx = X.cl y cy) :
    Primitive g x y :=
  Classical.choice (by
    obtain ⟨v, hv⟩ := (X.cl_eq ..).mp e
    exact ⟨⟨X.cx.proj (g-step) v, X.cx.mem_component.mpr (X.cx.proj_idempotent ..),
      by rw [← X.d_proj,hv]
         exact X.cx.mem_component.mp ((X.G g).sub_mem gx gy)⟩⟩)

/-- Maps on classes. -/
structure CohomologyMap (X Y : Cochain) extends Cohomology X →ₗ[ℂ] Cohomology Y where
  graded : ∀ ⦃g x⦄, Homogeneous g x → Homogeneous g (toLinearMap x)

namespace CohomologyMap
open Function

instance : FunLike (CohomologyMap X Y) (Cohomology X) (Cohomology Y) where
  coe f := f.toLinearMap
  coe_injective := by rintro ⟨f,p⟩ ⟨g,q⟩ e; cases DFunLike.coe_injective e; rfl

instance : LinearMapClass (CohomologyMap X Y) ℂ (Cohomology X) (Cohomology Y) where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

theorem map_degree (f : CohomologyMap X Y) {g x} (hx : Homogeneous g x) :
    Homogeneous g (f x) := f.graded hx

def ofMap (f : Hom X Y) : CohomologyMap X Y :=
  ⟨(mapH f).map, fun _ _ h => (mapH f).preservesDegree h⟩

def id (X : Cochain) : CohomologyMap X X := ⟨LinearMap.id, fun _ _ => _root_.id⟩

def comp (g : CohomologyMap Y Z) (f : CohomologyMap X Y) : CohomologyMap X Z :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun _ _ h => g.map_degree (f.map_degree h)⟩

@[simp] lemma comp_apply (g : CohomologyMap Y Z) (f : CohomologyMap X Y) (x) :
    g.comp f x = g (f x) := rfl

variable (f : CohomologyMap X Y)

theorem reflects_degree (h : Injective f) {g x} (p : Homogeneous g (f x)) : Homogeneous g x := by
  exact X.coh.cx.mem_component.mpr (h ((X.coh.cx.map_proj Y.coh.cx.toGrading
    f.toLinearMap (fun _ _ => f.map_degree) g x).trans (Y.coh.cx.mem_component.mp p)))

def inv (h : Bijective f) : CohomologyMap Y X :=
  let e := LinearEquiv.ofBijective f.toLinearMap h
  ⟨e.symm.toLinearMap, fun _ x p => f.reflects_degree h.1 (by
    change Homogeneous _ (e (e.symm x))
    rwa [e.apply_symm_apply])⟩

@[simp] lemma inv_apply (h : Bijective f) (x) : f.inv h (f x) = x :=
  (LinearEquiv.ofBijective f.toLinearMap h).symm_apply_apply _

@[simp] lemma apply_inv (h : Bijective f) (x) : f (f.inv h x) = x :=
  (LinearEquiv.ofBijective f.toLinearMap h).apply_symm_apply _

lemma inv_bijective (h : Bijective f) : Bijective (f.inv h) :=
  (LinearEquiv.ofBijective f.toLinearMap h).symm.bijective

def atLeft (p : Pairing X Y Z) {x : Cohomology X} (hx : Homogeneous 0 x) : CohomologyMap Y Z :=
  ⟨p.H.e x, fun g _ hy => zero_add g ▸ p.H.deg hx hy⟩

def atRight (p : Pairing X Y Z) {y : Cohomology Y} (hy : Homogeneous 0 y) : CohomologyMap X Z :=
  ⟨p.H.e.flip y, fun g _ hx => add_zero g ▸ p.H.deg hx hy⟩

end CohomologyMap

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

lemma acyclic_iff_subsingleton (X : Cochain) :
    X.cx.Acyclic ↔ Subsingleton (Cohomology X) := by
  rw [X.ungraded]
  constructor
  · intro h
    have z (x : Cohomology X) : x = 0 := by
      obtain ⟨_, e, rfl⟩ := X.surj x
      exact (X.cl_eq0 _).mpr (h e)
    exact ⟨fun x y => (z x).trans (z y).symm⟩
  · intro h x e
    exact (X.cl_eq0 e).mp (h.allEq ..)

lemma homogeneous_ofMap_zero {X Y : Cochain} (f : Hom X Y) {d x} (g : Homogeneous d x) :
    CohomologyMap.ofMap f x = 0 ↔ f.cohomologyMap d (X.extract d x) = 0 := by
  constructor
  · intro h
    rw [← mapH_extract f g, show mapH f x = 0 from h, map_zero]
  · intro h
    change mapH f x = 0
    rw [← X.includeDegree_extract g, mapH_degree, h, map_zero]

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

structure LinearRepresentatives (X : Cochain) extends Cohomology X →ₗ[ℂ] X where
  closed (x) : X.d (toLinearMap x) = 0
  class_eq (x) : X.cl (toLinearMap x) (closed x) = x
  degree {g x} : Homogeneous g x → toLinearMap x ∈ X.G g

def representatives (X : Cochain) : LinearRepresentatives X :=
  Classical.choice (by
    obtain ⟨s, e⟩ := X.onto.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr X.boundaries.mkQ_surjective)
    let f := fun i => (X.cycleComplex.proj i).comp s
    let g := X.coh.cx.sumMaps f
    let p := X.cycles.subtype.comp g
    have v {i x} (h : Homogeneous i x) : g x = X.cycleComplex.proj i (s x) :=
      X.coh.cx.sumMaps_apply h f
    refine ⟨⟨p, fun x => (g x).prop, fun x => ?_, fun h => ?_⟩⟩
    · change X.onto (g x) = x
      induction x using X.coh.cx.toGrading.induction with
      | H i x hx =>
        rw [v hx]
        change X.coh.cx.proj i ((X.onto.comp s) x) = x
        rw [e, LinearMap.id_apply, X.coh.cx.mem_component.mp hx]
      | A x y hx hy => rw [map_add,map_add,hx,hy]
    · rename_i i x
      change (g x).val ∈ _
      rw [v h]
      exact X.cx.mem_component.mpr (X.cx.proj_idempotent i (s x).val))

end

end OAI.CategoryTheory.BigradedDG.Morita
