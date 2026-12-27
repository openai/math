module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# The Néron universal property

Consequences for model homomorphisms and points. All conditional only on the universal
property itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

variable {R S : Type} [CommRing R] [CommRing S]
variable {K L : Type} [Field K] [Field L] [Algebra R K] [Algebra S L]
variable {G H J : GS K}

namespace GroupModel

/-- Base change along a morphism of base rings inducing a field map generically. -/
@[instance_reducible]
def bc (M : GroupModel R G) (f : R →+* S) (g : K →+* L)
    (h : (algebraMap S L).comp f = g.comp (algebraMap R K)) : GroupModel S (G.bc g) where
  scheme := M.scheme.bc f
  generic := (M.scheme.bcEq h).hom ≫ M.generic.bc g

lemma bc_generic_isIso (M : GroupModel R G) (f : R →+* S) (g : K →+* L)
    (h : (algebraMap S L).comp f = g.comp (algebraMap R K)) [IsIso M.generic] :
    IsIso (M.bc f g h).generic := by
  change IsIso ((M.scheme.bcEq h).hom ≫ (GS.baseChange g).map M.generic)
  infer_instance

private lemma bcEq_map (X : GS R) {a b : R →+* S} (h : a = b) (x : X.pts R) :
    (X.bcEq h).hom.app (.id S) (X.map a rfl x) = X.map b rfl x := by
  subst a
  rfl

private lemma bcEq_lie (X : GS R) {a b : R →+* S} (h : a = b) (x : X.Lie) :
    (X.bcEq h).hom.lie (X.lieBaseChange a x) = X.lieBaseChange b x := by
  subst a
  rfl

lemma points_bc (M : GroupModel R G) (f : R →+* S) (g : K →+* L)
    (h : (algebraMap S L).comp f = g.comp (algebraMap R K)) (x : M.scheme.pts R) :
    (M.bc f g h).points (M.scheme.map f rfl x) = G.map g rfl (M.points x) := by
  refine Eq.trans ?_ (M.generic.naturality (f := .id K) g rfl
    (M.scheme.map (f := .id R) (algebraMap R K) rfl x))
  exact congrArg (M.generic.app g) <|
    (congrArg ((M.scheme.bcEq h).hom.app (.id L))
      (M.scheme.map_map f rfl _ rfl x)).trans <|
    (bcEq_map _ h x).trans
      (M.scheme.map_map (algebraMap R K) rfl g rfl x).symm

lemma lie_bc (M : GroupModel R G) (f : R →+* S) (g : K →+* L)
    (h : (algebraMap S L).comp f = g.comp (algebraMap R K)) (x : M.scheme.Lie) :
    (M.bc f g h).lie (M.scheme.lieBaseChange f x) = G.lieBaseChange g (M.lie x) := by
  refine Eq.trans ?_ (M.generic.lie_baseChange g _)
  exact congrArg (M.generic.bc g).lie <|
    (congrArg (M.scheme.bcEq h).hom.lie
      (M.scheme.lieMap_lieBaseChange (f := f) _ rfl x)).trans <|
    (bcEq_lie _ h x).trans
      (M.scheme.lieMap_lieBaseChange (f := algebraMap R K) g rfl x).symm

/-- A morphism of models compatible with generic fiber maps. -/
def Extends (M : GroupModel R G) (N : GroupModel R H) (u : G ⟶ H) (v : M.scheme ⟶ N.scheme) :
    Prop :=
  v.bc (algebraMap R K) ≫ N.generic = M.generic ≫ u

variable {M : GroupModel R G} {N : GroupModel R H} {P : GroupModel R J}

namespace Extends
variable {u u' : G ⟶ H} {v v' : M.scheme ⟶ N.scheme} (hv : M.Extends N u v)
include hv

lemma points (x : M.scheme.pts R) :
    N.points (v.onPts R x) = u.onPts K (M.points x) :=
  (congrArg (N.generic.onPts K)
    (v.naturality (algebraMap R K) rfl x).symm).trans <|
  congr($(hv).onPts K (M.scheme.extend R K x))

lemma lie (x : M.scheme.Lie) :
    N.lie (v.lie x) = u.lie (M.lie x) :=
  (congrArg N.generic.lie (v.lie_extend K x).symm).trans <|
  congr($(hv).lie (M.scheme.lieExtend K x))

lemma comp {w : H ⟶ J} {z : N.scheme ⟶ P.scheme} (hz : N.Extends P w z) :
    M.Extends P (u ≫ w) (v ≫ z) := by
  change (v.bc _ ≫ z.bc _) ≫ _ = _
  rw [Category.assoc, hz, ← Category.assoc, hv, Category.assoc]

lemma add (hv' : M.Extends N u' v') :
    M.Extends N (u + u') (v + v') := by
  change (v.bc _ + v'.bc _) ≫ _ = _
  rw [Preadditive.add_comp, hv, hv', Preadditive.comp_add]

end Extends

lemma extends_zero (M : GroupModel R G) (N : GroupModel R H) : M.Extends N 0 0 := by
  change 0 ≫ N.generic = M.generic ≫ 0
  simp

lemma extends_id (M : GroupModel R G) : M.Extends M (𝟙 _) (𝟙 _) := by
  change 𝟙 _ ≫ M.generic = M.generic ≫ 𝟙 _
  simp

namespace IsNeron

open AlgebraicGeometry

private lemma smoothProd (X : GS R) (h : X.IsSmooth) : (X.prod X).IsSmooth := by
  obtain ⟨m, hm⟩ := h.exists_model
  refine ⟨Sch.prodModel m m, ?_⟩
  change Smooth (Limits.pullback.fst m.obj.hom m.obj.hom ≫ m.obj.hom)
  infer_instance

variable (h : M.IsNeron)
include h

/-- Group version of the Néron mapping property. -/
theorem ump_gs_bc (X : GS R) (hX : X.IsSmooth) :
    Bijective (fun v : X ⟶ M.scheme => v.bc (algebraMap R K)) := by
  have hu := h.ump _ hX.exists_model
  constructor
  · intro f g e
    exact (GS.forgetSpace R).map_injective <|
      hu.1 <| congr($(e).space)
  intro u
  obtain ⟨f,hf⟩ := hu.2 u.space
  let add := (X.prodFst X + X.prodSnd X).space
  let both := Sch.prodLift ((X.prodFst X).space ≫ f) ((X.prodSnd X).space ≫ f)
  let add' := (M.scheme.prodFst M.scheme + M.scheme.prodSnd M.scheme).space
  have e : add ≫ f = both ≫ add' := by
    apply (h.ump _ (smoothProd X hX).exists_model).1
    ext T _ a p
    let : Add ((M.scheme.space.bc (algebraMap R K)).pt a) :=
      inferInstanceAs (Add ((M.scheme.bc _).pt a))
    change (f.bc (algebraMap R K)).app a (p.1 + p.2) =
      (f.bc (algebraMap R K)).app a p.1 + (f.bc (algebraMap R K)).app a p.2
    dsimp only at hf
    rw [hf]
    exact map_add (u.app a) _ _
  let {T} [CommRing T] (a : R →+* T) : AddCommGroup (M.scheme.space.pt a) :=
    M.scheme.group a
  have hadd {T} [CommRing T] (a : R →+* T) (x y : X.pt a) :
      f.app a (x+y) = f.app a x + f.app a y :=
    congr($(e).app a (x,y))
  let v : X ⟶ M.scheme := {
    app := fun a => {
      toFun := f.app a
      map_add' := hadd a
      map_zero' := by
        simpa using (hadd a 0 0).symm
    }
    naturality i hi x := f.naturality i hi x
  }
  exact ⟨v, (GS.forgetSpace K).map_injective hf⟩

/-- Scheme version landing in the original generic group. -/
theorem ump_scheme (X : Sch R) (hX : ∃ m : X.Model, Smooth m.obj.hom) :
    Bijective (fun v : X ⟶ M.scheme.space =>
      v.bc (algebraMap R K) ≫ M.generic.space) := by
  have := h.iso
  exact (Iso.homCongr (.refl _) ((GS.forgetSpace K).mapIso (asIso M.generic))).bijective.comp
    (h.ump X hX)

/-- Group version landing in the original generic group. -/
theorem ump_gs (X : GS R) (hX : X.IsSmooth) :
    Bijective (fun v : X ⟶ M.scheme =>
      v.bc (algebraMap R K) ≫ M.generic) := by
  have := h.iso
  exact (Iso.homCongr (.refl _) (asIso M.generic)).bijective.comp
    (h.ump_gs_bc X hX)

theorem existsUnique_extends (hN : N.scheme.IsSmooth) (u : H ⟶ G) :
    ∃! v, N.Extends M u v :=
  (h.ump_gs _ hN).existsUnique _

/-- Extending a map defined generically to a Néron model. -/
def lift (hN : N.scheme.IsSmooth) (u : H ⟶ G) : N.scheme ⟶ M.scheme :=
  (h.existsUnique_extends hN u).exists.choose

lemma extends_lift (hN : N.scheme.IsSmooth) (u : H ⟶ G) :
    N.Extends M u (h.lift hN u) :=
  (h.existsUnique_extends hN u).exists.choose_spec

lemma lift_eq (hN : N.scheme.IsSmooth) {u : H ⟶ G} {v : N.scheme ⟶ M.scheme}
    (hv : N.Extends M u v) : h.lift hN u = v :=
  (h.existsUnique_extends hN u).unique (h.extends_lift hN u) hv

@[simp]
lemma lift_zero (hN : N.scheme.IsSmooth) : h.lift hN 0 = 0 :=
  h.lift_eq hN (N.extends_zero M)

@[simp]
lemma lift_add (hN : N.scheme.IsSmooth) (u u' : H ⟶ G) :
    h.lift hN (u + u') = h.lift hN u + h.lift hN u' :=
  h.lift_eq hN ((h.extends_lift hN u).add (h.extends_lift hN u'))

@[simp]
lemma lift_id : h.lift h.smooth (𝟙 G) = 𝟙 _ :=
  h.lift_eq h.smooth M.extends_id

lemma lift_comp (hN : N.IsNeron) (hP : P.scheme.IsSmooth) (u : J ⟶ H) (v : H ⟶ G) :
    h.lift hP (u ≫ v) = hN.lift hP u ≫ h.lift hN.smooth v :=
  h.lift_eq hP ((hN.extends_lift hP u).comp (h.extends_lift hN.smooth v))

/-- Extension of an isomorphism between generic fibers. -/
@[instance_reducible]
def mapIso (hN : N.IsNeron) (e : G ≅ H) : M.scheme ≅ N.scheme where
  hom := hN.lift h.smooth e.hom
  inv := h.lift hN.smooth e.inv
  hom_inv_id := by rw [← h.lift_comp hN, e.hom_inv_id, lift_id]
  inv_hom_id := by rw [← hN.lift_comp h, e.inv_hom_id, lift_id]

lemma lie_range_eq {M' : GroupModel R G} (h' : M'.IsNeron) :
    M.lie.range = M'.lie.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, (h'.extends_lift h.smooth (𝟙 _)).lie x⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, (h.extends_lift h'.smooth (𝟙 _)).lie x⟩

omit h in
private def sectionsEquiv (X : Sch R) : X.pts R ≃ (Sch.trivial R ⟶ X) where
  toFun x := {
    app := fun f _ => X.map f rfl x
    naturality := by
      intro S T _ _ f g i hi _
      exact (X.map_map_eq hi x).symm
  }
  invFun u := u.onPts R .unit
  left_inv := X.map_id
  right_inv u := Sch.hom_ext (fun a _ => (u.naturality a rfl .unit).symm)

/-- Integral points are in bijection with generic-fiber points. -/
theorem bijective_points : Bijective M.points := by
  have hs : Smooth (Sch.trivialModel R).obj.hom := by
    change Smooth (𝟙 _)
    infer_instance
  exact (sectionsEquiv G.space).symm.bijective.comp <|
    (h.ump_scheme _ ⟨_,hs⟩).comp (sectionsEquiv M.scheme.space).bijective

end IsNeron
end GroupModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
