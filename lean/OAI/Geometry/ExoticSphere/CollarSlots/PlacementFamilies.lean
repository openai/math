import OAI.Geometry.Manifold.OrientedEmbeddings

/-!
A morphism between families of oriented pieces specifies one target and a placement for each source.
-/

/-!
## Placement matrices

A simple category of lists of halls, arrows given by total placements, one per input
targeting some output.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Function _root_.CategoryTheory

structure ManifoldFamily where
  ι : Type
  chamberSpace : ι → Manifold.Collars.OrientedManifold 3

abbrev ManifoldFamily.minus (X : ManifoldFamily) : ManifoldFamily := ⟨X.ι, fun i => (X.chamberSpace i).neg⟩

structure FamilyMap (X Y : ManifoldFamily) where
  next : X.ι → Y.ι
  leg (i : X.ι) : Manifold.Collars.OrientedEmbedding (X.chamberSpace i) (Y.chamberSpace (next i))

def same {A B : Manifold.Collars.OrientedManifold 3} (e : A = B) :
    Manifold.Collars.OrientedEmbedding A B :=
  e ▸ Manifold.Collars.OrientedEmbedding.refl A

lemma same_twice {A B C : Manifold.Collars.OrientedManifold 3} (e : A = B) (f : B = C) :
    (same e).comp (same f) = same (e.trans f) := by cases e; cases f; rfl

namespace FamilyMap

instance : Category ManifoldFamily where
  Hom := FamilyMap
  id _ := ⟨id, fun _ => .refl _⟩
  comp f g := ⟨g.next ∘ f.next, fun i => (f.leg i).comp (g.leg _)⟩

variable {X Y Z : ManifoldFamily}

def Component (f : X ⟶ Y) (i : X.ι) (j : Y.ι) (e : Manifold.Collars.OrientedEmbedding (X.chamberSpace i)
      (Y.chamberSpace j)) :
    Prop :=
  (⟨j, e⟩ : Σ k, Manifold.Collars.OrientedEmbedding (X.chamberSpace i) (Y.chamberSpace k)) = ⟨_, f.leg i⟩

lemma component (f : X ⟶ Y) (i : X.ι) : f.Component i _ (f.leg i) := rfl

lemma Component.uniq {f : X ⟶ Y} {i j} {e e'} (h : f.Component i j e) (h' : f.Component i j e') :
    e = e' := by cases h; cases h'; rfl

lemma Component.dest {f : X ⟶ Y} {i j e} (h : f.Component i j e) : j = f.next i := by cases h; rfl

lemma Component.comp {f : X ⟶ Y} {g : Y ⟶ Z} {i j k} {e d}
    (h : f.Component i j e) (h' : g.Component j k d) : Component (f ≫ g) i k (e.comp d) := by
  cases h; cases h'; rfl

lemma ext {f g : X ⟶ Y}
    (k : ∀ i, ∃ j e, f.Component i j e ∧ g.Component i j e) : f = g := by
  have h : f.next = g.next := by
    funext i
    obtain ⟨_, _, h, h'⟩ := k i
    exact h.dest.symm.trans h'.dest
  obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; cases h
  congr
  funext i
  obtain ⟨_, _, h, h'⟩ := k i
  cases h
  exact h'.uniq (component _ _)

lemma ext_left {f g : X ⟶ Y}
    (k : ∀ i, g.Component i _ (f.leg i)) : f = g :=
  ext fun i => ⟨_, _, f.component _, k i⟩

def minus (f : X ⟶ Y) : X.minus ⟶ Y.minus :=
  ⟨f.next, fun i => (f.leg i).neg⟩

lemma Component.minus {f : X ⟶ Y} {i j e}
    (h : f.Component i j e) : f.minus.Component i j e.neg := by cases h; rfl

def send (f : X ⟶ Y) (x : Σ i, (X.chamberSpace i).X) :
    Σ j, (Y.chamberSpace j).X := ⟨_, (f.leg x.1).f x.2⟩

def Bijective (f : X ⟶ Y) := _root_.Function.Bijective f.send

lemma Bijective.comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : f.Bijective) (h' : g.Bijective) :
    Bijective (f ≫ g) :=
  _root_.Function.Bijective.comp h' h

lemma Bijective.minus {f : X ⟶ Y} (h : f.Bijective) : f.minus.Bijective := h

lemma bijective_iso (i : X ≅ Y) : Bijective i.hom :=
  ⟨LeftInverse.injective (show LeftInverse (send i.inv) (send i.hom) from
    fun x => congrFun (congrArg send i.hom_inv_id) x),
   fun x => ⟨send i.inv x, congrFun (congrArg send i.inv_hom_id) x⟩⟩

def reindex (n : X.ι → Y.ι) (hue : ∀ i, X.chamberSpace i = Y.chamberSpace (n i)) : X ⟶ Y :=
  ⟨n, fun i => same (hue i)⟩

lemma component_reindex {n : X.ι → Y.ι} {hue} {i j} (e : n i = j) (h : X.chamberSpace i = Y.chamberSpace j) :
    Component (reindex n hue) i j (same h) := by cases e; rfl

lemma reindex_comp (n : X.ι → Y.ι) (m : Y.ι → Z.ι) (hue) (hue') :
    reindex n hue ≫ reindex m hue' =
      reindex (m ∘ n) (fun i => (hue i).trans (hue' _)) := by
  refine ext_left fun i => ?_
  rw [show (reindex n hue ≫ reindex m hue').leg i = _ from same_twice (hue i) (hue' _)]
  exact component _ _

lemma reindex_comp_id (n : X.ι → Y.ι) (m : Y.ι → X.ι) (hue) (hue')
    (h : LeftInverse m n) : reindex n hue ≫ reindex m hue' = 𝟙 X := by
  rw [reindex_comp]
  exact Eq.symm (ext_left fun i => component_reindex (n := m ∘ n) (h i) rfl)

def reindexIso (X Y : ManifoldFamily) (n : X.ι ≃ Y.ι)
    (hue : ∀ i, Y.chamberSpace (n i) = X.chamberSpace i) : X ≅ Y where
  hom := reindex n (fun i => (hue i).symm)
  inv := reindex n.symm fun j =>
    (congrArg Y.chamberSpace (n.apply_symm_apply j)).symm.trans (hue _)
  hom_inv_id := reindex_comp_id _ _ _ _ n.symm_apply_apply
  inv_hom_id := reindex_comp_id _ _ _ _ n.apply_symm_apply

end FamilyMap
end CollarSlots

end

end OAI.Geometry.ExoticSphere
