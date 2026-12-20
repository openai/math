module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Cut

/-!
# Subquotient diagrams

Pointwise versions of `Stage.Obj.Cut.sub`, `quot`, `interval`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {Q : Shape} {C : Stage} {D E : Rep Q C}

namespace Cut

variable (U : D.Cut)

@[implicit_reducible] def sub : Rep Q C where
  obj i := (U.app i).sub
  map a h := (D.map a h).subMap _ _ (U.closed a h)
  map_one i := by
    ext x
    apply (U.app i).incl_injective
    rw [Obj.Hom.incl_subMap, D.map_one]
    rfl
  map_mul {i j k a b} h g := by
    ext x
    apply (U.app k).incl_injective
    simp only [Obj.Hom.comp_apply, Obj.Hom.incl_subMap]
    rw [D.map_mul h g, Obj.Hom.comp_apply]

@[implicit_reducible] def quot : Rep Q C where
  obj i := (U.app i).quot
  map a h := (D.map a h).quotMap _ _ (U.closed a h)
  map_one i := by
    ext y
    obtain ⟨x, rfl⟩ := (U.app i).proj_surjective y
    rw [Obj.Hom.quotMap_proj, D.map_one]
    rfl
  map_mul {i j k a b} h g := by
    ext y
    obtain ⟨x, rfl⟩ := (U.app i).proj_surjective y
    simp only [Obj.Hom.comp_apply, Obj.Hom.quotMap_proj]
    rw [D.map_mul h g, Obj.Hom.comp_apply]

def incl : U.sub ⟶ᵣ D where
  app i := (U.app i).incl
  naturality _ _ := rfl

@[implicit_reducible] def proj : D ⟶ᵣ U.quot where
  app i := (U.app i).proj
  naturality _ _ := rfl

lemma incl_app (i) : U.incl.app i = (U.app i).incl := rfl
lemma proj_app (i) : U.proj.app i = (U.app i).proj := rfl

lemma incl_injective : U.incl.Injective := fun i => (U.app i).incl_injective
lemma proj_surjective : U.proj.Surjective := fun i => (U.app i).proj_surjective

@[simp] lemma range_incl : U.incl.range = U := ext_app fun i => (U.app i).range_incl
@[simp] lemma ker_incl : U.incl.ker = ⊥ := ext_app fun i => (U.app i).ker_incl
@[simp] lemma range_proj : U.proj.range = ⊤ := ext_app fun i => (U.app i).range_proj
@[simp] lemma ker_proj : U.proj.ker = U := ext_app fun i => (U.app i).ker_proj

lemma short : U.incl.Short U.proj := fun i =>
  ⟨U.incl_injective i,
    (U.app i).range_incl.trans (U.app i).ker_proj.symm,
    U.proj_surjective i⟩

end Cut

namespace Hom

def restrict (φ : D ⟶ᵣ E) (V : E.Cut) (h : φ.range ≤ V) : D ⟶ᵣ V.sub where
  app i := (φ.app i).restrict _ (h i)
  naturality {i j} a g := by
    apply Obj.Hom.ext
    intro x
    apply (V.app j).incl_injective
    exact φ.naturality_apply a g x

def descend (φ : D ⟶ᵣ E) (U : D.Cut) (h : U ≤ φ.ker) : U.quot ⟶ᵣ E where
  app i := (φ.app i).descend _ (h i)
  naturality {i j} a g := by
    apply Obj.Hom.ext
    intro y
    obtain ⟨x, rfl⟩ := (U.app i).proj_surjective y
    exact φ.naturality_apply a g x

@[simp] lemma incl_restrict (φ : D ⟶ᵣ E) (V : E.Cut) (h : φ.range ≤ V) :
    V.incl.comp (φ.restrict V h) = φ := rfl

@[simp] lemma descend_proj (φ : D ⟶ᵣ E) (U : D.Cut) (h : U ≤ φ.ker) :
    (φ.descend U h).comp U.proj = φ := rfl

variable (φ : D ⟶ᵣ E) (U : D.Cut) (V : E.Cut)

def subMap (h : φ.map U ≤ V) : U.sub ⟶ᵣ V.sub :=
  (φ.comp U.incl).restrict V (by
    rw [range, comp_map, map_top, Cut.range_incl]
    exact h)

def quotMap (h : φ.map U ≤ V) : U.quot ⟶ᵣ V.quot :=
  (V.proj.comp φ).descend U (by
    rw [ker, comp_comap, comap_bot, Cut.ker_proj]
    exact map_le.mp h)

lemma subMap_app (h : φ.map U ≤ V) (i) :
    (φ.subMap U V h).app i = (φ.app i).subMap _ _ (h i) := rfl

lemma quotMap_app (h : φ.map U ≤ V) (i) :
    (φ.quotMap U V h).app i = (φ.app i).quotMap _ _ (h i) := rfl

lemma incl_subMap (h : φ.map U ≤ V) :
    V.incl.comp (φ.subMap U V h) = φ.comp U.incl := rfl

lemma quotMap_proj (h : φ.map U ≤ V) :
    (φ.quotMap U V h).comp U.proj = V.proj.comp φ := rfl

end Hom

namespace Cut

variable (U W : D.Cut)

/-- Interval object, denominator first. -/
abbrev interval : Rep Q C := (U.proj.map W).sub

def cls : W.sub ⟶ᵣ U.interval W := U.proj.subMap W _ le_rfl

lemma incl_cls : (U.proj.map W).incl.comp (U.cls W) = U.proj.comp W.incl := rfl

lemma cls_app (i) : (U.cls W).app i = (U.app i).cls (W.app i) := rfl

lemma cls_surjective : (U.cls W).Surjective := fun i => (U.app i).cls_surjective (W.app i)

end Cut

namespace Hom

variable (φ : D ⟶ᵣ E) (U W : D.Cut) (V Z : E.Cut)

def intervalMap (hu : φ.map U ≤ V) (hw : φ.map W ≤ Z) :
    U.interval W ⟶ᵣ V.interval Z :=
  (φ.quotMap U V hu).subMap _ _ (by
    rw [← comp_map, quotMap_proj, comp_map]
    exact V.proj.map_mono hw)

lemma intervalMap_app (hu : φ.map U ≤ V) (hw : φ.map W ≤ Z) (i) :
    (φ.intervalMap U W V Z hu hw).app i =
      (φ.app i).intervalMap (U.app i) (W.app i) (V.app i) (Z.app i) (hu i) (hw i) := rfl

lemma intervalMap_cls (hu : φ.map U ≤ V) (hw : φ.map W ≤ Z) :
    (φ.intervalMap U W V Z hu hw).comp (U.cls W) =
      (V.cls Z).comp (φ.subMap W Z hw) := rfl

end Hom
end OAI.NumberTheory.BSD.C05.Rep
