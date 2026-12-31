module

public import OAI.NumberTheory.Langlands.EN.Geo.Embed
public import OAI.NumberTheory.Langlands.CAT0IsometricInheritance

/-!
# Restricting entropy geometry to a closed convex subspace
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

noncomputable section

variable {K : LabelKit}

/-- Subgeometry. -/
structure Geo.Sub (G : Geo K) where
  set : ∀ A, Set (State G A)
  closed (A) : IsClosed (set A)
  convex (A) : GeoConvex (set A)
  zero_mem (A) : 0 ∈ set A
  push_mem {A B} (e : Gate A B) {x} : x ∈ set A → push e x ∈ set B
  tens_mem {A B x y} : x ∈ set A → y ∈ set B → x ⊗ₑ y ∈ set _
  warm_mem {A x} (t) : x ∈ set A → warm x t ∈ set A

namespace Geo.Sub

open Langlands

variable {G : Geo K} (S : G.Sub) {A B : Lab K}

/-- Geometry on these states. -/
def geo : Geo K where
  carrier A := S.set A
  zero A := ⟨⟨0,S.zero_mem A⟩⟩
  complete A := (S.closed A).completeSpace_coe
  cat A := GeoConvex.cat (S.convex A)
  unit := inferInstance
  act e x := ⟨push e x.val, S.push_mem e x.property⟩
  prod x y := ⟨x.val ⊗ₑ y.val, S.tens_mem x.property y.property⟩
  rate := G.rate
  translate x t := ⟨warm x.val t, S.warm_mem t x.property⟩
  longitude x := lon x.val
  act_refl x := Subtype.ext (G.act_refl x.val)
  act_trans e f x := Subtype.ext (G.act_trans e f x.val)
  act_zero e := Subtype.ext (G.act_zero e)
  dist_act e x y := G.dist_act e x.val y.val
  act_prod e f x y := Subtype.ext (G.act_prod e f x.val y.val)
  act_assoc x y z := Subtype.ext (G.act_assoc x.val y.val z.val)
  act_swap x y := Subtype.ext (G.act_swap x.val y.val)
  act_unit x := Subtype.ext (G.act_unit x.val)
  prod_zero A B := Subtype.ext (G.prod_zero A B)
  dist_prod x x' y y' := G.dist_prod x.val x'.val y.val y'.val
  longitude_zero A := G.longitude_zero A
  translate_add x s t := Subtype.ext (G.translate_add x.val s t)
  dist_translate x y t := G.dist_translate x.val y.val t
  act_translate e x t := Subtype.ext (G.act_translate e x.val t)
  translate_prod x y t := Subtype.ext (G.translate_prod x.val y.val t)
  anchor_control e he s t h := Subtype.ext (G.anchor_control e he s t h)

@[simp] theorem rate_geo (A) : rate S.geo A = rate G A := rfl

/-- Inclusion into ambient geometry. -/
def incl (x : State S.geo A) : State G A := x.1

theorem isometry_incl : Isometry (S.incl (A := A)) := isometry_subtype_coe

@[simp] theorem range_incl : Set.range (S.incl (A := A)) = S.set A := Subtype.range_val

@[simp] theorem incl_zero : S.incl (0 : State S.geo A) = 0 := rfl

@[simp] theorem incl_push (e : Gate A B) (x) :
    S.incl (push e x) = push e (S.incl x) := rfl

@[simp] theorem incl_tens (x : State S.geo A) (y : State S.geo B) :
    S.incl (x ⊗ₑ y) = S.incl x ⊗ₑ S.incl y := rfl

@[simp] theorem incl_warm (x : State S.geo A) (t) :
    S.incl (warm x t) = warm (S.incl x) t := rfl

theorem cone [IsCone G] (h : ∀ A x, x ∈ S.set A → ∀ r, 0 ≤ r → dilate r x ∈ S.set A) :
    IsCone S.geo where
  cone A := S.isometry_incl.catCone_of_dilate S.incl_zero (fun x r hr => by
    rw [range_incl]
    exact h _ _ x.2 r hr)

/-- Inclusion as a geometry embedding. -/
def embed : S.geo.Embed G where
  app := S.incl
  map_zero _ := rfl
  map_push _ _ := rfl
  map_tens _ _ := rfl
  isometry _ := S.isometry_incl

end Geo.Sub

end

end OAI.NumberTheory.Langlands.EN
