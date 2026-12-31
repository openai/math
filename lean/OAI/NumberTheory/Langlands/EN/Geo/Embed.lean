module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Isometric embedding compatible with gates and tensor

No requirement on temperatures; one use is to install new anchor lines
on a subgeometry.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.Geo

open Lab

variable {K : LabelKit}

structure Embed (G H : Geo K) where
  app {A} : State G A → State H A
  map_zero (A) : app (A := A) 0 = 0
  map_push {A B} (e : Gate A B) (x) : app (push e x) = push e (app x)
  map_tens {A B} (x : State G A) (y : State G B) :
    app (x ⊗ₑ y) = app x ⊗ₑ app y
  isometry (A) : Isometry (app (A := A))

namespace Embed

open Langlands

variable {G H L : Geo K}

instance : CoeFun (G.Embed H) (fun _ => ∀ {A}, State G A → State H A) :=
  ⟨fun e => @app _ _ _ e⟩
attribute [coe] app

attribute [simp] map_zero map_push map_tens

variable (e : G.Embed H) {A : Lab K}

@[simp] theorem inj (x y : State G A) : e x = e y ↔ x = y :=
  (e.isometry A).injective.eq_iff

@[simp] theorem dist_eq (x y : State G A) : dist (e x) (e y) = dist x y :=
  (e.isometry A).dist_eq x y

@[simp] theorem map_interp (x y : State G A) (t) :
    e (interp x y t) = interp (e x) (e y) t :=
  (e.isometry A).interp x y t

@[simp] theorem map_dilate [IsCone G] [IsCone H] (x : State G A) (t) :
    e (dilate t x) = dilate t (e x) :=
  (e.isometry A).dilate (e.map_zero A) t x

def id (G : Geo K) : G.Embed G where
  app x := x
  map_zero _ := rfl
  map_push _ _ := rfl
  map_tens _ _ := rfl
  isometry _ := isometry_id

def trans (f : H.Embed L) : G.Embed L where
  app x := f (e x)
  map_zero _ := by simp
  map_push _ _ := by simp
  map_tens _ _ := by simp
  isometry A := (f.isometry A).comp (e.isometry A)

end Embed

end OAI.NumberTheory.Langlands.EN.Geo
