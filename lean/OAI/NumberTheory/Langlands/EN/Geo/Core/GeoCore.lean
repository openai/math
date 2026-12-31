module

public import OAI.NumberTheory.Langlands.EN.Geo.Sub
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Closure of partial entropy geometry -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Geo

open Lab

variable {K : LabelKit}

/-- Possibly incomplete subsystem. -/
structure Core (G : Geo K) where
  mem {A} : State G A → Prop
  mem_zero (A) : mem (0 : State G A)
  mem_push {A B} (e : Gate A B) {x} : mem x → mem (push e x)
  mem_tens {A B} {x : State G A} {y : State G B} : mem x → mem y → mem (x ⊗ₑ y)
  mem_warm {A} {x : State G A} (t) : mem x → mem (warm x t)
  mem_interp {A} {x : State G A} {y} (t) : mem x → mem y → mem (interp x y t)

namespace Core

variable {G : Geo K} (C : G.Core) {A : Lab K}

def close : G.Sub where
  set A := closure {x | C.mem x}
  closed _ := isClosed_closure
  convex A := by
    intro x hx y hy t _ _
    exact map_mem_closure₂ (f := fun x y => interp x y t)
      (by unfold Function.uncurry; fun_prop) hx hy fun _ hx _ hy => C.mem_interp _ hx hy
  zero_mem A := subset_closure (C.mem_zero A)
  push_mem e _ hx := map_mem_closure (f := push e) (by fun_prop) hx fun _ => C.mem_push e
  tens_mem hx hy :=
    map_mem_closure₂ (f := tens) (by unfold Function.uncurry; fun_prop)
      hx hy fun _ hx _ hy => C.mem_tens hx hy
  warm_mem t hx := map_mem_closure (f := fun x => warm x t) (by fun_prop) hx fun _ => C.mem_warm t

def geo : Geo K := C.close.geo

def embed : C.geo.Embed G := C.close.embed

def ofMem {x : State G A} (h : C.mem x) : State C.geo A := ⟨x, subset_closure h⟩

@[simp] theorem embed_ofMem {x : State G A} (h : C.mem x) :
    C.embed (C.ofMem h) = x := rfl

@[simp] theorem embed_warm (x : State C.geo A) (t) :
    C.embed (warm x t) = warm (C.embed x) t := rfl

theorem dense (A) :
    Dense {x : State C.geo A | C.mem (C.embed x)} := by
  intro x
  rw [(C.embed.isometry A).isEmbedding.isInducing.closure_eq_preimage_closure_image]
  rw [Set.mem_preimage]
  refine closure_mono (s := {x | C.mem x}) ?_ x.2
  exact fun _ h => ⟨C.ofMem h,h,rfl⟩

end Core
end OAI.NumberTheory.Langlands.EN.Geo
