module

public import OAI.NumberTheory.HeckeWeil.EN.Tiny
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Ent OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C02

/-- The length category and realization functor of a single page. -/
structure Book (s : HeckeWeil.Ent.Scale) where
  C : Stage
  [full : C.Full]
  ob : Reg s → C.Obj
  /-- Categorical action of value maps. Contravariant. -/
  map {A B} (f : Value A B) : ob B ⟶ₒ ob A
  map_id (A) : map (Value.id A) = (ob A).id
  map_comp {A B D} {g : Value B D} {f : Value A B} (hg : Quasi g) (hf : Quasi f) :
    map (g ∘ₑ f) = (map f).comp (map g)
  map_add {A B} {f g : Value A B} (hf : Quasi f) (hg : Quasi g) :
    map (f + g) = map f + map g
  map_congr {A B} {f g : Value A B} (h : Tiny (f - g)) : map f = map g
  map_injective {A B} {f : Value A B} (hf : Onto f) : Function.Injective (map f)
  map_surjective {A B} {f : Value A B} (hf : MonoMap f) : Function.Surjective (map f)
  map_junk {A B} {f : Value A B} (hf : ¬ Quasi f) : map f = 0

attribute [instance] Book.full

namespace Book

variable {s : HeckeWeil.Ent.Scale}

/-- Cuts of the object of a label. -/
abbrev Cut (P : Book s) (A : Reg s) := (P.ob A).Cut

/-- Product cut on a product register. -/
def prod (P : Book s) {A B} (X : P.Cut A) (Y : P.Cut B) : P.Cut (A ×ₑ B) :=
  (P.map (Value.fst A B)).map X ⊔ (P.map (Value.snd A B)).map Y

end Book

/-- A generic page, with locals and specialization. -/
structure Pages (s : HeckeWeil.Ent.Scale) {ι : Type} (ν : ι → ℝ) where
  G : Book s
  L (v : ι) (d : ℝ) : Book s
  /-- Specialization to a place and duration. -/
  spec {A} (v : ι) (d : ℝ) : G.Cut A → (L v d).Cut A
  /-- Cost on generic cuts. -/
  cost {A} : G.Cut A → WithTop ℝ
  nonneg_ν (v : ι) : 0 ≤ ν v
  vol (A : Reg s) : (G.ob A).vol = A.rate
  vol_L (v d) (A : Reg s) : ((L v d).ob A).vol = max d 0 * A.rate
  len_spec (v d) {A} (X : G.Cut A) : len (spec v d X) = max d 0 * len X
  spec_mono (v d) {A} : Monotone (spec (A := A) v d)
  map_spec_le (v d) {A B} (f : Value A B) (X : G.Cut B) :
    ((L v d).map f).map (spec v d X) ≤ spec v d ((G.map f).map X)
  cost_nonneg {A} (X : G.Cut A) : 0 ≤ cost X
  cost_lsc (A) : LowerSemicontinuous (cost (A := A))
  cost_bot (A) : cost (⊥ : G.Cut A) = 0
  cost_top (A) : cost (⊤ : G.Cut A) = 0
  cost_prod {A B} (X : G.Cut A) (Y : G.Cut B) :
    cost (G.prod X Y) = cost X + cost Y
  loss_le {A B} (f : Value A B) (X : G.Cut B) (Y : G.Cut A) (S : Finset ι) (d : ι → ℝ) :
    cost (X ⊓ (G.map f).comap Y) + cost (Y ⊔ (G.map f).map X)
      + (↑(∑ v ∈ S, ν v * (
          len (spec v (d v) X ⊓ ((L v (d v)).map f).comap (spec v (d v) Y))
          - max (d v) 0 * len (X ⊓ (G.map f).comap Y)) : ℝ) : WithTop ℝ)
    ≤ cost X + cost Y

end OAI.NumberTheory.BSD.C02
