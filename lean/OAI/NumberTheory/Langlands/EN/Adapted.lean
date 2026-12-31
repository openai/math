module

public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.EN.JAction.Action
public import OAI.NumberTheory.Langlands.EN.LiftGeo
public import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Joint Jensen action in entropy geometry, with respect to a lift
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.EN

open Rack

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {K : LabelKit} {G : Geo K} {F : SGFun K.groupoid (Row.core C)}
  {Ω : Type*}

/-- A closure property allowing arbitrary changes off the mean and center. -/
structure JAction.Patch (J : JensenTest Ω) (j : JAction G J.h) : Prop where
  mem {A} {x y : Ω → State G A} (hx : j.good x) (by' : HasBound y)
      (hc : x J.center = y J.center) (he : ∀ᶠ s in J.source.ae, x s = y s) :
    j.good y

/-- The good families lift to families with joint Jensen tests. -/
def LiftGeo.Adapted (L : LiftGeo G S F) (J : JensenTest Ω) (j : JAction G J.h) : Prop :=
  ∃ g : Gens S Ω, Joint J S g ∧
    ∀ ⦃A⦄ ⦃x : Ω → State G A⦄, j.good x → (fun s ↦ L.map (x s)) ∈ g _

class LiftActionAPI : Prop where
  result {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {K : LabelKit} {G : Geo K} {F : SGFun K.groupoid (Row.core C)}
    (L : LiftGeo G S F) (hL : L.Isometric)
    {Ω : Type} {J : JensenTest Ω} {g : Gens S Ω} (hg : Joint J S g) :
    ∃ j : JAction G J.h, L.Adapted J j ∧ j.Patch J ∧
      ∀ ⦃A⦄ ⦃x : Ω → State G A⦄, (fun s ↦ L.map (x s)) ∈ g _ → j.good x

end OAI.NumberTheory.Langlands.EN
