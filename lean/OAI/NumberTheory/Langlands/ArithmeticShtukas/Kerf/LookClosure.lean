module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.LookLaw.Look
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor.Lower

/-!
# Activating the crossfire law
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter

theorem look_law : LookLaw := by
  intro F _ _ g _ _ _ _ _ _ _ _ W S h hs c b P ready floats rings I U e m here ι a pos u v le
  obtain ⟨M, code⟩ := rings here ι pos
  let K (w : SpanWidth) := Pact.career b ι U c.d.vert (fun _ => w) m
  have crew : c.d.Crew c.d.vert := .vert
  have license (w : SpanWidth) :
      Warranty (K w) id (strait b ι P.t a).Wide
        ((P.v c.d U fun _ => w).recipe m ι a) M := by
    have t := floats.current U crew (fun _ => w)
    exact
      { primed := ⟨_, _, (t.ready here ι).xy⟩
        good := ⟨_, t.price here ι pos⟩
        anchor := ⟨_, _, code crew (fun _ => w), fun _ _ _ _ => rfl⟩ }
  intro _ _ _ _ _ w z
  refine cross_law (K u) (fun _ => v) ((c.diary I).regular U le) ?_ (license u) (license v) w z
  exact Eventually.of_forall fun _ _ p => (Harbor.vert_shortens ready le p).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
