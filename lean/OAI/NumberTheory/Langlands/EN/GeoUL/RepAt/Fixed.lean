module

public import OAI.NumberTheory.Langlands.EN.UltraGeo
public import OAI.NumberTheory.Langlands.UFrame.FixedLens

/-!
# Fixed finite labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

lemma GeoUL.RepAt.push_const {I : Type} {U : UFrame I} {s : ULScale I}
    {Gs : I → Geo finiteKit} {G : Geo finiteKit} {L : GeoUL U.fixedLens s Gs G}
    {A B : Lab finiteKit} {xs : (i : I) → State (Gs i) A} {x : State G A}
    (hx : L.RepAt (U.fixedLens.base A) xs x) (e : Gate A B) :
    L.Rep (fun i => EN.push e (xs i)) (EN.push e x) :=
  hx.push e (fun _ => e) (U.reps_fixed _)

end OAI.NumberTheory.Langlands.EN
